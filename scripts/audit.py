"""Build Lean and record the axioms of each project theorem, failing closed."""
from pathlib import Path
from hashlib import sha256
import json, re, subprocess, sys

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
THEOREM = re.compile(r'^(?:@\[[^\n]+?\] )?(?:lemma|theorem) ([\w.\']+)', re.M)


def sources():
    base = ROOT
    files = sorted((base / 'Entropy').rglob('*.lean'))
    files = [p for p in files if '.lake' not in p.relative_to(base).parts]
    files.append(base / 'Entropy.lean')
    return base, files


def fingerprint(base, files):
    h = sha256()
    for f in files + [base / 'lean-toolchain', base / 'lakefile.toml', base / 'lake-manifest.json']:
        h.update(f.relative_to(ROOT).as_posix().encode() + b'\0' + f.read_bytes() + b'\0')
    return h.hexdigest()


def declarations(files):
    entries = {}
    for file in files:
        source = file.read_text()
        if re.search(r'\b(sorry|admit|axiom|native_decide)\b', source):
            raise ValueError(f'Unexpected proof escape or axiom in {file.name}')
        for match in THEOREM.finditer(source):
            name = 'Entropy.' + match[1]
            if name in entries:
                raise ValueError(f'Duplicate declaration {name}')
            entries[name] = dict(file=file.relative_to(ROOT).as_posix(),
                                 line=source.count('\n', 0, match.start()) + 1)
    if not entries:
        raise ValueError('No declarations found')
    return entries


def parse(log, entries):
    for name, rec in entries.items():
        pattern = rf"'{re.escape(name)}' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
        hit = re.search(pattern, log)
        if not hit:
            raise ValueError(f'Missing evidence for {name}')
        axioms = {a.strip() for a in (hit[1] or '').split(',') if a.strip()}
        if axioms - ALLOWED:
            raise ValueError(f'Unapproved axioms for {name}: {axioms - ALLOWED}')
        rec['axioms'] = sorted(axioms)


def audit():
    base, files = sources()
    entries = declarations(files)
    subprocess.run(['lake', 'build'], cwd=base, check=True)
    check = base / '.lake' / 'Audit.lean'
    check.write_text('import Entropy\n'
                     + ''.join(f'#print axioms {n}\n' for n in entries))
    proc = subprocess.run(['lake', 'env', 'lean', str(check)], cwd=base, capture_output=True,
                          text=True)
    if proc.returncode:
        sys.exit(proc.stdout + proc.stderr)
    parse(proc.stdout, entries)
    report = dict(toolchain=(base / 'lean-toolchain').read_text().strip(),
                  sha256=fingerprint(base, files), theorems=entries)
    (base / 'proofs.json').write_text(json.dumps(report, indent=2, ensure_ascii=False) + '\n')
    print(f'{len(entries)} declarations checked. All transitive axioms allowed.')


if __name__ == '__main__':
    audit()
