"""Generate the offline page and the Markdown checklist from audited declarations."""
from html import escape as esc
import json, sys
from audit import ROOT, ALLOWED, sources, declarations, fingerprint

SECTIONS = {'1':'Main results', '2':'Free groups and submodularity', '3':'The left–right invariant',
            '4':'Local centralizers', '5':'Conditional entropy and MASAs', '6':'Free group rigidity',
            '7':'Nonamenable groups', 'A':'Stationary couplings', 'B':'Domain examples'}


def read_audit():
    base, files = sources()
    declared = declarations(files)
    record = base / 'proofs.json'
    data = json.loads(record.read_text())
    if data['sha256'] != fingerprint(base, files):
        raise ValueError(f'Outdated audit for {base.name}. Run the Lean audit again.')
    proofs = data['theorems']
    if proofs.keys() != declared.keys():
        raise ValueError('Audit does not cover the current declarations')
    for name, proof in proofs.items():
        if set(proof['axioms']) - ALLOWED or any(proof[k] != v for k,v in declared[name].items()):
            raise ValueError(f'Invalid evidence for {name}')
    return declared, proofs


def validate(rows, declared, proofs):
    byref = {r['ref']:r for r in rows}
    if len(byref) != len(rows):
        raise ValueError('Duplicate reference')
    seen = set()
    def visit(key, stack):
        if key in stack or key not in byref:
            raise ValueError(f'Invalid dependency {stack} → {key}')
        if key in seen:
            return
        row = byref[key]
        for dep in row['depends']:
            visit(dep, stack + [key])
        if set(row['proofs']) - declared.keys():
            raise ValueError('Unknown proof at ' + key)
        for proof in row.get('revision_proofs', []):
            if proof not in row['proofs'] or proof not in proofs:
                raise ValueError('Missing revised proof for ' + key)
        if row.get('complete'):
            if row['complete'] not in row['proofs'] or row['complete'] not in proofs:
                raise ValueError('Missing final declaration for ' + key)
            if row['remaining'] or any(byref[d]['status'] != 'Checked' for d in row['depends']):
                raise ValueError('Unresolved obligations for ' + key)
            row['status'] = 'Checked'
        elif any(p in proofs for p in row['proofs']):
            row['status'] = 'Partial'
        elif row['proofs']:
            row['status'] = 'Unbuilt'
        else:
            row['status'] = 'Planned'
        seen.add(key)
    for key in byref:
        visit(key, [])
    if declared.keys() - {p for r in rows for p in r['proofs']}:
        raise ValueError('Assign all new declarations to a manuscript target')
    return byref


def badge(status):
    return f'<span class="badge {status.lower()}">{status}</span>'


def link(ref):
    return f'<a class="dep" href="#r{ref}">{ref}</a>'


def proof_html(name, rec, checked):
    path = rec['file']
    src = (ROOT/path).read_text().splitlines()
    code = '\n'.join(src[rec['line']-1:]).split('\n\n', 1)[0].strip()
    label = 'Checked' if checked else 'Unbuilt'
    axioms = ', '.join(rec['axioms']) if checked else 'Awaiting verification'
    return f"""<details class="code"><summary>{badge(label)}<code>{esc(name)}</code></summary>
      <div class="source">{path} · line {rec['line']}</div><pre>{esc(code)}</pre>
      <div class="source">{'Axioms · ' if checked else ''}{esc(axioms)}</div></details>"""


def domain_definitions():
    parts = []
    for module, name in [('DomainFailure', 'domainFailure'), ('DomainProduct', 'domainProduct'),
                         ('DomainExamples', 'domainCentralizerProduct'), ('DomainExample', 'domainUndefined')]:
        path = f'Entropy/Matrix/{module}.lean'
        src = (ROOT/path).read_text()
        start = src.index('def ' + name + ' ')
        code = src[start:].split('\n\n', 1)[0]
        parts.append(f'<details class="code"><summary>Definition <code>Entropy.{name}</code></summary>'
                     f'<div class="source">{path}</div><pre>{esc(code)}</pre></details>')
    return ''.join(parts)


def render():
    decl,proofs = read_audit()
    rows = json.loads((ROOT/'targets.json').read_text())
    index = validate(rows, decl, proofs)
    nav,sections = [],[]
    checked = sum(t['status'] == 'Checked' for t in rows)
    coverage = (f'All {checked} targets are checked, including both appendices.'
                if checked == len(rows) else f'{checked} of {len(rows)} targets are checked.')
    baseline = 'The source is the 22 December 2026 manuscript.'
    law = 'The general nonamenable cases of Theorem 1.2 and Corollary 1.3 use the Gaboriau–Lyons random embedding as an explicit hypothesis.'
    md = ['# Formalization status','',
      'Generated from targets.json and the Lean audit. The count includes 37 manuscript targets and two free-group supplements, Theorem 1.2a and Corollary 1.3a.','',
      f'The project has {len(proofs)} checked Lean declarations.','',
      ' '.join((coverage, baseline, law)),'',
      '| Reference | Statement | Status | Depends on | Final declaration or outstanding work |',
      '| --- | --- | --- | --- | --- |']
    for k,heading in SECTIONS.items():
        group = [r for r in rows if r['ref'].split('.')[0]==k]
        if not group:
            continue
        nav.append(f'<a href="#s{k}"><span>{k}</span>{esc(heading)}</a>')
        parts = [f'<section id="s{k}"><h2><small>{"§ " if k.isdigit() else "App. "}{k}</small>{esc(heading)}</h2>']
        for r in group:
            ref, status, title = r['ref'],r['status'],esc(r['title'])
            evidence = [r.get('complete',''), *r.get('revision_proofs', [])]
            md.append(f"| {r['kind']} {ref} | {r['title']} | {status} | {', '.join(r['depends']) or '—'} | {r['remaining'] or ', '.join(evidence)} |")
            deps = ' '.join(map(link,r['depends']))
            uses = ' '.join(link(rr['ref']) for rr in rows if ref in rr['depends'])
            names = r['proofs']
            detail = ''.join(proof_html(n, proofs.get(n,decl[n]), n in proofs) for n in names)
            if ref == 'B':
                detail = domain_definitions() + detail
            main = ref in ('1.1','1.2','1.2a','1.3a','2.4')
            claim = esc(r['statement'])
            formula = {'1.1':'<i>f</i><sub>lr</sub>(α<sup>D</sup>, ψ<sub>D</sub>) = <i>f</i><sub>ab</sub>(σ<sup>D</sup>) = <i>H</i><sub>D</sub>',
                       '1.3a':'σ<sup>D</sup> ≅ σ<sup>E</sup> &nbsp; ⇔ &nbsp; Λ<sub>D</sub> = Λ<sub>E</sub>',
                       '1.2':'Λ<sub>D</sub> = Λ<sub>E</sub> &nbsp; · &nbsp; α<sub>g</sub><sup>E</sup> ∘ T = β<sub>χ(g)</sub><sup>E</sup> ∘ T ∘ α<sub>g</sub><sup>D</sup>'}.get('1.2' if ref == '1.2a' else ref)
            more = ''
            if deps: more += '<div class="links">Uses '+deps+'</div>'
            if uses: more += '<div class="links">Used in '+uses+'</div>'
            if r['remaining']:
                more += '<p><b>Open work</b> &nbsp;'+esc(r['remaining'])+'</p>'
            else:
                more += '<p><b>Complete proof</b> &nbsp;<code>'+esc(r['complete'])+'</code></p>'
                if r.get('revision_proofs'):
                    more += '<p><b>December 22 revision</b> ' + ', '.join(
                        '<code>'+esc(n)+'</code>' for n in r['revision_proofs']) + '</p>'
            page = f"p. {r['page']}" if r['page'] else "Supplement"
            head = f'{r["kind"]} {ref}'
            parts.append(f"""<details class="entry" id="r{ref}" data-state="{status}" data-section="{k}">
              <summary><span class="head"><span class="ref">{head}</span>{badge(status)}<span class="page">{page}</span></span>
              <span class="title">{title}</span>
              {f'<span class="formula">{formula}</span>' if formula else ''}
              {f'<span class="claim">{claim}</span>' if main else ''}</summary>
              <div class="more">{'' if main else f'<p class="claim">{claim}</p>'}{more}{detail}</div></details>""")
        sections.append('\n'.join(parts)+'</section>')
    counts = {s:sum(r['status']==s for r in rows) for s in ['Checked','Partial','Unbuilt','Planned']}
    filters = ''.join(f'<option value="{s}">{s} ({v})</option>' for s,v in counts.items())
    body = (ROOT/'site/template.html').read_text()
    values = dict(COVERAGE=coverage, NAV=''.join(nav), SECTIONS='\n'.join(sections), TOTAL=len(rows),
                  FILTERS=filters, NPROOFS=len(proofs), CHECKED=counts['Checked'],
                  PARTIAL=counts['Partial'],
                  MAINNOTE=('The two main theorems remain open in Lean.' if all(index[k]['status']!='Checked' for k in ['1.1','1.2']) else 'Theorem 1.2 and Corollary 1.3 take the Gaboriau–Lyons law as an explicit hypothesis. The free-group proofs 1.2a and 1.3a are independent of it.'),
                  CORE=(ROOT/'lean-toolchain').read_text().strip().split(':v')[-1])
    for key,val in values.items():
        body = body.replace('@@'+key+'@@',str(val))
    body = '\n'.join(line.rstrip() for line in body.splitlines()) + '\n'
    if '@@' in body:
        raise ValueError('Unresolved template variable')
    for filename, data in [('index.html',body),('STATUS.md','\n'.join(md)+'\n')]:
        target = ROOT/filename
        if '--check' in sys.argv:
            if not target.exists() or target.read_text()!=data:
                sys.exit(f'{filename} is out of date')
        else:
            target.write_text(data)
    print(counts, 'Lean declarations:',len(proofs))


if __name__ == '__main__':
    render()
