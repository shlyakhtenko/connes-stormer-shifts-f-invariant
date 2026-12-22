"""Regression checks for the report, proof audit and manuscript dependencies."""
from html.parser import HTMLParser
import copy, json, re, subprocess, unittest, shutil
from audit import ROOT, parse
from render import validate, read_audit

LATEST = 'https://github.com/shlyakhtenko/connes-stormer-shifts-f-invariant/blob/main/index.html?raw=1'

class Page(HTMLParser):
    def __init__(self):
        super().__init__()
        self.ids, self.links, self.states = [], [], {}
    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        if 'id' in a:
            self.ids.append(a['id'])
        if tag == 'a':
            self.links.append(a['href'])
        if 'data-state' in a:
            self.states[a['id'][1:]] = a['data-state']

class ReportTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = json.loads((ROOT/'targets.json').read_text())
        cls.declared, cls.proofs = read_audit()
        cls.html = (ROOT/'index.html').read_text()
        cls.page = Page()
        cls.page.feed(cls.html)

    def test_reload(self):
        page = (ROOT/'index.html').read_text()
        self.assertEqual(page.count('id="reload"'), 1)
        self.assertEqual(self.page.links.count(LATEST), 1)
        link = re.search(r'<a id="reload" [^>]*>', page)[0]
        self.assertIn(LATEST.replace('&', '&amp;'), link)
        self.assertIn('target="_blank"', link)
        self.assertIn('rel="noopener noreferrer"', link)
        self.assertNotIn('location.reload', page)
        self.assertNotIn('window.open(', page)
        self.assertIn('id="reload-help"', page)

    def test_navigation(self):
        self.assertEqual(len(self.page.ids),len(set(self.page.ids)))
        for href in self.page.links:
            if href == LATEST:
                continue
            self.assertTrue(href.startswith('#') and href[1:] in self.page.ids,href)
        self.assertNotIn('@@',self.html)

    def test_coverage(self):
        refs = {f'{k}.{i}' for k,n in zip('1234567A',[3,4,6,2,6,6,6,3]) for i in range(1,n+1)}
        refs.update({'B','1.2a','1.3a'})
        self.assertEqual(refs,set(self.page.states))
        result = validate(copy.deepcopy(self.rows),self.declared,self.proofs)
        self.assertEqual({k:v['status'] for k,v in result.items()},self.page.states)
        self.assertEqual(self.page.states['2.4'],'Checked')
        for name in self.proofs:
            self.assertIn('<code>'+name+'</code>',self.html)

    def test_release_coverage(self):
        self.assertEqual(len(self.rows), 39)
        self.assertEqual(set(self.page.states.values()), {'Checked'})
        self.assertTrue(all(not r['remaining'] and r['complete'] in self.proofs for r in self.rows))
        self.assertIn('All 39 targets are checked', self.html)
        self.assertIn('All 39 targets are checked', (ROOT/'STATUS.md').read_text())
        self.assertIn('Entropy.domain_examples', self.html)
        self.assertNotIn('Appendix B remains open', self.html)
        self.assertIn('Gaboriau–Lyons', self.html)

    def test_revised_manuscript(self):
        self.assertIn('22 December 2026', self.html)
        self.assertIn('39 pages', self.html)
        rows = {r['ref']: r for r in self.rows}
        for ref, page, names in [
            ('3.2', 9, ['observation_coordinates', 'state_fixed_observation']),
            ('7.3', 28, ['site_projection_supremum']),
            ('B', 36, ['domain_label_gap', 'domain_fixed_label_limit', 'domain_conditional_transfer'])
        ]:
            self.assertEqual(rows[ref]['page'], page)
            self.assertEqual(rows[ref]['revision_proofs'], ['Entropy.' + n for n in names])
            bad = copy.deepcopy(self.rows)
            entry = next(r for r in bad if r['ref'] == ref)
            entry['proofs'].remove(entry['revision_proofs'][0])
            with self.assertRaisesRegex(ValueError, 'Missing revised proof'):
                validate(bad, self.declared, self.proofs)

    def test_free_group_independence(self):
        self.assertEqual(self.page.states['1.2a'], 'Checked')
        self.assertEqual(self.page.states['1.3a'], 'Checked')
        todo = ['Entropy.Matrix.FreeBinary']
        seen = set()
        while todo:
            module = todo.pop()
            if module in seen:
                continue
            seen.add(module)
            self.assertFalse(module.startswith('Entropy.External'), module)
            path = ROOT.joinpath(*module.split('.')).with_suffix('.lean')
            source = path.read_text()
            self.assertNotIn('GaboriauLyonsInput', source)
            todo.extend(re.findall(r'^\s*import\s+(Entropy[.\w]*)', source, re.M))
        self.assertIn('Entropy.Matrix.FreeGroupRigidity', seen)
        self.assertIn('Entropy.Matrix.FreeLifting', seen)

    def test_reject_cycle_and_unknown(self):
        for key in ['1.1','9.9']:
            bad = copy.deepcopy(self.rows)
            bad[0]['depends'].append(key)
            with self.assertRaises(ValueError):
                validate(bad,self.declared,self.proofs)

    def test_reject_unsupported_completion(self):
        bad = copy.deepcopy(self.rows)
        bad[0]['complete']='Entropy.free_vanishing'
        with self.assertRaises(ValueError):
            validate(bad,self.declared,self.proofs)

    def test_reject_unknown_axioms_and_missing_evidence(self):
        for text in ["'a' depends on axioms: [sorryAx]", "'a' depends on axioms: [other]",'']:
            with self.assertRaises(ValueError):
                parse(text,{'a':{}})

    @unittest.skipUnless(shutil.which('node'),'Node unavailable')
    def test_javascript_syntax(self):
        js = re.search(r'<script>(.*?)</script>',self.html,re.S)[1]
        subprocess.run(['node','--check'],input=js,text=True,check=True)

if __name__ == '__main__':
    unittest.main(verbosity=2)
