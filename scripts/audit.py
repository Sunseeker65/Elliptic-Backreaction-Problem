import re, sys
from pathlib import Path
src=Path('EBP.lean').read_text()
log=Path(sys.argv[1]).read_text()
expected={'EBP.'+n for n in re.findall(r'^theorem\s+(\w+)',src,re.M)}
printed=set(re.findall(r'^#print axioms (EBP\.\w+)$',src,re.M))
assert len(expected)==33 and expected==printed, (expected-printed,printed-expected)
assert not re.search(r'^\s*(?:axiom|constant|opaque)\s|\b(?:sorry|admit)\b',src,re.M)
allowed={'propext','Classical.choice','Quot.sound'}
reports=[]
for n,deps in re.findall(r"'(EBP\.\w+)' depends on axioms:\s*\[([^\]]*)\]",log):
    actual={d.strip() for d in deps.split(',') if d.strip()}
    assert actual<=allowed,(n,actual-allowed)
    reports.append(n)
reports+=re.findall(r"'(EBP\.\w+)' does not depend on any axioms",log)
assert set(reports)==expected and len(reports)==len(expected), (expected-set(reports),set(reports)-expected,len(reports))
print(f'All {len(expected)} theorem dependency reports accepted.')
