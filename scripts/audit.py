import re, sys
from pathlib import Path
src=Path('EBP.lean').read_text()
log=Path(sys.argv[1]).read_text()
expected={'EBP.'+n for n in re.findall(r'^theorem\s+(\w+)',src,re.M)}
printed=set(re.findall(r'^#print axioms (EBP\.\w+)$',src,re.M))
baseline = {"EBP." + n for n in ['background_X', 'background_Y', 'background_ricci', 'background_euler', 'background_ricciSq', 'background_riemannSq', 'conformal_weyl_identity', 'gauss_bonnet_identity', 'anomaly_from_euler', 'anomaly_even', 'anomaly_strict_decrease', 'anomaly_injective_positive', 'two_point_obstruction', 'elliptic_backreaction_obstruction', 'stress_trace', 'stress_difference', 'stress_derivative', 'stress_conservation_algebra', 'anomaly_equation_of_state', 'discriminant_identity', 'discriminant_nonnegative', 'restricted_minimum_scale', 'curve_quotient', 'b_ricci_from_jets', 'b_euler_from_jets', 'b_acceleration_from_first_integral', 'b_ricci_derivative_zero', 'b_trace_determines_pressure', 'b_conservation_trace_equiv', 'b_reconstruction_weighted_derivative', 'b_weighted_difference_derivative', 'b_reconstruction_pointwise', 'b_reconstruction_constant_unique']}
assert baseline <= expected, ("Missing previously verified declarations", baseline-expected)
assert expected == printed, (expected-printed,printed-expected)
assert len(re.findall(r"^theorem\s+(\w+)",src,re.M)) == len(expected)
assert len(re.findall(r"^#print axioms (EBP\.\w+)$",src,re.M)) == len(expected)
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
