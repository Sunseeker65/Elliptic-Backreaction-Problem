# Elliptic Backreaction Problem — Package A

Stephan U. Breu · ESGSG · 5 December 2026

Initial candidate Lean 4.32.0 certificate. The supplied GLT certificate uses 4.36.0 and has 405 accepted dependency reports; this independent package intentionally uses 4.32.0 as requested. No GLT certificate is imported or modified. Exact upstream version compatibility is checked by CI, not assumed verified locally.

## Scope

23 theorem declarations: reduced FLRW jet identities, curvature contractions, anomaly parity and injectivity, two-point and function-level trace obstruction, stress reconstruction identities and derivative, discriminant restriction, and algebraic quotient equivalence. The physical FLRW curvature and QFT trace-anomaly formulae are external inputs, not formalized tensor geometry or local covariant renormalization. The obstruction is local at positive scale factor and requires nonzero radiation, total anomaly and gravitational coupling. The restricted quadratic Friedmann model assumes the effective Box R coefficient is zero; its lower scale bound is not a bounce theorem.

## Reproduction

Run `lake update`, `lake exe cache get`, `lake build --wfail`, `lake env lean EBP.lean > ebp-verification-local.log 2>&1` and `python3 scripts/audit.py ebp-verification-local.log`. The workflow archives the commit-specific log and checks every theorem for dependencies outside propext, Classical.choice and Quot.sound. The expected count is 23. A green run is required before calling this formalized.

Local status: 16 symbolic residual checks passed. No Lean executable or Mathlib cache was available locally and GitHub DNS failed; compilation and dependency audit are pending. The scripts and symbolic log are included. Symbolic checks do not verify inequalities or Lean tactics.

## Research register (open, not prescriptive)

Next closure obligations: derive reduced curvature expressions from metric/jet conventions; prove reconstruction uniqueness by integrating the conservation law; connect trace counterterms to geometric identities; derive the restricted Friedmann law from general FLRW conservation; classify the normalised backreaction curve, branch points and time differential; study analytic continuation and finite-gap obstructions, then general renormalisation, linear response and physical stability. Preserve counterexamples and degenerate parameter cases. The working paper is a guide, not a fixed research specification.

## Correction to working paper v0.1

The symbolic audit detected an incorrect pressure coefficient in section 4: replace 7 BC²/(12 a⁸) with 5 BC²/(12 a⁸), and w = 7/3 with w = 5/3. The energy density and anomaly are unchanged. The corrected pressure obeys both trace and conservation. The working paper is not silently modified.
