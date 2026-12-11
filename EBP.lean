
/-! AX98: canonical commutator algebra, phase-space transport, off-diagonal
response and geometric transport identities. Append to the verified EBP file.
This block does not assert existence of a continuum Hadamard state, a product
of singular distributions, or a geometric renormalized stress tensor.
The ring identities apply to bosonic CCR and fermionic CAR separately.
-/
namespace EBP.AX98

noncomputable section

set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

section Algebra
variable {A : Type*} [Ring A]

def comm (a b : A) : A := a*b-b*a
def anti (a b : A) : A := a*b+b*a

theorem comm_swap (a b : A) : comm a b = -comm b a := by
  unfold comm; noncomm_ring

theorem comm_self (a : A) : comm a a = 0 := by
  unfold comm; noncomm_ring

theorem comm_add_left (a b c : A) : comm (a+b) c = comm a c + comm b c := by
  unfold comm; noncomm_ring

theorem comm_add_right (a b c : A) : comm a (b+c) = comm a b + comm a c := by
  unfold comm; noncomm_ring

theorem comm_mul_left (a b c : A) : comm (a*b) c = a*comm b c + comm a c*b := by
  unfold comm; noncomm_ring

theorem comm_mul_right (a b c : A) : comm a (b*c) = comm a b*c + b*comm a c := by
  unfold comm; noncomm_ring

theorem comm_jacobi (a b c : A) :
    comm a (comm b c) + comm b (comm c a) + comm c (comm a b) = 0 := by
  unfold comm; noncomm_ring

theorem comm_quad (a b c d : A) :
    comm (a*b) (c*d) = a*comm b c*d + a*c*comm b d +
      comm a c*d*b + c*comm a d*b := by
  unfold comm; noncomm_ring

theorem car_quad (a b c d : A) :
    comm (a*b) (c*d) = a*anti b c*d - a*c*anti b d +
      anti a c*d*b - c*anti a d*b := by
  unfold comm anti; noncomm_ring

theorem car_linear (a b c : A) :
    comm (a*b) c = a*anti b c - anti a c*b := by
  unfold comm anti; noncomm_ring

theorem comm_central_sub (a b u v : A)
    (hu : comm u b = 0) (hv : comm a v = 0) (huv : comm u v = 0) :
    comm (a-u) (b-v) = comm a b := by
  unfold comm at *
  calc
    (a-u)*(b-v)-(b-v)*(a-u) =
      (a*b-b*a)-(u*b-b*u)-(a*v-v*a)+(u*v-v*u) := by noncomm_ring
    _ = a*b-b*a := by rw [hu,hv,huv]; simp

theorem comm_quad_locality (a b c d : A)
    (hbc : comm b c = 0) (hbd : comm b d = 0)
    (hac : comm a c = 0) (had : comm a d = 0) : comm (a*b) (c*d) = 0 := by
  rw [comm_quad,hbc,hbd,hac,had]; simp

theorem car_quad_locality (a b c d : A)
    (hbc : anti b c = 0) (hbd : anti b d = 0)
    (hac : anti a c = 0) (had : anti a d = 0) : comm (a*b) (c*d) = 0 := by
  rw [car_quad,hbc,hbd,hac,had]; simp

theorem boson_square (a b : A) (h : comm a b*a = a*comm a b)
    (h' : comm a b*b = b*comm a b) :
    comm (a*a) (b*b) = 2*comm a b*(a*b+b*a) := by
  rw [comm_quad]
  have h1 : a*comm a b*b = comm a b*a*b := by rw [h]
  have h2 : a*b*comm a b = comm a b*a*b := by
    calc
      a*b*comm a b = a*(b*comm a b) := by noncomm_ring
      _ = a*(comm a b*b) := by rw [h']
      _ = comm a b*a*b := by rw [h]; noncomm_ring
  have h3 : b*comm a b*a = comm a b*b*a := by rw [h']
  rw [h1,h2,h3]
  noncomm_ring

end Algebra

section Expectation
variable {A : Type*} [Ring A] [Module ℂ A]

-- The algebra action and the linear functional are supplied by a representation.
-- No positivity or quasifree-state existence is asserted here.
theorem expectation_comm_swap (ω : A →ₗ[ℂ] ℂ) (a b : A) :
    ω (comm a b) = -ω (comm b a) := by
  rw [comm_swap a b, map_neg]

theorem expectation_comm_add (ω : A →ₗ[ℂ] ℂ) (a b c : A) :
    ω (comm (a+b) c) = ω (comm a c) + ω (comm b c) := by
  rw [comm_add_left,map_add]

theorem expectation_car_local (ω : A →ₗ[ℂ] ℂ) (a b c d : A)
    (hbc : anti b c = 0) (hbd : anti b d = 0)
    (hac : anti a c = 0) (had : anti a d = 0) : ω (comm (a*b) (c*d)) = 0 := by
  rw [car_quad_locality a b c d hbc hbd hac had,map_zero]

theorem expectation_ccr_local (ω : A →ₗ[ℂ] ℂ) (a b c d : A)
    (hbc : comm b c = 0) (hbd : comm b d = 0)
    (hac : comm a c = 0) (had : comm a d = 0) : ω (comm (a*b) (c*d)) = 0 := by
  rw [comm_quad_locality a b c d hbc hbd hac had,map_zero]

end Expectation

section WickContractions
-- Algebraic contractions of a complex two-point function, before taking
-- coincident limits. The required analytic product is a separate problem.
def bosonCross (ac ad bc bd : ℂ) : ℂ := ac*bd+ad*bc
def fermionCross (ac ad bc bd : ℂ) : ℂ := -ac*bd+ad*bc

theorem boson_wick_connected (ab cd ac ad bc bd : ℂ) :
    ab*cd+ac*bd+ad*bc-ab*cd = bosonCross ac ad bc bd := by
  unfold bosonCross; ring

theorem fermion_wick_connected (ab cd ac ad bc bd : ℂ) :
    ab*cd-ac*bd+ad*bc-ab*cd = fermionCross ac ad bc bd := by
  unfold fermionCross; ring

theorem boson_cross_swap_left (ac ad bc bd : ℂ) :
    bosonCross ac ad bc bd = bosonCross bc bd ac ad := by
  unfold bosonCross; ring

theorem fermion_cross_swap_left (ac ad bc bd : ℂ) :
    fermionCross ac ad bc bd = -fermionCross bc bd ac ad := by
  unfold fermionCross; ring

theorem boson_cross_factor (ac ad bc bd k l : ℂ) :
    bosonCross (k*ac) (k*ad) (l*bc) (l*bd) = k*l*bosonCross ac ad bc bd := by
  unfold bosonCross; ring

theorem fermion_cross_factor (ac ad bc bd k l : ℂ) :
    fermionCross (k*ac) (k*ad) (l*bc) (l*bd) = k*l*fermionCross ac ad bc bd := by
  unfold fermionCross; ring

theorem square_wick_difference (w z : ℂ) : 2*w^2-2*z^2 = 2*(w-z)*(w+z) := by ring

theorem square_wick_response_nonzero (w z : ℂ) (h₁ : w ≠ z) (h₂ : w ≠ -z) :
    2*w^2-2*z^2 ≠ 0 := by
  rw [square_wick_difference]
  have hd : w-z ≠ 0 := sub_ne_zero.mpr h₁
  have hs : w+z ≠ 0 := by
    intro h
    apply h₂
    calc
      w = (w+z)-z := by ring
      _ = -z := by rw [h,zero_sub]
  exact mul_ne_zero (mul_ne_zero (by norm_num) hd) hs

end WickContractions

section PhaseSpace
-- Exact two-dimensional canonical phase space of one scalar mode.
def symp (q p r s : ℝ) : ℝ := q*s-p*r

theorem symp_skew (q p r s : ℝ) : symp q p r s = -symp r s q p := by
  unfold symp; ring

theorem symp_alternating (q p : ℝ) : symp q p q p = 0 := by
  unfold symp; ring

theorem symp_nondegenerate (q p : ℝ) (h : ∀ r s : ℝ, symp q p r s = 0) : q=0 ∧ p=0 := by
  have hq := h 0 1
  have hp := h 1 0
  simp [symp] at hq hp
  exact ⟨hq,hp⟩

theorem symp_matrix (a b c d q p r s : ℝ) :
    symp (a*q+b*p) (c*q+d*p) (a*r+b*s) (c*r+d*s) = (a*d-b*c)*symp q p r s := by
  unfold symp; ring

theorem symp_matrix_iff (a b c d : ℝ) :
    (∀ q p r s : ℝ, symp (a*q+b*p) (c*q+d*p) (a*r+b*s) (c*r+d*s) = symp q p r s) ↔
    a*d-b*c=1 := by
  constructor
  · intro h
    have h₀ := h 1 0 0 1
    simpa [symp] using h₀
  · intro h q p r s
    rw [symp_matrix,h,one_mul]

theorem symp_inverse_left (a b c d q p : ℝ) (h : a*d-b*c=1) :
    d*(a*q+b*p)-b*(c*q+d*p)=q ∧ -c*(a*q+b*p)+a*(c*q+d*p)=p := by
  constructor
  · linear_combination q*h
  · linear_combination p*h

theorem symp_inverse_right (a b c d q p : ℝ) (h : a*d-b*c=1) :
    a*(d*q-b*p)+b*(-c*q+a*p)=q ∧ c*(d*q-b*p)+d*(-c*q+a*p)=p := by
  constructor
  · linear_combination q*h
  · linear_combination p*h

theorem symp_composition (a b c d e f g h : ℝ) :
    (a*e+b*g)*(c*f+d*h)-(a*f+b*h)*(c*e+d*g) = (a*d-b*c)*(e*h-f*g) := by ring

theorem symp_ode_derivative (q p r s : ℝ → ℝ) (t Ω : ℝ)
    (hq : HasDerivAt q (p t) t) (hp : HasDerivAt p (-Ω*q t) t)
    (hr : HasDerivAt r (s t) t) (hs : HasDerivAt s (-Ω*r t) t) :
    HasDerivAt (fun x => symp (q x) (p x) (r x) (s x)) 0 t := by
  have H := (hq.mul hs).sub (hp.mul hr)
  convert H using 1 <;> simp [symp] <;> ring

theorem symp_hamiltonian_derivative (q p r s : ℝ → ℝ) (t A B C : ℝ)
    (hq : HasDerivAt q (A*q t+B*p t) t)
    (hp : HasDerivAt p (C*q t-A*p t) t)
    (hr : HasDerivAt r (A*r t+B*s t) t)
    (hs : HasDerivAt s (C*r t-A*s t) t) :
    HasDerivAt (fun x => symp (q x) (p x) (r x) (s x)) 0 t := by
  have H := (hq.mul hs).sub (hp.mul hr)
  convert H using 1 <;> simp [symp] <;> ring

theorem canonical_covariance_invariance (a b c d x y z : ℝ) :
    (a^2*x+2*a*b*y+b^2*z)*(c^2*x+2*c*d*y+d^2*z)-
      (a*c*x+(a*d+b*c)*y+b*d*z)^2 = (a*d-b*c)^2*(x*z-y^2) := by ring

theorem canonical_uncertainty_invariance (a b c d x y z : ℝ) (h : a*d-b*c=1)
    (hu : (1/4:ℝ) ≤ x*z-y^2) :
    (1/4:ℝ) ≤ (a^2*x+2*a*b*y+b^2*z)*(c^2*x+2*c*d*y+d^2*z)-
      (a*c*x+(a*d+b*c)*y+b*d*z)^2 := by
  rw [canonical_covariance_invariance,h]
  simpa using hu

end PhaseSpace

section CausalResponse
variable {X : Type*}
-- A pointwise retarded kernel is NOT a multiplication of distributions.
noncomputable def retarded (past : X → X → Prop) (K : X → X → ℂ) (x y : X) : ℂ := by
  classical
  exact if past x y then -Complex.I*K x y else 0

theorem retarded_future_zero (past : X → X → Prop) (K : X → X → ℂ) (x y : X)
    (h : ¬ past x y) : retarded past K x y = 0 := by
  classical
  simp [retarded,h]

theorem retarded_past_value (past : X → X → Prop) (K : X → X → ℂ) (x y : X)
    (h : past x y) : retarded past K x y = -Complex.I*K x y := by
  classical
  simp [retarded,h]

theorem retarded_nonzero (past : X → X → Prop) (K : X → X → ℂ) (x y : X)
    (h : past x y) (hk : K x y ≠ 0) : retarded past K x y ≠ 0 := by
  rw [retarded_past_value past K x y h]
  exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hk

theorem retarded_add (past : X → X → Prop) (K L : X → X → ℂ) (x y : X) :
    retarded past (fun u v => K u v+L u v) x y = retarded past K x y+retarded past L x y := by
  classical
  by_cases h : past x y <;> simp [retarded,h,mul_add]

theorem retarded_causal_split (past : X → X → Prop) (K : X → X → ℂ) (x y : X)
    (hp : past x y) (hf : ¬ past y x) :
    retarded past K x y-retarded past K y x = -Complex.I*K x y := by
  rw [retarded_past_value past K x y hp, retarded_future_zero past K y x hf,sub_zero]

-- Contact distributions are represented here by their defining annihilation
-- on tests in a designated off-diagonal subspace. No topology is assumed.
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

def localOn (S : Submodule ℂ V) (L : V →ₗ[ℂ] ℂ) : Prop := ∀ f ∈ S, L f=0

theorem local_add (S : Submodule ℂ V) (L M : V →ₗ[ℂ] ℂ)
    (hL : localOn S L) (hM : localOn S M) : localOn S (L+M) := by
  intro f hf
  change L f+M f=0
  rw [hL f hf,hM f hf,add_zero]

theorem local_smul (S : Submodule ℂ V) (L : V →ₗ[ℂ] ℂ) (c : ℂ)
    (hL : localOn S L) : localOn S (c • L) := by
  intro f hf
  change c*L f=0
  rw [hL f hf,mul_zero]

theorem local_difference (S : Submodule ℂ V) (L M : V →ₗ[ℂ] ℂ)
    (hL : localOn S L) (hM : localOn S M) : localOn S (L-M) := by
  intro f hf
  change L f-M f=0
  rw [hL f hf,hM f hf,sub_zero]

theorem contact_cannot_cancel (S : Submodule ℂ V) (R L : V →ₗ[ℂ] ℂ)
    (hL : localOn S L) (f : V) (hf : f ∈ S) (hR : R f ≠ 0) : (R+L) f ≠ 0 := by
  change R f+L f ≠ 0
  rw [hL f hf,add_zero]
  exact hR

theorem contact_invariant_restriction (S : Submodule ℂ V) (R L : V →ₗ[ℂ] ℂ)
    (hL : localOn S L) : ∀ f ∈ S, (R+L) f=R f := by
  intro f hf
  change R f+L f=R f
  rw [hL f hf,add_zero]

theorem response_nonlocal_after_contact (S : Submodule ℂ V) (R L : V →ₗ[ℂ] ℂ)
    (hL : localOn S L) (hR : ¬ localOn S R) : ¬ localOn S (R+L) := by
  intro h
  apply hR
  intro f hf
  rw [← contact_invariant_restriction S R L hL f hf]
  exact h f hf

end CausalResponse

section Geometry
-- Geometric identities for radial Hessians, with actual differentiation
-- of the radial world function still to be connected to the AX97 family.
theorem radial_eigen_radial (u v x y z : ℝ) (h : x^2+y^2+z^2=1) :
    (u*x*x+v*(1-x*x))*x + (u-v)*x*y*y + (u-v)*x*z*z=u*x := by
  linear_combination ((u-v)*x)*h

theorem radial_eigen_transverse (u v x y z a b c : ℝ) (h : x*a+y*b+z*c=0) :
    (u*x*x+v*(1-x*x))*a+(u-v)*x*y*b+(u-v)*x*z*c=v*a := by
  linear_combination ((u-v)*x)*h

theorem radial_spatial_det (u v x y z : ℝ) (h : x^2+y^2+z^2=1) :
    let A := v+(u-v)*x^2
    let B := v+(u-v)*y^2
    let C := v+(u-v)*z^2
    let D := (u-v)*x*y
    let E := (u-v)*x*z
    let F := (u-v)*y*z
    A*B*C+2*D*E*F-A*F^2-B*E^2-C*D^2 = u*v^2 := by
  dsimp
  linear_combination ((u-v)*v^2)*h

theorem radial_four_det (a b c d v : ℝ) :
    a*d*v*v-b*c*v*v=(a*d-b*c)*v^2 := by ring

theorem radial_four_det_nonzero (a b c d v : ℝ) (h : a*d-b*c ≠ 0) (hv : v ≠ 0) :
    (a*d-b*c)*v^2 ≠ 0 := mul_ne_zero h (pow_ne_zero 2 hv)

-- Four dimensional conformal metric volume density = a^4 for positive a.
theorem conformal_volume_positive (a : ℝ) (ha : 0<a) : 0<a^4 := by positivity

theorem vanVleck_conformal_weight (D a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    D/(a^4*b^4)*(a*b)^4=D := by
  field_simp [ha,hb] <;> ring

theorem flat_world_eikonal (t x y z : ℝ) :
    -t^2+x^2+y^2+z^2=2*((-t^2+x^2+y^2+z^2)/2) := by ring

theorem conformal_massless_mode (a da dda q dq ddq k : ℝ) (ha : a ≠ 0) :
    let φ := q/a
    let dφ := dq/a-q*da/a^2
    let ddφ := ddq/a-2*dq*da/a^2-q*dda/a^2+2*q*da^2/a^3
    ddφ+2*(da/a)*dφ+(k^2+dda/a)*φ=(ddq+k^2*q)/a := by
  dsimp
  field_simp [ha] <;> ring

theorem conformal_mode_solution (a da dda q dq ddq k : ℝ) (ha : a ≠ 0)
    (h : ddq+k^2*q=0) :
    (ddq/a-2*dq*da/a^2-q*dda/a^2+2*q*da^2/a^3)+
    2*(da/a)*(dq/a-q*da/a^2)+(k^2+dda/a)*(q/a)=0 := by
  calc
    _ = (ddq+k^2*q)/a := conformal_massless_mode a da dda q dq ddq k ha
    _ = 0 := by rw [h,zero_div]

theorem conformal_canonical_symp (a da q p r s : ℝ) (ha : a ≠ 0) :
    a^2*symp (q/a) (p/a-q*da/a^2) (r/a) (s/a-r*da/a^2)=symp q p r s := by
  unfold symp
  field_simp [ha] <;> ring

theorem conformal_mode_product (a b q r : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (q/a)*(r/b)*(a*b)=q*r := by field_simp [ha,hb] <;> ring

-- Differentiate an actual quotient rather than merely naming its jet.
theorem conformal_field_derivative (a q : ℝ → ℝ) (t da dq : ℝ)
    (ha : HasDerivAt a da t) (hq : HasDerivAt q dq t) (hn : a t ≠ 0) :
    HasDerivAt (fun x => q x/a x) (dq/a t-q t*da/(a t)^2) t := by
  have H := hq.div ha hn
  convert H using 1 <;> field_simp [hn] <;> ring

-- Coincidence jet of reciprocal powers; these are actual first derivatives.
theorem reciprocal_scale_derivative (a : ℝ → ℝ) (t da : ℝ)
    (ha : HasDerivAt a da t) (hn : a t ≠ 0) :
    HasDerivAt (fun x => 1/a x) (-da/(a t)^2) t := by
  have H := (hasDerivAt_const t (1:ℝ)).div ha hn
  convert H using 1 <;> simp <;> ring

end Geometry

section Transport
-- Product differentiation for the Hadamard transport amplitude. Inputs
-- are derivatives of actual scalar functions on a parameterized curve.
theorem transport_product (U V : ℝ → ℝ) (t u v c : ℝ)
    (hU : HasDerivAt U u t) (hV : HasDerivAt V v t)
    (hu : u+c*U t=0) (hv : v-c*V t=0) :
    HasDerivAt (fun s => U s*V s) 0 t := by
  have H := hU.mul hV
  have hz : u*V t+U t*v=0 := by
    linear_combination V t*hu+U t*hv
  rw [hz] at H
  exact H

theorem transport_ratio (U V : ℝ → ℝ) (t u v c : ℝ)
    (hU : HasDerivAt U u t) (hV : HasDerivAt V v t)
    (hn : V t ≠ 0) (hu : u+c*U t=0) (hv : v+c*V t=0) :
    HasDerivAt (fun s => U s/V s) 0 t := by
  have H := hU.div hV hn
  have hz : u*V t-U t*v=0 := by
    linear_combination V t*hu-U t*hv
  rw [hz,zero_div] at H
  exact H

theorem transport_square (U : ℝ → ℝ) (t u c : ℝ)
    (hU : HasDerivAt U u t) (hu : u+c*U t=0) :
    HasDerivAt (fun s => (U s)^2) (-2*c*(U t)^2) t := by
  have H := hU.mul hU
  have hz : u*U t+U t*u = -2*c*(U t)^2 := by
    linear_combination (2*U t)*hu
  rw [hz] at H
  convert H using 1 <;> simp [pow_two]

theorem transport_square_root (U : ℝ → ℝ) (t u c : ℝ)
    (hU : HasDerivAt U u t) (hn : U t ≠ 0)
    (h : 2*U t*u+2*c*(U t)^2=0) : u+c*U t=0 := by
  have hz : (2*U t)*(u+c*U t)=0 := by linear_combination h
  exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (by norm_num) hn)

-- Hadamard transport coefficient recurrence at coincidence in dimension four
-- for the convention 2 sigma^mu nabla_mu U + (box sigma - 4) U = 0.
-- The geometric values of box sigma and P U are external to these identities.
theorem hadamard_V0_coincidence (v p : ℝ) (h : 2*v = -p) : v = -p/2 := by linarith

theorem hadamard_recursion_coincidence (n : ℕ) (v p : ℝ)
    (h : 2*((n:ℝ)+1)*((n:ℝ)+2)*v = -p) :
    v = -p/(2*((n:ℝ)+1)*((n:ℝ)+2)) := by
  have hn : (0:ℝ) ≤ n := by positivity
  have hd : 2*((n:ℝ)+1)*((n:ℝ)+2) ≠ 0 := by positivity
  apply (eq_div_iff hd).2
  linear_combination h

end Transport

section AX97Bridge
-- Directly reuses AX97's verified integral and endpoint-average construction.
open EBP.AX97

noncomputable def extendedNullAmplitude (a : ℝ → ℝ) (x y : ℝ) : ℝ :=
  endpointAverage a (fun t => (a t)^2) 1 0 x y / (a x*a y)

theorem ax98_null_extension_offdiag (a : ℝ → ℝ) (x y : ℝ)
    (hx : a x ≠ 0) (hy : a y ≠ 0) (hxy : y ≠ x) :
    extendedNullAmplitude a x y = nullAmplitude a x y := by
  have h := ax97_moment_interval_average a (fun t => (a t)^2) 1 0 x y
  rw [ax97_moment_zero_energy] at h
  unfold extendedNullAmplitude nullAmplitude
  rw [h]
  field_simp [hx,hy,sub_ne_zero.mpr hxy] <;> ring

theorem ax98_null_extension_diagonal (a : ℝ → ℝ) (x : ℝ) (hx : a x ≠ 0) :
    extendedNullAmplitude a x x = 1 := by
  unfold extendedNullAmplitude
  rw [ax97_endpointAverage_diagonal,ax97_safeQ_zero_energy]
  simp only [inv_one,one_pow,mul_one]
  field_simp [hx] <;> ring

theorem ax98_null_extension_continuous (a : ℝ → ℝ) (ha : Continuous a)
    (hn : ∀ x, a x ≠ 0) : Continuous (fun z : ℝ × ℝ => extendedNullAmplitude a z.1 z.2) := by
  have hA : Continuous (fun z : ℝ × ℝ => endpointAverage a (fun t => (a t)^2) 1 0 z.1 z.2) :=
    (ax97_endpointAverage_joint a _ ha (ha.pow 2) 1).comp
      (continuous_const.prodMk continuous_id)
  exact hA.div ((ha.comp continuous_fst).mul (ha.comp continuous_snd))
    (fun z => mul_ne_zero (hn z.1) (hn z.2))

theorem ax98_primitive_reverse (g : ℝ → ℝ) (hg : Continuous g) (x y : ℝ) :
    primitive g y x = -primitive g x y := by
  have h := ax97_primitive_add g hg x y x
  rw [ax97_primitive_diagonal] at h
  linarith

theorem ax98_null_symmetry (a : ℝ → ℝ) (ha : Continuous a) (x y : ℝ)
    (hx : a x ≠ 0) (hy : a y ≠ 0) (hxy : y ≠ x) :
    nullAmplitude a x y = nullAmplitude a y x := by
  unfold nullAmplitude
  rw [ax98_primitive_reverse _ (ha.pow 2) x y]
  field_simp [hx,hy,sub_ne_zero.mpr hxy,sub_ne_zero.mpr (Ne.symm hxy)] <;> ring

theorem ax98_null_extension_symmetry (a : ℝ → ℝ) (ha : Continuous a) (x y : ℝ)
    (hx : a x ≠ 0) (hy : a y ≠ 0) :
    extendedNullAmplitude a x y = extendedNullAmplitude a y x := by
  by_cases h : y=x
  · subst y; rfl
  · rw [ax98_null_extension_offdiag a x y hx hy h,
        ax98_null_extension_offdiag a y x hy hx (Ne.symm h)]
    exact ax98_null_symmetry a ha x y hx hy h

theorem ax98_vanVleck_null_normalized (a : ℝ → ℝ) (x : ℝ) (hx : a x ≠ 0) :
    (extendedNullAmplitude a x x)^2=1 := by
  rw [ax98_null_extension_diagonal a x hx]
  norm_num

theorem ax98_vanVleck_null_continuous (a : ℝ → ℝ) (ha : Continuous a)
    (hn : ∀ x, a x ≠ 0) : Continuous (fun z : ℝ × ℝ => (extendedNullAmplitude a z.1 z.2)^2) :=
  (ax98_null_extension_continuous a ha hn).pow 2

end AX97Bridge
end
end EBP.AX98


-- Dependency audit for the new declarations.
#print axioms EBP.AX98.comm_swap
#print axioms EBP.AX98.comm_self
#print axioms EBP.AX98.comm_add_left
#print axioms EBP.AX98.comm_add_right
#print axioms EBP.AX98.comm_mul_left
#print axioms EBP.AX98.comm_mul_right
#print axioms EBP.AX98.comm_jacobi
#print axioms EBP.AX98.comm_quad
#print axioms EBP.AX98.car_quad
#print axioms EBP.AX98.car_linear
#print axioms EBP.AX98.comm_central_sub
#print axioms EBP.AX98.comm_quad_locality
#print axioms EBP.AX98.car_quad_locality
#print axioms EBP.AX98.boson_square
#print axioms EBP.AX98.expectation_comm_swap
#print axioms EBP.AX98.expectation_comm_add
#print axioms EBP.AX98.expectation_car_local
#print axioms EBP.AX98.expectation_ccr_local
#print axioms EBP.AX98.boson_wick_connected
#print axioms EBP.AX98.fermion_wick_connected
#print axioms EBP.AX98.boson_cross_swap_left
#print axioms EBP.AX98.fermion_cross_swap_left
#print axioms EBP.AX98.boson_cross_factor
#print axioms EBP.AX98.fermion_cross_factor
#print axioms EBP.AX98.square_wick_difference
#print axioms EBP.AX98.square_wick_response_nonzero
#print axioms EBP.AX98.symp_skew
#print axioms EBP.AX98.symp_alternating
#print axioms EBP.AX98.symp_nondegenerate
#print axioms EBP.AX98.symp_matrix
#print axioms EBP.AX98.symp_matrix_iff
#print axioms EBP.AX98.symp_inverse_left
#print axioms EBP.AX98.symp_inverse_right
#print axioms EBP.AX98.symp_composition
#print axioms EBP.AX98.symp_ode_derivative
#print axioms EBP.AX98.symp_hamiltonian_derivative
#print axioms EBP.AX98.canonical_covariance_invariance
#print axioms EBP.AX98.canonical_uncertainty_invariance
#print axioms EBP.AX98.retarded_future_zero
#print axioms EBP.AX98.retarded_past_value
#print axioms EBP.AX98.retarded_nonzero
#print axioms EBP.AX98.retarded_add
#print axioms EBP.AX98.retarded_causal_split
#print axioms EBP.AX98.local_add
#print axioms EBP.AX98.local_smul
#print axioms EBP.AX98.local_difference
#print axioms EBP.AX98.contact_cannot_cancel
#print axioms EBP.AX98.contact_invariant_restriction
#print axioms EBP.AX98.response_nonlocal_after_contact
#print axioms EBP.AX98.radial_eigen_radial
#print axioms EBP.AX98.radial_eigen_transverse
#print axioms EBP.AX98.radial_spatial_det
#print axioms EBP.AX98.radial_four_det
#print axioms EBP.AX98.radial_four_det_nonzero
#print axioms EBP.AX98.conformal_volume_positive
#print axioms EBP.AX98.vanVleck_conformal_weight
#print axioms EBP.AX98.flat_world_eikonal
#print axioms EBP.AX98.conformal_massless_mode
#print axioms EBP.AX98.conformal_mode_solution
#print axioms EBP.AX98.conformal_canonical_symp
#print axioms EBP.AX98.conformal_mode_product
#print axioms EBP.AX98.conformal_field_derivative
#print axioms EBP.AX98.reciprocal_scale_derivative
#print axioms EBP.AX98.transport_product
#print axioms EBP.AX98.transport_ratio
#print axioms EBP.AX98.transport_square
#print axioms EBP.AX98.transport_square_root
#print axioms EBP.AX98.hadamard_V0_coincidence
#print axioms EBP.AX98.hadamard_recursion_coincidence
#print axioms EBP.AX98.ax98_null_extension_offdiag
#print axioms EBP.AX98.ax98_null_extension_diagonal
#print axioms EBP.AX98.ax98_null_extension_continuous
#print axioms EBP.AX98.ax98_primitive_reverse
#print axioms EBP.AX98.ax98_null_symmetry
#print axioms EBP.AX98.ax98_null_extension_symmetry
#print axioms EBP.AX98.ax98_vanVleck_null_normalized
#print axioms EBP.AX98.ax98_vanVleck_null_continuous
