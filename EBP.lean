import Mathlib

/-! EBP package A. Reduced FLRW algebra, not a tensor-calculus or QFT certificate.
The FLRW curvature formulae and conformal trace identity are physical inputs.
All gravitational couplings are constant. No impimport Mathlib

/-! EBP package A. Reduced FLRW algebra, not a tensor-calculus or QFT certificate.
The FLRW curvature formulae and conformal trace identity are physical inputs.
All gravitational couplings are constant. No imported GLT or FHT obligations. -/

namespace EBP

noncomputable def X (K a v : ℝ) : ℝ := (v^2 + K*a^2)/a^4
noncomputable def Y (a v w : ℝ) : ℝ := (a*w-v^2)/a^4
noncomputable def ricci (x y : ℝ) : ℝ := 6*(x+y)
noncomputable def euler (x y : ℝ) : ℝ := 24*x*y
noncomputable def ricciSq (x y : ℝ) : ℝ := 12*(x^2+x*y+y^2)
noncomputable def riemannSq (x y : ℝ) : ℝ := 12*(x^2+y^2)
noncomputable def anomaly (B C l a : ℝ) : ℝ := B*(C^2/a^8-l^2)
noncomputable def rho (B C l D a : ℝ) : ℝ := D/a^4+B*C^2/(4*a^8)+B*l^2/4
noncomputable def pressure (B C l D a : ℝ) : ℝ := D/(3*a^4)+5*B*C^2/(12*a^8)-B*l^2/4
noncomputable def traceResidual (g B C l L a : ℝ) : ℝ := 12*l+4*L-g*anomaly B C l a

theorem background_X (C K l a v : ℝ) (ha : a ≠ 0)
    (hf : v^2 = C-K*a^2-l*a^4) : X K a v = C/a^4-l := by
  unfold X
  rw [hf]
  field_simp
  ring

theorem background_Y (C K l a v w : ℝ) (ha : a ≠ 0)
    (hf : v^2 = C-K*a^2-l*a^4) (hw : w = -K*a-2*l*a^3) :
    Y a v w = -C/a^4-l := by
  unfold Y
  rw [hf, hw]
  field_simp
  ring

theorem background_ricci (q l : ℝ) : ricci (q-l) (-q-l) = -12*l := by
  unfold ricci
  ring

theorem background_euler (q l : ℝ) : euler (q-l) (-q-l) = 24*(l^2-q^2) := by
  unfold euler
  ring

theorem background_ricciSq (q l : ℝ) : ricciSq (q-l) (-q-l) = 36*l^2+12*q^2 := by
  unfold ricciSq
  ring

theorem background_riemannSq (q l : ℝ) : riemannSq (q-l) (-q-l) = 24*l^2+24*q^2 := by
  unfold riemannSq
  ring

theorem conformal_weyl_identity (x y : ℝ) :
    riemannSq x y - 2*ricciSq x y + ricci x y^2/3 = 0 := by
  unfold riemannSq ricciSq ricci
  ring

theorem gauss_bonnet_identity (x y : ℝ) :
    riemannSq x y - 4*ricciSq x y + ricci x y^2 = euler x y := by
  unfold riemannSq ricciSq ricci euler
  ring

theorem anomaly_from_euler (B C l a : ℝ) (ha : a ≠ 0) :
    -(B/24)*euler (C/a^4-l) (-C/a^4-l) = anomaly B C l a := by
  unfold euler anomaly
  field_simp
  ring

theorem anomaly_even (B C l a : ℝ) : anomaly B C l (-a) = anomaly B C l a := by
  unfold anomaly
  rw [show (-a)^8 = a^8 by ring]

theorem anomaly_strict_decrease (B C l a b : ℝ) (hB : 0 < B) (hC : C ≠ 0)
    (ha : 0 < a) (hab : a < b) : anomaly B C l b < anomaly B C l a := by
  have hb : 0 < b := lt_trans ha hab
  have hp : a^8 < b^8 := by gcongr
  have hpos : 0 < C^2 := sq_pos_of_ne_zero hC
  have hd : C^2/b^8 < C^2/a^8 := by
    apply (div_lt_div_iff₀ (by positivity : 0 < b^8) (by positivity : 0 < a^8)).2
    exact mul_lt_mul_of_pos_left hp hpos
  unfold anomaly
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right hd _) hB

theorem anomaly_injective_positive (B C l a b : ℝ) (hB : B ≠ 0) (hC : C ≠ 0)
    (ha : 0 < a) (hb : 0 < b) (h : anomaly B C l a = anomaly B C l b) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · exfalso
    rcases lt_or_gt_of_ne hB with hn | hp
    · have hh := anomaly_strict_decrease (-B) C l a b (by linarith) hC ha hab
      have hnEq : anomaly (-B) C l a = anomaly (-B) C l b := by
        calc
          anomaly (-B) C l a = -anomaly B C l a := by unfold anomaly; ring
          _ = -anomaly B C l b := by rw [h]
          _ = anomaly (-B) C l b := by unfold anomaly; ring
      linarith
    · exact (ne_of_lt (anomaly_strict_decrease B C l a b hp hC ha hab)) h.symm
  · exact hab
  · exfalso
    rcases lt_or_gt_of_ne hB with hn | hp
    · have hh := anomaly_strict_decrease (-B) C l b a (by linarith) hC hb hab
      have hnEq : anomaly (-B) C l a = anomaly (-B) C l b := by
        calc
          anomaly (-B) C l a = -anomaly B C l a := by unfold anomaly; ring
          _ = -anomaly B C l b := by rw [h]
          _ = anomaly (-B) C l b := by unfold anomaly; ring
      linarith
    · exact (ne_of_lt (anomaly_strict_decrease B C l b a hp hC hb hab)) h

theorem two_point_obstruction (g B C l L a b : ℝ) (hg : g ≠ 0) (hB : B ≠ 0)
    (hC : C ≠ 0) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (h1 : traceResidual g B C l L a = 0) (h2 : traceResidual g B C l L b = 0) : False := by
  unfold traceResidual at h1 h2
  have hm : g*anomaly B C l a = g*anomaly B C l b := by linarith
  have he : anomaly B C l a = anomaly B C l b := by
    have hz : g*(anomaly B C l a-anomaly B C l b)=0 := by rw [mul_sub, hm, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hg)
  exact hab (anomaly_injective_positive B C l a b hB hC ha hb he)

theorem elliptic_backreaction_obstruction (g B C l L : ℝ) (a : ℝ → ℝ) (s : Set ℝ)
    (hg : g ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (ha : ∀ t ∈ s, 0 < a t)
    (hv : ∃ t ∈ s, ∃ u ∈ s, a t ≠ a u) :
    ¬ ∀ t ∈ s, traceResidual g B C l L (a t) = 0 := by
  intro h
  obtain ⟨t, ht, u, hu, htu⟩ := hv
  exact two_point_obstruction g B C l L (a t) (a u) hg hB hC (ha t ht) (ha u hu) htu (h t ht) (h u hu)

theorem stress_trace (B C l D a : ℝ) (ha : a ≠ 0) :
    -rho B C l D a + 3*pressure B C l D a = anomaly B C l a := by
  unfold rho pressure anomaly
  field_simp
  ring

theorem stress_difference (B C l D E a : ℝ) :
    rho B C l D a-rho B C l E a = (D-E)/a^4 := by
  unfold rho
  rw [sub_div]
  ring

theorem stress_derivative (B C l D a : ℝ) (ha : a ≠ 0) :
    HasDerivAt (rho B C l D) (-4*D/a^5-2*B*C^2/a^9) a := by
  have h₁ := (hasDerivAt_const a D).div ((hasDerivAt_id a).pow 4)
    (pow_ne_zero 4 ha)
  have h₂ := (hasDerivAt_const a (B*C^2)).div
    ((hasDerivAt_const a (4:ℝ)).mul ((hasDerivAt_id a).pow 8))
    (mul_ne_zero (by norm_num) (pow_ne_zero 8 ha))
  have h := (h₁.add h₂).add (hasDerivAt_const a (B*l^2/4))
  have hρ : HasDerivAt (rho B C l D) _ a := h
  simp only [id_eq, zero_mul, zero_add, add_zero, mul_one, zero_sub] at hρ
  have he : -4*D/a^5-2*B*C^2/a^9 =
      -(D*(4*a^3))/(a^4)^2 +
      -(B*C^2*(4*(8*a^7)))/(4*a^8)^2 := by
    field_simp [ha]
    ring
  rw [he]
  exact hρ

theorem stress_conservation_algebra (B C l D a : ℝ) (ha : a ≠ 0) :
    a*(-4*D/a^5-2*B*C^2/a^9)+3*(rho B C l D a+pressure B C l D a)=0 := by
  unfold rho pressure
  field_simp
  ring

theorem anomaly_equation_of_state (B C a : ℝ) (ha : a ≠ 0) :
    5*B*C^2/(12*a^8) = (5/3)*(B*C^2/(4*a^8)) := by
  field_simp
  ring

theorem discriminant_identity (g L C a x : ℝ)
    (h : g*x^2-x+L+C/a^4=0) :
    (1-2*g*x)^2 = 1-4*g*(L+C/a^4) := by
  nlinarith [congrArg (fun z : ℝ => 4*g*z) h]

theorem discriminant_nonnegative (g L C a x : ℝ)
    (h : g*x^2-x+L+C/a^4=0) : 0 ≤ 1-4*g*(L+C/a^4) := by
  rw [← discriminant_identity g L C a x h]
  positivity

theorem restricted_minimum_scale (g L C a x : ℝ) (hg : 0 < g) (hC : 0 < C)
    (ha : a ≠ 0) (h : g*x^2-x+L+C/a^4=0) :
    0 < 1-4*g*L ∧ 4*g*C ≤ (1-4*g*L)*a^4 := by
  have hd := discriminant_nonnegative g L C a x h
  have hp : 0 < a^4 := by positivity
  have hh : 4*g*C ≤ (1-4*g*L)*a^4 := by
    have hh0 : 4*g*(C/a^4) ≤ 1-4*g*L := by linarith
    have hm := mul_le_mul_of_nonneg_right hh0 hp.le
    have he : 4*g*(C/a^4)*a^4 = 4*g*C := by field_simp
    rwa [he] at hm
  constructor
  · by_contra! hn
    have hz := mul_nonpos_of_nonpos_of_nonneg hn hp.le
    have hgc : 0 < 4*g*C := by positivity
    linarith
  · exact hh

theorem curve_quotient (g L C K a y : ℝ) (ha : a ≠ 0) :
    g*(y^2+K*a^2)^2-a^4*(y^2+K*a^2)+L*a^8+C*a^4=0 ↔
    g*((y/a)^2+K)^2-a^2*((y/a)^2+K)+L*(a^2)^2+C=0 := by
  have hp : a^4 ≠ 0 := pow_ne_zero 4 ha
  constructor
  · intro h
    have hz : a^4*(g*((y/a)^2+K)^2-a^2*((y/a)^2+K)+L*(a^2)^2+C)=0 := by
      calc
        a^4*(g*((y/a)^2+K)^2-a^2*((y/a)^2+K)+L*(a^2)^2+C) =
          g*(y^2+K*a^2)^2-a^4*(y^2+K*a^2)+L*a^8+C*a^4 := by field_simp
        _ = 0 := h
    exact (mul_eq_zero.mp hz).resolve_left hp
  · intro h
    calc
      g*(y^2+K*a^2)^2-a^4*(y^2+K*a^2)+L*a^8+C*a^4 =
        a^4*(g*((y/a)^2+K)^2-a^2*((y/a)^2+K)+L*(a^2)^2+C) := by field_simp
      _ = 0 := by rw [h, mul_zero]

/-! Package B: differential identities and uniqueness of conserved isotropic stress.
The reduced FLRW curvature formulas and the trace anomaly remain external physical inputs. -/

theorem b_ricci_from_jets (C K l a v w : ℝ) (ha : a ≠ 0)
    (hf : v^2 = C-K*a^2-l*a^4) (hw : w = -K*a-2*l*a^3) :
    ricci (X K a v) (Y a v w) = -12*l := by
  rw [background_X C K l a v ha hf, background_Y C K l a v w ha hf hw]
  unfold ricci
  ring

theorem b_euler_from_jets (C K l a v w : ℝ) (ha : a ≠ 0)
    (hf : v^2 = C-K*a^2-l*a^4) (hw : w = -K*a-2*l*a^3) :
    euler (X K a v) (Y a v w) = 24*(l^2-C^2/a^8) := by
  rw [background_X C K l a v ha hf, background_Y C K l a v w ha hf hw]
  unfold euler
  field_simp [ha]
  all_goals ring

theorem b_acceleration_from_first_integral (a v : ℝ → ℝ) (C K l t u w : ℝ)
    (ha : HasDerivAt a u t) (hv : HasDerivAt v w t)
    (hu : u = v t) (hn : v t ≠ 0)
    (hf : ∀ s : ℝ, v s ^ 2 + K*a s^2 + l*a s^4 = C) :
    w = -K*a t-2*l*a t^3 := by
  have h := (((hv.pow 2).add ((hasDerivAt_const t K).mul (ha.pow 2))).add
    ((hasDerivAt_const t l).mul (ha.pow 4)))
  have hc : (fun s => v s^2 + K*a s^2 + l*a s^4) = fun _ => C := funext hf
  change HasDerivAt (fun s => v s^2 + K*a s^2 + l*a s^4) _ t at h
  rw [hc] at h
  have hz := h.unique (hasDerivAt_const t C)
  norm_num at hz
  rw [hu] at hz
  have he : 2*v t*(w+K*a t+2*l*a t^3) = 0 := by
    nlinarith [hz]
  have hne : 2*v t ≠ 0 := mul_ne_zero (by norm_num) hn
  have hh := (mul_eq_zero.mp he).resolve_left hne
  linarith

theorem b_ricci_derivative_zero (R : ℝ → ℝ) (l t : ℝ)
    (h : ∀ s, R s = -12*l) : HasDerivAt R 0 t := by
  rw [show R = fun _ => -12*l from funext h]
  exact hasDerivAt_const t _

theorem b_trace_determines_pressure (r p A : ℝ) (h : -r+3*p=A) :
    p = (A+r)/3 := by linarith

theorem b_conservation_trace_equiv (a r p A dr : ℝ) (h : -r+3*p=A) :
    a*dr+3*(r+p)=0 ↔ a*dr+4*r+A=0 := by
  constructor
  · intro hh
    linarith
  · intro hh
    linarith

theorem b_reconstruction_weighted_derivative (B C l D a : ℝ) (ha : a ≠ 0) :
    HasDerivAt (fun x => x^4*rho B C l D x)
      (-a^3*anomaly B C l a) a := by
  have h := ((hasDerivAt_id a).pow 4).mul (stress_derivative B C l D a ha)
  convert h using 1
  all_goals first | rfl | (simp; unfold rho anomaly; field_simp [ha]; all_goals ring)

theorem b_weighted_difference_derivative (r s : ℝ → ℝ) (a dr ds A : ℝ)
    (hr : HasDerivAt r dr a) (hs : HasDerivAt s ds a)
    (h₁ : a*dr+4*r a+A=0) (h₂ : a*ds+4*s a+A=0) :
    HasDerivAt (fun x => x^4*(r x-s x)) 0 a := by
  have h := ((hasDerivAt_id a).pow 4).mul (hr.sub hs)
  have he : (4:ℝ)*a^3*(r a-s a)+a^4*(dr-ds)=0 := by
    linear_combination a^3*(h₁-h₂)
  convert h using 1
  all_goals first | rfl | (simp; nlinarith [he])

theorem b_reconstruction_pointwise (B C l a r p : ℝ) (ha : a ≠ 0)
    (h : -r+3*p=anomaly B C l a) :
    ∃ D : ℝ, r=rho B C l D a ∧ p=pressure B C l D a := by
  let D := a^4*(r-B*C^2/(4*a^8)-B*l^2/4)
  have hr : r=rho B C l D a := by
    dsimp [rho, D]
    field_simp [ha]
    all_goals ring
  refine ⟨D, hr, ?_⟩
  have ht := stress_trace B C l D a ha
  linarith

theorem b_reconstruction_constant_unique (B C l D E a : ℝ) (ha : a ≠ 0)
    (h : rho B C l D a=rho B C l E a) : D=E := by
  have hh := stress_difference B C l D E a
  rw [h, sub_self] at hh
  have hz : D-E=0 := by
    have hd : (D-E)/a^4=0 := hh.symm
    field_simp [ha] at hd
    simpa only [mul_zero] using hd
  exact sub_eq_zero.mp hz


/-! Package C: global reconstruction and reduced self-consistent dynamics.
The general FLRW conformal trace is -B*X*Y in the sector with vanishing
net coefficient of the derivative curvature term. -/

theorem c_weighted_difference_constant (r s : ℝ → ℝ) (U : Set ℝ)
    (ho : IsOpen U) (hc : IsPreconnected U) (dr ds A : ℝ → ℝ)
    (hr : ∀ x ∈ U, HasDerivAt r (dr x) x)
    (hs : ∀ x ∈ U, HasDerivAt s (ds x) x)
    (h₁ : ∀ x ∈ U, x*dr x+4*r x+A x=0)
    (h₂ : ∀ x ∈ U, x*ds x+4*s x+A x=0)
    (x y : ℝ) (hx : x ∈ U) (hy : y ∈ U) :
    x^4*(r x-s x)=y^4*(r y-s y) := by
  have h (z : ℝ) (hz : z ∈ U) : HasDerivAt (fun t => t^4*(r t-s t)) 0 z :=
    b_weighted_difference_derivative r s z (dr z) (ds z) (A z)
      (hr z hz) (hs z hz) (h₁ z hz) (h₂ z hz)
  exact ho.is_const_of_deriv_eq_zero hc
    (fun z hz => (h z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (h z hz).deriv) hx hy

theorem c_global_reconstruction (B C l : ℝ) (r dr : ℝ → ℝ) (U : Set ℝ)
    (ho : IsOpen U) (hc : IsPreconnected U) (x₀ : ℝ) (hx₀ : x₀ ∈ U)
    (hn : ∀ x ∈ U, x ≠ 0) (hr : ∀ x ∈ U, HasDerivAt r (dr x) x)
    (he : ∀ x ∈ U, x*dr x+4*r x+anomaly B C l x=0) :
    ∃! D : ℝ, ∀ x ∈ U, r x=rho B C l D x := by
  let D := x₀^4*(r x₀-rho B C l 0 x₀)
  have hbase (x : ℝ) (hx : x ∈ U) :
      x*(-4*0/x^5-2*B*C^2/x^9)+4*rho B C l 0 x+anomaly B C l x=0 := by
    exact (b_conservation_trace_equiv x (rho B C l 0 x) (pressure B C l 0 x)
      (anomaly B C l x) _ (stress_trace B C l 0 x (hn x hx))).mp
      (stress_conservation_algebra B C l 0 x (hn x hx))
  have hrepr : ∀ x ∈ U, r x=rho B C l D x := by
    intro x hx
    have hh := c_weighted_difference_constant r (rho B C l 0) U ho hc dr
      (fun z => -4*0/z^5-2*B*C^2/z^9) (anomaly B C l) hr
      (fun z hz => stress_derivative B C l 0 z (hn z hz)) he hbase x x₀ hx hx₀
    change x^4*(r x-rho B C l 0 x)=D at hh
    have hd := stress_difference B C l D 0 x
    rw [sub_zero] at hd
    have hq : r x-rho B C l 0 x=D/x^4 :=
      (eq_div_iff (pow_ne_zero 4 (hn x hx))).2 (by simpa only [mul_comm] using hh)
    linarith
  refine ⟨D, hrepr, ?_⟩
  intro E hE
  exact b_reconstruction_constant_unique B C l E D x₀ (hn x₀ hx₀)
    ((hE x₀ hx₀).symm.trans (hrepr x₀ hx₀))

theorem c_geometry_kinematic_identity (H dH k x y : ℝ)
    (hx : x=H^2+k) (hy : y=H^2+dH) :
    2*H*dH-2*H*k=2*H*(y-x) := by
  rw [hx, hy]
  ring

theorem c_conformal_stress_trace (B x y r : ℝ) :
    -r+3*((r-B*x*y)/3) = -B*x*y := by ring

theorem c_conformal_conservation (B H x y a D dx : ℝ) (_ha : a ≠ 0)
    (hx : dx=2*H*(y-x)) :
    B/2*x*dx-4*H*(D/a^4)+4*H*(B*x^2/4+D/a^4)-H*B*x*y=0 := by
  rw [hx]
  ring

theorem c_friedmann_reduction (g B x L C a D : ℝ) :
    3*x=3*L+3*C/a^4+g*(B*x^2/4+D/a^4) ↔
    (g*B/12)*x^2-x+L+(C+g*D/3)/a^4=0 := by
  constructor
  · intro h
    rw [add_div]
    ring_nf at h ⊢
    linarith
  · intro h
    rw [add_div] at h
    ring_nf at h ⊢
    linarith

theorem c_branch_factorization (g L C a x : ℝ) (hg : g ≠ 0)
    (hd : 0 ≤ 1-4*g*(L+C/a^4)) :
    g*x^2-x+L+C/a^4=0 ↔
    x=(1-Real.sqrt (1-4*g*(L+C/a^4)))/(2*g) ∨
    x=(1+Real.sqrt (1-4*g*(L+C/a^4)))/(2*g) := by
  let s := Real.sqrt (1-4*g*(L+C/a^4))
  have hs : s^2=1-4*g*(L+C/a^4) := Real.sq_sqrt hd
  change _ ↔ x=(1-s)/(2*g) ∨ x=(1+s)/(2*g)
  have hn : 2*g ≠ 0 := mul_ne_zero (by norm_num) hg
  constructor
  · intro h
    have hf : (2*g*x-1+s)*(2*g*x-1-s)=0 := by
      nlinarith [congrArg (fun z : ℝ => 4*g*z) h, hs]
    rcases mul_eq_zero.mp hf with h₁ | h₂
    · left
      apply (eq_div_iff hn).2
      nlinarith
    · right
      apply (eq_div_iff hn).2
      nlinarith
  · intro h
    rcases h with h | h
    · have hh := (eq_div_iff hn).1 h
      have hf : (2*g*x-1+s)*(2*g*x-1-s)=0 := by
        have hz : 2*g*x-1+s=0 := by nlinarith
        rw [hz, zero_mul]
      have he : 4*g*(g*x^2-x+L+C/a^4)=0 := by nlinarith [hf, hs]
      exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) hg)
    · have hh := (eq_div_iff hn).1 h
      have hf : (2*g*x-1+s)*(2*g*x-1-s)=0 := by
        have hz : 2*g*x-1-s=0 := by nlinarith
        rw [hz, mul_zero]
      have he : 4*g*(g*x^2-x+L+C/a^4)=0 := by nlinarith [hf, hs]
      exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) hg)

theorem c_classical_branch_rationalized (g q : ℝ) (hg : g ≠ 0)
    (hd : 0 ≤ 1-4*g*q) :
    (1-Real.sqrt (1-4*g*q))/(2*g)=2*q/(1+Real.sqrt (1-4*g*q)) := by
  have hs := Real.sq_sqrt hd
  have hn : 1+Real.sqrt (1-4*g*q) ≠ 0 := by positivity
  apply (div_eq_div_iff (mul_ne_zero (by norm_num) hg) hn).2
  nlinarith

theorem c_branch_collision (g L C a x : ℝ) (hg : g ≠ 0)
    (h : g*x^2-x+L+C/a^4=0) :
    1-4*g*(L+C/a^4)=0 ↔ x=1/(2*g) := by
  rw [← discriminant_identity g L C a x h]
  have hn : 2*g ≠ 0 := mul_ne_zero (by norm_num) hg
  constructor
  · intro hh
    have hz : 1-2*g*x=0 := by nlinarith
    apply (eq_div_iff hn).2
    nlinarith
  · intro hh
    have he := (eq_div_iff hn).1 hh
    have hz : 1-2*g*x=0 := by nlinarith
    rw [hz]
    norm_num

theorem c_differentiated_constraint (a x : ℝ → ℝ) (g L C t da dx : ℝ)
    (ha : HasDerivAt a da t) (hx : HasDerivAt x dx t) (hn : a t ≠ 0)
    (hf : ∀ u, g*x u^2-x u+L+C/a u^4=0) :
    (1-2*g*x t)*dx = -4*C*da/a t^5 := by
  have h := ((((hasDerivAt_const t g).mul (hx.pow 2)).sub hx).add
    (hasDerivAt_const t L)).add ((hasDerivAt_const t C).div (ha.pow 4)
      (pow_ne_zero 4 hn))
  change HasDerivAt (fun u => g*x u^2-x u+L+C/a u^4) _ t at h
  rw [show (fun u => g*x u^2-x u+L+C/a u^4) = fun _ => 0 from funext hf] at h
  have hz := h.unique (hasDerivAt_const t (0:ℝ))
  norm_num at hz
  have hq : -(C*(4*a t^3*da))/(a t^4)^2 = -4*C*da/a t^5 := by
    field_simp [hn]
  -- The derivative of the quotient is normalized independently.
  have hz' : g*(2*x t*dx)-dx + -(C*(4*a t^3*da))/(a t^4)^2=0 := by
    convert hz using 1
  rw [hq] at hz'
  linear_combination -hz' 

theorem c_collision_obstructs_finite_derivative (g C a da dx x : ℝ)
    (hC : C ≠ 0) (ha : a ≠ 0) (hda : da ≠ 0)
    (hc : 1-2*g*x=0)
    (hd : (1-2*g*x)*dx = -4*C*da/a^5) : False := by
  rw [hc, zero_mul] at hd
  have hz : -4*C*da=0 := (div_eq_zero_iff.mp hd.symm).resolve_right (pow_ne_zero 5 ha)
  exact (mul_ne_zero (mul_ne_zero (by norm_num) hC) hda) hz

theorem c_acceleration_from_response (g C a H x y : ℝ)
    (ha : a ≠ 0) (hH : H ≠ 0)
    (h : (1-2*g*x)*(2*H*(y-x)) = -4*C*(H*a)/a^5) :
    (1-2*g*x)*(y-x) = -2*C/a^4 := by
  have hq : -4*C*(H*a)/a^5=2*H*(-2*C/a^4) := by
    field_simp [ha]
    ring
  rw [hq] at h
  have hz : (2*H)*((1-2*g*x)*(y-x)-(-2*C/a^4))=0 := by
    linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left
    (mul_ne_zero (by norm_num) hH))

/-! Package D: conic quotient, double-cover coordinates and exceptional loci.
No claim of a formally established genus or complex uniformization is made. -/

noncomputable def conic (g L C u v : ℝ) : ℝ := g*v^2-u*v+L*u^2+C

theorem d_conic_discriminant (g L C u v : ℝ) (h : conic g L C u v=0) :
    (2*g*v-u)^2=(1-4*g*L)*u^2-4*g*C := by
  unfold conic at h
  nlinarith [congrArg (fun z : ℝ => 4*g*z) h]

theorem d_conic_smooth_affine (g L C u v : ℝ) (hC : C ≠ 0)
    (h : conic g L C u v=0) : ¬ (2*L*u-v=0 ∧ 2*g*v-u=0) := by
  rintro ⟨h₁,h₂⟩
  unfold conic at h
  apply hC
  linear_combination h - u/2*h₁ - v/2*h₂

theorem d_conic_centered_form (g L C u v w : ℝ) (hg : g ≠ 0)
    (hw : w=2*g*v-u) :
    conic g L C u v=0 ↔ w^2=(1-4*g*L)*u^2-4*g*C := by
  constructor
  · intro h
    rw [hw]
    exact d_conic_discriminant g L C u v h
  · intro h
    rw [hw] at h
    have hz : 4*g*conic g L C u v=0 := by
      unfold conic
      nlinarith
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (by norm_num) hg)

theorem d_lift_equation (g L C K a z : ℝ) :
    conic g L C (a^2) (z^2+K)=
      g*z^4+(2*g*K-a^2)*z^2+g*K^2-K*a^2+L*a^4+C := by
  unfold conic
  ring

theorem d_lift_even_scale (g L C K a z : ℝ) :
    conic g L C ((-a)^2) (z^2+K)=conic g L C (a^2) (z^2+K) := by
  rw [show (-a)^2=a^2 by ring]

theorem d_lift_even_velocity (g L C K a z : ℝ) :
    conic g L C (a^2) ((-z)^2+K)=conic g L C (a^2) (z^2+K) := by
  rw [show (-z)^2=z^2 by ring]

theorem d_zero_scale_fiber (g L C K z : ℝ) :
    conic g L C (0^2) (z^2+K)=0 ↔ g*(z^2+K)^2+C=0 := by
  unfold conic
  simp

theorem d_no_real_zero_scale_fiber (g L C K z : ℝ) (hg : 0 < g) (hC : 0 < C) :
    conic g L C (0^2) (z^2+K) ≠ 0 := by
  intro h
  have hh := (d_zero_scale_fiber g L C K z).mp h
  have hn : 0 ≤ g*(z^2+K)^2 := mul_nonneg hg.le (sq_nonneg _)
  linarith

theorem d_turning_fiber (g L C K a : ℝ) :
    conic g L C (a^2) (0^2+K)=0 ↔ L*a^4-K*a^2+g*K^2+C=0 := by
  unfold conic
  constructor
  · intro h
    linear_combination h
  · intro h
    linear_combination h

theorem d_flat_turning_unique (g L C a b : ℝ) (hL : L ≠ 0)
    (ha : 0 < a) (hb : 0 < b)
    (h₁ : conic g L C (a^2) 0=0) (h₂ : conic g L C (b^2) 0=0) : a=b := by
  unfold conic at h₁ h₂
  have hz : L*(a^4-b^4)=0 := by linear_combination h₁-h₂
  have he := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hL)
  rcases lt_trichotomy a b with h | h | h
  · have hh : a^4 < b^4 := by gcongr
    linarith
  · exact h
  · have hh : b^4 < a^4 := by gcongr
    linarith

theorem d_time_differential_identity (a v z : ℝ) (ha : a ≠ 0)
    (hz : z=v/a) : 2*a*v=2*a^2*z := by
  rw [hz]
  field_simp [ha]


/-! Package E: complex projective quartic and exceptional loci.
The gradient calculation is a prerequisite for the plane-curve genus formula,
not a formalization of that formula or of complex uniformization. -/

noncomputable def eQuartic (g L C K a z b : ℂ) : ℂ :=
  g*(z^2+K*b^2)^2-a^2*(z^2+K*b^2)+L*a^4+C*b^4

theorem e_homogeneous (g L C K a z b s : ℂ) :
    eQuartic g L C K (s*a) (s*z) (s*b)=s^4*eQuartic g L C K a z b := by
  unfold eQuartic
  ring

theorem e_euler_gradient (g L C K a z b : ℂ) :
    a*(2*a*(2*L*a^2-z^2-K*b^2))+
    z*(2*z*(2*g*(z^2+K*b^2)-a^2))+
    b*(2*b*(2*g*K*(z^2+K*b^2)-K*a^2+2*C*b^2))=
    4*eQuartic g L C K a z b := by
  unfold eQuartic
  ring

theorem e_affine_gradient_regular (g L C K a z : ℂ)
    (hg : g ≠ 0) (hC : C ≠ 0)
    (h0 : g*K^2+C ≠ 0) (h1 : 4*L*(g*K^2+C)-K^2 ≠ 0)
    (h : eQuartic g L C K a z 1=0) :
    ¬ (2*a*(2*L*a^2-z^2-K)=0 ∧ 2*z*(2*g*(z^2+K)-a^2)=0) := by
  rintro ⟨ha,hz⟩
  have hh : g*(z^2+K)^2-a^2*(z^2+K)+L*a^4+C=0 := by
    simpa [eQuartic] using h
  have hA := (mul_eq_zero.mp ha).resolve_left
  have hZ := (mul_eq_zero.mp hz).resolve_left
  by_cases ha0 : a=0
  · by_cases hz0 : z=0
    · apply h0
      simpa [ha0,hz0] using hh
    · have hv : 2*g*(z^2+K)-a^2=0 := hZ (mul_ne_zero (by norm_num) hz0)
      have hv0 : z^2+K=0 := by
        have ht : (2*g)*(z^2+K)=0 := by linear_combination hv + ha0*a
        exact (mul_eq_zero.mp ht).resolve_left (mul_ne_zero (by norm_num) hg)
      apply hC
      simpa [ha0,hv0] using hh
  · have hu : 2*L*a^2-z^2-K=0 := hA (mul_ne_zero (by norm_num) ha0)
    by_cases hz0 : z=0
    · have hu' : 2*L*a^2-K=0 := by simpa [hz0] using hu
      have hh' : g*K^2-a^2*K+L*a^4+C=0 := by simpa [hz0] using hh
      apply h1
      linear_combination 4*L*hh' - (2*L*a^2-K)*hu'
    · have hv : 2*g*(z^2+K)-a^2=0 := hZ (mul_ne_zero (by norm_num) hz0)
      apply hC
      linear_combination hh - a^2/2*hu - (z^2+K)/2*hv

theorem e_infinity_gradient_regular (g L C K a z : ℂ)
    (hg : g ≠ 0) (hL : L ≠ 0) (hd : 4*g*L-1 ≠ 0)
    (hp : a ≠ 0 ∨ z ≠ 0) (h : eQuartic g L C K a z 0=0) :
    ¬ (2*a*(2*L*a^2-z^2)=0 ∧ 2*z*(2*g*z^2-a^2)=0) := by
  rintro ⟨ha,hz⟩
  have hh : g*z^4-a^2*z^2+L*a^4=0 := by
    unfold eQuartic at h
    linear_combination h
  have ha0 : a ≠ 0 := by
    intro h0
    have hzz : g*z^4=0 := by simpa [h0] using hh
    have hz0 : z=0 := by
      by_contra hn
      exact (pow_ne_zero 4 hn) ((mul_eq_zero.mp hzz).resolve_left hg)
    rcases hp with hp | hp
    · exact hp h0
    · exact hp hz0
  have hz0 : z ≠ 0 := by
    intro h0
    have haa : L*a^4=0 := by simpa [h0] using hh
    exact (pow_ne_zero 4 ha0) ((mul_eq_zero.mp haa).resolve_left hL)
  have hu := (mul_eq_zero.mp ha).resolve_left (mul_ne_zero (by norm_num) ha0)
  have hv := (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (by norm_num) hz0)
  have ht : (4*g*L-1)*a^2=0 := by linear_combination 2*g*hu+hv
  exact (mul_ne_zero hd (pow_ne_zero 2 ha0)) ht

theorem e_infinity_slope (g L C K a z : ℂ) (ha : a ≠ 0)
    (h : eQuartic g L C K a z 0=0) :
    g*(z^2/a^2)^2-z^2/a^2+L=0 := by
  have hh : g*z^4-a^2*z^2+L*a^4=0 := by
    unfold eQuartic at h
    linear_combination h
  have ht : a^4*(g*(z^2/a^2)^2-z^2/a^2+L)=0 := by
    calc
      a^4*(g*(z^2/a^2)^2-z^2/a^2+L) = g*z^4-a^2*z^2+L*a^4 := by
        field_simp [ha]
      _ = 0 := hh
  exact (mul_eq_zero.mp ht).resolve_left (pow_ne_zero 4 ha)

theorem e_distinct_infinity_slopes (g L r s : ℂ)
    (hr : g*r^2-r+L=0) (hs : g*s^2-s+L=0)
    (hne : r ≠ s) : g*(r+s)=1 := by
  have ht : (r-s)*(g*(r+s)-1)=0 := by linear_combination hr-hs
  exact sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left (sub_ne_zero.mpr hne))

theorem e_collision_nonzero_coordinates (g L C u v : ℂ)
    (hg : g ≠ 0) (hC : C ≠ 0)
    (h : g*v^2-u*v+L*u^2+C=0) (hc : 2*g*v-u=0) : u ≠ 0 ∧ v ≠ 0 := by
  have hv : v ≠ 0 := by
    intro hv0
    have hu0 : u=0 := by linear_combination -hc + 2*g*hv0
    apply hC
    simpa [hu0,hv0] using h
  refine ⟨?_,hv⟩
  intro hu0
  have ht : 2*g*v=0 := by linear_combination hc+hu0
  exact (mul_ne_zero (mul_ne_zero (by norm_num) hg) hv) ht

theorem e_collision_simple_projection (g L C u v : ℂ)
    (hC : C ≠ 0) (h : g*v^2-u*v+L*u^2+C=0)
    (hc : 2*g*v-u=0) : 2*L*u-v ≠ 0 := by
  intro hu
  apply hC
  linear_combination h-u/2*hu-v/2*hc

theorem e_collision_tangent (g L C u v du dv : ℂ)
    (hC : C ≠ 0) (h : g*v^2-u*v+L*u^2+C=0)
    (hc : 2*g*v-u=0)
    (ht : (2*L*u-v)*du+(2*g*v-u)*dv=0) : du=0 := by
  rw [hc,zero_mul,add_zero] at ht
  exact (mul_eq_zero.mp ht).resolve_left (e_collision_simple_projection g L C u v hC h hc)

/-! Package F: exact differential constraints and obstruction to polynomial
first integrals for the scale-squared profile. This is not a general
finite-gap classification. -/

theorem f_scale_squared_constraint (g L C K u z du : ℝ)
    (h : conic g L C u (z^2+K)=0) (hd : du=2*u*z) :
    g*du^4-4*u^2*(u-2*g*K)*du^2+16*u^4*(L*u^2-K*u+g*K^2+C)=0 := by
  rw [hd]
  unfold conic at h
  linear_combination 16*u^4*h

theorem f_cubic_coefficients (g L C K A B u : ℝ) :
    conic g L C u (A*u+B+K)=
    (g*A^2-A+L)*u^2+(2*g*A*(B+K)-(B+K))*u+g*(B+K)^2+C := by
  unfold conic
  ring

theorem f_quadratic_three_zeros (A B C x y z : ℝ)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : A*x^2+B*x+C=0) (hy : A*y^2+B*y+C=0)
    (hz : A*z^2+B*z+C=0) : A=0 ∧ B=0 ∧ C=0 := by
  have h₁ : (x-y)*(A*(x+y)+B)=0 := by linear_combination hx-hy
  have h₂ : (x-z)*(A*(x+z)+B)=0 := by linear_combination hx-hz
  have h₃ := (mul_eq_zero.mp h₁).resolve_left (sub_ne_zero.mpr hxy)
  have h₄ := (mul_eq_zero.mp h₂).resolve_left (sub_ne_zero.mpr hxz)
  have h₅ : A*(y-z)=0 := by linear_combination h₃-h₄
  have hA := (mul_eq_zero.mp h₅).resolve_right (sub_ne_zero.mpr hyz)
  have hB : B=0 := by simpa [hA] using h₃
  exact ⟨hA,hB,by simpa [hA,hB] using hx⟩

theorem f_affine_conic_obstruction (g L C K A B x y z : ℝ)
    (hg : 0 < g) (hC : 0 < C) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : conic g L C x (A*x+B+K)=0)
    (hy : conic g L C y (A*y+B+K)=0)
    (hz : conic g L C z (A*z+B+K)=0) : False := by
  rw [f_cubic_coefficients] at hx hy hz
  have hh := f_quadratic_three_zeros (g*A^2-A+L)
    (2*g*A*(B+K)-(B+K)) (g*(B+K)^2+C) x y z hxy hxz hyz
    (by simpa only [add_assoc] using hx)
    (by simpa only [add_assoc] using hy)
    (by simpa only [add_assoc] using hz)
  have hp : 0 ≤ g*(B+K)^2 := mul_nonneg hg.le (sq_nonneg _)
  linarith [hh.2.2]

theorem f_velocity_affine (u z du A B : ℝ) (hu : u ≠ 0)
    (hd : du=2*u*z) (hc : du^2=4*u^2*(A*u+B)) : z^2=A*u+B := by
  rw [hd] at hc
  have hh : (4*u^2)*(z^2-(A*u+B))=0 := by linear_combination hc
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hu)))

theorem f_restricted_cubic_obstruction (g L C K A B : ℝ) (u z du : ℝ → ℝ)
    (hg : 0 < g) (hC : 0 < C)
    (hn : ∀ t, u t ≠ 0) (hd : ∀ t, du t=2*u t*z t)
    (hf : ∀ t, conic g L C (u t) (z t^2+K)=0)
    (hc : ∀ t, du t^2=4*u t^2*(A*u t+B))
    (p q r : ℝ) (hpq : u p ≠ u q) (hpr : u p ≠ u r) (hqr : u q ≠ u r) : False := by
  have h (t : ℝ) : conic g L C (u t) (A*u t+B+K)=0 := by
    rw [← f_velocity_affine (u t) (z t) (du t) A B (hn t) (hd t) (hc t)]
    exact hf t
  exact f_affine_conic_obstruction g L C K A B _ _ _ hg hC hpq hpr hqr (h p) (h q) (h r)

theorem f_collision_jet_obstruction (g L C K u z du dz : ℝ)
    (hC : C ≠ 0) (hu : u ≠ 0) (hz : z ≠ 0)
    (h : conic g L C u (z^2+K)=0) (hc : 2*g*(z^2+K)-u=0)
    (hd : du=2*u*z)
    (ht : (2*L*u-z^2-K)*du+(2*g*(z^2+K)-u)*(2*z*dz)=0) : False := by
  have hv : 2*L*u-(z^2+K) ≠ 0 := by
    intro hv
    unfold conic at h
    apply hC
    linear_combination h-u/2*hv-(z^2+K)/2*hc
  rw [hc,zero_mul,add_zero,hd] at ht
  have hv' : 2*L*u-z^2-K ≠ 0 := by
    intro he
    apply hv
    linear_combination he
  exact (mul_ne_zero hv' (mul_ne_zero (mul_ne_zero (by norm_num) hu) hz)) ht

theorem f_distinct_pole_coefficients (r s A : ℂ)
    (hne : r ≠ s) (hr0 : r ≠ 0) (hs0 : s ≠ 0) (hA : A ≠ 0) :
    A/r ≠ A/s := by
  intro h
  have hh := (div_eq_div_iff hr0 hs0).mp h
  have ht : A*(r-s)=0 := by linear_combination -hh
  exact (mul_ne_zero hA (sub_ne_zero.mpr hne)) ht

theorem f_squared_discriminant (g L C K u q : ℝ)
    (h : g*q^2-4*u^2*(u-2*g*K)*q+16*u^4*(L*u^2-K*u+g*K^2+C)=0) :
    (g*q-2*u^2*(u-2*g*K))^2=4*u^4*((1-4*g*L)*u^2-4*g*C) := by
  linear_combination g*h

theorem f_negative_discriminant_witness (g L C : ℝ) (hg : 0 < g) (hC : 0 < C) :
    ∃ u : ℝ, u ≠ 0 ∧ (1-4*g*L)*u^2-4*g*C < 0 := by
  let d := 1-4*g*L
  let v := 2*g*C/(|d|+1)
  have hb : 0 < |d|+1 := by positivity
  have hv : 0 < v := div_pos (by positivity) hb
  have hs : (Real.sqrt v)^2=v := Real.sq_sqrt hv.le
  have he : (|d|+1)*v=2*g*C := by
    have hv' : v*(|d|+1)=2*g*C := (div_mul_cancel₀ _ (ne_of_gt hb))
    simpa only [mul_comm] using hv'
  have hm := mul_le_mul_of_nonneg_right (le_abs_self d) hv.le
  have hp : 0 < g*C := mul_pos hg hC
  refine ⟨Real.sqrt v, ne_of_gt (Real.sqrt_pos.2 hv), ?_⟩
  change d*(Real.sqrt v)^2-4*g*C < 0
  rw [hs]
  nlinarith

theorem f_no_polynomial_velocity_square (g L C K : ℝ) (P : Polynomial ℝ)
    (hg : 0 < g) (hC : 0 < C)
    (h : {u : ℝ | g*(P.eval u)^2-4*u^2*(u-2*g*K)*P.eval u+
      16*u^4*(L*u^2-K*u+g*K^2+C)=0}.Infinite) : False := by
  let T := Polynomial.X (R := ℝ)
  let Q := Polynomial.C g*P^2-Polynomial.C 4*T^2*(T-Polynomial.C (2*g*K))*P+
    Polynomial.C 16*T^4*(Polynomial.C L*T^2-Polynomial.C K*T+Polynomial.C (g*K^2+C))
  have he (u : ℝ) : Q.eval u = g*(P.eval u)^2-4*u^2*(u-2*g*K)*P.eval u+
      16*u^4*(L*u^2-K*u+g*K^2+C) := by
    simp [Q,T,add_assoc]
  have hroot : {u : ℝ | Q.IsRoot u}.Infinite := by
    apply h.mono
    intro u hu
    change Q.eval u=0
    rw [he]
    exact hu
  have hQ : Q=0 := Polynomial.eq_zero_of_infinite_isRoot Q hroot
  obtain ⟨u,hu,hd⟩ := f_negative_discriminant_witness g L C hg hC
  have hh : g*(P.eval u)^2-4*u^2*(u-2*g*K)*P.eval u+
      16*u^4*(L*u^2-K*u+g*K^2+C)=0 := by
    rw [← he,hQ,Polynomial.eval_zero]
  have hs := f_squared_discriminant g L C K u (P.eval u) hh
  have hp : 0 < 4*u^4 := mul_pos (by norm_num) (by
    rw [show u^4=(u^2)^2 by ring]
    exact sq_pos_of_ne_zero (pow_ne_zero 2 hu))
  have hn := mul_neg_of_pos_of_neg hp hd
  linarith [sq_nonneg (g*P.eval u-2*u^2*(u-2*g*K))]

theorem f_no_polynomial_first_integral_profile (g L C K : ℝ) (P : Polynomial ℝ)
    (u z du : ℝ → ℝ) (hg : 0 < g) (hC : 0 < C)
    (hi : (Set.range u).Infinite)
    (hd : ∀ t, du t=2*u t*z t)
    (hf : ∀ t, conic g L C (u t) (z t^2+K)=0)
    (hc : ∀ t, P.eval (u t)=du t^2) : False := by
  apply f_no_polynomial_velocity_square g L C K P hg hC
  apply hi.mono
  intro x hx
  obtain ⟨t,rfl⟩ := hx
  change g*(P.eval (u t))^2-4*(u t)^2*(u t-2*g*K)*P.eval (u t)+
    16*(u t)^4*(L*(u t)^2-K*u t+g*K^2+C)=0
  rw [hc t]
  linear_combination f_scale_squared_constraint g L C K (u t) (z t) (du t) (hf t) (hd t)

/-! Package G: reduced trace counterterms and compensation. The tensorial
renormalization identities are inputs, not derived here. -/

theorem g_constant_trace_counterterm (g B C l L a b k : ℝ)
    (hg : g ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (h₁ : traceResidual g B C l L a+k=0)
    (h₂ : traceResidual g B C l L b+k=0) : False := by
  apply two_point_obstruction g B C l (L+k/4) a b hg hB hC ha hb hab
  · unfold traceResidual at *
    linarith
  · unfold traceResidual at *
    linarith

theorem g_box_constant (H dR ddR : ℝ) (h₁ : dR=0) (h₂ : ddR=0) :
    -ddR-3*H*dR=0 := by rw [h₁,h₂]; ring

theorem g_counterterm_shift (g B C l L a H dR ddR k : ℝ)
    (h₁ : dR=0) (h₂ : ddR=0) :
    traceResidual g B C l L a+k*(-ddR-3*H*dR)=traceResidual g B C l L a := by
  rw [g_box_constant H dR ddR h₁ h₂, mul_zero, add_zero]

theorem g_compensating_trace (g B C l L a T : ℝ) (hg : g ≠ 0)
    (h : traceResidual g B C l L a-g*T=0) :
    T=(12*l+4*L)/g-anomaly B C l a := by
  unfold traceResidual at h
  have he : g*(T+anomaly B C l a)=12*l+4*L := by nlinarith
  have hq : T+anomaly B C l a=(12*l+4*L)/g :=
    (eq_div_iff hg).2 (by simpa only [mul_comm] using he)
  linarith

theorem g_compensator_strict_increase (g B C l L a b Ta Tb : ℝ)
    (hg : g ≠ 0) (hB : 0 < B) (hC : C ≠ 0) (ha : 0 < a) (hab : a < b)
    (h₁ : traceResidual g B C l L a-g*Ta=0)
    (h₂ : traceResidual g B C l L b-g*Tb=0) : Ta < Tb := by
  rw [g_compensating_trace g B C l L a Ta hg h₁,
    g_compensating_trace g B C l L b Tb hg h₂]
  linarith [anomaly_strict_decrease B C l a b hB hC ha hab]

theorem g_nonincreasing_trace_obstruction (g B C l L a b Ta Tb : ℝ)
    (hg : g ≠ 0) (hB : 0 < B) (hC : C ≠ 0) (ha : 0 < a) (hab : a < b)
    (ht : Tb ≤ Ta) (h₁ : traceResidual g B C l L a-g*Ta=0)
    (h₂ : traceResidual g B C l L b-g*Tb=0) : False := by
  exact (not_lt_of_ge ht) (g_compensator_strict_increase g B C l L a b Ta Tb hg hB hC ha hab h₁ h₂)

theorem g_bounded_trace_gap (g B C l L a b Ta Tb M : ℝ)
    (hg : g ≠ 0) (ht : Tb-Ta ≤ M)
    (h₁ : traceResidual g B C l L a-g*Ta=0)
    (h₂ : traceResidual g B C l L b-g*Tb=0) :
    anomaly B C l a-anomaly B C l b ≤ M := by
  rw [g_compensating_trace g B C l L a Ta hg h₁,
    g_compensating_trace g B C l L b Tb hg h₂] at ht
  linarith

/-! Package H: local response and independent conserved matter compensation.
These are reduced scalar identities, not a nonlocal QFT response kernel. -/

theorem h_exact_response (g L x dx q dq : ℝ)
    (h₁ : g*x^2-x+L+q=0) (h₂ : g*(x+dx)^2-(x+dx)+L+q+dq=0) :
    (1-2*g*x)*dx=g*dx^2+dq := by
  linear_combination -h₂+h₁

theorem h_linear_response_unique (g x dq dx dy : ℝ) (hn : 1-2*g*x ≠ 0)
    (h₁ : (1-2*g*x)*dx=dq) (h₂ : (1-2*g*x)*dy=dq) : dx=dy := by
  have hz : (1-2*g*x)*(dx-dy)=0 := by linear_combination h₁-h₂
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hn)

theorem h_linear_response_value (g x dq dx : ℝ) (hn : 1-2*g*x ≠ 0)
    (h : (1-2*g*x)*dx=dq) : dx=dq/(1-2*g*x) := by
  exact (eq_div_iff hn).2 (by simpa only [mul_comm] using h)

theorem h_collision_source_sign (g x dx dq : ℝ) (hg : 0 < g)
    (hc : 1-2*g*x=0) (h : (1-2*g*x)*dx=g*dx^2+dq) : dq ≤ 0 := by
  rw [hc, zero_mul] at h
  have hp : 0 ≤ g*dx^2 := mul_nonneg hg.le (sq_nonneg dx)
  linarith

theorem h_collision_no_linear_response (g x dx dq : ℝ)
    (hc : 1-2*g*x=0) (hq : dq ≠ 0) (h : (1-2*g*x)*dx=dq) : False := by
  rw [hc, zero_mul] at h
  exact hq h.symm

theorem h_sum_conservation (a r s dr ds A T : ℝ)
    (hr : a*dr+4*r+A=0) (hs : a*ds+4*s+T=0) :
    a*(dr+ds)+4*(r+s)+(A+T)=0 := by linear_combination hr+hs

theorem h_compensation_conservation (a r s dr ds A T Q : ℝ)
    (hr : a*dr+4*r+A=0) (hs : a*ds+4*s+T=0) (ht : A+T=Q) :
    a*(dr+ds)+4*(r+s)+Q=0 := by
  rw [← ht]
  exact h_sum_conservation a r s dr ds A T hr hs

theorem h_constant_trace_solution (Q D a : ℝ) (ha : a ≠ 0) :
    a*(-4*D/a^5)+4*(D/a^4-Q/4)+Q=0 := by
  field_simp [ha]; ring

theorem h_compensation_density (B C l D E Q a : ℝ) :
    rho B C l D a + (E/a^4-Q/4-B*C^2/(4*a^8)-B*l^2/4) =
      (D+E)/a^4-Q/4 := by
  rw [add_div]
  unfold rho
  ring

theorem h_compensation_negative_near_zero (B C l E Q a : ℝ)
    (ha : a ≠ 0) (h : E*a^4 < B*C^2/4)
    (hq : 0 ≤ Q/4+B*l^2/4) :
    E/a^4-Q/4-B*C^2/(4*a^8)-B*l^2/4 < 0 := by
  have hp : 0 < a^8 := by positivity
  have he : (E/a^4-B*C^2/(4*a^8))*a^8=E*a^4-B*C^2/4 := by
    field_simp [ha]
  have hn : E/a^4-B*C^2/(4*a^8)<0 := by
    by_contra! hh
    have hm := mul_nonneg hh hp.le
    rw [he] at hm
    linarith
  linarith

/-! Side branch: independently conserved compensation has a fixed leading
stress coefficient. The following statements are pointwise reduced tests. -/

theorem h_compensating_pressure (B C l E Q a r p : ℝ) (ha : a ≠ 0)
    (hr : r=E/a^4-Q/4-B*C^2/(4*a^8)-B*l^2/4)
    (ht : -r+3*p=Q-anomaly B C l a) :
    p=E/(3*a^4)+Q/4-5*B*C^2/(12*a^8)+B*l^2/4 := by
  unfold anomaly at ht
  -- The rational denominators must be normalized before linear elimination.
  have he : E/(3*a^4)=E/a^4/3 := by field_simp [ha]
  have hb : 5*B*C^2/(12*a^8)=5/3*(B*C^2/(4*a^8)) := by
    field_simp [ha]; ring
  rw [he,hb]
  have hc : B*(C^2/a^8-l^2)=4*(B*C^2/(4*a^8))-B*l^2 := by
    field_simp [ha]
  rw [hc] at ht
  linarith

theorem h_compensating_nec_identity (B C l E Q a : ℝ) (ha : a ≠ 0) :
    (E/a^4-Q/4-B*C^2/(4*a^8)-B*l^2/4)+
    (E/(3*a^4)+Q/4-5*B*C^2/(12*a^8)+B*l^2/4)=
    4*E/(3*a^4)-2*B*C^2/(3*a^8) := by
  field_simp [ha]; ring

theorem h_compensating_nec_obstruction (B C l E Q a : ℝ) (ha : a ≠ 0)
    (h : 2*E*a^4 < B*C^2) :
    (E/a^4-Q/4-B*C^2/(4*a^8)-B*l^2/4)+
    (E/(3*a^4)+Q/4-5*B*C^2/(12*a^8)+B*l^2/4)<0 := by
  rw [h_compensating_nec_identity B C l E Q a ha]
  have hp : 0 < a^8 := by positivity
  have he : (4*E/(3*a^4)-2*B*C^2/(3*a^8))*a^8=
      (2/3)*(2*E*a^4-B*C^2) := by
    field_simp [ha]; ring
  by_contra! hn
  have hm := mul_nonneg hn hp.le
  rw [he] at hm
  linarith

/-! Package I: reduced dynamical rigidity, including a branch-independent
necessary condition for two distinct positive turning radii. -/

theorem i_turning_two_roots (g L C K u v : ℝ) (hne : u ≠ v)
    (hu : L*u^2-K*u+g*K^2+C=0)
    (hv : L*v^2-K*v+g*K^2+C=0) :
    L*(u+v)=K ∧ L*u*v=g*K^2+C := by
  have h : (u-v)*(L*(u+v)-K)=0 := by linear_combination hu-hv
  have hs := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne))
  refine ⟨hs, ?_⟩
  linear_combination -hu + u*hs

theorem i_turning_positive_parameters (g L C K u v : ℝ)
    (hg : 0 < g) (hC : 0 < C) (hu : 0 < u) (hv : 0 < v) (hne : u ≠ v)
    (h₁ : L*u^2-K*u+g*K^2+C=0)
    (h₂ : L*v^2-K*v+g*K^2+C=0) : 0 < L ∧ 0 < K := by
  obtain ⟨hs,hp⟩ := i_turning_two_roots g L C K u v hne h₁ h₂
  have hq : 0 < g*K^2+C := add_pos_of_nonneg_of_pos (mul_nonneg hg.le (sq_nonneg K)) hC
  have hL : 0 < L := by
    by_contra! hn
    have hh := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hn hu.le) hv.le
    linarith
  refine ⟨hL, ?_⟩
  rw [← hs]
  exact mul_pos hL (add_pos hu hv)

theorem i_turning_discriminant (g L C K u v : ℝ) (hne : u ≠ v)
    (h₁ : L*u^2-K*u+g*K^2+C=0)
    (h₂ : L*v^2-K*v+g*K^2+C=0) :
    K^2-4*L*(g*K^2+C)=L^2*(u-v)^2 := by
  obtain ⟨hs,hp⟩ := i_turning_two_roots g L C K u v hne h₁ h₂
  rw [← hp, ← hs]
  ring

theorem i_no_two_turning_nonpositive_curvature (g L C K u v : ℝ)
    (hg : 0 < g) (hC : 0 < C) (hK : K ≤ 0) (hu : 0 < u) (hv : 0 < v)
    (h₁ : L*u^2-K*u+g*K^2+C=0)
    (h₂ : L*v^2-K*v+g*K^2+C=0) : u=v := by
  by_contra hne
  exact (not_lt_of_ge hK) (i_turning_positive_parameters g L C K u v hg hC hu hv hne h₁ h₂).2

theorem i_classical_branch_curvature_order (g C a x y : ℝ)
    (hC : 0 < C) (ha : a ≠ 0) (hb : 0 < 1-2*g*x)
    (hr : (1-2*g*x)*(y-x) = -2*C/a^4) : y < x := by
  have hn : -2*C/a^4 < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
  by_contra! h
  have hp := mul_nonneg hb.le (sub_nonneg.mpr h)
  linarith

theorem i_quantum_branch_curvature_order (g C a x y : ℝ)
    (hC : 0 < C) (ha : a ≠ 0) (hb : 1-2*g*x < 0)
    (hr : (1-2*g*x)*(y-x) = -2*C/a^4) : x < y := by
  have hn : -2*C/a^4 < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
  by_contra! h
  have hp := mul_nonneg_of_nonpos_of_nonpos hb.le (sub_nonpos.mpr h)
  linarith

theorem i_regular_response_excludes_collision (g C a x y : ℝ)
    (hC : 0 < C) (ha : a ≠ 0)
    (hr : (1-2*g*x)*(y-x) = -2*C/a^4) : 1-2*g*x ≠ 0 := by
  intro h
  rw [h, zero_mul] at hr
  have hn : -2*C/a^4 < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
  linarith

theorem i_no_classical_bounce_nonpositive_curvature (g C K a x y : ℝ)
    (hC : 0 < C) (ha : a ≠ 0) (hK : K ≤ 0) (hb : 0 < 1-2*g*x)
    (hx : x=K/a^2) (hr : (1-2*g*x)*(y-x) = -2*C/a^4) : y < 0 := by
  have hx0 : x ≤ 0 := by
    rw [hx]
    exact div_nonpos_of_nonpos_of_nonneg hK (sq_nonneg a)
  exact lt_of_lt_of_le (i_classical_branch_curvature_order g C a x y hC ha hb hr) hx0

/-! Package J: global attained-extrema no-go, with explicit kinematic input.
No periodic-extrema existence or general semiclassical stability is assumed proved. -/

theorem j_stationary_turning_equation (g L C K a v : ℝ) (hv : v=0)
    (hf : conic g L C (a^2) ((v/a)^2+K)=0) :
    L*a^4-K*a^2+g*K^2+C=0 := by
  rw [hv, zero_div] at hf
  exact (d_turning_fiber g L C K a).mp hf

theorem j_distinct_stationary_radii_require_closed (g L C K a b : ℝ)
    (hg : 0 < g) (hC : 0 < C) (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b)
    (h₁ : conic g L C (a^2) (0^2+K)=0)
    (h₂ : conic g L C (b^2) (0^2+K)=0) : 0 < L ∧ 0 < K := by
  have hsq : a^2 ≠ b^2 := by
    intro h
    apply hne
    have hz : (a-b)*(a+b)=0 := by linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (ne_of_gt (add_pos ha hb)))
  apply i_turning_positive_parameters g L C K (a^2) (b^2) hg hC (by positivity) (by positivity) hsq
  · have h := (d_turning_fiber g L C K a).mp h₁
    linear_combination h
  · have h := (d_turning_fiber g L C K b).mp h₂
    linear_combination h

theorem j_attained_extrema_require_closed (g L C K : ℝ) (a : ℝ → ℝ)
    (s t : ℝ) (hg : 0 < g) (hC : 0 < C) (ha : ∀ r, 0 < a r)
    (hmin : IsLocalMin a s) (hmax : IsLocalMax a t) (hne : a s ≠ a t)
    (hf : ∀ r, conic g L C (a r^2) ((deriv a r/a r)^2+K)=0) :
    0 < L ∧ 0 < K := by
  have hs := hf s
  have ht := hf t
  rw [hmin.deriv_eq_zero, zero_div] at hs
  rw [hmax.deriv_eq_zero, zero_div] at ht
  exact j_distinct_stationary_radii_require_closed g L C K (a s) (a t) hg hC (ha s) (ha t) hne hs ht

theorem j_global_extrema_no_go (g L C K : ℝ) (a : ℝ → ℝ) (s t : ℝ)
    (hg : 0 < g) (hC : 0 < C) (hK : K ≤ 0 ∨ L ≤ 0)
    (ha : ∀ r, 0 < a r) (hmin : IsLocalMin a s) (hmax : IsLocalMax a t)
    (hlo : ∀ r, a s ≤ a r) (hhi : ∀ r, a r ≤ a t)
    (hf : ∀ r, conic g L C (a r^2) ((deriv a r/a r)^2+K)=0) :
    ∀ r, a r=a s := by
  have he : a s=a t := by
    by_contra hn
    obtain ⟨hL,hK'⟩ := j_attained_extrema_require_closed g L C K a s t hg hC ha hmin hmax hn hf
    rcases hK with hk | hl
    · exact (not_lt_of_ge hk) hK'
    · exact (not_lt_of_ge hl) hL
  intro r
  apply le_antisymm _ (hlo r)
  rw [he]
  exact hhi r

/-! Side branch: the obstruction has an exact algebraic escape locus.
These are necessary turning conditions, not sufficient existence of a cycle. -/

theorem j_two_turning_gap (g L C K u v : ℝ) (hne : u ≠ v) (hL : L ≠ 0)
    (h₁ : L*u^2-K*u+g*K^2+C=0)
    (h₂ : L*v^2-K*v+g*K^2+C=0) :
    0 < K^2-4*L*(g*K^2+C) := by
  rw [i_turning_discriminant g L C K u v hne h₁ h₂]
  exact mul_pos (sq_pos_of_ne_zero hL) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))

theorem j_two_turning_upper_coupling (g L C K u v : ℝ)
    (hg : 0 < g) (hC : 0 < C) (hu : 0 < u) (hv : 0 < v) (hne : u ≠ v)
    (h₁ : L*u^2-K*u+g*K^2+C=0)
    (h₂ : L*v^2-K*v+g*K^2+C=0) : 4*g*L < 1 := by
  obtain ⟨hL,hK⟩ := i_turning_positive_parameters g L C K u v hg hC hu hv hne h₁ h₂
  have hd := j_two_turning_gap g L C K u v hne (ne_of_gt hL) h₁ h₂
  by_contra! hn
  have hp := mul_nonneg (sub_nonneg.mpr hn) (sq_nonneg K)
  have hc : 0 < 4*L*C := by positivity
  nlinarith only [hd,hp,hc]

/-! Stronger obstruction: the upper turning radius cannot be a regular maximum
when the reduced acceleration equation extends to it. -/

theorem j_upper_turning_classical (g L C K u v : ℝ)
    (hg : 0 < g) (hC : 0 < C) (hu : 0 < u) (huv : u < v)
    (h₁ : L*u^2-K*u+g*K^2+C=0)
    (h₂ : L*v^2-K*v+g*K^2+C=0) : 2*g*K < v := by
  have hv := lt_trans hu huv
  have hne := ne_of_lt huv
  obtain ⟨hL,hK⟩ := i_turning_positive_parameters g L C K u v hg hC hu hv hne h₁ h₂
  obtain ⟨hs,_⟩ := i_turning_two_roots g L C K u v hne h₁ h₂
  have hc := j_two_turning_upper_coupling g L C K u v hg hC hu hv hne h₁ h₂
  have hlt : K < 2*L*v := by
    have hh := mul_lt_mul_of_pos_left huv hL
    nlinarith only [hs,hh]
  have hh := mul_lt_mul_of_pos_left hlt (show 0 < 2*g by positivity)
  have hk := mul_lt_mul_of_pos_right hc hv
  nlinarith only [hh,hk]

theorem j_regular_upper_turning_acceleration (g L C K u v y : ℝ)
    (hg : 0 < g) (hC : 0 < C) (hu : 0 < u) (huv : u < v)
    (h₁ : L*u^2-K*u+g*K^2+C=0)
    (h₂ : L*v^2-K*v+g*K^2+C=0)
    (hr : (1-2*g*(K/v))*(y-K/v) = -2*C/v^2) : 0 < y := by
  have hv := lt_trans hu huv
  have hn := ne_of_gt hv
  have hne := ne_of_lt huv
  obtain ⟨hL,_⟩ := i_turning_positive_parameters g L C K u v hg hC hu hv hne h₁ h₂
  obtain ⟨hs,hp⟩ := i_turning_two_roots g L C K u v hne h₁ h₂
  have hb := j_upper_turning_classical g L C K u v hg hC hu huv h₁ h₂
  have he : (v-2*g*K)*v*y=K*v-2*(g*K^2+C) := by
    have hh := congrArg (fun z : ℝ => z*v^2) hr
    have hleft : (1-2*g*(K/v))*(y-K/v)*v^2 = (v-2*g*K)*(v*y-K) := by
      field_simp [hn]
    have hright : (-2*C/v^2)*v^2 = -2*C := by
      exact div_mul_cancel₀ _ (pow_ne_zero 2 hn)
    change (1-2*g*(K/v))*(y-K/v)*v^2 = (-2*C/v^2)*v^2 at hh
    rw [hleft,hright] at hh
    linear_combination hh
  have he' : K*v-2*(g*K^2+C)=L*v*(v-u) := by
    linear_combination -v*hs+2*hp
  rw [he'] at he
  have hpos : 0 < L*v*(v-u) := mul_pos (mul_pos hL hv) (sub_pos.mpr huv)
  by_contra! hy
  have hnon := mul_nonpos_of_nonneg_of_nonpos (mul_pos (sub_pos.mpr hb) hv).le hy
  linarith

theorem j_no_regular_two_turning_cycle (g L C K u v y : ℝ)
    (hg : 0 < g) (hC : 0 < C) (hu : 0 < u) (huv : u < v)
    (h₁ : L*u^2-K*u+g*K^2+C=0)
    (h₂ : L*v^2-K*v+g*K^2+C=0)
    (hr : (1-2*g*(K/v))*(y-K/v) = -2*C/v^2) (hy : y ≤ 0) : False := by
  exact (not_lt_of_ge hy) (j_regular_upper_turning_acceleration g L C K u v y hg hC hu huv h₁ h₂ hr)

open Filter Topology

/-! Package K: a constraint-only global obstruction. No second derivative,
acceleration equation, or differentiability at a branch collision is used. -/

theorem k_turning_polynomial_factor (g L C K u v r : ℝ) (hne : u ≠ v)
    (hu : L*u^2-K*u+g*K^2+C=0) (hv : L*v^2-K*v+g*K^2+C=0) :
    L*r^2-K*r+g*K^2+C=L*(r-u)*(r-v) := by
  obtain ⟨hs,hp⟩ := i_turning_two_roots g L C K u v hne hu hv
  linear_combination r*hs-hp

theorem k_turning_polynomial_negative (g L C K u v r : ℝ) (hg : 0 < g)
    (hC : 0 < C) (hu : 0 < u) (hur : u < r) (hrv : r < v)
    (h₁ : L*u^2-K*u+g*K^2+C=0) (h₂ : L*v^2-K*v+g*K^2+C=0) :
    L*r^2-K*r+g*K^2+C < 0 := by
  have huv := lt_trans hur hrv
  have hv := lt_trans hu huv
  obtain ⟨hL,_⟩ := i_turning_positive_parameters g L C K u v hg hC hu hv
    (ne_of_lt huv) h₁ h₂
  rw [k_turning_polynomial_factor g L C K u v r (ne_of_lt huv) h₁ h₂]
  exact mul_neg_of_pos_of_neg (mul_pos hL (sub_pos.mpr hur)) (sub_neg.mpr hrv)

theorem k_conic_shift_identity (g L C K r z : ℝ) :
    conic g L C r (z^2+K) =
      (L*r^2-K*r+g*K^2+C)+z^2*(g*z^2+2*g*K-r) := by
  unfold conic
  ring

theorem k_classical_branch_turning_polynomial_nonnegative (g L C K r z : ℝ)
    (hg : 0 < g) (hf : conic g L C r (z^2+K)=0)
    (hb : 2*g*(z^2+K) ≤ r) : 0 ≤ L*r^2-K*r+g*K^2+C := by
  have hp : 0 ≤ g*z^2 := mul_nonneg hg.le (sq_nonneg z)
  have hq : g*z^2+2*g*K-r ≤ 0 := by linarith
  have hn := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg z) hq
  rw [k_conic_shift_identity] at hf
  linarith

theorem k_intermediate_radius_quantum_branch (g L C K u v r z : ℝ)
    (hg : 0 < g) (hC : 0 < C) (hu : 0 < u) (hur : u < r) (hrv : r < v)
    (h₁ : L*u^2-K*u+g*K^2+C=0) (h₂ : L*v^2-K*v+g*K^2+C=0)
    (hf : conic g L C r (z^2+K)=0) : r < 2*g*(z^2+K) := by
  by_contra! hb
  exact (not_lt_of_ge (k_classical_branch_turning_polynomial_nonnegative g L C K r z hg hf hb))
    (k_turning_polynomial_negative g L C K u v r hg hC hu hur hrv h₁ h₂)

theorem k_upper_fiber_zero_or_gap (g L C K v z : ℝ)
    (h : L*v^2-K*v+g*K^2+C=0) (hf : conic g L C v (z^2+K)=0) :
    z=0 ∨ g*z^2=v-2*g*K := by
  rw [k_conic_shift_identity,h,zero_add] at hf
  rcases mul_eq_zero.mp hf with hz | he
  · left
    by_contra hn
    exact (pow_ne_zero 2 hn) hz
  · right
    linarith

/-- A continuous real velocity profile cannot visit two positive turning
radii while attaining the upper radius as a global maximum. -/
theorem k_no_continuous_two_turning_profile (g L C K u v : ℝ) (r z : ℝ → ℝ)
    (hg : 0 < g) (hC : 0 < C) (hu : 0 < u) (huv : u < v)
    (h₁ : L*u^2-K*u+g*K^2+C=0) (h₂ : L*v^2-K*v+g*K^2+C=0)
    (hr : Continuous r) (hz : Continuous z) (hhi : ∀ t, r t ≤ v)
    (hf : ∀ t, conic g L C (r t) (z t^2+K)=0)
    (s t : ℝ) (hs : r s=u) (ht : r t=v) (hzt : z t=0) : False := by
  have hb := j_upper_turning_classical g L C K u v hg hC hu huv h₁ h₂
  let S : Set ℝ := {x | r x=v ∧ z x=0}
  have hclosed : IsClosed S := (isClosed_eq hr continuous_const).inter
    (isClosed_eq hz continuous_const)
  have hgap : Continuous (fun x => 2*g*(z x^2+K)-r x) := by fun_prop
  have hopen : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    change r x=v ∧ z x=0 at hx
    have hU : {y : ℝ | u < r y} ∈ 𝓝 x :=
      (isOpen_lt continuous_const hr).mem_nhds (show u < r x by rw [hx.1]; exact huv)
    have hV : {y : ℝ | 2*g*(z y^2+K)-r y < 0} ∈ 𝓝 x :=
      (isOpen_lt hgap continuous_const).mem_nhds (show 2*g*(z x^2+K)-r x < 0 by
        rw [hx.1,hx.2]
        simpa using sub_neg.mpr hb)
    filter_upwards [hU,hV] with y hy₁ hy₂
    change u < r y at hy₁
    change 2*g*(z y^2+K)-r y < 0 at hy₂
    have hyr : r y=v := by
      by_contra hne
      have hlt := lt_of_le_of_ne (hhi y) hne
      have hq := k_intermediate_radius_quantum_branch g L C K u v (r y) (z y)
        hg hC hu hy₁ hlt h₁ h₂ (hf y)
      linarith
    have hfy := hf y
    rw [hyr] at hfy
    have hyz : z y=0 := by
      rcases k_upper_fiber_zero_or_gap g L C K v (z y) h₂ hfy with h | h
      · exact h
      · rw [hyr] at hy₂
        exfalso
        linarith
    exact ⟨hyr,hyz⟩
  have hcl : IsClopen S := by constructor <;> assumption
  have hall : S=Set.univ := hcl.eq_univ ⟨t,ht,hzt⟩
  have hmem : s∈S := by rw [hall]; exact Set.mem_univ s
  change r s=v ∧ z s=0 at hmem
  linarith [hmem.1]

/-- Global attained-extrema obstruction for a positive C1 scale factor.
The constraint alone is sufficient; no acceleration equation is required. -/
theorem k_no_C1_attained_extrema_cycle (g L C K : ℝ) (a : ℝ → ℝ) (s t : ℝ)
    (hg : 0 < g) (hC : 0 < C) (ha : ∀ x, 0 < a x)
    (hc : Continuous a) (hd : Continuous (deriv a))
    (hmin : IsLocalMin a s) (hmax : IsLocalMax a t)
    (hlo : ∀ x, a s ≤ a x) (hhi : ∀ x, a x ≤ a t)
    (hf : ∀ x, conic g L C (a x^2) ((deriv a x/a x)^2+K)=0) :
    ∀ x, a x=a s := by
  have he : a s=a t := by
    by_contra hne
    have hlt := lt_of_le_of_ne (hlo t) hne
    have hsq : a s^2 < a t^2 := by
      nlinarith only [mul_pos (sub_pos.mpr hlt) (add_pos (ha t) (ha s))]
    have h₁ := j_stationary_turning_equation g L C K (a s) (deriv a s)
      hmin.deriv_eq_zero (hf s)
    have h₂ := j_stationary_turning_equation g L C K (a t) (deriv a t)
      hmax.deriv_eq_zero (hf t)
    have hs : L*(a s^2)^2-K*a s^2+g*K^2+C=0 := by linear_combination h₁
    have ht : L*(a t^2)^2-K*a t^2+g*K^2+C=0 := by linear_combination h₂
    have hcr : Continuous (fun x => a x^2) := hc.pow 2
    have hcz : Continuous (fun x => deriv a x/a x) := hd.div hc (fun x => ne_of_gt (ha x))
    have hbound : ∀ x, a x^2 ≤ a t^2 := by
      intro x
      nlinarith only [mul_nonneg (sub_nonneg.mpr (hhi x)) (add_nonneg (ha t).le (ha x).le)]
    have hzero : deriv a t/a t=0 := by rw [hmax.deriv_eq_zero,zero_div]
    exact k_no_continuous_two_turning_profile g L C K (a s^2) (a t^2)
      (fun x => a x^2) (fun x => deriv a x/a x) hg hC (pow_pos (ha s) 2) hsq hs ht
      hcr hcz hbound hf s t rfl rfl hzero
  intro x
  apply le_antisymm _ (hlo x)
  rw [he]
  exact hhi x

/-! Package L: constant scalar curvature rigidity beyond the original quartic
ansatz. FLRW trace and kinematic identities remain explicit physical inputs. -/

theorem l_constant_sum_product_roots (R E x y p q : ℝ)
    (hs : x+y=R) (hp : x*y=E) (hs' : p+q=R) (hp' : p*q=E) :
    x=p ∨ x=q := by
  have h : (x-p)*(x-q)=0 := by linear_combination x*hs-hp-x*hs'+hp'
  rcases mul_eq_zero.mp h with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h)

theorem l_continuous_two_value_profile (x : ℝ → ℝ) (p q : ℝ)
    (hc : Continuous x) (h : ∀ t, x t=p ∨ x t=q) (s : ℝ) (hs : x s=p) :
    ∀ t, x t=p := by
  by_cases hpq : p=q
  · intro t
    rcases h t with ht | ht
    · exact ht
    · exact ht.trans hpq.symm
  · let S : Set ℝ := {t | x t=p}
    have hclosed : IsClosed S := isClosed_eq hc continuous_const
    have hopen : IsOpen S := by
      have he : S=({t : ℝ | x t=q})ᶜ := by
        ext t
        change x t=p ↔ x t≠q
        constructor
        · intro ht
          rw [ht]
          exact hpq
        · intro ht
          exact (h t).resolve_right ht
      rw [he]
      exact (isClosed_eq hc (continuous_const : Continuous (fun _ : ℝ => q))).isOpen_compl
    have hcl : IsClopen S := by constructor <;> assumption
    have hall : S=Set.univ := hcl.eq_univ ⟨s,hs⟩
    intro t
    have ht : t∈S := by rw [hall]; exact Set.mem_univ t
    exact ht

theorem l_constant_ricci_euler_profile (x y : ℝ → ℝ) (R E : ℝ)
    (hc : Continuous x) (hs : ∀ t, ricci (x t) (y t)=R)
    (he : ∀ t, euler (x t) (y t)=E) (s : ℝ) :
    ∀ t, x t=x s ∧ y t=y s := by
  have hsum (t : ℝ) : x t+y t=R/6 := by
    have hh := hs t
    unfold ricci at hh
    linarith
  have hprod (t : ℝ) : x t*y t=E/24 := by
    have hh := he t
    unfold euler at hh
    linarith
  have htwo (t : ℝ) : x t=x s ∨ x t=y s :=
    l_constant_sum_product_roots (R/6) (E/24) (x t) (y t) (x s) (y s)
      (hsum t) (hprod t) (hsum s) (hprod s)
  have hx := l_continuous_two_value_profile x (x s) (y s) hc htwo s rfl
  intro t
  refine ⟨hx t,?_⟩
  linarith [hsum t,hsum s,hx t]

/-- Constant Ricci scalar and a constant total trace, with a nonzero Euler
anomaly coefficient and no other varying trace, force both reduced curvature
variables to be constant. -/
theorem l_constant_ricci_trace_rigidity (x y : ℝ → ℝ) (R B T A : ℝ)
    (hB : B ≠ 0) (hc : Continuous x) (hs : ∀ t, ricci (x t) (y t)=R)
    (ht : ∀ t, -B*x t*y t+T=A) (s : ℝ) : ∀ t, x t=x s ∧ y t=y s := by
  have he (t : ℝ) : euler (x t) (y t)=euler (x s) (y s) := by
    have hz : B*(x t*y t-x s*y s)=0 := by linear_combination ht s-ht t
    have hp := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hB)
    unfold euler
    rw [show 24*x t*y t=24*(x t*y t) by ring, hp]
    ring
  exact l_constant_ricci_euler_profile x y R (euler (x s) (y s)) hc hs he s

theorem l_nonstatic_constant_curvature (x y H : ℝ → ℝ) (R B T A : ℝ)
    (hB : B ≠ 0) (hc : Continuous x) (hs : ∀ t, ricci (x t) (y t)=R)
    (ht : ∀ t, -B*x t*y t+T=A)
    (hk : ∀ t, HasDerivAt x (2*H t*(y t-x t)) t)
    (s : ℝ) (hn : H s ≠ 0) : ∀ t, x t=R/12 ∧ y t=R/12 := by
  have hconst := l_constant_ricci_trace_rigidity x y R B T A hB hc hs ht s
  have he : x=fun _ => x s := funext (fun t => (hconst t).1)
  have hd := hk s
  have hd' : HasDerivAt (fun _ : ℝ => x s) (2*H s*(y s-x s)) s := by
    rw [← he]
    exact hd
  have hz := hd'.unique (hasDerivAt_const s (x s))
  have hxy : y s=x s := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left
    (mul_ne_zero (by norm_num) hn))
  have hh := hs s
  unfold ricci at hh
  have hx : x s=R/12 := by linarith
  intro t
  exact ⟨(hconst t).1.trans hx,(hconst t).2.trans (hxy.trans hx)⟩

/-- A nonzero radiation integration constant is incompatible with constant
X on a nonconstant positive scale-factor profile in the reduced constraint. -/
theorem l_constant_X_excludes_radiation_motion (g L C x a b : ℝ)
    (hC : C ≠ 0) (ha : 0 < a) (hb : 0 < b)
    (h₁ : g*x^2-x+L+C/a^4=0) (h₂ : g*x^2-x+L+C/b^4=0) : a=b := by
  have he : C/a^4=C/b^4 := by linarith
  have hh := (div_eq_div_iff (pow_ne_zero 4 (ne_of_gt ha))
    (pow_ne_zero 4 (ne_of_gt hb))).mp he
  have hz : C*(b^4-a^4)=0 := by linear_combination hh
  have hpow := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hC)
  rcases lt_trichotomy a b with h | h | h
  · have hp : a^4 < b^4 := by gcongr
    linarith
  · exact h
  · have hp : b^4 < a^4 := by gcongr
    linarith

/-! Package M: exact static escape locus and rigidity of finite branch changes.
These are algebraic conditions, not a stability or existence theorem. -/

theorem m_static_balance (g L C K u : ℝ) (hu : 0 < u)
    (hf : L*u^2-K*u+g*K^2+C=0)
    (hr : (1-2*g*(K/u))*(0-K/u) = -2*C/u^2) :
    K*u=2*(g*K^2+C) ∧ 2*L*u=K := by
  have hn := ne_of_gt hu
  have h : (u-2*g*K)*(-K)= -2*C := by
    have hh := congrArg (fun z : ℝ => z*u^2) hr
    have hleft : (1-2*g*(K/u))*(0-K/u)*u^2=(u-2*g*K)*(-K) := by
      field_simp [hn]
      ring
    have hright : (-2*C/u^2)*u^2 = -2*C := div_mul_cancel₀ _ (pow_ne_zero 2 hn)
    change (1-2*g*(K/u))*(0-K/u)*u^2=(-2*C/u^2)*u^2 at hh
    rw [hleft,hright] at hh
    exact hh
  have hK : K*u=2*(g*K^2+C) := by linear_combination -h
  refine ⟨hK,?_⟩
  have hz : u*(2*L*u-K)=0 := by linear_combination 2*hf+hK
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hn)

theorem m_static_positive_parameters (g L C K u : ℝ)
    (hg : 0 < g) (hC : 0 < C) (hu : 0 < u)
    (hb : K*u=2*(g*K^2+C)) (hl : 2*L*u=K) : 0 < K ∧ 0 < L := by
  have hp : 0 < g*K^2+C := add_pos_of_nonneg_of_pos (mul_nonneg hg.le (sq_nonneg K)) hC
  have hK : 0 < K := by
    by_contra! hn
    have hnon := mul_nonpos_of_nonpos_of_nonneg hn hu.le
    linarith
  refine ⟨hK,?_⟩
  by_contra! hn
  have hnon := mul_nonpos_of_nonpos_of_nonneg (show 2*L ≤ 0 by linarith) hu.le
  linarith

theorem m_static_discriminant_zero (g L C K u : ℝ)
    (hb : K*u=2*(g*K^2+C)) (hl : 2*L*u=K) :
    K^2-4*L*(g*K^2+C)=0 := by linear_combination 2*L*hb-K*hl

theorem m_static_radius_unique (g C K u v : ℝ) (hK : K ≠ 0)
    (hu : K*u=2*(g*K^2+C)) (hv : K*v=2*(g*K^2+C)) : u=v := by
  have hz : K*(u-v)=0 := by linear_combination hu-hv
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hK)

theorem m_static_classical_branch (g C K u : ℝ) (hC : 0 < C) (hK : 0 < K)
    (hb : K*u=2*(g*K^2+C)) : 2*g*K < u := by
  by_contra! hn
  have hh := mul_le_mul_of_nonneg_left hn hK.le
  nlinarith only [hb,hh,hC]

theorem m_static_turning_polynomial_square (g L C K u r : ℝ)
    (hb : K*u=2*(g*K^2+C)) (hl : 2*L*u=K) :
    L*r^2-K*r+g*K^2+C=L*(r-u)^2 := by
  linear_combination (r-u/2)*hl-hb/2

/-- At a smooth collision, a nonzero scale radius forces the Hubble
coordinate to vanish if the differentiated conic constraint holds. -/
theorem m_collision_requires_stationarity (g L C K u z du dz : ℝ)
    (hC : C ≠ 0) (hu : u ≠ 0) (hf : conic g L C u (z^2+K)=0)
    (hc : 2*g*(z^2+K)-u=0) (hd : du=2*u*z)
    (ht : (2*L*u-z^2-K)*du+(2*g*(z^2+K)-u)*(2*z*dz)=0) : z=0 := by
  by_contra hn
  exact f_collision_jet_obstruction g L C K u z du dz hC hu hn hf hc hd ht

theorem m_collision_stationary_radius (g L C K u : ℝ) (hg : 0 < g)
    (hu : 0 < u) (hf : conic g L C u (0^2+K)=0)
    (hc : 2*g*K=u) : 0 < K ∧ (1-4*g*L)*g*K^2=C := by
  have hK : 0 < K := by
    by_contra! hn
    have hh := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*g by positivity) hn
    linarith
  refine ⟨hK,?_⟩
  unfold conic at hf
  norm_num at hf
  rw [← hc] at hf
  linear_combination -hf


/-! Package N: actual periodicity closure and a positive-derivative
obstruction. Package O: reduced R^2 tensor identities and a periodic trace
obstruction independent of the coefficients of Euler and box-R terms.
Proper-time FLRW identities and the covariant trace law remain physical inputs. -/

theorem n_periodic_attains_extrema (a : ℝ → ℝ) (T : ℝ)
    (hT : 0 < T) (hp : Function.Periodic a T) (hc : Continuous a) :
    ∃ s t : ℝ, (∀ x, a s ≤ a x) ∧ (∀ x, a x ≤ a t) := by
  have hne : (Set.Icc (0:ℝ) T).Nonempty := ⟨0,le_rfl,hT.le⟩
  obtain ⟨s,_,hs⟩ := isCompact_Icc.exists_isMinOn hne hc.continuousOn
  obtain ⟨t,_,ht⟩ := isCompact_Icc.exists_isMaxOn hne hc.continuousOn
  refine ⟨s,t,?_,?_⟩
  · intro x
    obtain ⟨y,hy,he⟩ := hp.exists_mem_Ico₀ hT x
    rw [he]
    exact hs ⟨hy.1,hy.2.le⟩
  · intro x
    obtain ⟨y,hy,he⟩ := hp.exists_mem_Ico₀ hT x
    rw [he]
    exact ht ⟨hy.1,hy.2.le⟩

/-- Actual periodicity, rather than assumed attained extrema. -/
theorem n_no_positive_periodic_constraint (g L C K T : ℝ) (a : ℝ → ℝ)
    (hg : 0 < g) (hC : 0 < C) (hT : 0 < T)
    (ha : ∀ x, 0 < a x) (hc : Continuous a) (hd : Continuous (deriv a))
    (hp : Function.Periodic a T)
    (hf : ∀ x, conic g L C (a x^2) ((deriv a x/a x)^2+K)=0) :
    ∀ x, a x=a 0 := by
  obtain ⟨s,t,hs,ht⟩ := n_periodic_attains_extrema a T hT hp hc
  have hmin : IsLocalMin a s := Filter.Eventually.of_forall hs
  have hmax : IsLocalMax a t := Filter.Eventually.of_forall ht
  have h := k_no_C1_attained_extrema_cycle g L C K a s t hg hC ha hc hd
    hmin hmax hs ht hf
  intro x
  exact (h x).trans (h 0).symm

/-- A periodic primitive with continuous nonnegative derivative has zero
 derivative everywhere. The derivative itself need not be assumed periodic. -/
theorem n_periodic_primitive_nonnegative (F f : ℝ → ℝ) (T : ℝ)
    (hT : 0 < T) (hp : Function.Periodic F T) (hc : Continuous f)
    (hd : ∀ t, HasDerivAt F (f t) t) (hn : ∀ t, 0 ≤ f t) : ∀ t, f t=0 := by
  intro t
  have hlt : t < t+T := by linarith
  have hi : (∫ x in t..t+T, f x)=F (t+T)-F t :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (hc.intervalIntegrable t (t+T))
  rw [hp t,sub_self] at hi
  by_contra hne
  have hpos : 0 < f t := lt_of_le_of_ne (hn t) (Ne.symm hne)
  have hI := intervalIntegral.integral_pos hlt hc.continuousOn
    (fun x _ => hn x) ⟨t,⟨le_rfl,hlt.le⟩,hpos⟩
  rw [hi] at hI
  exact (lt_irrefl 0) hI

/-- Reduced R^2 energy component, with convention
H_ab = 2 R R_ab - g_ab R^2/2 + 2(g_ab box R - nabla_a nabla_b R). -/
noncomputable def oR2Energy (H x R dR : ℝ) : ℝ := 6*R*x-R^2/2+6*H*dR
noncomputable def oR2Trace (H dR ddR : ℝ) : ℝ := -6*ddR-18*H*dR

theorem o_R2_energy_equivalent (H x y R dR : ℝ) (hR : R=6*(x+y)) :
    oR2Energy H x R dR = -6*R*y+R^2/2+6*H*dR := by
  unfold oR2Energy
  rw [hR]
  ring

theorem o_R2_constant_scalar (H x y R : ℝ) (hR : R=6*(x+y)) :
    oR2Energy H x R 0=18*(x^2-y^2) := by
  unfold oR2Energy
  rw [hR]
  ring

theorem o_R2_stationary_energy (x y R dR : ℝ) (hR : R=6*(x+y)) :
    oR2Energy 0 x R dR=18*(x^2-y^2) := by
  unfold oR2Energy
  rw [hR]
  ring

theorem o_R2_conservation_jet (H x y R dH dx dR ddR : ℝ)
    (hR : R=6*(x+y)) (hH : dH=y-H^2) (hx : dx=2*H*(y-x)) :
    (6*dR*x+6*R*dx-R*dR+6*dH*dR+6*H*ddR)+
      H*(4*oR2Energy H x R dR+oR2Trace H dR ddR)=0 := by
  unfold oR2Energy oR2Trace
  rw [hR,hH,hx]
  ring

/-- At a stationary point, the R^2 correction changes the former turning
 polynomial by a term depending on acceleration squared. alpha includes
 the chosen normalization and the sign of the gravitational coupling. -/
theorem o_modified_stationary_constraint (g L C K u y alpha dR : ℝ)
    (hu : u ≠ 0)
    (hf : g*(K/u)^2-K/u+L+C/u^2+
      alpha*oR2Energy 0 (K/u) (6*(K/u+y)) dR=0) :
    L*u^2-K*u+g*K^2+C+18*alpha*(K^2-u^2*y^2)=0 := by
  rw [o_R2_stationary_energy _ _ _ _ rfl] at hf
  have he : (g*(K/u)^2-K/u+L+C/u^2+alpha*(18*((K/u)^2-y^2)))*u^2 =
      L*u^2-K*u+g*K^2+C+18*alpha*(K^2-u^2*y^2) := by
    field_simp [hu]
    ring
  rw [hf,zero_mul] at he
  exact he.symm

/-- The old two-root polynomial cannot be reused unchanged for arbitrary
 higher-curvature coupling. This is an exact algebraic escape condition. -/
theorem o_flat_stationary_obstruction (g L C u y alpha dR : ℝ)
    (hu : 0 < u) (hC : 0 < C) (hL : 0 ≤ L) (halpha : alpha ≤ 0)
    (hf : g*(0/u)^2-0/u+L+C/u^2+
      alpha*oR2Energy 0 (0/u) (6*(0/u+y)) dR=0) : False := by
  have hh := o_modified_stationary_constraint g L C 0 u y alpha dR (ne_of_gt hu) hf
  have hp : 0 ≤ L*u^2 := mul_nonneg hL (sq_nonneg u)
  have hq : 0 ≤ (-alpha)*(u^2*y^2) := mul_nonneg (by linarith)
    (mul_nonneg (sq_nonneg u) (sq_nonneg y))
  nlinarith only [hh,hp,hq,hC]

/-- A periodic weighted trace law in proper time. The constants B and beta
 may have either sign. The input is the FLRW trace equation multiplied by a^3:
 R - 4 Lambda = B X Y + beta (ddR + 3 H dR).
 Here v = da/dt, w = dv/dt, r = dR/dt and q = dr/dt. -/
noncomputable def oTraceFlux (B beta K a v r : ℝ) : ℝ :=
  6*a^2*v-B*(v^3/3+K*v)-beta*a^3*r

noncomputable def oTraceBulk (K Lambda a v : ℝ) : ℝ :=
  6*a*v^2-6*K*a+4*Lambda*a^3

theorem o_weighted_trace_flux_jet (B beta K Lambda a v w r q : ℝ)
    (ht : 6*(a^2*w+a*(v^2+K))-4*Lambda*a^3 =
      B*(v^2+K)*w+beta*(a^3*q+3*a^2*v*r)) :
    6*(2*a*v^2+a^2*w)-B*(v^2+K)*w-beta*(a^3*q+3*a^2*v*r)=
      oTraceBulk K Lambda a v := by
  unfold oTraceBulk
  linear_combination ht

/-- Derivative of the complete flux, not just an assumed integrated law. -/
theorem o_trace_flux_derivative (B beta K Lambda : ℝ) (a v w r q : ℝ → ℝ) (t : ℝ)
    (ha : HasDerivAt a (v t) t) (hv : HasDerivAt v (w t) t)
    (hr : HasDerivAt r (q t) t)
    (ht : 6*(a t^2*w t+a t*(v t^2+K))-4*Lambda*a t^3 =
      B*(v t^2+K)*w t+beta*(a t^3*q t+3*a t^2*v t*r t)) :
    HasDerivAt (fun s => oTraceFlux B beta K (a s) (v s) (r s))
      (oTraceBulk K Lambda (a t) (v t)) t := by
  have h1 := (hasDerivAt_const t (6:ℝ)).mul ((ha.pow 2).mul hv)
  have h2 := (hasDerivAt_const t B).mul (((hv.pow 3).div_const 3).add
    ((hasDerivAt_const t K).mul hv))
  have h3 := (hasDerivAt_const t beta).mul ((ha.pow 3).mul hr)
  have h := (h1.sub h2).sub h3
  have hf : ((fun _ : ℝ => (6 : ℝ)) * (a ^ 2 * v) -
      (fun _ : ℝ => B) * ((fun x => (v ^ 3) x / 3) + (fun _ : ℝ => K) * v) -
      (fun _ : ℝ => beta) * (a ^ 3 * r)) =
      (fun s => oTraceFlux B beta K (a s) (v s) (r s)) := by
    funext s
    simp only [oTraceFlux, Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Pi.pow_apply]
    ring
  rw [hf] at h
  have he : oTraceBulk K Lambda (a t) (v t) =
      (0 * (a ^ 2 * v) t + 6 * ((↑(2 : ℕ) : ℝ) * a t ^ (2 - 1) * v t * v t + (a ^ 2) t * w t) -
        (0 * ((fun x => (v ^ 3) x / 3) + (fun _ : ℝ => K) * v) t +
          B * ((↑(3 : ℕ) : ℝ) * v t ^ (3 - 1) * w t / 3 + (0 * v t + K * w t))) -
        (0 * (a ^ 3 * r) t + beta * ((↑(3 : ℕ) : ℝ) * a t ^ (3 - 1) * v t * r t + (a ^ 3) t * q t))) := by
    norm_num [oTraceBulk, Pi.mul_apply, Pi.pow_apply, Pi.add_apply, Pi.sub_apply]
    linear_combination -ht
  rw [he]
  exact h

theorem o_trace_bulk_nonnegative (K Lambda a v : ℝ)
    (ha : 0 < a) (hK : K ≤ 0) (hL : 0 ≤ Lambda) :
    0 ≤ oTraceBulk K Lambda a v := by
  unfold oTraceBulk
  have h1 : 0 ≤ 6*a*v^2 := mul_nonneg (by positivity) (sq_nonneg v)
  have h2 : 0 ≤ -(6*K)*a := mul_nonneg (by linarith) ha.le
  have h3 : 0 ≤ 4*Lambda*a^3 := mul_nonneg (by positivity) (pow_nonneg ha.le 3)
  linarith

theorem o_zero_bulk_forces_stationarity (K Lambda a v : ℝ)
    (ha : 0 < a) (hK : K ≤ 0) (hL : 0 ≤ Lambda)
    (hz : oTraceBulk K Lambda a v=0) : v=0 ∧ K=0 ∧ Lambda=0 := by
  unfold oTraceBulk at hz
  have h1 : 0 ≤ 6*a*v^2 := mul_nonneg (by positivity) (sq_nonneg v)
  have h2 : 0 ≤ -(6*K)*a := mul_nonneg (by linarith) ha.le
  have h3 : 0 ≤ 4*Lambda*a^3 := mul_nonneg (by positivity) (pow_nonneg ha.le 3)
  have hz1 : 6*a*v^2=0 := by linarith
  have hz2 : -(6*K)*a=0 := by linarith
  have hz3 : (4*Lambda)*a^3=0 := by linarith
  have hv := (mul_eq_zero.mp hz1).resolve_left (mul_ne_zero (by norm_num) (ne_of_gt ha))
  have hk := (mul_eq_zero.mp hz2).resolve_right (ne_of_gt ha)
  have hl := (mul_eq_zero.mp hz3).resolve_right (pow_ne_zero 3 (ne_of_gt ha))
  refine ⟨?_,?_,?_⟩
  · nlinarith only [hv]
  · linarith
  · linarith

/-- Coefficient-independent periodic no-go for the weighted trace law.
Unlike the earlier Friedmann-constraint results, beta need not vanish. -/
theorem o_periodic_trace_no_go (B beta K Lambda T : ℝ) (a v w r q : ℝ → ℝ)
    (hT : 0 < T) (hK : K ≤ 0) (hL : 0 ≤ Lambda)
    (hpos : ∀ t, 0 < a t) (ha : ∀ t, HasDerivAt a (v t) t)
    (hv : ∀ t, HasDerivAt v (w t) t) (hr : ∀ t, HasDerivAt r (q t) t)
    (hpa : Function.Periodic a T) (hpv : Function.Periodic v T)
    (hpr : Function.Periodic r T)
    (ht : ∀ t, 6*(a t^2*w t+a t*(v t^2+K))-4*Lambda*a t^3 =
      B*(v t^2+K)*w t+beta*(a t^3*q t+3*a t^2*v t*r t)) :
    (∀ t, v t=0) ∧ K=0 ∧ Lambda=0 := by
  let F := fun t => oTraceFlux B beta K (a t) (v t) (r t)
  let f := fun t => oTraceBulk K Lambda (a t) (v t)
  have hp : Function.Periodic F T := by
    intro t
    change oTraceFlux B beta K (a (t+T)) (v (t+T)) (r (t+T)) = _
    rw [hpa t,hpv t,hpr t]
  have hca : Continuous a := continuous_iff_continuousAt.mpr (fun t => (ha t).continuousAt)
  have hcv : Continuous v := continuous_iff_continuousAt.mpr (fun t => (hv t).continuousAt)
  have hc : Continuous f := by
    dsimp [f,oTraceBulk]
    fun_prop
  have hd : ∀ t, HasDerivAt F (f t) t := fun t =>
    o_trace_flux_derivative B beta K Lambda a v w r q t (ha t) (hv t) (hr t) (ht t)
  have hz := n_periodic_primitive_nonnegative F f T hT hp hc hd
    (fun t => o_trace_bulk_nonnegative K Lambda (a t) (v t) (hpos t) hK hL)
  have he (t : ℝ) := o_zero_bulk_forces_stationarity K Lambda (a t) (v t)
    (hpos t) hK hL (hz t)
  exact ⟨fun t => (he t).1,(he 0).2⟩

/-- Bridge from proper-time FLRW curvature identities to the weighted trace
law. The geometric identities are supplied in denominator-free form. -/
theorem o_weighted_trace_from_geometry (B beta K Lambda a v w H x y R r q : ℝ)
    (hx : a^2*x=v^2+K) (hy : a*y=w) (hH : a*H=v) (hR : R=6*(x+y))
    (ht : R-4*Lambda=B*x*y+beta*(q+3*H*r)) :
    6*(a^2*w+a*(v^2+K))-4*Lambda*a^3 =
      B*(v^2+K)*w+beta*(a^3*q+3*a^2*v*r) := by
  have hxy : a^3*x*y=(v^2+K)*w := by
    rw [← hx,← hy]
    ring
  have hRic : a^3*R=6*(a^2*w+a*(v^2+K)) := by
    rw [hR,← hx,← hy]
    ring
  have hbox : a^3*(q+3*H*r)=a^3*q+3*a^2*v*r := by
    rw [← hH]
    ring
  linear_combination a^3*ht-hRic+B*hxy+beta*hbox

/-- A positive nonconstant scale profile is incompatible with the full
reduced trace law for K <= 0 and Lambda >= 0, even with nonzero box-R
coupling, assuming a common period for a, v and the curvature derivative.
No first integral or spectral ansatz is imposed. -/
theorem o_geometric_periodic_trace_no_go (B beta K Lambda T : ℝ)
    (a v w H x y R r q : ℝ → ℝ) (hT : 0 < T) (hK : K ≤ 0) (hL : 0 ≤ Lambda)
    (hpos : ∀ t, 0 < a t) (ha : ∀ t, HasDerivAt a (v t) t)
    (hv : ∀ t, HasDerivAt v (w t) t) (hr : ∀ t, HasDerivAt r (q t) t)
    (hpa : Function.Periodic a T) (hpv : Function.Periodic v T)
    (hpr : Function.Periodic r T)
    (hx : ∀ t, a t^2*x t=v t^2+K) (hy : ∀ t, a t*y t=w t)
    (hH : ∀ t, a t*H t=v t) (hR : ∀ t, R t=6*(x t+y t))
    (ht : ∀ t, R t-4*Lambda=B*x t*y t+beta*(q t+3*H t*r t)) :
    (∀ t, v t=0) ∧ K=0 ∧ Lambda=0 := by
  apply o_periodic_trace_no_go B beta K Lambda T a v w r q hT hK hL hpos
    ha hv hr hpa hpv hpr
  intro t
  exact o_weighted_trace_from_geometry B beta K Lambda (a t) (v t) (w t)
    (H t) (x t) (y t) (R t) (r t) (q t) (hx t) (hy t) (hH t) (hR t) (ht t)

/-! Package P: explicit physical derivative bridges and compatibility of the
reduced homogeneous constraint and trace equations. The covariant QFT and
tensor identities remain inputs. No nonlocal stability claim is made. -/

/-- A genuine C1 profile, rather than only a continuous totalized deriv. -/
theorem p_C1_periodic_constraint (g L C K T : ℝ) (a v : ℝ → ℝ)
    (hg : 0 < g) (hC : 0 < C) (hT : 0 < T)
    (hpos : ∀ t, 0 < a t) (ha : ∀ t, HasDerivAt a (v t) t)
    (hcv : Continuous v) (hp : Function.Periodic a T)
    (hf : ∀ t, conic g L C (a t^2) ((v t/a t)^2+K)=0) :
    ∀ t, a t=a 0 := by
  have he : deriv a = v := funext (fun t => (ha t).deriv)
  apply n_no_positive_periodic_constraint g L C K T a hg hC hT hpos
    (continuous_iff_continuousAt.mpr (fun t => (ha t).continuousAt))
  · rw [he]
    exact hcv
  · exact hp
  · rw [he]
    exact hf

/-- Differentiation preserves the period for a genuine derivative profile. -/
theorem p_periodic_derivative_profile (f df : ℝ → ℝ) (T : ℝ)
    (hp : Function.Periodic f T) (hd : ∀ t, HasDerivAt f (df t) t) :
    Function.Periodic df T := by
  intro t
  have hc := (hd (t+T)).comp t ((hasDerivAt_id t).add_const T)
  have hc' : HasDerivAt (fun x => f (x+T)) (df (t+T)) t := by
    simpa [Function.comp_def] using hc
  have he : (fun x => f (x+T)) = f := funext hp
  rw [he] at hc'
  exact hc'.unique (hd t)

/-- Explicit curvature derivative chain; periodicity of r is derived from
periodicity of the actual Ricci scalar. -/
theorem p_periodic_geometric_trace_chain (B beta K Lambda T : ℝ)
    (a v w H x y R r q : ℝ → ℝ) (hT : 0 < T) (hK : K ≤ 0) (hL : 0 ≤ Lambda)
    (hpos : ∀ t, 0 < a t) (ha : ∀ t, HasDerivAt a (v t) t)
    (hv : ∀ t, HasDerivAt v (w t) t) (hR' : ∀ t, HasDerivAt R (r t) t)
    (hr : ∀ t, HasDerivAt r (q t) t) (hpa : Function.Periodic a T)
    (hpR : Function.Periodic R T)
    (hx : ∀ t, a t^2*x t=v t^2+K) (hy : ∀ t, a t*y t=w t)
    (hH : ∀ t, a t*H t=v t) (hR : ∀ t, R t=6*(x t+y t))
    (ht : ∀ t, R t-4*Lambda=B*x t*y t+beta*(q t+3*H t*r t)) :
    (∀ t, v t=0) ∧ K=0 ∧ Lambda=0 := by
  exact o_geometric_periodic_trace_no_go B beta K Lambda T a v w H x y R r q
    hT hK hL hpos ha hv hr hpa (p_periodic_derivative_profile a v T hpa ha)
    (p_periodic_derivative_profile R r T hpR hR') hx hy hH hR ht

/-- The curvature period is a consequence of the scale period and its
actual derivatives, not an extra recurrence assumption. -/
theorem p_curvature_period_from_scale (K T : ℝ) (a v w x y R : ℝ → ℝ)
    (hpos : ∀ t, 0 < a t) (ha : ∀ t, HasDerivAt a (v t) t)
    (hv : ∀ t, HasDerivAt v (w t) t) (hp : Function.Periodic a T)
    (hx : ∀ t, a t^2*x t=v t^2+K) (hy : ∀ t, a t*y t=w t)
    (hR : ∀ t, R t=6*(x t+y t)) : Function.Periodic R T := by
  have hpv := p_periodic_derivative_profile a v T hp ha
  have hpw := p_periodic_derivative_profile v w T hpv hv
  intro t
  have hx' := hx (t+T)
  have hy' := hy (t+T)
  rw [hp t,hpv t] at hx'
  rw [hp t,hpw t] at hy'
  have hxe : a t^2*(x (t+T)-x t)=0 := by linear_combination hx'-hx t
  have hye : a t*(y (t+T)-y t)=0 := by linear_combination hy'-hy t
  have hxx := sub_eq_zero.mp ((mul_eq_zero.mp hxe).resolve_left (pow_ne_zero 2 (ne_of_gt (hpos t))))
  have hyy := sub_eq_zero.mp ((mul_eq_zero.mp hye).resolve_left (ne_of_gt (hpos t)))
  rw [hR (t+T),hR t,hxx,hyy]

/-- Full derivative-chain version of the geometric periodic trace no-go.
Only the scale factor is assumed periodic. -/
theorem p_trace_no_go_scale_period_only (B beta K Lambda T : ℝ)
    (a v w H x y R r q : ℝ → ℝ) (hT : 0 < T) (hK : K ≤ 0) (hL : 0 ≤ Lambda)
    (hpos : ∀ t, 0 < a t) (ha : ∀ t, HasDerivAt a (v t) t)
    (hv : ∀ t, HasDerivAt v (w t) t) (hR' : ∀ t, HasDerivAt R (r t) t)
    (hr : ∀ t, HasDerivAt r (q t) t) (hpa : Function.Periodic a T)
    (hx : ∀ t, a t^2*x t=v t^2+K) (hy : ∀ t, a t*y t=w t)
    (hH : ∀ t, a t*H t=v t) (hR : ∀ t, R t=6*(x t+y t))
    (ht : ∀ t, R t-4*Lambda=B*x t*y t+beta*(q t+3*H t*r t)) :
    (∀ t, v t=0) ∧ K=0 ∧ Lambda=0 := by
  exact p_periodic_geometric_trace_chain B beta K Lambda T a v w H x y R r q
    hT hK hL hpos ha hv hR' hr hpa
    (p_curvature_period_from_scale K T a v w x y R hpos ha hv hpa hx hy hR)
    hx hy hH hR ht

noncomputable def pConstraint (g L C alpha a H x R r : ℝ) : ℝ :=
  g*x^2-x+L+C/a^4+alpha*oR2Energy H x R r

noncomputable def pTraceResidual (g L alpha H x y R r q : ℝ) : ℝ :=
  R-12*L-12*g*x*y-18*alpha*(q+3*H*r)

/-- The same alpha and g occur on both sides, with Lambda=3 L.
This is the reduced Bianchi/conservation identity, not a covariant derivation. -/
theorem p_constraint_trace_jet (g L C alpha a H x y R r q dH dx : ℝ)
    (hR : R=6*(x+y)) (hH : dH=y-H^2) (hx : dx=2*H*(y-x)) :
    2*g*x*dx-dx-4*H*(C/a^4)+
      alpha*(6*r*x+6*R*dx-R*r+6*dH*r+6*H*q)+
      4*H*pConstraint g L C alpha a H x R r =
      -(H/3)*pTraceResidual g L alpha H x y R r q := by
  have hc := o_R2_conservation_jet H x y R dH dx r q hR hH hx
  unfold pConstraint pTraceResidual
  rw [hx] at hc ⊢
  unfold oR2Energy oR2Trace at hc
  unfold oR2Energy
  rw [hR] at hc ⊢
  linear_combination alpha*hc

/-- A trace solution propagates the homogeneous constraint, provided its
actual derivative is the reduced conservation jet. -/
theorem p_weighted_constraint_propagation (a F dF H : ℝ → ℝ)
    (ha : ∀ t, HasDerivAt a (a t*H t) t)
    (hF : ∀ t, HasDerivAt F (dF t) t)
    (hjet : ∀ t, dF t+4*H t*F t=0) (t₀ t : ℝ) :
    a t^4*F t=a t₀^4*F t₀ := by
  have hd (s : ℝ) : HasDerivAt (fun z => a z^4*F z) 0 s := by
    have hh := ((ha s).pow 4).mul (hF s)
    have he : 4*a s^3*(a s*H s)*F s+a s^4*dF s=0 := by
      linear_combination a s^4*hjet s
    have hf : a^4*F = (fun z => a z^4*F z) := by
      funext z
      rfl
    rw [hf] at hh
    have hh' : HasDerivAt (fun z => a z^4*F z)
        (4*a s^3*(a s*H s)*F s+a s^4*dF s) s := by
      apply hh.congr_deriv
      norm_num [Pi.pow_apply, Pi.mul_apply]
    rw [he] at hh'
    exact hh'
  exact is_const_of_deriv_eq_zero (fun z => (hd z).differentiableAt)
    (fun z => (hd z).deriv) t t₀

/-- Actual derivative of the reduced R^2 energy, with the curvature
and curvature derivative linked by the supplied derivative chain. -/
theorem p_R2_energy_derivative (H x R r : ℝ → ℝ) (t dH dx q : ℝ)
    (hH : HasDerivAt H dH t) (hx : HasDerivAt x dx t)
    (hR : HasDerivAt R (r t) t) (hr : HasDerivAt r q t) :
    HasDerivAt (fun s => oR2Energy (H s) (x s) (R s) (r s))
      (6*r t*x t+6*R t*dx-R t*r t+6*dH*r t+6*H t*q) t := by
  have h1 := (hasDerivAt_const t (6:ℝ)).mul (hR.mul hx)
  have h2 := (hR.pow 2).div_const 2
  have h3 := (hasDerivAt_const t (6:ℝ)).mul (hH.mul hr)
  have hh := (h1.sub h2).add h3
  have hf : ((fun _ : ℝ => (6:ℝ)) * (R*x) - (fun s => (R^2) s/2) +
      (fun _ : ℝ => (6:ℝ)) * (H*r)) =
      (fun s => oR2Energy (H s) (x s) (R s) (r s)) := by
    funext s
    simp only [oR2Energy,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.pow_apply]
    ring
  rw [hf] at hh
  apply hh.congr_deriv
  norm_num [Pi.mul_apply,Pi.pow_apply]
  ring

/-- Actual derivative of the modified Friedmann residual, not an assumed
constraint derivative. -/
theorem p_constraint_derivative (g L C alpha : ℝ) (a H x R r : ℝ → ℝ)
    (t dH dx q : ℝ) (hn : a t ≠ 0)
    (ha : HasDerivAt a (a t*H t) t) (hH : HasDerivAt H dH t)
    (hx : HasDerivAt x dx t) (hR : HasDerivAt R (r t) t)
    (hr : HasDerivAt r q t) :
    HasDerivAt (fun s => pConstraint g L C alpha (a s) (H s) (x s) (R s) (r s))
      (2*g*x t*dx-dx-4*H t*(C/a t^4)+
        alpha*(6*r t*x t+6*R t*dx-R t*r t+6*dH*r t+6*H t*q)) t := by
  have h1 := ((((hasDerivAt_const t g).mul (hx.pow 2)).sub hx).add
    (hasDerivAt_const t L)).add ((hasDerivAt_const t C).div (ha.pow 4)
      (pow_ne_zero 4 hn))
  have h2 := (hasDerivAt_const t alpha).mul
    (p_R2_energy_derivative H x R r t dH dx q hH hx hR hr)
  have hh := h1.add h2
  have hf : ((fun _ : ℝ => g)*x^2-x+(fun _ : ℝ => L)+
      (fun _ : ℝ => C)/a^4+(fun _ : ℝ => alpha)*
      (fun s => oR2Energy (H s) (x s) (R s) (r s))) =
      (fun s => pConstraint g L C alpha (a s) (H s) (x s) (R s) (r s)) := by
    funext s
    rfl
  rw [hf] at hh
  apply hh.congr_deriv
  norm_num [Pi.mul_apply,Pi.pow_apply,Pi.sub_apply,Pi.add_apply,Pi.div_apply]
  field_simp [hn]
  ring

/-- The full derivative identity gives propagation of an initially satisfied
constraint for a regular trace solution, in this reduced local sector. -/
theorem p_trace_propagates_friedmann (g L C alpha : ℝ)
    (a H x y R r q dH dx : ℝ → ℝ) (t₀ : ℝ)
    (hn : ∀ t, a t ≠ 0) (ha : ∀ t, HasDerivAt a (a t*H t) t)
    (hH' : ∀ t, HasDerivAt H (dH t) t) (hx' : ∀ t, HasDerivAt x (dx t) t)
    (hR' : ∀ t, HasDerivAt R (r t) t) (hr : ∀ t, HasDerivAt r (q t) t)
    (hR : ∀ t, R t=6*(x t+y t)) (hH : ∀ t, dH t=y t-H t^2)
    (hx : ∀ t, dx t=2*H t*(y t-x t))
    (ht : ∀ t, pTraceResidual g L alpha (H t) (x t) (y t) (R t) (r t) (q t)=0)
    (hinit : pConstraint g L C alpha (a t₀) (H t₀) (x t₀) (R t₀) (r t₀)=0) :
    ∀ t, pConstraint g L C alpha (a t) (H t) (x t) (R t) (r t)=0 := by
  let F := fun t => pConstraint g L C alpha (a t) (H t) (x t) (R t) (r t)
  let dF := fun t => 2*g*x t*dx t-dx t-4*H t*(C/a t^4)+
    alpha*(6*r t*x t+6*R t*dx t-R t*r t+6*dH t*r t+6*H t*q t)
  have hd : ∀ t, HasDerivAt F (dF t) t := fun t =>
    p_constraint_derivative g L C alpha a H x R r t (dH t) (dx t) (q t)
      (hn t) (ha t) (hH' t) (hx' t) (hR' t) (hr t)
  have hj : ∀ t, dF t+4*H t*F t=0 := by
    intro t
    have hh := p_constraint_trace_jet g L C alpha (a t) (H t) (x t) (y t)
      (R t) (r t) (q t) (dH t) (dx t) (hR t) (hH t) (hx t)
    rw [ht t,mul_zero] at hh
    exact hh
  intro t
  have he := p_weighted_constraint_propagation a F dF H ha hd hj t₀ t
  have h0 : F t₀=0 := hinit
  rw [h0,mul_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero 4 (hn t))

/-- At a nonstationary point, vanishing constraint and its derivative imply
vanishing trace residual. No claim is made for a static interval. -/
theorem p_constraint_implies_trace_nonstationary (g L C alpha a H x y R r q dH dx : ℝ)
    (hH0 : H ≠ 0) (hR : R=6*(x+y)) (hH : dH=y-H^2) (hx : dx=2*H*(y-x))
    (hf : pConstraint g L C alpha a H x R r=0)
    (hd : 2*g*x*dx-dx-4*H*(C/a^4)+
      alpha*(6*r*x+6*R*dx-R*r+6*dH*r+6*H*q)=0) :
    pTraceResidual g L alpha H x y R r q=0 := by
  have hh := p_constraint_trace_jet g L C alpha a H x y R r q dH dx hR hH hx
  rw [hf,hd,mul_zero,add_zero] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left (by
    exact neg_ne_zero.mpr (div_ne_zero hH0 (by norm_num)))

/-- The algebraic static example is a witness to nonemptiness of the
reduced constraint and response hypotheses; not a quantum state witness. -/
theorem p_static_witness :
    ∃ g L C K u : ℝ, 0 < g ∧ 0 < C ∧ 0 < u ∧
      L*u^2-K*u+g*K^2+C=0 ∧
      (1-2*g*(K/u))*(0-K/u) = -2*C/u^2 := by
  refine ⟨1,1/8,1,1,4,?_⟩
  norm_num

/-- Linearized reduced homogeneous acceleration coefficient at a static
solution. The perturbation equations are explicit jet inputs. -/
theorem p_static_linear_acceleration (g C K u x A dx dy : ℝ)
    (hu : 0 < u) (hx : x=K/u)
    (hb : K*u=2*(g*K^2+C))
    (hdx : u*dx = -2*K*A)
    (hdy : (1-2*g*x)*(dy-dx)+2*g*x*dx=8*C*A/u^2) :
    (1-2*g*x)*dy=2*x*A := by
  have hn := ne_of_gt hu
  have hk : u*x=K := by rw [hx]; field_simp [hn]
  have h1 : u^2*(1-2*g*x)*dy=u^2*(2*x*A) := by
    have h2 : (1-2*g*x)*(dy-dx)*u^2+2*g*x*dx*u^2=8*C*A := by
      have hh := congrArg (fun z : ℝ => z*u^2) hdy
      have he : (8*C*A/u^2)*u^2=8*C*A := div_mul_cancel₀ _ (pow_ne_zero 2 hn)
      change ((1-2*g*x)*(dy-dx)+2*g*x*dx)*u^2=(8*C*A/u^2)*u^2 at hh
      rw [he] at hh
      linear_combination hh
    linear_combination h2+(u-4*g*K)*hdx-4*A*hb+(-4*g*u*dx-2*u*A)*hk
  have h3 : u^2*((1-2*g*x)*dy-2*x*A)=0 := by linear_combination h1
  exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left (pow_ne_zero 2 hn))

/-- Positivity of the reduced static acceleration coefficient. This is a
linear diagnostic, not nonlinear stability or a full QFT response result. -/
theorem p_static_positive_linear_coefficient (g L C K u : ℝ)
    (hg : 0 < g) (hC : 0 < C) (hu : 0 < u)
    (hb : K*u=2*(g*K^2+C)) (hl : 2*L*u=K) :
    0 < (2*(K/u))/(1-2*g*(K/u)) := by
  have hK := (m_static_positive_parameters g L C K u hg hC hu hb hl).1
  have hgap := m_static_classical_branch g C K u hC hK hb
  have hden : 0 < 1-2*g*(K/u) := by
    have he : 1-2*g*(K/u)=(u-2*g*K)/u := by field_simp [ne_of_gt hu]
    rw [he]
    exact div_pos (sub_pos.mpr hgap) hu
  exact div_pos (mul_pos (by norm_num) (div_pos hK hu)) hden

/-! Package Q: rational first-integral obstruction in the same real
reduced conformal sector. No ellipticity or polynomial degree assumption. -/

theorem q_negative_discriminant_interval (g L C : ℝ) (hg : 0 < g) (hC : 0 < C) :
    ∃ b : ℝ, 0 < b ∧ ∀ u ∈ Set.Ioo 0 b,
      (1-4*g*L)*u^2-4*g*C < 0 ∧ (1-4*g*L)*u^2-2*g*C < 0 := by
  let d := 1-4*g*L
  let s := 2*g*C/(|d|+1)
  have hb : 0 < |d|+1 := by positivity
  have hs : 0 < s := div_pos (by positivity) hb
  have he : (|d|+1)*s=2*g*C := by
    have h := div_mul_cancel₀ (2*g*C) (ne_of_gt hb)
    simpa only [s, mul_comm] using h
  refine ⟨Real.sqrt s,Real.sqrt_pos.2 hs,?_⟩
  intro u hu
  have hsq : u^2 ≤ s := by
    have h := mul_le_mul hu.2.le hu.2.le hu.1.le (Real.sqrt_nonneg s)
    rw [← Real.sq_sqrt hs.le]
    simpa only [pow_two] using h
  have h1 := mul_le_mul_of_nonneg_right (le_abs_self d) (sq_nonneg u)
  have h2 := mul_le_mul_of_nonneg_left hsq (abs_nonneg d)
  have hp : 0 < g*C := mul_pos hg hC
  change d*u^2-4*g*C < 0 ∧ d*u^2-2*g*C < 0
  constructor
  · nlinarith only [he,h1,h2,hs,hp]
  · nlinarith only [he,h1,h2,hs,hp]

theorem q_rational_squared_discriminant (g L C K u p q : ℝ)
    (h : g*p^2-4*u^2*(u-2*g*K)*p*q+
      16*u^4*(L*u^2-K*u+g*K^2+C)*q^2=0) :
    (g*p-2*u^2*(u-2*g*K)*q)^2=4*u^4*((1-4*g*L)*u^2-4*g*C)*q^2 := by
  linear_combination g*h

theorem q_no_rational_velocity_square (g L C K : ℝ) (P Q : Polynomial ℝ)
    (hg : 0 < g) (hC : 0 < C) (hQ : Q ≠ 0)
    (h : {u : ℝ | g*(P.eval u)^2-4*u^2*(u-2*g*K)*P.eval u*Q.eval u+
      16*u^4*(L*u^2-K*u+g*K^2+C)*(Q.eval u)^2=0}.Infinite) : False := by
  let T := Polynomial.X (R := ℝ)
  let A := Polynomial.C g*P^2-Polynomial.C 4*T^2*(T-Polynomial.C (2*g*K))*P*Q+
    Polynomial.C 16*T^4*(Polynomial.C L*T^2-Polynomial.C K*T+Polynomial.C (g*K^2+C))*Q^2
  have he (u : ℝ) : A.eval u=g*(P.eval u)^2-4*u^2*(u-2*g*K)*P.eval u*Q.eval u+
      16*u^4*(L*u^2-K*u+g*K^2+C)*(Q.eval u)^2 := by simp [A,T,add_assoc]
  have hroot : {u : ℝ | A.IsRoot u}.Infinite := by
    apply h.mono
    intro u hu
    change A.eval u=0
    rw [he]
    exact hu
  have hA := Polynomial.eq_zero_of_infinite_isRoot A hroot
  obtain ⟨b,hb,hd⟩ := q_negative_discriminant_interval g L C hg hC
  have hroots : {u : ℝ | Q.IsRoot u}.Infinite := by
    have hI : (Set.Ioo (0 : ℝ) b).Infinite :=
      Set.infinite_coe_iff.mp (Set.Ioo.infinite hb)
    apply hI.mono
    intro u hu
    change Q.eval u=0
    by_contra hn
    have hh : g*(P.eval u)^2-4*u^2*(u-2*g*K)*P.eval u*Q.eval u+
        16*u^4*(L*u^2-K*u+g*K^2+C)*(Q.eval u)^2=0 := by
      rw [← he,hA,Polynomial.eval_zero]
    have hs := q_rational_squared_discriminant g L C K u (P.eval u) (Q.eval u) hh
    have hu0 : 0 < u := hu.1
    have hp : 0 < 4*u^4 := by positivity
    have hneg := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hp (hd u hu).1) (sq_pos_of_ne_zero hn)
    linarith [sq_nonneg (g*P.eval u-2*u^2*(u-2*g*K)*Q.eval u)]
  exact hQ (Polynomial.eq_zero_of_infinite_isRoot Q hroots)

theorem q_no_rational_first_integral_profile (g L C K : ℝ) (P Q : Polynomial ℝ)
    (u z du : ℝ → ℝ) (hg : 0 < g) (hC : 0 < C) (hQ : Q ≠ 0)
    (hi : (Set.range u).Infinite) (hd : ∀ t, du t=2*u t*z t)
    (hf : ∀ t, conic g L C (u t) (z t^2+K)=0)
    (hc : ∀ t, P.eval (u t)=du t^2*Q.eval (u t)) : False := by
  apply q_no_rational_velocity_square g L C K P Q hg hC hQ
  apply hi.mono
  intro x hx
  obtain ⟨t,rfl⟩ := hx
  change g*(P.eval (u t))^2-4*(u t)^2*(u t-2*g*K)*P.eval (u t)*Q.eval (u t)+
    16*(u t)^4*(L*(u t)^2-K*u t+g*K^2+C)*(Q.eval (u t))^2=0
  rw [hc t]
  linear_combination (Q.eval (u t))^2*f_scale_squared_constraint g L C K (u t) (z t) (du t) (hf t) (hd t)

/-- A regular nonstationary point on the classical branch: the reduced
algebraic phase space is nonempty away from the static configurations. -/
theorem q_nonstationary_witness :
    ∃ g L C K u z : ℝ, 0 < g ∧ 0 < C ∧ 0 < u ∧ z ≠ 0 ∧
      conic g L C u (z^2+K)=0 ∧ 2*g*(z^2+K)<u := by
  refine ⟨1,0,2,0,3,1,?_⟩
  norm_num [conic]

/-- Conformal geometric test-tensor potential V=z'+z^2+K.
This is not the full linearized semiclassical tensor operator. -/
theorem q_tensor_centered_identity (g L C K u z du dz V : ℝ)
    (hf : conic g L C u (z^2+K)=0) (hn : z ≠ 0)
    (hd : du=2*u*z) (hz : dz=V-z^2-K)
    (ht : (2*L*u-z^2-K)*du+(2*g*(z^2+K)-u)*(2*z*dz)=0) :
    (2*g*(z^2+K)-u)*(g*V-u)=(1-4*g*L)*u^2-2*g*C := by
  rw [hd,hz] at ht
  have h : (2*z)*((2*g*(z^2+K)-u)*V-2*g*(z^2+K)^2+2*L*u^2)=0 := by
    linear_combination ht
  have hv := (mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) hn)
  unfold conic at hf
  linear_combination g*hv+2*g*hf

/-- The squared test-potential relation after clearing a rational denominator. -/
theorem q_tensor_rational_relation (g L C K u z V p q : ℝ)
    (hf : conic g L C u (z^2+K)=0)
    (hv : (2*g*(z^2+K)-u)*(g*V-u)=(1-4*g*L)*u^2-2*g*C)
    (hp : p=V*q) :
    ((1-4*g*L)*u^2-4*g*C)*(g*p-u*q)^2=
      ((1-4*g*L)*u^2-2*g*C)^2*q^2 := by
  rw [hp]
  have hd := d_conic_discriminant g L C u (z^2+K) hf
  rw [← hd]
  calc
    (2*g*(z^2+K)-u)^2*(g*(V*q)-u*q)^2 =
        ((2*g*(z^2+K)-u)*(g*V-u))^2*q^2 := by ring
    _ = _ := by rw [hv]

/-- Real rational test potentials of the scale-squared variable are excluded.
This excludes the original affine GLT tensor ansatz on a nonstationary
reduced branch, not all possible finite-gap potentials. -/
theorem q_no_rational_tensor_relation (g L C : ℝ) (P Q : Polynomial ℝ)
    (hg : 0 < g) (hC : 0 < C) (hQ : Q ≠ 0)
    (h : {u : ℝ | ((1-4*g*L)*u^2-4*g*C)*(g*P.eval u-u*Q.eval u)^2=
      ((1-4*g*L)*u^2-2*g*C)^2*(Q.eval u)^2}.Infinite) : False := by
  let T := Polynomial.X (R := ℝ)
  let D := Polynomial.C (1-4*g*L)*T^2-Polynomial.C (4*g*C)
  let N := Polynomial.C (1-4*g*L)*T^2-Polynomial.C (2*g*C)
  let A := D*(Polynomial.C g*P-T*Q)^2-N^2*Q^2
  have he (u : ℝ) : A.eval u=
      ((1-4*g*L)*u^2-4*g*C)*(g*P.eval u-u*Q.eval u)^2-
      ((1-4*g*L)*u^2-2*g*C)^2*(Q.eval u)^2 := by simp [A,D,N,T]
  have hroot : {u : ℝ | A.IsRoot u}.Infinite := by
    apply h.mono
    intro u hu
    change A.eval u=0
    rw [he]
    exact sub_eq_zero.mpr hu
  have hA := Polynomial.eq_zero_of_infinite_isRoot A hroot
  obtain ⟨b,hb,hd⟩ := q_negative_discriminant_interval g L C hg hC
  have hroots : {u : ℝ | Q.IsRoot u}.Infinite := by
    have hI : (Set.Ioo (0 : ℝ) b).Infinite :=
      Set.infinite_coe_iff.mp (Set.Ioo.infinite hb)
    apply hI.mono
    intro u hu
    change Q.eval u=0
    by_contra hn
    have hh := he u
    rw [hA,Polynomial.eval_zero] at hh
    have hnon := mul_nonpos_of_nonpos_of_nonneg (hd u hu).1.le
      (sq_nonneg (g*P.eval u-u*Q.eval u))
    have hpos := mul_pos (sq_pos_of_ne_zero (ne_of_lt (hd u hu).2))
      (sq_pos_of_ne_zero hn)
    linarith
  exact hQ (Polynomial.eq_zero_of_infinite_isRoot Q hroots)

/-- Abstract nonstationary-patch theorem. The jet assumptions are those
obtained by differentiating the conformal constraint on a regular patch. -/
theorem q_no_rational_tensor_profile (g L C K : ℝ) (P Q : Polynomial ℝ)
    {ι : Type*} (u z du dz V : ι → ℝ)
    (hg : 0 < g) (hC : 0 < C) (hQ : Q ≠ 0) (hi : (Set.range u).Infinite)
    (hn : ∀ t, z t ≠ 0) (hf : ∀ t, conic g L C (u t) (z t^2+K)=0)
    (hd : ∀ t, du t=2*u t*z t) (hz : ∀ t, dz t=V t-z t^2-K)
    (ht : ∀ t, (2*L*u t-z t^2-K)*du t+
      (2*g*(z t^2+K)-u t)*(2*z t*dz t)=0)
    (hP : ∀ t, P.eval (u t)=V t*Q.eval (u t)) : False := by
  apply q_no_rational_tensor_relation g L C P Q hg hC hQ
  apply hi.mono
  intro x hx
  obtain ⟨t,rfl⟩ := hx
  exact q_tensor_rational_relation g L C K (u t) (z t) (V t) (P.eval (u t))
    (Q.eval (u t)) (hf t)
    (q_tensor_centered_identity g L C K (u t) (z t) (du t) (dz t) (V t)
      (hf t) (hn t) (hd t) (hz t) (ht t)) (hP t)

/-- Differentiate the conic on a genuine open time domain. -/
theorem q_conic_derivative_on_open (g L C K : ℝ) (u z : ℝ → ℝ)
    (U : Set ℝ) (hU : IsOpen U) (t du dz : ℝ) (ht : t ∈ U)
    (hu : HasDerivAt u du t) (hz : HasDerivAt z dz t)
    (hf : ∀ s ∈ U, conic g L C (u s) (z s^2+K)=0) :
    (2*L*u t-z t^2-K)*du+(2*g*(z t^2+K)-u t)*(2*z t*dz)=0 := by
  let v := fun s => z s^2+K
  have hv : HasDerivAt v (2*z t*dz) t := by
    have hh := (hz.pow 2).add_const K
    simpa [v,Pi.pow_apply] using hh
  have hh := ((((hasDerivAt_const t g).mul (hv.pow 2)).sub (hu.mul hv)).add
    ((hasDerivAt_const t L).mul (hu.pow 2))).add (hasDerivAt_const t C)
  have he : ((fun _ : ℝ => g)*v^2-u*v+(fun _ : ℝ => L)*u^2+(fun _ : ℝ => C)) =
      (fun s => conic g L C (u s) (z s^2+K)) := by
    funext s
    simp only [conic,v,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.pow_apply]
  rw [he] at hh
  have he' : (fun _ : ℝ => (0:ℝ)) =ᶠ[𝓝 t] (fun s => conic g L C (u s) (z s^2+K)) := by
    filter_upwards [hU.mem_nhds ht] with s hs
    exact (hf s hs).symm
  have hzero := (hh.congr_of_eventuallyEq he').unique (hasDerivAt_const t (0:ℝ))
  norm_num [v,Pi.mul_apply,Pi.pow_apply,Pi.add_apply,Pi.sub_apply] at hzero
  linear_combination hzero

/-- Direct link to the classical GLT affine tensor potential: use the
geometric potential a''/a+K on a genuine regular nonstationary patch. -/
theorem q_geometric_tensor_rational_obstruction (g L C K : ℝ) (P Q : Polynomial ℝ)
    (a v w : ℝ → ℝ) (U : Set ℝ) (hU : IsOpen U)
    (hg : 0 < g) (hC : 0 < C) (hQ : Q ≠ 0)
    (hi : (Set.range (fun t : U => a t^2)).Infinite)
    (hpos : ∀ t ∈ U, 0 < a t) (hn : ∀ t ∈ U, v t ≠ 0)
    (ha : ∀ t ∈ U, HasDerivAt a (v t) t)
    (hv : ∀ t ∈ U, HasDerivAt v (w t) t)
    (hf : ∀ t ∈ U, conic g L C (a t^2) ((v t/a t)^2+K)=0)
    (hP : ∀ t ∈ U, P.eval (a t^2)=(w t/a t+K)*Q.eval (a t^2)) : False := by
  let u := fun t => a t^2
  let z := fun t => v t/a t
  let V := fun t => w t/a t+K
  have hdu (t : ℝ) (ht : t ∈ U) : HasDerivAt u (2*u t*z t) t := by
    have hh : HasDerivAt u (2*a t*v t) t := by
      have hp := (ha t ht).pow 2
      have he : a^2 = u := by
        funext s
        rfl
      rw [he] at hp
      apply hp.congr_deriv
      norm_num
    apply hh.congr_deriv
    dsimp [u,z]
    field_simp [ne_of_gt (hpos t ht)]
  have hdz (t : ℝ) (ht : t ∈ U) : HasDerivAt z (V t-z t^2-K) t := by
    have hh : HasDerivAt z ((w t*a t-v t*v t)/(a t)^2) t :=
      (hv t ht).div (ha t ht) (ne_of_gt (hpos t ht))
    apply hh.congr_deriv
    dsimp [V,z]
    field_simp [ne_of_gt (hpos t ht)]; ring
  apply q_no_rational_tensor_profile g L C K P Q
    (fun t : U => u t) (fun t : U => z t)
    (fun t : U => 2*u t*z t) (fun t : U => V t-z t^2-K) (fun t : U => V t)
    hg hC hQ hi
  · intro t
    exact div_ne_zero (hn t t.property) (ne_of_gt (hpos t t.property))
  · exact fun t => hf t t.property
  · intro t
    rfl
  · intro t
    rfl
  · intro t
    exact q_conic_derivative_on_open g L C K u z U hU t (2*u t*z t)
      (V t-z t^2-K) t.property (hdu t t.property) (hdz t t.property) hf
  · exact fun t => hP t t.property

/-! Package R: complex collision geometry and local order certificates.
Analytic local coordinates, continuation and Laurent valuation rules remain
external. The integer certificates below are not a formalization of them. -/

theorem r_complex_centered (g L C K u z : ℂ)
    (hf : g*(z^2+K)^2-u*(z^2+K)+L*u^2+C=0) :
    (2*g*(z^2+K)-u)^2=(1-4*g*L)*u^2-4*g*C := by
  linear_combination 4*g*hf

theorem r_collision_nonzero_discriminant (g L C u : ℂ)
    (hg : g ≠ 0) (hC : C ≠ 0)
    (h : (1-4*g*L)*u^2=4*g*C) :
    u ≠ 0 ∧ 1-4*g*L ≠ 0 := by
  have hn : 4*g*C ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hg) hC
  constructor
  · intro hu
    apply hn
    rw [hu] at h
    simpa using h.symm
  · intro hd
    apply hn
    rw [hd] at h
    simpa using h.symm

theorem r_collision_numerator (g L C u : ℂ)
    (hg : g ≠ 0) (hC : C ≠ 0)
    (h : (1-4*g*L)*u^2=4*g*C) :
    (1-4*g*L)*u^2-2*g*C=2*g*C ∧ 2*g*C ≠ 0 := by
  constructor
  · linear_combination h
  · exact mul_ne_zero (mul_ne_zero (by norm_num) hg) hC

theorem r_collision_local_factor (g L C u u0 W : ℂ)
    (h : W^2=(1-4*g*L)*u^2-4*g*C)
    (h0 : (1-4*g*L)*u0^2=4*g*C) :
    W^2=(1-4*g*L)*(u-u0)*(u+u0) := by
  linear_combination h+h0

theorem r_collision_factor_unit (g L C u0 : ℂ)
    (hg : g ≠ 0) (hC : C ≠ 0)
    (h : (1-4*g*L)*u0^2=4*g*C) :
    (1-4*g*L)*(u0+u0) ≠ 0 := by
  obtain ⟨hu,hd⟩ := r_collision_nonzero_discriminant g L C u0 hg hC h
  apply mul_ne_zero hd
  intro he
  apply hu
  linear_combination he/2

theorem r_complex_tensor_centered (g L C K u z du dz V : ℂ)
    (hf : g*(z^2+K)^2-u*(z^2+K)+L*u^2+C=0) (hn : z ≠ 0)
    (hd : du=2*u*z) (hz : dz=V-z^2-K)
    (ht : (2*L*u-z^2-K)*du+(2*g*(z^2+K)-u)*(2*z*dz)=0) :
    (2*g*(z^2+K)-u)*(g*V-u)=(1-4*g*L)*u^2-2*g*C := by
  rw [hd,hz] at ht
  have h : (2*z)*((2*g*(z^2+K)-u)*V-2*g*(z^2+K)^2+2*L*u^2)=0 := by
    linear_combination ht
  have hv := (mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) hn)
  linear_combination g*hv+2*g*hf

/-- The potential has a nonremovable pole in the curve coordinate W. -/
theorem r_tensor_cannot_be_finite_at_collision (g L C u V : ℂ)
    (hg : g ≠ 0) (hC : C ≠ 0)
    (h : (1-4*g*L)*u^2=4*g*C)
    (hv : (0:ℂ)*(g*V-u)=(1-4*g*L)*u^2-2*g*C) : False := by
  obtain ⟨he,hn⟩ := r_collision_numerator g L C u hg hC h
  rw [he,zero_mul] at hv
  exact hn hv.symm

/-- At a stationary collision, W and z^2 differ by u-u0. -/
theorem r_stationary_collision_factor (g K u u0 z W : ℂ)
    (h0 : u0=2*g*K) (hW : W=2*g*(z^2+K)-u) :
    W+(u-u0)=2*g*z^2 := by
  linear_combination hW-h0

/-- Orders are in a local coordinate on the normalized curve. The analytic
valuation laws (and the existence of that coordinate) are external inputs.
The time order follows from du/deta=2uz and u0 != 0. -/
theorem r_ordinary_collision_orders (m n k p : ℤ)
    (hm : m=1) (hn : n=2*m) (hk : k=n) (hp : p=m) :
    k=2 ∧ p=1 ∧ ¬ ∃ j : ℤ, k*j=p := by
  have hkk : k=2 := by omega
  have hpp : p=1 := by omega
  refine ⟨hkk,hpp,?_⟩
  rintro ⟨j,hj⟩
  rw [hkk,hpp] at hj
  omega

/-- z is a local coordinate at the stationary collision; W has order two.
The minimum-order law gives ord(W + (u-u0)) = ord(W) since ord(u-u0)=2 ord(W). -/
theorem r_stationary_collision_orders (m n k p : ℤ)
    (hn : n=2*m) (hz : m=2)
    (hk : k=n-1) (hp : p=m) :
    k=3 ∧ p=2 ∧ ¬ ∃ j : ℤ, k*j=p := by
  have hkk : k=3 := by omega
  have hpp : p=2 := by omega
  refine ⟨hkk,hpp,?_⟩
  rintro ⟨j,hj⟩
  rw [hkk,hpp] at hj
  omega

/-- Uniform pole-order test for a meromorphic time germ pulled back by a
ramified time map. No such germ can have either collision pole order. -/
theorem r_collision_order_excludes_laurent (k p : ℤ)
    (h : (k=2 ∧ p=1) ∨ (k=3 ∧ p=2)) :
    ¬ ∃ j : ℤ, k*j=p := by
  rintro ⟨j,hj⟩
  rcases h with ⟨hk,hp⟩ | ⟨hk,hp⟩
  · rw [hk,hp] at hj
    omega
  · rw [hk,hp] at hj
    omega

/-! Package S: robustness, exceptional sectors, and stationary KdV
leading-order certificate. No global analytic-continuation theorem is claimed. -/

theorem s_collision_opposite_nonstationary (g K u : ℂ) (hu : u ≠ 0) :
    u ≠ 2*g*K ∨ -u ≠ 2*g*K := by
  by_cases h : u=2*g*K
  · right
    intro hneg
    apply hu
    linear_combination (h-hneg)/2
  · exact Or.inl h

theorem s_stationary_collision_parameter (g L C K u : ℂ)
    (hg : g ≠ 0) (hu : u=2*g*K)
    (h : (1-4*g*L)*u^2=4*g*C) :
    (1-4*g*L)*g*K^2=C := by
  rw [hu] at h
  have hh : (4*g)*((1-4*g*L)*g*K^2-C)=0 := by linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (mul_ne_zero (by norm_num) hg))

theorem s_no_real_discriminant_zero_parameter (g L C K u z : ℝ)
    (hg : 0 < g) (hC : 0 < C) (hd : 1-4*g*L ≤ 0)
    (hf : conic g L C u (z^2+K)=0) : False := by
  have h := d_conic_discriminant g L C u (z^2+K) hf
  have hp : 0 < g*C := mul_pos hg hC
  have hn := mul_nonpos_of_nonpos_of_nonneg hd (sq_nonneg u)
  linarith [sq_nonneg (2*g*(z^2+K)-u)]

/-- Zero anomaly: the conic reduces to the original affine first integral. -/
theorem s_zero_anomaly_classical (L C K u z : ℝ)
    (hu : u ≠ 0) (hf : conic 0 L C u (z^2+K)=0) :
    z^2+K=L*u+C/u := by
  unfold conic at hf
  have he : (z^2+K)*u=L*u^2+C := by linear_combination -hf
  calc
    z^2+K = ((z^2+K)*u)/u := by field_simp [hu]
    _ = (L*u^2+C)/u := by rw [he]
    _ = L*u+C/u := by field_simp [hu]

/-- Zero radiation is a genuine exceptional sector; constant X solves the
constraint for all positive scale factors when it is a vacuum root. -/
theorem s_zero_radiation_constant_X (g L x a : ℝ)
    (h : g*x^2-x+L=0) : g*x^2-x+L+0/a^4=0 := by
  simpa using h

theorem s_zero_radiation_conic_factor (g L u v x : ℝ)
    (h : g*x^2-x+L=0) : conic g L 0 u v=(v-x*u)*(g*v+(g*x-1)*u) := by
  unfold conic
  linear_combination u^2*h

/-- In the zero-radiation constant-X sector the geometric potential is affine. -/
theorem s_zero_radiation_affine_potential (u x y V : ℝ)
    (hy : y=x) (hV : V=u*(x+y)) : V=2*x*u := by
  rw [hy] at hV
  linear_combination hV

/-- A lower-order differential monomial with f factors of V and total
number d of time derivatives has curve pole order at most f*p+d*k.
At fixed KdV weight, the leading linear derivative dominates all nonlinear
terms when 0 < p < 2*k. -/
theorem s_kdv_nonlinear_order_gap (k p f d N : ℤ)
    (hk : 0 < k) (hgap : p < 2*k)
    (hf : 2 ≤ f) (hw : 2*f+d ≤ 2+N) :
    f*p+d*k < p+N*k := by
  have h1 := mul_pos (show 0 < f-1 by omega) (show 0 < 2*k-p by omega)
  have h2 := mul_nonneg (show 0 ≤ 2+N-2*f-d by omega) hk.le
  nlinarith only [h1,h2]

/-- Lower linear derivatives are also strictly subordinate. -/
theorem s_kdv_lower_linear_order_gap (k p d N : ℤ)
    (hk : 0 < k) (hd : d < N) : p+d*k < p+N*k := by
  have h := mul_pos (sub_pos.mpr hd) hk
  nlinarith only [h]

/-- Leading differentiation coefficient cannot vanish at a positive pole.
Used when differentiating in time through a ramification of order k. -/
theorem s_collision_derivative_leading_nonzero (p k n : ℤ)
    (hp : 0 < p) (hk : 0 < k) (hn : 0 ≤ n) : p+n*k ≠ 0 := by
  have h := mul_nonneg hn hk.le
  omega

/-- Explicit ordinary collision with positive couplings and a real velocity.
It is a boundary point, not a regular physical solution at that point. -/
theorem s_ordinary_collision_witness :
    ∃ g L C K u z : ℝ, 0 < g ∧ 0 < C ∧ 0 < u ∧ z ≠ 0 ∧
      conic g L C u (z^2+K)=0 ∧ 2*g*(z^2+K)-u=0 := by
  refine ⟨1,0,1,0,2,1,?_⟩
  norm_num [conic]

/-- Exceptional stationary collision with positive couplings. -/
theorem s_stationary_collision_witness :
    ∃ g L C K u : ℝ, 0 < g ∧ 0 < C ∧ 0 < u ∧
      conic g L C u K=0 ∧ 2*g*K-u=0 := by
  refine ⟨1,0,1,1,2,?_⟩
  norm_num [conic]


/-- Differentiated discriminant and time differential, in any curve parameter. -/
theorem r_time_differential_jet (d u z W du dW dt : ℂ)
    (h : 2*W*dW=2*d*u*du) (ht : du=2*u*z*dt) :
    W*dW=2*d*u^2*z*dt := by
  rw [ht] at h
  linear_combination h/2

/-- In the stationary chart z, differentiated W=2g(z²+K)-u
and the discriminant eliminate du. -/
theorem r_stationary_time_differential_jet (g d u z W du dW dt : ℂ)
    (h : 2*W*dW=2*d*u*du) (hw : dW=4*g*z-du)
    (ht : du=2*u*z*dt) (hz : z ≠ 0) :
    (W+d*u)*u*dt=2*g*W := by
  rw [hw,ht] at h
  have he : (4*z)*((W+d*u)*u*dt-2*g*W)=0 := by
    linear_combination -h
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) hz))

/-- A point in the smooth-quartic parameter sector, on a real regular
classical branch. The witness is for the reduced equations, not a QFT state. -/
theorem s_generic_regular_witness :
    ∃ g L C K u z : ℝ, 0 < g ∧ 0 < C ∧ 0 < u ∧ z ≠ 0 ∧
      L ≠ 0 ∧ 1-4*g*L ≠ 0 ∧ g*K^2+C ≠ 0 ∧
      4*L*(g*K^2+C)-K^2 ≠ 0 ∧
      conic g L C u (z^2+K)=0 ∧ 2*g*(z^2+K)<u := by
  refine ⟨1,1/8,1,0,4,1,?_⟩
  norm_num [conic]

/-! Package T: analytic and meromorphic orders of actual complex germs.
The charts are local hypotheses; global construction/continuation on the
normalization and the identification with a physical test operator remain
separate obligations. No arbitrary integer valuation is assumed here. -/

theorem t_analytic_factor_order (f h : ℂ → ℂ) (n : ℕ)
    (hf : AnalyticAt ℂ f 0) (hh : AnalyticAt ℂ h 0) (hn : h 0 ≠ 0)
    (he : ∀ᶠ s in 𝓝 (0:ℂ), f s=s^n*h s) :
    analyticOrderAt f 0 = (n:ENat) := by
  apply (hf.analyticOrderAt_eq_natCast).2
  exact ⟨h,hh,hn,by simpa [smul_eq_mul] using he⟩

theorem t_analytic_to_meromorphic_order (f : ℂ → ℂ) (n : ℕ)
    (hf : AnalyticAt ℂ f 0) (ho : analyticOrderAt f 0 = (n:ENat)) :
    meromorphicOrderAt f 0 = ((n:ℤ):WithTop ℤ) := by
  rw [hf.meromorphicOrderAt_eq,ho,ENat.map_coe]

theorem t_analytic_unit_order (f : ℂ → ℂ)
    (hf : AnalyticAt ℂ f 0) (hn : f 0 ≠ 0) :
    meromorphicOrderAt f 0 = 0 := by
  apply (meromorphicOrderAt_eq_int_iff (n := 0) hf.meromorphicAt).2
  exact ⟨f,hf,hn,by simp⟩

/-- Actual analytic time coordinate: a zero of order n in its derivative
produces a zero of order n+1 in the centered time map. -/
theorem t_time_order_from_derivative (tau : ℂ → ℂ) (n : ℕ)
    (ht : AnalyticAt ℂ tau 0)
    (hd : analyticOrderAt (deriv tau) 0 = (n:ENat)) :
    analyticOrderAt (fun s => tau s-tau 0) 0 = ((n+1:ℕ):ENat) := by
  calc
    _ = analyticOrderAt (deriv tau) 0 + 1 := ht.analyticOrderAt_deriv_add_one.symm
    _ = _ := by simp [hd]

/-- A weighted time derivative, with an analytic nonvanishing denominator,
determines the time ramification directly from the collision coordinate. -/
theorem t_time_order_from_weighted_derivative (W D tau : ℂ → ℂ) (c : ℂ) (n : ℕ)
    (hW : AnalyticAt ℂ W 0) (hD : AnalyticAt ℂ D 0) (ht : AnalyticAt ℂ tau 0)
    (hD0 : D 0 ≠ 0) (hc : c ≠ 0)
    (ho : analyticOrderAt W 0 = (n:ENat))
    (he : ∀ᶠ s in 𝓝 (0:ℂ), D s*deriv tau s=c*W s) :
    analyticOrderAt (fun s => tau s-tau 0) 0 = ((n+1:ℕ):ENat) := by
  obtain ⟨q,hq,hq0,hfac⟩ := (hW.analyticOrderAt_eq_natCast).1 ho
  let A : ℂ → ℂ := fun s => c*q s/D s
  have hA : AnalyticAt ℂ A 0 := (analyticAt_const.mul hq).div hD hD0
  have hA0 : A 0 ≠ 0 := div_ne_zero (mul_ne_zero hc hq0) hD0
  apply t_time_order_from_derivative tau n ht
  apply t_analytic_factor_order (deriv tau) A n ht.deriv hA hA0
  filter_upwards [he,hfac,hD.continuousAt.eventually_ne hD0] with s hs hf hn
  have hf' : W s=s^n*q s := by simpa [smul_eq_mul] using hf
  rw [hf'] at hs
  change deriv tau s=s^n*(c*q s/D s)
  rw [← mul_div_assoc]
  apply (eq_div_iff hn).2
  linear_combination hs

/-- The ordinary chart W=s has analytic order one. -/
theorem t_ordinary_coordinate_order :
    analyticOrderAt (fun s : ℂ => s) 0 = (1:ENat) := by
  apply t_analytic_factor_order (fun s : ℂ => s) (fun _ : ℂ => 1) 1
    analyticAt_id analyticAt_const one_ne_zero
  filter_upwards with s
  simp

/-- At a stationary collision z=s the conic identities give a genuine
analytic factor of order two, not just an assigned integer order. -/
theorem t_stationary_coordinate_order (g d u0 : ℂ) (u W : ℂ → ℂ)
    (hg : g ≠ 0) (hd : d ≠ 0) (hu0 : u0 ≠ 0)
    (hu : AnalyticAt ℂ u 0) (hW : AnalyticAt ℂ W 0)
    (huv : u 0=u0) (hW0 : W 0=0)
    (he : ∀ᶠ s in 𝓝 (0:ℂ), W s^2=d*(u s-u0)*(u s+u0))
    (hs : ∀ᶠ s in 𝓝 (0:ℂ), W s+(u s-u0)=2*g*s^2) :
    analyticOrderAt W 0 = (2:ENat) := by
  let D : ℂ → ℂ := fun s => W s+d*(u s+u0)
  let N : ℂ → ℂ := fun s => 2*g*d*(u s+u0)
  have hD : AnalyticAt ℂ D 0 := hW.add (analyticAt_const.mul (hu.add analyticAt_const))
  have hN : AnalyticAt ℂ N 0 := analyticAt_const.mul (hu.add analyticAt_const)
  have hsum : u0+u0 ≠ 0 := by
    intro h
    apply hu0
    linear_combination h/2
  have hD0 : D 0 ≠ 0 := by
    change W 0+d*(u 0+u0) ≠ 0
    rw [hW0,huv,zero_add]
    exact mul_ne_zero hd hsum
  have hN0 : N 0 ≠ 0 := by
    change 2*g*d*(u 0+u0) ≠ 0
    rw [huv]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hg) hd) hsum
  let A : ℂ → ℂ := fun s => N s/D s
  have hA : AnalyticAt ℂ A 0 := hN.div hD hD0
  have hA0 : A 0 ≠ 0 := div_ne_zero hN0 hD0
  apply t_analytic_factor_order W A 2 hW hA hA0
  filter_upwards [he,hs,hD.continuousAt.eventually_ne hD0] with s hf hj hn
  change W s=s^2*(N s/D s)
  rw [← mul_div_assoc]
  apply (eq_div_iff hn).2
  dsimp [D,N]
  linear_combination hf+d*(u s+u0)*hj

noncomputable def tCurvePotential (g d C : ℂ) (u W : ℂ → ℂ) : ℂ → ℂ :=
  fun s => (u s*W s+d*u s^2-2*g*C)/(g*W s)

/-- The curve potential is genuinely meromorphic in the curve chart and
has order minus the order of W; the numerator is an analytic unit. -/
theorem t_curve_potential_order (g d C : ℂ) (u W : ℂ → ℂ) (n : ℕ)
    (hg : g ≠ 0) (hC : C ≠ 0)
    (hu : AnalyticAt ℂ u 0) (hW : AnalyticAt ℂ W 0)
    (hW0 : W 0=0) (hc : d*u 0^2=4*g*C)
    (ho : analyticOrderAt W 0 = (n:ENat)) :
    MeromorphicAt (tCurvePotential g d C u W) 0 ∧
      meromorphicOrderAt (tCurvePotential g d C u W) 0 = ((-(n:ℤ)):WithTop ℤ) := by
  let A : ℂ → ℂ := fun s => u s*W s+d*u s^2-2*g*C
  let D : ℂ → ℂ := fun s => g*W s
  have hA : AnalyticAt ℂ A 0 :=
    ((hu.mul hW).add (analyticAt_const.mul (hu.pow 2))).sub analyticAt_const
  have hG : AnalyticAt ℂ (fun _ : ℂ => g) 0 := analyticAt_const
  have hD : AnalyticAt ℂ D 0 := hG.mul hW
  have hAeq : A 0=2*g*C := by
    change u 0*W 0+d*u 0^2-2*g*C=2*g*C
    rw [hW0]
    linear_combination hc
  have hA0 : A 0 ≠ 0 := by
    rw [hAeq]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hg) hC
  have hAo := t_analytic_unit_order A hA hA0
  have hGo := t_analytic_unit_order (fun _ : ℂ => g) hG hg
  have hWo := t_analytic_to_meromorphic_order W n hW ho
  have hDo : meromorphicOrderAt D 0 = ((n:ℤ):WithTop ℤ) := by
    change meromorphicOrderAt (fun s => g*W s) 0 = _
    rw [fun_meromorphicOrderAt_mul hG.meromorphicAt hW.meromorphicAt,hGo,hWo,zero_add]
  constructor
  · exact hA.meromorphicAt.fun_div hD.meromorphicAt
  · change meromorphicOrderAt (fun s => A s/D s) 0 = _
    have he : (0:WithTop ℤ)-((n:ℤ):WithTop ℤ)=((-(n:ℤ)):WithTop ℤ) := by
      change ((0-(n:ℤ):ℤ):WithTop ℤ)=((-(n:ℤ)):WithTop ℤ)
      simp
    rw [fun_meromorphicOrderAt_div hA.meromorphicAt hD.meromorphicAt,hAo,hDo,he]

/-- The actual order-composition theorem for meromorphic functions gives
an obstruction to descent through a ramified analytic time map. -/
theorem t_ramified_meromorphic_obstruction (V tau : ℂ → ℂ) (k : ℕ) (p : ℤ)
    (hk : k ≠ 0) (hdiv : ¬ ∃ j : ℤ, j*(k:ℤ) = -p)
    (ht : AnalyticAt ℂ tau 0)
    (hto : analyticOrderAt (fun s => tau s-tau 0) 0 = (k:ENat))
    (hVo : meromorphicOrderAt V 0 = ((-p):WithTop ℤ)) :
    ¬ ∃ F : ℂ → ℂ, MeromorphicAt F (tau 0) ∧ (F ∘ tau) =ᶠ[𝓝[≠] (0:ℂ)] V := by
  rintro ⟨F,hF,he⟩
  have hnc : ¬ Filter.EventuallyConst tau (𝓝 (0:ℂ)) := by
    intro hc
    have hh := eventuallyConst_iff_analyticOrderAt_sub_eq_top.mp hc
    rw [hto] at hh
    exact ENat.coe_ne_top k hh
  have hh := hF.meromorphicOrderAt_comp ht hnc
  rw [meromorphicOrderAt_congr he,hVo,hto] at hh
  have hmap : ENat.map (Nat.cast : ℕ → ℤ) (k:ENat)=((k:ℤ):WithTop ℤ) := rfl
  rw [hmap] at hh
  have hk' : (k:ℤ) ≠ 0 := by exact_mod_cast hk
  have hk'' : ((k:ℤ):WithTop ℤ) ≠ 0 := by
    intro h
    exact hk' (WithTop.coe_injective h)
  have hfinite : meromorphicOrderAt F (tau 0) ≠ ⊤ := by
    intro htop
    rw [htop,WithTop.top_mul hk''] at hh
    exact WithTop.coe_ne_top hh
  obtain ⟨j,hj⟩ := WithTop.ne_top_iff_exists.mp hfinite
  rw [← hj,← WithTop.coe_mul] at hh
  exact hdiv ⟨j,(WithTop.coe_injective hh).symm⟩

/-- Ordinary collision: explicit analytic chart W=s and the weighted time
identity imply failure of meromorphic descent. -/
theorem t_ordinary_collision_no_meromorphic (g d C : ℂ) (u z tau : ℂ → ℂ)
    (hg : g ≠ 0) (hC : C ≠ 0) (hd : d ≠ 0) (hu0 : u 0 ≠ 0) (hz0 : z 0 ≠ 0)
    (hu : AnalyticAt ℂ u 0) (hz : AnalyticAt ℂ z 0) (ht : AnalyticAt ℂ tau 0)
    (hc : d*u 0^2=4*g*C)
    (he : ∀ᶠ s in 𝓝 (0:ℂ), 2*d*u s^2*z s*deriv tau s=s) :
    ¬ ∃ F : ℂ → ℂ, MeromorphicAt F (tau 0) ∧
      (F ∘ tau) =ᶠ[𝓝[≠] (0:ℂ)] tCurvePotential g d C u (fun s => s) := by
  let D : ℂ → ℂ := fun s => 2*d*u s^2*z s
  have hD : AnalyticAt ℂ D 0 := (analyticAt_const.mul (hu.pow 2)).mul hz
  have hD0 : D 0 ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hd)
    (pow_ne_zero 2 hu0)) hz0
  have hW : AnalyticAt ℂ (fun s : ℂ => s) 0 := analyticAt_id
  have hto := t_time_order_from_weighted_derivative (fun s : ℂ => s) D tau 1 1
    hW hD ht hD0 one_ne_zero t_ordinary_coordinate_order (by simpa [D] using he)
  have hp := (t_curve_potential_order g d C u (fun s => s) 1 hg hC hu hW rfl hc
    t_ordinary_coordinate_order).2
  apply t_ramified_meromorphic_obstruction _ tau 2 1 (by norm_num) ?_ ht hto hp
  rintro ⟨j,hj⟩
  omega

/-- Stationary collision: z=s, W has order two and the time map order three.
The exceptional stationary point is not an escape from the analytic no-go. -/
theorem t_stationary_collision_no_meromorphic (g d C u0 : ℂ) (u W tau : ℂ → ℂ)
    (hg : g ≠ 0) (hC : C ≠ 0) (hd : d ≠ 0) (hu0 : u0 ≠ 0)
    (hu : AnalyticAt ℂ u 0) (hW : AnalyticAt ℂ W 0) (ht : AnalyticAt ℂ tau 0)
    (huv : u 0=u0) (hW0 : W 0=0) (hc : d*u 0^2=4*g*C)
    (he : ∀ᶠ s in 𝓝 (0:ℂ), W s^2=d*(u s-u0)*(u s+u0))
    (hs : ∀ᶠ s in 𝓝 (0:ℂ), W s+(u s-u0)=2*g*s^2)
    (hj : ∀ᶠ s in 𝓝 (0:ℂ), (W s+d*u s)*u s*deriv tau s=2*g*W s) :
    ¬ ∃ F : ℂ → ℂ, MeromorphicAt F (tau 0) ∧
      (F ∘ tau) =ᶠ[𝓝[≠] (0:ℂ)] tCurvePotential g d C u W := by
  have hWo := t_stationary_coordinate_order g d u0 u W hg hd hu0 hu hW huv hW0 he hs
  let D : ℂ → ℂ := fun s => (W s+d*u s)*u s
  have hD : AnalyticAt ℂ D 0 := (hW.add (analyticAt_const.mul hu)).mul hu
  have hD0 : D 0 ≠ 0 := by
    change (W 0+d*u 0)*u 0 ≠ 0
    rw [hW0,huv,zero_add]
    exact mul_ne_zero (mul_ne_zero hd hu0) hu0
  have hto := t_time_order_from_weighted_derivative W D tau (2*g) 2 hW hD ht hD0
    (mul_ne_zero (by norm_num) hg) hWo hj
  have hp := (t_curve_potential_order g d C u W 2 hg hC hu hW hW0 hc hWo).2
  apply t_ramified_meromorphic_obstruction _ tau 3 2 (by norm_num) ?_ ht hto hp
  rintro ⟨j,hj⟩
  omega

/-! Package U: existence of ordinary complex collisions, exact orders of
iterated time derivatives, and noncancellation of differential monomials.
Global irreducibility, analytic continuation on a normalization and the
finite-gap/KdV correspondence are not being formalized by these lemmas. -/

theorem u_ordinary_complex_collision_exists (g L C K : ℂ)
    (hg : g ≠ 0) (hC : C ≠ 0) (hd : 1-4*g*L ≠ 0) :
    ∃ u z : ℂ, u ≠ 0 ∧ z ≠ 0 ∧
      g*(z^2+K)^2-u*(z^2+K)+L*u^2+C=0 ∧ 2*g*(z^2+K)-u=0 := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (4*g*C/(1-4*g*L)) (n := 2) (by norm_num)
  have hrc : (1-4*g*L)*r^2=4*g*C := by
    rw [hr,← mul_div_assoc,mul_div_cancel_left₀ _ hd]
  have hr0 := (r_collision_nonzero_discriminant g L C r hg hC hrc).1
  have hx : ∃ u : ℂ, (1-4*g*L)*u^2=4*g*C ∧ u ≠ 0 ∧ u ≠ 2*g*K := by
    rcases s_collision_opposite_nonstationary g K r hr0 with h | h
    · exact ⟨r,hrc,hr0,h⟩
    · refine ⟨-r,?_,neg_ne_zero.mpr hr0,h⟩
      simpa using hrc
  obtain ⟨u,hu,hu0,huK⟩ := hx
  have hg2 : 2*g ≠ 0 := mul_ne_zero (by norm_num) hg
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (u/(2*g)-K) (n := 2) (by norm_num)
  have hW : 2*g*(z^2+K)-u=0 := by
    rw [hz,sub_add_cancel,← mul_div_assoc,mul_div_cancel_left₀ u hg2,sub_self]
  have hz0 : z ≠ 0 := by
    intro h
    apply huK
    rw [h] at hW
    linear_combination -hW
  refine ⟨u,z,hu0,hz0,?_,hW⟩
  have h : 4*g*(g*(z^2+K)^2-u*(z^2+K)+L*u^2+C)=0 := by
    linear_combination (2*g*(z^2+K)-u)*hW-hu
  exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) hg)

/-- Iteration of the actual time derivative in a local curve chart. -/
noncomputable def uTimeD (D V : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => V
  | n+1 => fun s => deriv (uTimeD D V n) s / D s

/-- All iterated time derivatives have the predicted exact pole orders.
Here D is the derivative of the time map in the chosen curve coordinate. -/
theorem u_iterated_time_derivative_order (D V : ℂ → ℂ) (k p : ℤ)
    (hk : 0 < k) (hp : 0 < p)
    (hD : MeromorphicAt D 0) (hV : MeromorphicAt V 0)
    (hDo : meromorphicOrderAt D 0 = ((k-1:ℤ):WithTop ℤ))
    (hVo : meromorphicOrderAt V 0 = ((-p:ℤ):WithTop ℤ)) (n : ℕ) :
    MeromorphicAt (uTimeD D V n) 0 ∧
      meromorphicOrderAt (uTimeD D V n) 0 = ((-p-(n:ℤ)*k:ℤ):WithTop ℤ) := by
  induction n with
  | zero => simpa [uTimeD] using And.intro hV hVo
  | succ n ih =>
    have hneg : -p-(n:ℤ)*k < 0 := by
      have h := mul_nonneg (show 0 ≤ (n:ℤ) by positivity) hk.le
      linarith
    have hn : ((-p-(n:ℤ)*k:ℤ):ℂ) ≠ 0 := by
      exact_mod_cast (ne_of_lt hneg)
    have hder := meromorphicOrderAt_deriv_eq_sub_one
      (f := uTimeD D V n) (x := (0:ℂ)) (n := -p-(n:ℤ)*k) hn ih.2
    have hmd := ih.1.deriv
    constructor
    · exact hmd.fun_div hD
    · change meromorphicOrderAt (fun s => deriv (uTimeD D V n) s/D s) 0 = _
      rw [fun_meromorphicOrderAt_div hmd hD,hder,hDo]
      change (((-p-(n:ℤ)*k-1)-(k-1):ℤ):WithTop ℤ)=_
      apply congrArg (fun j : ℤ => (j:WithTop ℤ))
      push_cast
      ring

/-- A differential monomial indexed by a list of derivative orders. -/
noncomputable def uMonomial (D V : ℂ → ℂ) : List ℕ → ℂ → ℂ
  | [] => fun _ => 1
  | j::js => fun s => uTimeD D V j s*uMonomial D V js s

/-- The pole order of every actual differential monomial is the sum of
its constituent pole orders, including the empty constant monomial. -/
theorem u_differential_monomial_order (D V : ℂ → ℂ) (k p : ℤ)
    (hk : 0 < k) (hp : 0 < p)
    (hD : MeromorphicAt D 0) (hV : MeromorphicAt V 0)
    (hDo : meromorphicOrderAt D 0 = ((k-1:ℤ):WithTop ℤ))
    (hVo : meromorphicOrderAt V 0 = ((-p:ℤ):WithTop ℤ)) (js : List ℕ) :
    MeromorphicAt (uMonomial D V js) 0 ∧
      meromorphicOrderAt (uMonomial D V js) 0 =
        ((-(js.length:ℤ)*p-(js.sum:ℤ)*k:ℤ):WithTop ℤ) := by
  induction js with
  | nil =>
    have h : AnalyticAt ℂ (fun _ : ℂ => (1:ℂ)) 0 := analyticAt_const
    have ho := t_analytic_unit_order (fun _ : ℂ => (1:ℂ)) h one_ne_zero
    constructor
    · exact h.meromorphicAt
    · simpa [uMonomial] using ho
  | cons j js ih =>
    obtain ⟨hm,ho⟩ := u_iterated_time_derivative_order D V k p hk hp hD hV hDo hVo j
    constructor
    · exact hm.fun_mul ih.1
    · change meromorphicOrderAt (fun s => uTimeD D V j s*uMonomial D V js s) 0 = _
      rw [fun_meromorphicOrderAt_mul hm ih.1,ho,ih.2]
      change (((-p-(j:ℤ)*k)+(-(js.length:ℤ)*p-(js.sum:ℤ)*k):ℤ):WithTop ℤ)=_
      apply congrArg (fun j : ℤ => (j:WithTop ℤ))
      simp only [List.length_cons,List.sum_cons,Nat.cast_add,Nat.cast_one]
      ring

/-- A complete finite sum with strictly larger orders cannot cancel a
nonzero principal term. This statement concerns actual meromorphic germs. -/
theorem u_zero_germ_order : meromorphicOrderAt (0:ℂ → ℂ) 0 = ⊤ := by
  apply meromorphicOrderAt_eq_top_iff.2
  filter_upwards with s
  rfl

theorem u_finite_sum_order_above {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (b : ℤ) (hm : ∀ i ∈ s, MeromorphicAt (f i) 0)
    (ho : ∀ i ∈ s, (b:WithTop ℤ) < meromorphicOrderAt (f i) 0) :
    MeromorphicAt (s.sum f) 0 ∧ (b:WithTop ℤ) < meromorphicOrderAt (s.sum f) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,u_zero_germ_order]
    exact ⟨by exact (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0:ℂ)) 0).meromorphicAt,
      by simp⟩
  | @insert i s hi ih =>
    have hmi := hm i (Finset.mem_insert_self i s)
    have hoi := ho i (Finset.mem_insert_self i s)
    obtain ⟨hms,hos⟩ := ih (fun j hj => hm j (Finset.mem_insert_of_mem hj))
      (fun j hj => ho j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert hi]
    exact ⟨hmi.add hms,lt_of_lt_of_le (lt_min hoi hos) (meromorphicOrderAt_add hmi hms)⟩

theorem u_leading_order_no_cancellation {ι : Type*} (s : Finset ι)
    (f : ι → ℂ → ℂ) (lead : ℂ → ℂ) (b : ℤ)
    (hl : meromorphicOrderAt lead 0 = (b:WithTop ℤ))
    (hm : ∀ i ∈ s, MeromorphicAt (f i) 0)
    (ho : ∀ i ∈ s, (b:WithTop ℤ) < meromorphicOrderAt (f i) 0) :
    ¬ (lead+s.sum f) =ᶠ[𝓝[≠] (0:ℂ)] (0:ℂ → ℂ) := by
  intro hz
  obtain ⟨hms,hos⟩ := u_finite_sum_order_above s f b hm ho
  have hh : meromorphicOrderAt (lead+s.sum f) 0 = (b:WithTop ℤ) := by
    rw [meromorphicOrderAt_add_eq_left_of_lt hms (by rwa [hl]),hl]
  rw [meromorphicOrderAt_congr hz,u_zero_germ_order] at hh
  exact WithTop.coe_ne_top hh.symm

/-- The order bound for all lower terms of a normalized stationary KdV
polynomial of highest derivative order N. The list records its factors. -/
theorem u_weighted_monomial_gap (k p N f d : ℤ) (hk : 0 < k) (hp : 0 < p)
    (hN : 0 ≤ N) (hgap : p < 2*k)
    (hw : (f=0 ∧ d=0) ∨ (f=1 ∧ d<N) ∨ (2≤f ∧ 2*f+d≤2+N)) :
    f*p+d*k < p+N*k := by
  rcases hw with ⟨hf,hd⟩ | ⟨hf,hd⟩ | ⟨hf,hd⟩
  · rw [hf,hd,zero_mul,zero_mul,zero_add]
    exact add_pos_of_pos_of_nonneg hp (mul_nonneg hN hk.le)
  · rw [hf,one_mul]
    exact s_kdv_lower_linear_order_gap k p d N hk hd
  · exact s_kdv_nonlinear_order_gap k p f d N hk hgap hf hd

/-- An actual differential-polynomial equation with the stationary KdV
weight structure cannot vanish on the punctured curve germ. The leading
coefficient is normalized to one. Zero coefficients are allowed. -/
theorem u_stationary_weighted_equation_obstruction {ι : Type*}
    (D V : ℂ → ℂ) (k p : ℤ) (N : ℕ) (s : Finset ι)
    (js : ι → List ℕ) (c : ι → ℂ)
    (hk : 0 < k) (hp : 0 < p) (hgap : p < 2*k)
    (hD : MeromorphicAt D 0) (hV : MeromorphicAt V 0)
    (hDo : meromorphicOrderAt D 0 = ((k-1:ℤ):WithTop ℤ))
    (hVo : meromorphicOrderAt V 0 = ((-p:ℤ):WithTop ℤ))
    (hw : ∀ i ∈ s, ((js i).length=0 ∧ (js i).sum=0) ∨
      ((js i).length=1 ∧ (js i).sum<N) ∨
      (2≤(js i).length ∧ 2*(js i).length+(js i).sum≤2+N)) :
    ¬ (uTimeD D V N+s.sum (fun i => fun z => c i*uMonomial D V (js i) z))
       =ᶠ[𝓝[≠] (0:ℂ)] (0:ℂ → ℂ) := by
  let f : ι → ℂ → ℂ := fun i z => c i*uMonomial D V (js i) z
  have hlead := (u_iterated_time_derivative_order D V k p hk hp hD hV hDo hVo N).2
  apply u_leading_order_no_cancellation s f (uTimeD D V N) (-p-(N:ℤ)*k) hlead
  · intro i hi
    have hc : AnalyticAt ℂ (fun _ : ℂ => c i) 0 := analyticAt_const
    exact hc.meromorphicAt.fun_mul
      (u_differential_monomial_order D V k p hk hp hD hV hDo hVo (js i)).1
  · intro i hi
    by_cases hci : c i=0
    · have he : f i=0 := by
        funext z
        simp [f,hci]
      rw [he,u_zero_germ_order]
      change ((-p-(N:ℤ)*k:ℤ):WithTop ℤ) < ⊤
      exact WithTop.coe_lt_top _
    · have hc : AnalyticAt ℂ (fun _ : ℂ => c i) 0 := analyticAt_const
      have hco := t_analytic_unit_order (fun _ : ℂ => c i) hc hci
      obtain ⟨hmi,hoi⟩ := u_differential_monomial_order D V k p hk hp hD hV hDo hVo (js i)
      change ((-p-(N:ℤ)*k:ℤ):WithTop ℤ) <
        meromorphicOrderAt (fun z => c i*uMonomial D V (js i) z) 0
      rw [fun_meromorphicOrderAt_mul hc.meromorphicAt hmi,hco,zero_add,hoi]
      apply WithTop.coe_lt_coe.mpr
      have hweight : (((js i).length:ℤ)=0 ∧ ((js i).sum:ℤ)=0) ∨
          (((js i).length:ℤ)=1 ∧ ((js i).sum:ℤ)<(N:ℤ)) ∨
          (2≤((js i).length:ℤ) ∧ 2*((js i).length:ℤ)+((js i).sum:ℤ)≤2+(N:ℤ)) := by
        rcases hw i hi with ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩
        · exact Or.inl ⟨by exact_mod_cast ha,by exact_mod_cast hb⟩
        · exact Or.inr (Or.inl ⟨by exact_mod_cast ha,by exact_mod_cast hb⟩)
        · exact Or.inr (Or.inr ⟨by exact_mod_cast ha,by exact_mod_cast hb⟩)
      have hgap' := u_weighted_monomial_gap k p (N:ℤ) ((js i).length:ℤ)
        ((js i).sum:ℤ) hk hp (by positivity) hgap hweight
      linarith only [hgap']

/-! Package V: global curve reduction and the ordinary collision bridge.
The connected normalization and holomorphic identity theorem argument is
recorded separately in VW-analysis.md. These are its algebraic and local
analytic certificates, not a formalization of Riemann surfaces. -/

theorem v_conic_parameter_product (b g C u W : ℂ)
    (h : W^2=b^2*u^2-4*g*C) : (W+b*u)*(b*u-W)=4*g*C := by
  linear_combination -h

theorem v_conic_parameter_nonzero (b g C u W : ℂ)
    (hg : g ≠ 0) (hC : C ≠ 0) (h : W^2=b^2*u^2-4*g*C) : W+b*u ≠ 0 := by
  intro hz
  have he := v_conic_parameter_product b g C u W h
  rw [hz,zero_mul] at he
  exact (mul_ne_zero (mul_ne_zero (by norm_num : (4:ℂ) ≠ 0) hg) hC) he.symm

theorem v_conic_parameter_inverse (b g C u W t : ℂ)
    (hb : b ≠ 0) (ht : t ≠ 0) (he : t=W+b*u)
    (h : W^2=b^2*u^2-4*g*C) :
    u=(t+4*g*C/t)/(2*b) ∧ W=(t-4*g*C/t)/2 := by
  have hp : t*(b*u-W)=4*g*C := by
    rw [he]
    exact v_conic_parameter_product b g C u W h
  have hq : 4*g*C/t=b*u-W := by
    apply (div_eq_iff ht).2
    linear_combination -hp
  rw [hq,he]
  constructor
  · apply (eq_div_iff (mul_ne_zero (by norm_num) hb)).2
    ring
  · apply (eq_div_iff (by norm_num : (2:ℂ) ≠ 0)).2
    ring

theorem v_conic_parameter_forward (b g C t : ℂ) (hb : b ≠ 0) (ht : t ≠ 0) :
    let u := (t+4*g*C/t)/(2*b)
    let W := (t-4*g*C/t)/2
    W^2=b^2*u^2-4*g*C ∧ W+b*u=t := by
  dsimp
  constructor
  · field_simp [hb,ht]; ring
  · field_simp [hb,ht]; ring

theorem v_double_cover_equation (b g C K u W t z : ℂ)
    (hb : b ≠ 0) (hg : g ≠ 0) (ht : t ≠ 0) (he : t=W+b*u)
    (h : W^2=b^2*u^2-4*g*C) (hz : W=2*g*(z^2+K)-u) :
    z^2=(b+1)*t/(4*g*b)+(1-b)*C/(b*t)-K := by
  obtain ⟨hu,hw⟩ := v_conic_parameter_inverse b g C u W t hb ht he h
  have h1 : 2*g*(z^2+K)=W+u := by linear_combination -hz
  rw [hu,hw] at h1
  have heq : 2*g*((b+1)*t/(4*g*b)+(1-b)*C/(b*t)-K+K)=
      (t-4*g*C/t)/2+(t+4*g*C/t)/(2*b) := by
    field_simp
    ring
  have hp : 2*g*(z^2-((b+1)*t/(4*g*b)+(1-b)*C/(b*t)-K))=0 := by
    linear_combination h1-heq
  exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left (mul_ne_zero (by norm_num) hg))

theorem v_cover_pole_coefficient_nonzero (b g C : ℂ)
    (hb : b ≠ 0) (hg : g ≠ 0) (hC : C ≠ 0) :
    (b+1)/(4*g*b) ≠ 0 ∨ (1-b)*C/b ≠ 0 := by
  by_cases h : b+1=0
  · right
    apply div_ne_zero _ hb
    apply mul_ne_zero _ hC
    intro he
    have hf : (2:ℂ)=0 := by linear_combination h+he
    norm_num at hf
  · exact Or.inl (div_ne_zero h (mul_ne_zero (mul_ne_zero (by norm_num) hg) hb))

/-- A polynomial identity valid for infinitely many base parameters
extends to every parameter, including the collision fiber after clearing
 denominators. This is an algebraic identity certificate. -/
theorem v_polynomial_identity_transfer (P : Polynomial ℂ)
    (h : {t : ℂ | P.IsRoot t}.Infinite) (t : ℂ) : P.eval t=0 := by
  rw [Polynomial.eq_zero_of_infinite_isRoot P h,Polynomial.eval_zero]

/-- Differentiating the ordinary chart W=s and using du/deta=2uz
produces precisely the time identity needed by package T. -/
theorem v_ordinary_chart_time_identity (d u z s du dt : ℂ)
    (h : s=d*u*du) (ht : du=2*u*z*dt) : 2*d*u^2*z*dt=s := by
  rw [ht] at h
  linear_combination -h

theorem v_ordinary_chart_orders (g d C : ℂ) (u z tau : ℂ → ℂ)
    (hg : g ≠ 0) (hC : C ≠ 0) (hd : d ≠ 0) (hu0 : u 0 ≠ 0) (hz0 : z 0 ≠ 0)
    (hu : AnalyticAt ℂ u 0) (hz : AnalyticAt ℂ z 0) (ht : AnalyticAt ℂ tau 0)
    (hc : d*u 0^2=4*g*C)
    (he : ∀ᶠ s in 𝓝 (0:ℂ), 2*d*u s^2*z s*deriv tau s=s) :
    MeromorphicAt (deriv tau) 0 ∧ meromorphicOrderAt (deriv tau) 0=1 ∧
    MeromorphicAt (tCurvePotential g d C u (fun s => s)) 0 ∧
    meromorphicOrderAt (tCurvePotential g d C u (fun s => s)) 0=(-1:WithTop ℤ) := by
  let D : ℂ → ℂ := fun s => 2*d*u s^2*z s
  have hD : AnalyticAt ℂ D 0 := (analyticAt_const.mul (hu.pow 2)).mul hz
  have hD0 : D 0 ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hd)
    (pow_ne_zero 2 hu0)) hz0
  have hfac : ∀ᶠ s in 𝓝 (0:ℂ), deriv tau s=s^1*(1/D s) := by
    filter_upwards [he,hD.continuousAt.eventually_ne hD0] with s hs hn
    rw [pow_one,← mul_div_assoc,mul_one]
    apply (eq_div_iff hn).2
    change 2*d*u s^2*z s*deriv tau s=s at hs
    change deriv tau s*(2*d*u s^2*z s)=s
    linear_combination hs
  have hA : AnalyticAt ℂ (fun s => 1/D s) 0 := analyticAt_const.div hD hD0
  have hA0 : 1/D 0 ≠ 0 := div_ne_zero one_ne_zero hD0
  have ho := t_analytic_factor_order (deriv tau) (fun s => 1/D s) 1 ht.deriv hA hA0 hfac
  have hm := t_analytic_to_meromorphic_order (deriv tau) 1 ht.deriv ho
  have hv := t_curve_potential_order g d C u (fun s => s) 1 hg hC hu analyticAt_id rfl hc
    t_ordinary_coordinate_order
  exact ⟨ht.deriv.meromorphicAt,by simpa using hm,hv.1,by simpa using hv.2⟩

/-! Package W: conformal vacuum retarded response, flat spatial sections.
Physical input: Anderson, Molina-Paris, Mottola, PRD 80 (2009) 084005,
Eq. (3.5)-(3.7), and PRD 67 (2003) 024026. The following is the boundary
value of the log kernel at positive frequency, away from threshold, in
terms of x=omega^2-|k|^2. Overall real nonzero spin-2 normalization is
kept explicit. No claim to formalize the QFT derivation or the entire
coupled FLRW operator. -/

noncomputable def wAbsorptive (b x : ℝ) : ℝ :=
  if 0 < x then -b*Real.pi*x^2 else 0

noncomputable def wRetardedSymbol (b mu x : ℝ) : ℂ :=
  ((b*x^2*Real.log (|x|/mu^2) : ℝ):ℂ) + (wAbsorptive b x : ℂ)*Complex.I

theorem w_symbol_imaginary_part (b mu x : ℝ) :
    (wRetardedSymbol b mu x).im=wAbsorptive b x := by
  simp only [wRetardedSymbol, Complex.add_im, Complex.ofReal_im,
    Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re,
    mul_one, mul_zero, add_zero, zero_add]

theorem w_spacelike_no_absorption (b x : ℝ) (hx : x ≤ 0) : wAbsorptive b x=0 := by
  simp [wAbsorptive,not_lt.mpr hx]

theorem w_timelike_nonzero_absorption (b x : ℝ) (hb : b ≠ 0) (hx : 0 < x) :
    wAbsorptive b x ≠ 0 := by
  rw [wAbsorptive,if_pos hx]
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hb) Real.pi_ne_zero) (pow_ne_zero 2 (ne_of_gt hx))

theorem w_absorption_scale_independent (b mu nu x : ℝ) :
    (wRetardedSymbol b mu x).im=(wRetardedSymbol b nu x).im := by
  rw [w_symbol_imaginary_part,w_symbol_imaginary_part]

/-- No polynomial local symbol can reproduce the absorptive part even on
one spacelike interval and one timelike point. -/
theorem w_no_polynomial_absorptive_symbol (b : ℝ) (P : Polynomial ℝ)
    (hb : b ≠ 0) (h : ∀ x : ℝ, x ≠ 0 → P.eval x=wAbsorptive b x) : False := by
  have hI : (Set.Ioo (-1:ℝ) 0).Infinite :=
    Set.infinite_coe_iff.mp (Set.Ioo.infinite (by norm_num))
  have hr : {x : ℝ | P.IsRoot x}.Infinite := by
    apply hI.mono
    intro x hx
    change P.eval x=0
    rw [h x (ne_of_lt hx.2),w_spacelike_no_absorption b x hx.2.le]
  have hp := Polynomial.eq_zero_of_infinite_isRoot P hr
  have h1 := h 1 (by norm_num)
  rw [hp,Polynomial.eval_zero] at h1
  exact w_timelike_nonzero_absorption b 1 hb (by norm_num) h1.symm

/-- Even a rational finite-dimensional transfer symbol cannot reproduce
this absorptive part across the threshold. No assumption on degree. -/
theorem w_no_rational_absorptive_symbol (b : ℝ) (P Q : Polynomial ℝ)
    (hb : b ≠ 0) (hQ : Q ≠ 0)
    (h : ∀ x : ℝ, x ≠ 0 → P.eval x=wAbsorptive b x*Q.eval x) : False := by
  have hI : (Set.Ioo (-1:ℝ) 0).Infinite :=
    Set.infinite_coe_iff.mp (Set.Ioo.infinite (by norm_num))
  have hr : {x : ℝ | P.IsRoot x}.Infinite := by
    apply hI.mono
    intro x hx
    change P.eval x=0
    rw [h x (ne_of_lt hx.2),w_spacelike_no_absorption b x hx.2.le,zero_mul]
  have hp := Polynomial.eq_zero_of_infinite_isRoot P hr
  have hJ : (Set.Ioo (0:ℝ) 1).Infinite :=
    Set.infinite_coe_iff.mp (Set.Ioo.infinite (by norm_num))
  have hq : {x : ℝ | Q.IsRoot x}.Infinite := by
    apply hJ.mono
    intro x hx
    change Q.eval x=0
    have he := h x (ne_of_gt hx.1)
    rw [hp,Polynomial.eval_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (w_timelike_nonzero_absorption b x hb hx.1)
  exact hQ (Polynomial.eq_zero_of_infinite_isRoot Q hq)

theorem w_real_local_counterterm_preserves_absorption (b mu x r : ℝ) :
    (wRetardedSymbol b mu x+(r:ℂ)).im=wAbsorptive b x := by
  simp [w_symbol_imaginary_part]

theorem w_conformal_weight_preserves_absorption (b mu x a : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hx : 0 < x) :
    ((1/(a:ℂ)^2)*wRetardedSymbol b mu x).im ≠ 0 := by
  have hn : 1/a^2 ≠ 0 := div_ne_zero one_ne_zero (pow_ne_zero 2 ha)
  have he : (1/(a:ℂ)^2)=((1/a^2:ℝ):ℂ) := by norm_cast
  rw [he]
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
    w_symbol_imaginary_part]
  exact mul_ne_zero hn (w_timelike_nonzero_absorption b x hb hx)

/-- The fixed-spatial-momentum frequency symbol also has an irreducible
threshold: the statement is not limited to polynomials of the invariant x. -/
theorem w_no_rational_frequency_absorption (b k : ℝ) (P Q : Polynomial ℝ)
    (hb : b ≠ 0) (hk : 0 < k) (hQ : Q ≠ 0)
    (h : ∀ w : ℝ, 0 < w → w ≠ k →
      P.eval w=wAbsorptive b (w^2-k^2)*Q.eval w) : False := by
  have hI : (Set.Ioo (0:ℝ) k).Infinite :=
    Set.infinite_coe_iff.mp (Set.Ioo.infinite hk)
  have hr : {w : ℝ | P.IsRoot w}.Infinite := by
    apply hI.mono
    intro w hw
    change P.eval w=0
    have hs : w^2-k^2 ≤ 0 := by
      have hh := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hw.2.le)
        (add_nonneg hw.1.le hk.le)
      nlinarith only [hh]
    rw [h w hw.1 (ne_of_lt hw.2),w_spacelike_no_absorption b _ hs,zero_mul]
  have hp := Polynomial.eq_zero_of_infinite_isRoot P hr
  have hJ : (Set.Ioo k (k+1)).Infinite :=
    Set.infinite_coe_iff.mp (Set.Ioo.infinite (by linarith))
  have hq : {w : ℝ | Q.IsRoot w}.Infinite := by
    apply hJ.mono
    intro w hw
    change Q.eval w=0
    have hw0 : 0 < w := lt_trans hk hw.1
    have hs : 0 < w^2-k^2 := by
      have hh := mul_pos (sub_pos.mpr hw.1) (add_pos hw0 hk)
      nlinarith only [hh]
    have he := h w hw0 (ne_of_gt hw.1)
    rw [hp,Polynomial.eval_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (w_timelike_nonzero_absorption b _ hb hs)
  exact hQ (Polynomial.eq_zero_of_infinite_isRoot Q hq)

/-! Package X: nonlocal tensor response. The physical distribution and
its covariant coefficients are imported from the cited linear-response
formula, not derived from an axiomatization of QFT in Lean. -/

noncomputable def xBareKernel (k r : ℝ) : ℝ := -2*Real.cos (k*r)/r

/-- Algebraic combination of the second and fourth derivative jets of the
regular kernel on r>0. The derivative jet values are separately derived
in the research record. -/
noncomputable def xTensorTail (k r : ℝ) : ℝ :=
  16*((k^2*r^2-3)*Real.cos (k*r)-3*k*r*Real.sin (k*r))/r^5

theorem x_bare_kernel_derivative (k r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (xBareKernel k)
      (2*k*Real.sin (k*r)/r+2*Real.cos (k*r)/r^2) r := by
  have hlin : HasDerivAt (fun t : ℝ => k*t) k r := by
    have hh := (hasDerivAt_const r k).mul (hasDerivAt_id r)
    exact hh.congr_deriv (by simp)
  have hc := hlin.cos
  have hh := ((hasDerivAt_const r (-2:ℝ)).mul hc).div (hasDerivAt_id r) hr
  have hf : ((fun _ : ℝ => (-2:ℝ)) * (fun t => Real.cos (k*t))) / (id : ℝ → ℝ) = xBareKernel k := by
    funext t
    rfl
  rw [hf] at hh
  apply hh.congr_deriv
  simp only [Pi.mul_apply, zero_mul, zero_add, id_eq]
  field_simp [hr]
  all_goals ring

theorem x_tensor_tail_jet (k r c s : ℝ) (hr : r ≠ 0) :
    (-2*(k^4*c/r-4*k^3*s/r^2-12*k^2*c/r^3+24*k*s/r^4+24*c/r^5)) +
      2*k^2*(-2*(-k^2*c/r+2*k*s/r^2+2*c/r^3))+k^4*(-2*c/r) =
      16*((k^2*r^2-3)*c-3*k*r*s)/r^5 := by
  field_simp [hr]
  ring

theorem x_tensor_tail_scaled (k r : ℝ) (hr : r ≠ 0) :
    r^5*xTensorTail k r=16*((k^2*r^2-3)*Real.cos (k*r)-3*k*r*Real.sin (k*r)) := by
  unfold xTensorTail
  field_simp [hr]

theorem x_tensor_tail_zero_momentum (r : ℝ) : xTensorTail 0 r = -48/r^5 := by
  simp [xTensorTail]
  all_goals ring

theorem x_tensor_tail_negative_small (k r : ℝ) (hr : 0 < r)
    (hkr : 0 ≤ k*r) (hsmall : k^2*r^2 < 3)
    (hc : 0 < Real.cos (k*r)) (hs : 0 ≤ Real.sin (k*r)) :
    xTensorTail k r < 0 := by
  have h1 := mul_neg_of_neg_of_pos (sub_neg.mpr hsmall) hc
  have h2 := mul_nonneg (show 0 ≤ 3*k*r by linarith only [hkr]) hs
  unfold xTensorTail
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr (lt_of_lt_of_le h1 h2))) (pow_pos hr 5)

/-- The scale-normalized off-diagonal tail has a nonzero continuous
extension to the diagonal. This proves existence of nonzero tails for
arbitrarily small positive separations without any sign hypotheses. -/
theorem x_scaled_tail_limit (k : ℝ) :
    Filter.Tendsto (fun r : ℝ => 16*((k^2*r^2-3)*Real.cos (k*r)-3*k*r*Real.sin (k*r)))
      (𝓝 0) (𝓝 (-48)) := by
  have hc : Continuous (fun r : ℝ => 16*((k^2*r^2-3)*Real.cos (k*r)-3*k*r*Real.sin (k*r))) := by
    fun_prop
  have ht : ContinuousAt _ (0:ℝ) := hc.continuousAt
  norm_num [ContinuousAt] at ht
  exact ht

theorem x_weighted_tail_nonzero (b a r k : ℝ) (hb : b ≠ 0) (ha : a ≠ 0)
    (ht : xTensorTail k r ≠ 0) : b/a^2*xTensorTail k r ≠ 0 := by
  exact mul_ne_zero (div_ne_zero hb (pow_ne_zero 2 ha)) ht

/-- Local operators depend only on the germ at the observation point.
A nonzero response to a perturbation vanishing near that point rules out
any representation by such an operator, of any finite differential order. -/
theorem x_germ_locality_obstruction (L N : (ℝ → ℝ) → ℝ → ℝ) (t : ℝ)
    (hL : ∀ f g, f =ᶠ[𝓝 t] g → L f t=L g t)
    (f : ℝ → ℝ) (hf : f =ᶠ[𝓝 t] (fun _ => 0))
    (hN : N f t ≠ N (fun _ => 0) t) :
    ¬ ∀ g h, g =ᶠ[𝓝 t] h → L g t+N g t=L h t+N h t := by
  intro he
  apply hN
  have hh := he f (fun _ => 0) hf
  rw [hL f (fun _ => 0) hf] at hh
  linarith

/-! Package Y: scale covariance, the Ward identity for the mixed tensor
and common anomaly coefficients. -/

noncomputable def ySpin2Coefficient : ℝ := 1/(120*(4*Real.pi)^2)
noncomputable def yEulerCoefficient : ℝ := -1/(360*(4*Real.pi)^2)

theorem y_scalar_anomaly_ratio : ySpin2Coefficient = -3*yEulerCoefficient := by
  unfold ySpin2Coefficient yEulerCoefficient
  ring

theorem y_spin2_positive : 0 < ySpin2Coefficient := by
  unfold ySpin2Coefficient
  positivity

theorem y_background_coupling (κ : ℝ) (hκ : 0 < κ) :
    0 < -2*κ*yEulerCoefficient ∧ -2*κ*yEulerCoefficient=2*κ*ySpin2Coefficient/3 := by
  have he := y_scalar_anomaly_ratio
  have hp := y_spin2_positive
  constructor <;> nlinarith [mul_pos hκ hp, congrArg (fun x : ℝ => κ*x) he]

/-- The full complex frequency symbol, not only its imaginary part, is
scale invariant when the independent Weyl coefficient runs. -/
theorem y_renormalized_symbol_invariant (b α μ ν x : ℝ)
    (hμ : 0 < μ) (hν : 0 < ν) (hx : x ≠ 0) :
    (((α+b*Real.log (ν^2/μ^2))*x^2:ℝ):ℂ)+wRetardedSymbol b ν x =
      ((α*x^2:ℝ):ℂ)+wRetardedSymbol b μ x := by
  have hlog : Real.log (|x|/ν^2)+Real.log (ν^2/μ^2)=Real.log (|x|/μ^2) := by
    rw [Real.log_div (abs_ne_zero.mpr hx) (pow_ne_zero 2 (ne_of_gt hν)),
      Real.log_div (pow_ne_zero 2 (ne_of_gt hν)) (pow_ne_zero 2 (ne_of_gt hμ)),
      Real.log_div (abs_ne_zero.mpr hx) (pow_ne_zero 2 (ne_of_gt hμ))]
    ring
  unfold wRetardedSymbol
  apply Complex.ext
  · simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero]
    linear_combination b*x^2*hlog
  · simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
      Complex.I_im,Complex.I_re,mul_one,mul_zero,add_zero,zero_add]

/-- The linearized trace of a mixed tensor includes the inverse metric
variation if expressed in covariant components. This is an exact
finite-index contraction certificate, not a covariant derivative proof. -/
theorem y_trace_variation {ι : Type*} [Fintype ι]
    (g dg T dT : ι → ι → ℝ) :
    (∑ i, ∑ j, (dg i j*T i j+g i j*dT i j)) =
      (∑ i, ∑ j, dg i j*T i j)+(∑ i, ∑ j, g i j*dT i j) := by
  simp only [Finset.sum_add_distrib]

/-- Coordinate mixed-tensor divergence evaluated on first-order jets.
The derivative array represents partial derivatives of T, not a connection. -/
def yDivergenceJet {ι : Type*} [Fintype ι]
    (P : ι → ι → ι → ℝ) (G : ι → ι → ι → ℝ)
    (T : ι → ι → ℝ) (j : ι) : ℝ :=
  (∑ i, P i i j) + (∑ i, ∑ l, (G i i l*T l j-G l i j*T i l))

/-- First-order coefficient of the mixed-tensor Ward residual. The
quadratic remainder is retained exactly; this is a coordinate jet identity. -/
theorem y_ward_linearization {ι : Type*} [Fintype ι]
    (P dP G dG : ι → ι → ι → ℝ) (T dT : ι → ι → ℝ) (j : ι) (e : ℝ) :
    yDivergenceJet (fun i l m => P i l m+e*dP i l m)
      (fun i l m => G i l m+e*dG i l m) (fun i l => T i l+e*dT i l) j =
    yDivergenceJet P G T j + e*((∑ i, dP i i j) +
      (∑ i, ∑ l, (dG i i l*T l j+G i i l*dT l j-dG l i j*T i l-G l i j*dT i l))) +
    e^2*(∑ i, ∑ l, (dG i i l*dT l j-dG l i j*dT i l)) := by
  have h (i l : ι) :
      (G i i l+e*dG i i l)*(T l j+e*dT l j)-
        (G l i j+e*dG l i j)*(T i l+e*dT i l) =
      (G i i l*T l j-G l i j*T i l)+
        e*(dG i i l*T l j+G i i l*dT l j-dG l i j*T i l-G l i j*dT i l)+
        e^2*(dG i i l*dT l j-dG l i j*dT i l) := by ring
  unfold yDivergenceJet
  simp only [h,Finset.sum_add_distrib,← Finset.mul_sum]
  all_goals ring

/-! Package Z: complex pole obstruction and physical flat-reference
stability diagnostics. No assertion of full FLRW stability. -/

/-- A rational double-cover function has an actual simple meromorphic
pole at zero if B is nonzero. -/
theorem z_cover_simple_pole (A B K : ℂ) (hB : B ≠ 0) :
    MeromorphicAt (fun t : ℂ => (A*t^2-K*t+B)/t) 0 ∧
    meromorphicOrderAt (fun t : ℂ => (A*t^2-K*t+B)/t) 0 = (-1:WithTop ℤ) := by
  let N : ℂ → ℂ := fun t => A*t^2-K*t+B
  have hN : AnalyticAt ℂ N 0 := ((analyticAt_const.mul (analyticAt_id.pow 2)).sub
    (analyticAt_const.mul analyticAt_id)).add analyticAt_const
  have hN0 : N 0 ≠ 0 := by simpa [N] using hB
  have ht : AnalyticAt ℂ (fun t : ℂ => t) 0 := analyticAt_id
  have ho := t_analytic_to_meromorphic_order (fun t : ℂ => t) 1 ht t_ordinary_coordinate_order
  constructor
  · exact hN.meromorphicAt.fun_div ht.meromorphicAt
  · change meromorphicOrderAt (fun t => N t/t) 0 = _
    rw [fun_meromorphicOrderAt_div hN.meromorphicAt ht.meromorphicAt,
      t_analytic_unit_order N hN hN0,ho]
    change (((0:ℤ)-1:ℤ):WithTop ℤ)=(-1:WithTop ℤ)
    norm_num

/-- No meromorphic germ squares to a function of odd order. -/
theorem z_no_meromorphic_square_simple_pole (F H : ℂ → ℂ)
    (hF : MeromorphicAt F 0) (hH : meromorphicOrderAt H 0 = (-1:WithTop ℤ))
    (he : (fun t => F t*F t) =ᶠ[𝓝[≠] (0:ℂ)] H) : False := by
  have hh := fun_meromorphicOrderAt_mul hF hF
  rw [meromorphicOrderAt_congr he,hH] at hh
  have hn : meromorphicOrderAt F 0 ≠ ⊤ := by
    intro ht
    rw [ht] at hh
    simp at hh
  obtain ⟨j,hj⟩ := WithTop.ne_top_iff_exists.mp hn
  rw [← hj,← WithTop.coe_add] at hh
  have hi : (-1:ℤ)=j+j := WithTop.coe_injective hh
  omega

theorem z_cover_not_meromorphic_square (A B K : ℂ) (hB : B ≠ 0) :
    ¬ ∃ F : ℂ → ℂ, MeromorphicAt F 0 ∧
      (fun t => F t*F t) =ᶠ[𝓝[≠] (0:ℂ)] (fun t => (A*t^2-K*t+B)/t) := by
  rintro ⟨F,hF,he⟩
  exact z_no_meromorphic_square_simple_pole F _ hF (z_cover_simple_pole A B K hB).2 he

/-- The flat TT inverse response symbol in the conventions of AMM (2009)
Eq. 2.19a. x=omega²-k². The sign is fixed by K²=-x. -/
noncomputable def zFlatInverse (κ b α μ x : ℝ) : ℂ :=
  ((-x/2+κ*α*x^2:ℝ):ℂ)+((κ:ℝ):ℂ)*wRetardedSymbol b μ x

theorem z_flat_inverse_im (κ b α μ x : ℝ) :
    (zFlatInverse κ b α μ x).im=κ*wAbsorptive b x := by
  simp only [zFlatInverse,Complex.add_im,Complex.ofReal_im,Complex.mul_im,
    Complex.ofReal_re,zero_mul,add_zero,zero_add,w_symbol_imaginary_part]

theorem z_no_real_timelike_tensor_zero (κ b α μ x : ℝ)
    (hκ : κ ≠ 0) (hb : b ≠ 0) (hx : 0 < x) : zFlatInverse κ b α μ x ≠ 0 := by
  intro he
  have hi := z_flat_inverse_im κ b α μ x
  rw [he,Complex.zero_im] at hi
  exact mul_ne_zero hκ (w_timelike_nonzero_absorption b x hb hx) hi.symm

theorem z_null_tensor_mode (κ b α μ : ℝ) : zFlatInverse κ b α μ 0 = 0 := by
  simp [zFlatInverse,wRetardedSymbol,wAbsorptive]

/-- Exact lower bound for the real positive-Laplace dispersion function.
This does not exclude complex growing roots or establish FLRW stability. -/
noncomputable def zLaplaceFactor (κ b ystar y : ℝ) : ℝ :=
  1+2*κ*b*y*(Real.log (y/ystar)-1)

theorem z_laplace_minimum (κ b ystar y : ℝ) (hκ : 0 < κ) (hb : 0 < b)
    (hs : 0 < ystar) (hy : 0 < y) :
    1-2*κ*b*ystar ≤ zLaplaceFactor κ b ystar y := by
  have h := Real.log_le_sub_one_of_pos (div_pos hs hy)
  have hlog : Real.log (ystar/y) = -Real.log (y/ystar) := by
    rw [Real.log_div (ne_of_gt hs) (ne_of_gt hy),Real.log_div (ne_of_gt hy) (ne_of_gt hs)]
    ring
  rw [hlog] at h
  have h1 : -(y*Real.log (y/ystar)) ≤ ystar-y := by
    have hh := mul_le_mul_of_nonneg_right h hy.le
    have he : ystar/y*y=ystar := div_mul_cancel₀ _ (ne_of_gt hy)
    rw [sub_mul,he,one_mul,neg_mul] at hh
    simpa only [mul_comm] using hh
  have h2 := mul_le_mul_of_nonneg_left (show 0 ≤ y*(Real.log (y/ystar)-1)+ystar by linarith only [h1, show y*(Real.log (y/ystar)-1)=y*Real.log (y/ystar)-y by ring]) (show 0 ≤ 2*κ*b by positivity)
  unfold zLaplaceFactor
  linarith only [h2, show 2*κ*b*(y*(Real.log (y/ystar)-1)+ystar)=2*κ*b*y*(Real.log (y/ystar)-1)+2*κ*b*ystar by ring]

theorem z_laplace_minimum_attained (κ b ystar : ℝ) (hs : 0 < ystar) :
    zLaplaceFactor κ b ystar ystar=1-2*κ*b*ystar := by
  rw [zLaplaceFactor,div_self (ne_of_gt hs),Real.log_one]
  ring

theorem z_no_positive_real_laplace_root (κ b ystar y : ℝ)
    (hκ : 0 < κ) (hb : 0 < b) (hs : 0 < ystar) (hy : 0 < y)
    (hsmall : 2*κ*b*ystar < 1) : zLaplaceFactor κ b ystar y ≠ 0 := by
  exact ne_of_gt (lt_of_lt_of_le (sub_pos.mpr hsmall) (z_laplace_minimum κ b ystar y hκ hb hs hy))

theorem z_critical_laplace_root (κ b ystar : ℝ) (hs : 0 < ystar)
    (he : 2*κ*b*ystar=1) : zLaplaceFactor κ b ystar ystar=0 := by
  rw [z_laplace_minimum_attained κ b ystar hs,he,sub_self]


/-- Nonzero temporal response arbitrarily close to the diagonal: the
scaled tail is continuous and nonzero at zero. This is an actual germ
statement, not a sign assumption on trigonometric functions. -/
theorem x_tail_eventually_nonzero (k : ℝ) :
    ∀ᶠ r in 𝓝[≠] (0:ℝ), xTensorTail k r ≠ 0 := by
  let F : ℝ → ℝ := fun r => 16*((k^2*r^2-3)*Real.cos (k*r)-3*k*r*Real.sin (k*r))
  have hc : Continuous F := by dsimp [F]; fun_prop
  have h0 : F 0 ≠ 0 := by norm_num [F]
  have he : ∀ᶠ r in 𝓝[≠] (0:ℝ), F r ≠ 0 :=
    (hc.continuousAt.eventually_ne h0).filter_mono nhdsWithin_le_nhds
  have hn : ∀ᶠ r in 𝓝[≠] (0:ℝ), r ≠ 0 := self_mem_nhdsWithin
  filter_upwards [he,hn] with r h hr
  exact div_ne_zero h (pow_ne_zero 5 hr)

/-- The opposite coordinate t=1/s changes the pole at infinity into a
simple pole at zero. The two possibilities exhaust the cover in V. -/
theorem z_cover_some_nonsquare_germ (A B K : ℂ) (h : A ≠ 0 ∨ B ≠ 0) :
    (¬ ∃ F : ℂ → ℂ, MeromorphicAt F 0 ∧
      (fun t => F t*F t) =ᶠ[𝓝[≠] (0:ℂ)] (fun t => (A*t^2-K*t+B)/t)) ∨
    (¬ ∃ F : ℂ → ℂ, MeromorphicAt F 0 ∧
      (fun t => F t*F t) =ᶠ[𝓝[≠] (0:ℂ)] (fun t => (B*t^2-K*t+A)/t)) := by
  rcases h with hA | hB
  · exact Or.inr (z_cover_not_meromorphic_square B A K hA)
  · exact Or.inl (z_cover_not_meromorphic_square A B K hB)

/-- Actual cover coefficients from V satisfy the nonsquare germ theorem. -/
theorem z_physical_cover_nonsquare_germ (b g C K : ℂ)
    (hb : b ≠ 0) (hg : g ≠ 0) (hC : C ≠ 0) :
    let A := (b+1)/(4*g*b)
    let B := (1-b)*C/b
    (¬ ∃ F : ℂ → ℂ, MeromorphicAt F 0 ∧
      (fun t => F t*F t) =ᶠ[𝓝[≠] (0:ℂ)] (fun t => (A*t^2-K*t+B)/t)) ∨
    (¬ ∃ F : ℂ → ℂ, MeromorphicAt F 0 ∧
      (fun t => F t*F t) =ᶠ[𝓝[≠] (0:ℂ)] (fun t => (B*t^2-K*t+A)/t)) := by
  dsimp
  exact z_cover_some_nonsquare_germ _ _ K (v_cover_pole_coefficient_nonzero b g C hb hg hC)

/-- Identify the positive Laplace parameter with the spacelike value of
 the flat inverse symbol. y=sigma^2+k^2 for real exponential rate sigma. -/
noncomputable def zLaplaceScale (b α μ : ℝ) : ℝ := μ^2*Real.exp (-1-α/b)

theorem z_laplace_scale_positive (b α μ : ℝ) (hμ : 0 < μ) :
    0 < zLaplaceScale b α μ := by
  unfold zLaplaceScale
  positivity

theorem z_flat_inverse_spacelike_factor (κ b α μ y : ℝ)
    (hb : b ≠ 0) (hμ : 0 < μ) (hy : 0 < y) :
    zFlatInverse κ b α μ (-y) = ((y/2*zLaplaceFactor κ b (zLaplaceScale b α μ) y:ℝ):ℂ) := by
  have hm : μ^2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hμ)
  have hs : zLaplaceScale b α μ ≠ 0 := ne_of_gt (z_laplace_scale_positive b α μ hμ)
  have hl : Real.log (y/zLaplaceScale b α μ) = Real.log (y/μ^2)+1+α/b := by
    rw [Real.log_div (ne_of_gt hy) hs, Real.log_div (ne_of_gt hy) hm, zLaplaceScale,
      Real.log_mul hm (Real.exp_ne_zero _), Real.log_exp]
    ring
  have habs : |(-y)|=y := by rw [abs_neg,abs_of_pos hy]
  unfold zFlatInverse wRetardedSymbol zLaplaceFactor
  rw [habs,hl,w_spacelike_no_absorption b (-y) (by linarith)]
  apply Complex.ext
  · simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,zero_mul,mul_zero,sub_zero,add_zero]
    field_simp [hb]
    all_goals ring
  · simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,
      Complex.I_re,Complex.I_im,zero_mul,mul_zero,add_zero,mul_one]

theorem z_no_real_exponential_tensor_root (κ b α μ σ k : ℝ)
    (hκ : 0 < κ) (hb : 0 < b) (hμ : 0 < μ) (hσ : 0 < σ)
    (hsmall : 2*κ*b*zLaplaceScale b α μ < 1) :
    zFlatInverse κ b α μ (-(σ^2+k^2)) ≠ 0 := by
  have hy : 0 < σ^2+k^2 := add_pos_of_pos_of_nonneg (pow_pos hσ 2) (sq_nonneg k)
  rw [z_flat_inverse_spacelike_factor κ b α μ _ (ne_of_gt hb) hμ hy]
  have hn := z_no_positive_real_laplace_root κ b (zLaplaceScale b α μ) _ hκ hb
    (z_laplace_scale_positive b α μ hμ) hy hsmall
  exact_mod_cast (mul_ne_zero (div_ne_zero (ne_of_gt hy) (by norm_num : (2:ℝ) ≠ 0)) hn)

noncomputable def xKernelJet1 (k r : ℝ) : ℝ :=
  (2:ℝ)*k^1*Real.sin (k*r)/r^1 + (2:ℝ)*k^0*Real.cos (k*r)/r^2

noncomputable def xKernelJet2 (k r : ℝ) : ℝ :=
  (2:ℝ)*k^2*Real.cos (k*r)/r^1 + (-4:ℝ)*k^1*Real.sin (k*r)/r^2 + (-4:ℝ)*k^0*Real.cos (k*r)/r^3

noncomputable def xKernelJet3 (k r : ℝ) : ℝ :=
  (-2:ℝ)*k^3*Real.sin (k*r)/r^1 + (-6:ℝ)*k^2*Real.cos (k*r)/r^2 + (12:ℝ)*k^1*Real.sin (k*r)/r^3 + (12:ℝ)*k^0*Real.cos (k*r)/r^4

noncomputable def xKernelJet4 (k r : ℝ) : ℝ :=
  (-2:ℝ)*k^4*Real.cos (k*r)/r^1 + (8:ℝ)*k^3*Real.sin (k*r)/r^2 + (24:ℝ)*k^2*Real.cos (k*r)/r^3 + (-48:ℝ)*k^1*Real.sin (k*r)/r^4 + (-48:ℝ)*k^0*Real.cos (k*r)/r^5

/-- Derivative of each elementary kernel jet term. -/
theorem x_cos_quotient_jet (c k r : ℝ) (n : ℕ) (hr : r ≠ 0) :
    HasDerivAt (fun t => c*Real.cos (k*t)/t^n)
      ((c*(-Real.sin (k*r)*k)*r^n-c*Real.cos (k*r)*(n*r^(n-1)))/(r^n)^2) r := by
  have hlin : HasDerivAt (fun t : ℝ => k*t) k r := by
    have hh := (hasDerivAt_const r k).mul (hasDerivAt_id r)
    exact hh.congr_deriv (by simp)
  have hh := ((hasDerivAt_const r c).mul hlin.cos).div ((hasDerivAt_id r).pow n) (pow_ne_zero n hr)
  have hf : ((fun _ : ℝ => c)*(fun t => Real.cos (k*t)))/(id : ℝ → ℝ)^n =
      (fun t => c*Real.cos (k*t)/t^n) := by funext t; rfl
  rw [hf] at hh
  apply hh.congr_deriv
  simp [Pi.mul_apply,Pi.pow_apply]

theorem x_sin_quotient_jet (c k r : ℝ) (n : ℕ) (hr : r ≠ 0) :
    HasDerivAt (fun t => c*Real.sin (k*t)/t^n)
      ((c*(Real.cos (k*r)*k)*r^n-c*Real.sin (k*r)*(n*r^(n-1)))/(r^n)^2) r := by
  have hlin : HasDerivAt (fun t : ℝ => k*t) k r := by
    have hh := (hasDerivAt_const r k).mul (hasDerivAt_id r)
    exact hh.congr_deriv (by simp)
  have hh := ((hasDerivAt_const r c).mul hlin.sin).div ((hasDerivAt_id r).pow n) (pow_ne_zero n hr)
  have hf : ((fun _ : ℝ => c)*(fun t => Real.sin (k*t)))/(id : ℝ → ℝ)^n =
      (fun t => c*Real.sin (k*t)/t^n) := by funext t; rfl
  rw [hf] at hh
  apply hh.congr_deriv
  simp [Pi.mul_apply,Pi.pow_apply]

theorem x_kernel_jet1_derivative (k r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (xKernelJet1 k) (xKernelJet2 k r) r := by
  have h0 := x_sin_quotient_jet ((2:ℝ)*k^1) k r 1 hr
  have h1 := x_cos_quotient_jet ((2:ℝ)*k^0) k r 2 hr
  have hh := (h0.add h1)
  have hf : ((fun t : ℝ => (2:ℝ)*k^1*Real.sin (k*t)/t^1) + (fun t : ℝ => (2:ℝ)*k^0*Real.cos (k*t)/t^2)) = xKernelJet1 k := by funext t; rfl
  rw [hf] at hh
  apply hh.congr_deriv
  unfold xKernelJet2
  norm_num
  all_goals field_simp [hr]
  all_goals ring

theorem x_kernel_jet2_derivative (k r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (xKernelJet2 k) (xKernelJet3 k r) r := by
  have h0 := x_cos_quotient_jet ((2:ℝ)*k^2) k r 1 hr
  have h1 := x_sin_quotient_jet ((-4:ℝ)*k^1) k r 2 hr
  have h2 := x_cos_quotient_jet ((-4:ℝ)*k^0) k r 3 hr
  have hh := ((h0.add h1).add h2)
  have hf : ((fun t : ℝ => (2:ℝ)*k^2*Real.cos (k*t)/t^1) + (fun t : ℝ => (-4:ℝ)*k^1*Real.sin (k*t)/t^2) + (fun t : ℝ => (-4:ℝ)*k^0*Real.cos (k*t)/t^3)) = xKernelJet2 k := by funext t; rfl
  rw [hf] at hh
  apply hh.congr_deriv
  unfold xKernelJet3
  norm_num
  all_goals field_simp [hr]
  all_goals ring

theorem x_kernel_jet3_derivative (k r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (xKernelJet3 k) (xKernelJet4 k r) r := by
  have h0 := x_sin_quotient_jet ((-2:ℝ)*k^3) k r 1 hr
  have h1 := x_cos_quotient_jet ((-6:ℝ)*k^2) k r 2 hr
  have h2 := x_sin_quotient_jet ((12:ℝ)*k^1) k r 3 hr
  have h3 := x_cos_quotient_jet ((12:ℝ)*k^0) k r 4 hr
  have hh := (((h0.add h1).add h2).add h3)
  have hf : ((fun t : ℝ => (-2:ℝ)*k^3*Real.sin (k*t)/t^1) + (fun t : ℝ => (-6:ℝ)*k^2*Real.cos (k*t)/t^2) + (fun t : ℝ => (12:ℝ)*k^1*Real.sin (k*t)/t^3) + (fun t : ℝ => (12:ℝ)*k^0*Real.cos (k*t)/t^4)) = xKernelJet3 k := by funext t; rfl
  rw [hf] at hh
  apply hh.congr_deriv
  unfold xKernelJet4
  norm_num
  all_goals field_simp [hr]
  all_goals ring

/-- Identify the first jet with the genuine derivative on the punctured line. -/
theorem x_kernel_first_jet (k r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (xBareKernel k) (xKernelJet1 k r) r := by
  apply (x_bare_kernel_derivative k r hr).congr_deriv
  simp [xKernelJet1]

/-- The explicit genuine derivative chain implies the tensor-tail formula.
The HasDerivAt statements hold away from the diagonal; no distributional
extension is asserted here. -/
theorem x_tensor_tail_actual_jets (k r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (xBareKernel k) (xKernelJet1 k r) r ∧
    HasDerivAt (xKernelJet1 k) (xKernelJet2 k r) r ∧
    HasDerivAt (xKernelJet2 k) (xKernelJet3 k r) r ∧
    HasDerivAt (xKernelJet3 k) (xKernelJet4 k r) r ∧
    xKernelJet4 k r+2*k^2*xKernelJet2 k r+k^4*xBareKernel k r=xTensorTail k r := by
  refine ⟨x_kernel_first_jet k r hr,x_kernel_jet1_derivative k r hr,
    x_kernel_jet2_derivative k r hr,x_kernel_jet3_derivative k r hr,?_⟩
  unfold xKernelJet4 xKernelJet2 xBareKernel xTensorTail
  field_simp [hr]
  all_goals ring

/-! Packages AA–AC. Algebraic global identity transfer on the actual
quadratic cover; separated-history response; scale-invariant flat stability.
The complete distributional response and full FLRW stability remain open. -/

/-- The numerator of the rational double-cover function z²=N(t)/t. -/
noncomputable def aaCoverNumerator (A B K : ℂ) : Polynomial ℂ :=
  Polynomial.monomial 2 A + Polynomial.monomial 1 (-K) + Polynomial.C B

theorem aa_cover_numerator_eval (A B K t : ℂ) :
    (aaCoverNumerator A B K).eval t = A*t^2-K*t+B := by
  simp only [aaCoverNumerator, Polynomial.eval_add, Polynomial.eval_monomial, Polynomial.eval_C, pow_one]
  ring

theorem aa_cover_numerator_degree (A B K : ℂ) (hA : A ≠ 0) :
    (aaCoverNumerator A B K).natDegree = 2 := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · unfold aaCoverNumerator
    have h2 : (Polynomial.monomial 2 A).natDegree ≤ 2 := by
      exact Polynomial.natDegree_monomial_le _
    have h1 : (Polynomial.monomial 1 (-K)).natDegree ≤ 1 := by
      exact Polynomial.natDegree_monomial_le _
    have h0 : (Polynomial.C B).natDegree ≤ 0 := by simp
    have h21 := Polynomial.natDegree_add_le_of_le h2 h1
    have h210 := Polynomial.natDegree_add_le_of_le h21 h0
    simpa using h210
  · simpa [aaCoverNumerator, Polynomial.coeff_monomial] using hA

theorem aa_cover_numerator_trailing (A B K : ℂ) (hB : B ≠ 0) :
    (aaCoverNumerator A B K).natTrailingDegree = 0 := by
  apply Polynomial.natTrailingDegree_eq_zero.mpr
  right
  simpa [aaCoverNumerator, Polynomial.coeff_monomial] using hB

theorem aa_cover_numerator_nonzero (A B K : ℂ) (h : A ≠ 0 ∨ B ≠ 0) :
    aaCoverNumerator A B K ≠ 0 := by
  intro hz
  rcases h with hA | hB
  · have hd := aa_cover_numerator_degree A B K hA
    rw [hz, Polynomial.natDegree_zero] at hd
    omega
  · have hc := congrArg (fun P : Polynomial ℂ => P.coeff 0) hz
    exact hB (by simpa [aaCoverNumerator, Polynomial.coeff_monomial] using hc)

/-- A norm identity t P²=N Q² has only the trivial solution. The two
possible simple poles are treated by degree at infinity or order at zero. -/
theorem aa_cover_norm_trivial (A B K : ℂ) (P Q : Polynomial ℂ)
    (h : A ≠ 0 ∨ B ≠ 0)
    (he : Polynomial.X * P^2 = aaCoverNumerator A B K * Q^2) : P=0 ∧ Q=0 := by
  have hN := aa_cover_numerator_nonzero A B K h
  by_cases hQ : Q=0
  · refine ⟨?_,hQ⟩
    by_contra hP
    have hn := mul_ne_zero (Polynomial.X_ne_zero : (Polynomial.X : Polynomial ℂ) ≠ 0) (pow_ne_zero 2 hP)
    apply hn
    simpa [hQ] using he
  · have hP : P ≠ 0 := by
      intro hp
      apply mul_ne_zero hN (pow_ne_zero 2 hQ)
      simpa [hp] using he.symm
    exfalso
    rcases h with hA | hB
    · have hd := congrArg Polynomial.natDegree he
      rw [Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 hP),
        Polynomial.natDegree_mul hN (pow_ne_zero 2 hQ), Polynomial.natDegree_X,
        Polynomial.natDegree_pow, Polynomial.natDegree_pow,
        aa_cover_numerator_degree A B K hA] at hd
      omega
    · have hd := congrArg Polynomial.natTrailingDegree he
      rw [Polynomial.natTrailingDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 hP),
        Polynomial.natTrailingDegree_mul hN (pow_ne_zero 2 hQ),
        Polynomial.natTrailingDegree_X, aa_cover_numerator_trailing A B K hB] at hd
      rw [pow_two, pow_two, Polynomial.natTrailingDegree_mul hP hP,
        Polynomial.natTrailingDegree_mul hQ hQ] at hd
      omega

/-- A polynomial relation P(t)+z Q(t)=0 on infinitely many base points
of either sheet is identically zero. No connected-surface hypothesis. -/
theorem aa_global_cover_identity (A B K : ℂ) (P Q : Polynomial ℂ)
    (h : A ≠ 0 ∨ B ≠ 0)
    (hi : {t : ℂ | ∃ z : ℂ, t*z^2=(aaCoverNumerator A B K).eval t ∧
      P.eval t+z*Q.eval t=0}.Infinite) : P=0 ∧ Q=0 := by
  let R := Polynomial.X*P^2-aaCoverNumerator A B K*Q^2
  have hr : {t : ℂ | R.IsRoot t}.Infinite := by
    apply hi.mono
    intro t ht
    obtain ⟨z,hz,he⟩ := ht
    change R.eval t=0
    simp only [R, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    have hp : P.eval t = -(z*Q.eval t) := by linear_combination he
    rw [hp, ← hz]
    ring
  have hR := Polynomial.eq_zero_of_infinite_isRoot R hr
  exact aa_cover_norm_trivial A B K P Q h (sub_eq_zero.mp hR)

/-- Physical coefficients of V satisfy the global identity theorem. -/
theorem aa_physical_global_identity (b g C K : ℂ) (P Q : Polynomial ℂ)
    (hb : b ≠ 0) (hg : g ≠ 0) (hC : C ≠ 0)
    (hi : {t : ℂ | ∃ z : ℂ,
      t*z^2=(aaCoverNumerator ((b+1)/(4*g*b)) ((1-b)*C/b) K).eval t ∧
      P.eval t+z*Q.eval t=0}.Infinite) : P=0 ∧ Q=0 := by
  exact aa_global_cover_identity _ _ _ P Q (v_cover_pole_coefficient_nonzero b g C hb hg hC) hi

/-- Time derivation of the rational base parameter t=W+b*u. -/
theorem aa_base_time_jet (b u W t z du dW dt : ℂ)
    (ht : t=W+b*u) (hdu : du=2*u*z)
    (hW : W*dW=b^2*u*du) (hdt : dt=dW+b*du) :
    W*dt=2*b*u*z*t := by
  rw [hdt,ht]
  linear_combination hW + (W+b*u)*b*hdu

/-- Derivative of the cover relation, away from t=0 and z=0. -/
theorem aa_cover_velocity_jet (A B t z dt dz : ℂ)
    (hz : z ≠ 0)
    (he : 2*z*dz=(A-B/t^2)*dt) :
    dz=(A-B/t^2)*dt/(2*z) := by
  apply (eq_div_iff (mul_ne_zero (by norm_num) hz)).2
  linear_combination he

/-- Multiplication stays in the two-dimensional rational-function ansatz. -/
theorem aa_cover_pair_product (p q r s z H : ℂ) (hz : z^2=H) :
    (p+z*q)*(r+z*s)=(p*r+H*q*s)+z*(p*s+q*r) := by
  linear_combination q*s*hz

/-- Inversion stays in the same ansatz wherever its norm is nonzero. -/
theorem aa_cover_pair_inverse (p q z H : ℂ) (hz : z^2=H)
    (hn : p^2-H*q^2 ≠ 0) :
    (p+z*q)*((p-z*q)/(p^2-H*q^2))=1 := by
  have he : (p+z*q)*(p-z*q)=p^2-H*q^2 := by
    linear_combination -q^2*hz
  rw [← mul_div_assoc, he, div_self hn]

/-- Actual off-diagonal tail, restricted to separated time intervals.
No distributional extension at r=0 is used. -/
theorem ab_tail_continuous_separated (k a b : ℝ) (ha : 0 < a) :
    ContinuousOn (xTensorTail k) (Set.Icc a b) := by
  unfold xTensorTail
  apply ContinuousOn.div
  · fun_prop
  · fun_prop
  · intro r hr
    exact pow_ne_zero 5 (ne_of_gt (lt_of_lt_of_le ha hr.1))

/-- A strictly negative kernel on a separated interval gives a genuine
nonzero integrated response, not merely a pointwise certificate. -/
theorem ab_separated_tail_integral_negative (k a b : ℝ) (ha : 0 < a) (hab : a < b)
    (hs : ∀ r ∈ Set.Icc a b, xTensorTail k r < 0) :
    (∫ r in a..b, xTensorTail k r) < 0 := by
  have hc := (ab_tail_continuous_separated k a b ha).neg
  have hi : 0 < (∫ r in a..b, -xTensorTail k r) :=
    intervalIntegral.integral_pos hab hc
      (fun r hr => neg_nonneg.mpr (hs r ⟨hr.1.le, hr.2⟩).le)
      ⟨a,⟨le_rfl,hab.le⟩,neg_pos.mpr (hs a ⟨le_rfl,hab.le⟩)⟩
  rw [intervalIntegral.integral_neg] at hi
  linarith

/-- Zero-momentum integrated response is nonzero for every separated
positive interval. This is an exact reference-sector witness. -/
theorem ab_zero_momentum_integrated_response (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    (∫ r in a..b, xTensorTail 0 r) < 0 := by
  apply ab_separated_tail_integral_negative 0 a b ha hab
  intro r hr
  rw [x_tensor_tail_zero_momentum]
  exact div_neg_of_neg_of_pos (by norm_num) (pow_pos (lt_of_lt_of_le ha hr.1) 5)

/-- A continuous history supported away from the observation time. -/
noncomputable def abHistoryBump (a b r : ℝ) : ℝ := max 0 ((r-a)*(b-r))

theorem ab_history_bump_germ_zero (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    abHistoryBump a b =ᶠ[𝓝 (0:ℝ)] (fun _ => 0) := by
  have h : ∀ᶠ r : ℝ in 𝓝 0, r < a := Iio_mem_nhds ha
  filter_upwards [h] with r hr
  unfold abHistoryBump
  exact max_eq_left (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr.le)
    (sub_nonneg.mpr (lt_trans hr hab).le))

theorem ab_history_bump_positive (a b r : ℝ) (hr : r ∈ Set.Ioo a b) :
    0 < abHistoryBump a b r := by
  unfold abHistoryBump
  exact lt_of_lt_of_le (mul_pos (sub_pos.mpr hr.1) (sub_pos.mpr hr.2)) (le_max_right _ _)

theorem ab_history_response_nonzero (k a b : ℝ) (ha : 0 < a) (hab : a < b)
    (hs : ∀ r ∈ Set.Ioo a b, xTensorTail k r < 0) :
    (∫ r in a..b, xTensorTail k r*abHistoryBump a b r) ≠ 0 := by
  have hc : ContinuousOn (fun r => -(xTensorTail k r*abHistoryBump a b r)) (Set.Icc a b) := by
    apply ContinuousOn.neg
    apply (ab_tail_continuous_separated k a b ha).mul
    unfold abHistoryBump
    fun_prop
  have hi := intervalIntegral.intervalIntegral_pos_of_pos_on
    (hc.intervalIntegrable_of_Icc hab.le)
    (fun r hr => neg_pos.mpr (mul_neg_of_neg_of_pos (hs r hr) (ab_history_bump_positive a b r hr))) hab
  rw [intervalIntegral.integral_neg] at hi
  exact ne_of_lt (by linarith only [hi])

/-- The running Weyl coupling leaves the physically relevant Laplace
scale invariant, so the flat real-mode criterion is scheme covariant. -/
theorem ac_laplace_scale_invariant (b α μ ν : ℝ) (hb : b ≠ 0)
    (hμ : 0 < μ) (hν : 0 < ν) :
    zLaplaceScale b (α+b*Real.log (ν^2/μ^2)) ν = zLaplaceScale b α μ := by
  have hm : μ^2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hμ)
  have hn : ν^2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hν)
  have hq : 0 < ν^2/μ^2 := div_pos (pow_pos hν 2) (pow_pos hμ 2)
  have he : -1-(α+b*Real.log (ν^2/μ^2))/b =
      (-1-α/b) + (-Real.log (ν^2/μ^2)) := by
    field_simp [hb]
    ring
  unfold zLaplaceScale
  rw [he, Real.exp_add, Real.exp_neg, Real.exp_log hq]
  field_simp [hm,hn]

/-- At the critical coupling a real exponential root exists precisely
at the minimum whenever the chosen momentum is below its scale. -/
theorem ac_critical_exponential_root (κ b α μ k : ℝ)
    (hb : 0 < b) (hμ : 0 < μ)
    (hc : 2*κ*b*zLaplaceScale b α μ=1) (hk : k^2 < zLaplaceScale b α μ) :
    ∃ σ : ℝ, 0 < σ ∧ zFlatInverse κ b α μ (-(σ^2+k^2))=0 := by
  let y := zLaplaceScale b α μ
  have hy : 0 < y := z_laplace_scale_positive b α μ hμ
  have hd : 0 < y-k^2 := sub_pos.mpr hk
  refine ⟨Real.sqrt (y-k^2), Real.sqrt_pos.2 hd, ?_⟩
  have he : (Real.sqrt (y-k^2))^2+k^2=y := by
    rw [Real.sq_sqrt hd.le]
    ring
  rw [he, z_flat_inverse_spacelike_factor κ b α μ y (ne_of_gt hb) hμ hy]
  have hz : zLaplaceFactor κ b y y=0 := z_critical_laplace_root κ b y hy hc
  rw [hz, mul_zero, Complex.ofReal_zero]

/-- Large Laplace parameter: the logarithmic response is positive
beyond e times the minimum scale, independent of the critical coupling. -/
theorem ac_large_laplace_positive (κ b ystar y : ℝ) (hκ : 0 < κ) (hb : 0 < b)
    (hs : 0 < ystar) (hy : Real.exp 1*ystar ≤ y) :
    0 < zLaplaceFactor κ b ystar y := by
  have hpos : 0 < y := lt_of_lt_of_le (mul_pos (Real.exp_pos 1) hs) hy
  have hdiv : Real.exp 1 ≤ y/ystar := (le_div_iff₀ hs).2 hy
  have hl := Real.log_le_log (Real.exp_pos 1) hdiv
  rw [Real.log_exp] at hl
  unfold zLaplaceFactor
  have hh : 0 ≤ 2*κ*b*y*(Real.log (y/ystar)-1) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hl)
  linarith

theorem ac_large_momentum_no_real_growth (κ b α μ σ k : ℝ)
    (hκ : 0 < κ) (hb : 0 < b) (hμ : 0 < μ) (hσ : 0 < σ)
    (hk : Real.exp 1*zLaplaceScale b α μ ≤ k^2) :
    zFlatInverse κ b α μ (-(σ^2+k^2)) ≠ 0 := by
  have hy : 0 < σ^2+k^2 := add_pos_of_pos_of_nonneg (pow_pos hσ 2) (sq_nonneg k)
  have hbound : Real.exp 1*zLaplaceScale b α μ ≤ σ^2+k^2 := by
    linarith only [hk, sq_nonneg σ]
  rw [z_flat_inverse_spacelike_factor κ b α μ _ (ne_of_gt hb) hμ hy]
  have hp := ac_large_laplace_positive κ b _ _ hκ hb (z_laplace_scale_positive b α μ hμ) hbound
  exact_mod_cast (mul_ne_zero (div_ne_zero (ne_of_gt hy) (by norm_num : (2:ℝ) ≠ 0)) (ne_of_gt hp))

/-! AD–AF: differentiable Ward paths, global rational cover certificates,
and real exponential roots of the flat reference symbol. -/

/-- Actual derivative of the coordinate Ward residual along a differentiable
family of arrays. This does not construct the renormalized QFT tensor. -/
theorem ad_ward_path_derivative {ι : Type*} [Fintype ι]
    (P G : ℝ → ι → ι → ι → ℝ) (T : ℝ → ι → ι → ℝ)
    (dP dG : ι → ι → ι → ℝ) (dT : ι → ι → ℝ) (s : ℝ) (j : ι)
    (hp : ∀ i l m, HasDerivAt (fun e => P e i l m) (dP i l m) s)
    (hg : ∀ i l m, HasDerivAt (fun e => G e i l m) (dG i l m) s)
    (ht : ∀ i l, HasDerivAt (fun e => T e i l) (dT i l) s) :
    HasDerivAt (fun e => yDivergenceJet (P e) (G e) (T e) j)
      ((∑ i, dP i i j) + ∑ i, ∑ l,
        ((dG i i l*T s l j+G s i i l*dT l j)-
         (dG l i j*T s i l+G s l i j*dT i l))) s := by
  unfold yDivergenceJet
  apply HasDerivAt.add
  · apply HasDerivAt.fun_sum
    intro i hi
    exact hp i i j
  · apply HasDerivAt.fun_sum
    intro i hi
    apply HasDerivAt.fun_sum
    intro l hl
    have hh := ((hg i i l).mul (ht l j)).sub ((hg l i j).mul (ht i l))
    have he : ((fun e => G e i i l) * (fun e => T e l j) -
        (fun e => G e l i j) * (fun e => T e i l)) =
        (fun e => G e i i l * T e l j - G e l i j * T e i l) := by
      funext e
      rfl
    rw [he] at hh
    simpa only [add_comm, mul_comm] using hh

/-- Conservation of the exact family implies the linearized Ward equation. -/
theorem ad_conserved_family_linearized {ι : Type*} [Fintype ι]
    (P G : ℝ → ι → ι → ι → ℝ) (T : ℝ → ι → ι → ℝ)
    (dP dG : ι → ι → ι → ℝ) (dT : ι → ι → ℝ) (s : ℝ) (j : ι)
    (hp : ∀ i l m, HasDerivAt (fun e => P e i l m) (dP i l m) s)
    (hg : ∀ i l m, HasDerivAt (fun e => G e i l m) (dG i l m) s)
    (ht : ∀ i l, HasDerivAt (fun e => T e i l) (dT i l) s)
    (hc : ∀ e, yDivergenceJet (P e) (G e) (T e) j = 0) :
    (∑ i, dP i i j) + ∑ i, ∑ l,
      ((dG i i l*T s l j+G s i i l*dT l j)-
       (dG l i j*T s i l+G s l i j*dT i l)) = 0 := by
  have h := ad_ward_path_derivative P G T dP dG dT s j hp hg ht
  have he : (fun e => yDivergenceJet (P e) (G e) (T e) j) = (fun _ => (0:ℝ)) := funext hc
  rw [he] at h
  exact h.unique (hasDerivAt_const s (0:ℝ))

/-- A global rational square is impossible, including denominators of
arbitrary polynomial degree. -/
theorem ae_no_rational_cover_square (A B K : ℂ) (P Q : Polynomial ℂ)
    (h : A ≠ 0 ∨ B ≠ 0) (hq : Q ≠ 0) :
    Polynomial.X*P^2 ≠ aaCoverNumerator A B K*Q^2 := by
  intro he
  exact hq (aa_cover_norm_trivial A B K P Q h he).2

/-- The rational square cannot even agree on infinitely many base points. -/
theorem ae_no_rational_square_on_infinite_set (A B K : ℂ) (P Q : Polynomial ℂ)
    (h : A ≠ 0 ∨ B ≠ 0) (hq : Q ≠ 0)
    (hi : {t : ℂ | t*(P.eval t)^2=(aaCoverNumerator A B K).eval t*(Q.eval t)^2}.Infinite) : False := by
  let R := Polynomial.X*P^2-aaCoverNumerator A B K*Q^2
  have hr : {t : ℂ | R.IsRoot t}.Infinite := by
    apply hi.mono
    intro t ht
    change t*(P.eval t)^2=(aaCoverNumerator A B K).eval t*(Q.eval t)^2 at ht
    change R.eval t=0
    simp only [R, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    exact sub_eq_zero.mpr ht
  exact ae_no_rational_cover_square A B K P Q h hq
    (sub_eq_zero.mp (Polynomial.eq_zero_of_infinite_isRoot R hr))

/-- Transfer a rational identity (with a common denominator) from infinitely
many regular base points to both sheets, at every regular point. -/
theorem ae_rational_identity_transfer (A B K : ℂ) (P Q S : Polynomial ℂ)
    (h : A ≠ 0 ∨ B ≠ 0)
    (hi : {t : ℂ | ∃ z : ℂ, t*z^2=(aaCoverNumerator A B K).eval t ∧
       S.eval t ≠ 0 ∧ (P.eval t+z*Q.eval t)/S.eval t=0}.Infinite) :
    ∀ t z : ℂ, (P.eval t+z*Q.eval t)/S.eval t=0 := by
  have hj : {t : ℂ | ∃ z : ℂ, t*z^2=(aaCoverNumerator A B K).eval t ∧
      P.eval t+z*Q.eval t=0}.Infinite := by
    apply hi.mono
    intro t ht
    obtain ⟨z,hz,hs,he⟩ := ht
    exact ⟨z,hz,(div_eq_zero_iff.mp he).resolve_right hs⟩
  obtain ⟨hp,hq⟩ := aa_global_cover_identity A B K P Q h hj
  intro t z
  simp [hp,hq]

/-- Continuous dispersion function on every strictly positive interval. -/
theorem af_laplace_continuous_positive (κ b ystar a c : ℝ) (ha : 0 < a) (hs : 0 < ystar) :
    ContinuousOn (zLaplaceFactor κ b ystar) (Set.Icc a c) := by
  unfold zLaplaceFactor
  apply continuousOn_const.add
  apply (continuousOn_const.mul continuousOn_id).mul
  apply ContinuousOn.sub
  · apply ContinuousOn.log
    · exact continuousOn_id.div_const ystar
    · intro y hy
      exact ne_of_gt (div_pos (lt_of_lt_of_le ha hy.1) hs)
  · exact continuousOn_const

/-- Supercritical coupling gives a root strictly above the minimum, below
exp(1) times its location. No asymptotic or numerical root finder is used. -/
theorem af_supercritical_upper_root (κ b ystar : ℝ) (hκ : 0 < κ) (hb : 0 < b)
    (hs : 0 < ystar) (hc : 1 < 2*κ*b*ystar) :
    ∃ y : ℝ, ystar < y ∧ y < Real.exp 1*ystar ∧ zLaplaceFactor κ b ystar y=0 := by
  have hneg : zLaplaceFactor κ b ystar ystar < 0 := by
    rw [z_laplace_minimum_attained κ b ystar hs]
    linarith
  have he : 1 < Real.exp (1:ℝ) := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by norm_num)
  have hab : ystar < Real.exp 1*ystar := by
    nlinarith [mul_pos (sub_pos.mpr he) hs]
  have hpos := ac_large_laplace_positive κ b ystar (Real.exp 1*ystar) hκ hb hs le_rfl
  obtain ⟨y,hy,hzero⟩ := intermediate_value_Icc hab.le
    (af_laplace_continuous_positive κ b ystar ystar (Real.exp 1*ystar) hs hs)
    (show (0:ℝ) ∈ Set.Icc (zLaplaceFactor κ b ystar ystar)
      (zLaplaceFactor κ b ystar (Real.exp 1*ystar)) from ⟨hneg.le,hpos.le⟩)
  refine ⟨y,lt_of_le_of_ne hy.1 ?_,lt_of_le_of_ne hy.2 ?_,hzero⟩
  · intro h
    rw [← h] at hzero
    exact (ne_of_lt hneg) hzero
  · intro h
    rw [h] at hzero
    exact (ne_of_gt hpos) hzero

/-- Exact existence threshold for real positive growth rates at momenta
strictly below the minimum scale, for the specified flat reference symbol. -/
theorem af_low_momentum_growth_iff (κ b α μ k : ℝ)
    (hκ : 0 < κ) (hb : 0 < b) (hμ : 0 < μ)
    (hk : k^2 < zLaplaceScale b α μ) :
    (∃ σ : ℝ, 0 < σ ∧ zFlatInverse κ b α μ (-(σ^2+k^2))=0) ↔
      1 ≤ 2*κ*b*zLaplaceScale b α μ := by
  constructor
  · rintro ⟨σ,hσ,he⟩
    by_contra hn
    exact (z_no_real_exponential_tensor_root κ b α μ σ k hκ hb hμ hσ (lt_of_not_ge hn)) he
  · intro hc
    rcases lt_or_eq_of_le hc with hs | he
    · obtain ⟨y,hy,_,hz⟩ := af_supercritical_upper_root κ b (zLaplaceScale b α μ)
        hκ hb (z_laplace_scale_positive b α μ hμ) hs
      have hd : 0 < y-k^2 := sub_pos.mpr (lt_trans hk hy)
      refine ⟨Real.sqrt (y-k^2),Real.sqrt_pos.2 hd,?_⟩
      have hsum : (Real.sqrt (y-k^2))^2+k^2=y := by
        rw [Real.sq_sqrt hd.le]
        ring
      rw [hsum,z_flat_inverse_spacelike_factor κ b α μ y (ne_of_gt hb) hμ
        (lt_trans (z_laplace_scale_positive b α μ hμ) hy),hz,mul_zero,Complex.ofReal_zero]
    · exact ac_critical_exponential_root κ b α μ k hb hμ he.symm hk

/-! AG. Polynomial jet recurrence for the global spectral obstruction.
Use w=t*z; w²=t*N(t), so no Laurent polynomial normal forms are needed.
The theorem excludes all stationary weighted equations in the precise
algebraic jet representation. The chain-rule bridge below makes the
representation actual on a regular complex-time trajectory. -/

abbrev agPair := Polynomial ℂ × Polynomial ℂ

noncomputable def agEval (F : agPair) (t w : ℂ) : ℂ := F.1.eval t+w*F.2.eval t

noncomputable def agScale (H : Polynomial ℂ) (F : agPair) : agPair := (H*F.1,H*F.2)

noncomputable def agMul (M : Polynomial ℂ) (F G : agPair) : agPair :=
  (F.1*G.1+M*F.2*G.2,F.1*G.2+F.2*G.1)

noncomputable def agDelta (M S R : Polynomial ℂ) (F : agPair) : agPair :=
  (S*M*F.2.derivative+R*F.2,S*F.1.derivative)

noncomputable def agNext (M H S R : Polynomial ℂ) (n : ℕ) (F : agPair) : agPair :=
  agScale H (agDelta M S R F) -
    agScale (Polynomial.C (2*(n:ℂ)+1)) (agMul M (0,H.derivative*S) F)

noncomputable def agNum (M H S R : Polynomial ℂ) (F : agPair) : ℕ → agPair
  | 0 => F
  | n+1 => agNext M H S R n (agNum M H S R F n)

noncomputable def agMon (M H S R : Polynomial ℂ) (F : agPair) : List ℕ → agPair
  | [] => (1,0)
  | j::js => agMul M (agNum M H S R F j) (agMon M H S R F js)

def agWeight (js : List ℕ) : ℕ := js.length+2*js.sum

theorem ag_eval_add (F G : agPair) (t w : ℂ) :
    agEval (F+G) t w=agEval F t w+agEval G t w := by
  change (F.1+G.1).eval t+w*(F.2+G.2).eval t=_
  simp only [Polynomial.eval_add,agEval]
  ring

theorem ag_eval_sub (F G : agPair) (t w : ℂ) :
    agEval (F-G) t w=agEval F t w-agEval G t w := by
  change (F.1-G.1).eval t+w*(F.2-G.2).eval t=_
  simp only [Polynomial.eval_sub,agEval]
  ring

theorem ag_eval_scale (H : Polynomial ℂ) (F : agPair) (t w : ℂ) :
    agEval (agScale H F) t w=H.eval t*agEval F t w := by
  simp only [agEval,agScale,Polynomial.eval_mul]
  ring

theorem ag_eval_mul (M : Polynomial ℂ) (F G : agPair) (t w : ℂ)
    (hw : w^2=M.eval t) :
    agEval (agMul M F G) t w=agEval F t w*agEval G t w := by
  simp only [agEval,agMul,Polynomial.eval_add,Polynomial.eval_mul]
  linear_combination -(F.2.eval t)*(G.2.eval t)*hw

theorem ag_eval_sum {ι : Type*} (s : Finset ι) (F : ι → agPair) (t w : ℂ) :
    agEval (∑ i ∈ s, F i) t w=∑ i ∈ s, agEval (F i) t w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [agEval]
  | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,ag_eval_add,ih]

/-- Global identity transfer for the polynomial coordinate w=t*z. -/
theorem ag_global_pair_identity (A B K : ℂ) (F : agPair)
    (h : A ≠ 0 ∨ B ≠ 0)
    (hi : {t : ℂ | ∃ w : ℂ, t ≠ 0 ∧ w^2=t*(aaCoverNumerator A B K).eval t ∧
      agEval F t w=0}.Infinite) : F=(0,0) := by
  have he : {t : ℂ | ∃ z : ℂ, t*z^2=(aaCoverNumerator A B K).eval t ∧
      F.1.eval t+z*(Polynomial.X*F.2).eval t=0}.Infinite := by
    apply hi.mono
    intro t ht
    obtain ⟨w,ht0,hw,hf⟩ := ht
    refine ⟨w/t,?_,?_⟩
    · have hdiv : w^2/t=(aaCoverNumerator A B K).eval t := by
        apply (div_eq_iff ht0).2
        linear_combination hw
      calc
        t*(w/t)^2=w^2/t := by
          field_simp [ht0]
        _ = _ := hdiv
    · rw [Polynomial.eval_mul,Polynomial.eval_X]
      have hwt : w/t*t=w := div_mul_cancel₀ _ ht0
      calc
        F.1.eval t+w/t*(t*F.2.eval t) = F.1.eval t+(w/t*t)*F.2.eval t := by ring
        _ = 0 := by rw [hwt]; exact hf
  obtain ⟨hp,hq⟩ := aa_global_cover_identity A B K F.1 (Polynomial.X*F.2) h he
  exact Prod.ext hp ((mul_eq_zero.mp hq).resolve_left Polynomial.X_ne_zero)

/-- The principal numerator at a simple pole cannot vanish at any order.
The factor H' S w is the scaled derivative of the denominator. -/
theorem ag_collision_jet_nonzero (M H S R : Polynomial ℂ) (F : agPair) (t w : ℂ)
    (hw : w^2=M.eval t) (hh : H.eval t=0)
    (hd : H.derivative.eval t*S.eval t*w ≠ 0) (hf : agEval F t w ≠ 0) (n : ℕ) :
    agEval (agNum M H S R F n) t w ≠ 0 := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    simp only [agNum,agNext,ag_eval_sub,ag_eval_scale,ag_eval_mul M _ _ t w hw,hh,
      zero_mul,zero_sub,Polynomial.eval_C]
    have he : agEval (0,H.derivative*S) t w = H.derivative.eval t*S.eval t*w := by
      simp [agEval,Polynomial.eval_mul]
      ring
    rw [he]
    have hn : (2*(n:ℂ)+1) ≠ 0 := by exact_mod_cast (show 2*n+1 ≠ 0 by omega)
    exact neg_ne_zero.mpr (mul_ne_zero hn (mul_ne_zero hd ih))

theorem ag_weight_gap (N : ℕ) (js : List ℕ)
    (hw : (js.length=0 ∧ js.sum=0) ∨ (js.length=1 ∧ js.sum<N) ∨
      (2≤js.length ∧ 2*js.length+js.sum≤2+N)) : agWeight js<2*N+1 := by
  unfold agWeight
  omega

/-- All lower terms vanish when the weighted differential equation is
cleared by H^(2*N+1) and evaluated at the collision. -/
noncomputable def agCleared {ι : Type*} (M H S R : Polynomial ℂ) (F : agPair)
    (N : ℕ) (s : Finset ι) (js : ι → List ℕ) (c : ι → ℂ) : agPair :=
  agNum M H S R F N + ∑ i ∈ s,
    agScale (Polynomial.C (c i)*H^(2*N+1-agWeight (js i)))
      (agMon M H S R F (js i))

theorem ag_cleared_collision_nonzero {ι : Type*} (M H S R : Polynomial ℂ) (F : agPair)
    (N : ℕ) (s : Finset ι) (js : ι → List ℕ) (c : ι → ℂ) (t w : ℂ)
    (hw : w^2=M.eval t) (hh : H.eval t=0)
    (hd : H.derivative.eval t*S.eval t*w ≠ 0) (hf : agEval F t w ≠ 0)
    (hweight : ∀ i ∈ s, (js i).length=0 ∧ (js i).sum=0 ∨
      (js i).length=1 ∧ (js i).sum<N ∨
      2≤(js i).length ∧ 2*(js i).length+(js i).sum≤2+N) :
    agEval (agCleared M H S R F N s js c) t w ≠ 0 := by
  unfold agCleared
  rw [ag_eval_add,ag_eval_sum]
  have hs : (∑ i ∈ s, agEval (agScale (Polynomial.C (c i)*H^(2*N+1-agWeight (js i)))
      (agMon M H S R F (js i))) t w)=0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hp : 2*N+1-agWeight (js i) ≠ 0 := by
      have h := ag_weight_gap N (js i) (hweight i hi)
      omega
    rw [ag_eval_scale,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,hh,zero_pow hp,
      mul_zero,zero_mul]
  rw [hs,add_zero]
  exact ag_collision_jet_nonzero M H S R F t w hw hh hd hf N

/-- Global weighted-polynomial obstruction on the actual double cover.
This is a polynomial identity proof, independent of any global time chart. -/
theorem ag_global_weighted_obstruction {ι : Type*} (A B K : ℂ)
    (H S R : Polynomial ℂ) (F : agPair) (N : ℕ) (s : Finset ι)
    (js : ι → List ℕ) (c : ι → ℂ) (t0 w0 : ℂ)
    (hAB : A ≠ 0 ∨ B ≠ 0)
    (hw : w0^2=t0*(aaCoverNumerator A B K).eval t0) (hh : H.eval t0=0)
    (hd : H.derivative.eval t0*S.eval t0*w0 ≠ 0) (hf : agEval F t0 w0 ≠ 0)
    (hweight : ∀ i ∈ s, (js i).length=0 ∧ (js i).sum=0 ∨
      (js i).length=1 ∧ (js i).sum<N ∨
      2≤(js i).length ∧ 2*(js i).length+(js i).sum≤2+N) :
    ¬ {t : ℂ | ∃ w : ℂ, t ≠ 0 ∧ w^2=t*(aaCoverNumerator A B K).eval t ∧
      agEval (agCleared (Polynomial.X*aaCoverNumerator A B K) H S R F N s js c) t w=0}.Infinite := by
  intro hi
  let M := Polynomial.X*aaCoverNumerator A B K
  have hm : w0^2=M.eval t0 := by simpa [M,Polynomial.eval_mul,Polynomial.eval_X] using hw
  have hn := ag_cleared_collision_nonzero M H S R F N s js c t0 w0 hm hh hd hf hweight
  have he := ag_global_pair_identity A B K (agCleared M H S R F N s js c) hAB hi
  rw [he] at hn
  exact hn (by simp [agEval])

/-- Physical cleared denominator and numerator. D=4gC. -/
noncomputable def agH (D : ℂ) : Polynomial ℂ :=
  Polynomial.X*(Polynomial.X^2-Polynomial.C D)
noncomputable def agS (D : ℂ) : Polynomial ℂ :=
  Polynomial.C 2*Polynomial.X*(Polynomial.X^2+Polynomial.C D)
noncomputable def agR (D A B K : ℂ) : Polynomial ℂ :=
  Polynomial.X*(Polynomial.X^2+Polynomial.C D)*
    (Polynomial.C (3*A)*Polynomial.X^2-Polynomial.C (2*K)*Polynomial.X+Polynomial.C B)
noncomputable def agF (b g D : ℂ) : agPair :=
  (Polynomial.C (1/(2*b*g))*(Polynomial.X^2+Polynomial.C D)*(Polynomial.X^2-Polynomial.C D)+
    Polynomial.C (1/(2*g))*(Polynomial.X^4+Polynomial.C (D^2)),0)

theorem ag_physical_collision_data (b g D t w : ℂ)
    (hg : g ≠ 0) (hD : D ≠ 0) (ht : t ≠ 0) (hw : w ≠ 0) (he : t^2=D) :
    (agH D).eval t=0 ∧ (agH D).derivative.eval t*(agS D).eval t*w ≠ 0 ∧
      agEval (agF b g D) t w ≠ 0 := by
  have hH : (agH D).eval t=0 := by simp [agH,he]
  have hHd : (agH D).derivative.eval t=2*D := by
    simp [agH,Polynomial.derivative_mul,Polynomial.derivative_sub,Polynomial.derivative_pow,he]
    linear_combination 2*he
  have hS : (agS D).eval t=4*t*D := by simp [agS,he]; ring
  have hF : agEval (agF b g D) t w=D^2/g := by
    have h4 : t^4=D^2 := by calc
      t^4=(t^2)^2 := by ring
      _=D^2 := by rw [he]
    simp [agEval,agF,he,h4]
    field_simp [hg]
    ring
  refine ⟨hH,?_,?_⟩
  · rw [hHd,hS]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hD)
      (mul_ne_zero (mul_ne_zero (by norm_num) ht) hD)) hw
  · rw [hF]
    exact div_ne_zero (pow_ne_zero 2 hD) hg

/-- Algebraic relation between the physical conic and the polynomial cover. -/
theorem ag_physical_cover (b g C K u W t z : ℂ)
    (hb : b ≠ 0) (hg : g ≠ 0) (ht : t ≠ 0)
    (he : t=W+b*u) (hc : W^2=b^2*u^2-4*g*C) (hz : W=2*g*(z^2+K)-u) :
    (t*z)^2=t*(aaCoverNumerator ((b+1)/(4*g*b)) ((1-b)*C/b) K).eval t := by
  have h := v_double_cover_equation b g C K u W t z hb hg ht he hc hz
  rw [aa_cover_numerator_eval]
  rw [mul_pow,h]
  field_simp [hb,hg,ht]
  ring

/-- Actual physical ordinary collision gives the polynomial obstruction.
All parameters and the pole witness are derived, not freely selected. -/
theorem ag_physical_global_obstruction {ι : Type*} (b g L C K : ℂ)
    (hb : b ≠ 0) (hg : g ≠ 0) (hC : C ≠ 0) (hb2 : b^2=1-4*g*L)
    (N : ℕ) (s : Finset ι) (js : ι → List ℕ) (c : ι → ℂ)
    (hweight : ∀ i ∈ s, (js i).length=0 ∧ (js i).sum=0 ∨
      (js i).length=1 ∧ (js i).sum<N ∨
      2≤(js i).length ∧ 2*(js i).length+(js i).sum≤2+N) :
    let A := (b+1)/(4*g*b)
    let B := (1-b)*C/b
    let D := 4*g*C
    let M := Polynomial.X*aaCoverNumerator A B K
    ¬ {t : ℂ | ∃ w : ℂ, t ≠ 0 ∧ w^2=t*(aaCoverNumerator A B K).eval t ∧
      agEval (agCleared M (agH D) (agS D) (agR D A B K) (agF b g D) N s js c) t w=0}.Infinite := by
  dsimp
  have hd : 1-4*g*L ≠ 0 := by rw [← hb2]; exact pow_ne_zero 2 hb
  obtain ⟨u,z,hu,hz,hcon,hW⟩ := u_ordinary_complex_collision_exists g L C K hg hC hd
  have hc := r_complex_centered g L C K u z hcon
  rw [hW,← hb2] at hc
  have ht2 : (b*u)^2=4*g*C := by linear_combination -hc
  have ht : b*u ≠ 0 := mul_ne_zero hb hu
  have hw : (b*u)*z ≠ 0 := mul_ne_zero ht hz
  have hD : 4*g*C ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hg) hC
  have hcover := ag_physical_cover b g C K u 0 (b*u) z hb hg ht (by ring)
    hc hW.symm
  obtain ⟨hH,hder,hF⟩ := ag_physical_collision_data b g (4*g*C) (b*u) ((b*u)*z) hg hD ht hw ht2
  exact ag_global_weighted_obstruction _ _ _ _ _ _ _ N s js c (b*u) ((b*u)*z)
    (v_cover_pole_coefficient_nonzero b g C hb hg hC) hcover hH hder hF hweight

/-! Actual derivatives of the polynomial-jet representation. The independent
variable is real time, with complex-valued curve coordinates. -/

noncomputable def agRational (H : Polynomial ℂ) (F : agPair) (m : ℕ) (t w : ℂ) : ℂ :=
  agEval F t w/(H.eval t)^m

/-- Chain rule for the polynomial pair on the real time axis. -/
theorem ag_pair_path_derivative (M H S R : Polynomial ℂ) (F : agPair)
    (t w : ℝ → ℂ) (r : ℝ) (dt dw : ℂ)
    (ht : HasDerivAt t dt r) (hw : HasDerivAt w dw r)
    (hcover : (w r)^2=M.eval (t r)) (hH : H.eval (t r) ≠ 0)
    (hdt : H.eval (t r)*dt=S.eval (t r)*w r)
    (hdw : H.eval (t r)*dw=R.eval (t r)) :
    HasDerivAt (fun x => agEval F (t x) (w x))
      (agEval (agDelta M S R F) (t r) (w r)/H.eval (t r)) r := by
  have hp : HasDerivAt (fun x => F.1.eval (t x)) (F.1.derivative.eval (t r)*dt) r :=
    (F.1.hasDerivAt (t r)).comp r ht
  have hq : HasDerivAt (fun x => F.2.eval (t x)) (F.2.derivative.eval (t r)*dt) r :=
    (F.2.hasDerivAt (t r)).comp r ht
  have hh := hp.add (hw.mul hq)
  have he : (fun x => F.1.eval (t x))+w*(fun x => F.2.eval (t x)) =
      (fun x => agEval F (t x) (w x)) := by funext x; rfl
  rw [he] at hh
  apply hh.congr_deriv
  simp [agEval,agDelta,Polynomial.eval_add,Polynomial.eval_mul]
  have hdt' : dt=S.eval (t r)*w r/H.eval (t r) := by
    apply (eq_div_iff hH).2
    linear_combination hdt
  have hdw' : dw=R.eval (t r)/H.eval (t r) := by
    apply (eq_div_iff hH).2
    linear_combination hdw
  rw [hdt',hdw',← hcover]
  field_simp [hH]
  ring

/-- Scalar quotient rule with the common denominator advanced by two
powers at every time derivative. -/
theorem ag_quotient_step_algebra (h a b p : ℂ) (n : ℕ) (hh : h ≠ 0) :
    ((a/h)*h^(2*n+1)-p*((2*(n:ℂ)+1)*h^(2*n)*(b/h)))/(h^(2*n+1))^2 =
      (h*a-(2*(n:ℂ)+1)*b*p)/h^(2*(n+1)+1) := by
  rw [show 2*(n+1)+1=2*n+1+2 by omega,pow_add h (2*n+1) 2,pow_succ h (2*n)]
  field_simp [hh,pow_ne_zero (2*n) hh]

/-- One actual time derivative is exactly the recursive polynomial jet. -/
theorem ag_rational_path_derivative (M H S R : Polynomial ℂ) (F : agPair)
    (t w : ℝ → ℂ) (r : ℝ) (dt dw : ℂ) (n : ℕ)
    (ht : HasDerivAt t dt r) (hw : HasDerivAt w dw r)
    (hcover : (w r)^2=M.eval (t r)) (hH : H.eval (t r) ≠ 0)
    (hdt : H.eval (t r)*dt=S.eval (t r)*w r)
    (hdw : H.eval (t r)*dw=R.eval (t r)) :
    HasDerivAt (fun x => agRational H F (2*n+1) (t x) (w x))
      (agRational H (agNext M H S R n F) (2*(n+1)+1) (t r) (w r)) r := by
  have hp := ag_pair_path_derivative M H S R F t w r dt dw ht hw hcover hH hdt hdw
  have hh : HasDerivAt (fun x => H.eval (t x)) (H.derivative.eval (t r)*dt) r :=
    (H.hasDerivAt (t r)).comp r ht
  have hpow := hh.pow (2*n+1)
  have h := hp.div hpow (pow_ne_zero (2*n+1) hH)
  have he : (fun x => agEval F (t x) (w x))/(fun x => H.eval (t x))^(2*n+1) =
      (fun x => agRational H F (2*n+1) (t x) (w x)) := by funext x; rfl
  rw [he] at h
  apply h.congr_deriv
  have hdt' : dt=S.eval (t r)*w r/H.eval (t r) := by
    apply (eq_div_iff hH).2
    linear_combination hdt
  have hder : H.derivative.eval (t r)*dt=
      (H.derivative.eval (t r)*S.eval (t r)*w r)/H.eval (t r) := by
    rw [hdt']
    ring
  have ha : agEval (0,H.derivative*S) (t r) (w r)=H.derivative.eval (t r)*S.eval (t r)*w r := by
    simp [agEval,Polynomial.eval_mul]
    ring
  have hidx : 2*n+1-1=2*n := by omega
  have hcast : ((2*n+1:ℕ):ℂ)=2*(n:ℂ)+1 := by
    push_cast
    rfl
  simp only [Pi.pow_apply,agRational,agNext,ag_eval_sub,ag_eval_scale,
    ag_eval_mul M _ _ (t r) (w r) hcover,Polynomial.eval_C,ha,hder,hidx,hcast]
  simpa only [mul_assoc] using (ag_quotient_step_algebra (H.eval (t r))
    (agEval (agDelta M S R F) (t r) (w r))
    (H.derivative.eval (t r)*S.eval (t r)*w r)
    (agEval F (t r) (w r)) n hH)

noncomputable def agActual (V : ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0 => V
  | n+1 => deriv (agActual V n)

/-- Actual iterated derivatives on an open regular time domain. -/
theorem ag_actual_jets (M H S R : Polynomial ℂ) (F : agPair)
    (t w V : ℝ → ℂ) (U : Set ℝ) (hU : IsOpen U)
    (hcover : ∀ r ∈ U, (w r)^2=M.eval (t r))
    (hH : ∀ r ∈ U, H.eval (t r) ≠ 0)
    (ht : ∀ r ∈ U, HasDerivAt t (S.eval (t r)*w r/H.eval (t r)) r)
    (hw : ∀ r ∈ U, HasDerivAt w (R.eval (t r)/H.eval (t r)) r)
    (hV : ∀ r ∈ U, V r=agRational H F 1 (t r) (w r)) (n : ℕ) :
    ∀ r ∈ U, agActual V n r=agRational H (agNum M H S R F n) (2*n+1) (t r) (w r) := by
  induction n with
  | zero => exact hV
  | succ n ih =>
    intro r hr
    have hdt : H.eval (t r)*(S.eval (t r)*w r/H.eval (t r))=S.eval (t r)*w r := by
      field_simp [hH r hr]
    have hdw : H.eval (t r)*(R.eval (t r)/H.eval (t r))=R.eval (t r) := by
      field_simp [hH r hr]
    have hd := ag_rational_path_derivative M H S R (agNum M H S R F n) t w r _ _ n
      (ht r hr) (hw r hr) (hcover r hr) (hH r hr) hdt hdw
    have he : agActual V n =ᶠ[𝓝 r]
        (fun x => agRational H (agNum M H S R F n) (2*n+1) (t x) (w x)) := by
      filter_upwards [hU.mem_nhds hr] with x hx
      exact ih x hx
    exact (hd.congr_of_eventuallyEq he).deriv

noncomputable def agActualMon (V : ℝ → ℂ) : List ℕ → ℝ → ℂ
  | [] => fun _ => 1
  | j::js => fun r => agActual V j r*agActualMon V js r

theorem ag_actual_monomial (M H S R : Polynomial ℂ) (F : agPair) (V : ℝ → ℂ)
    (r : ℝ) (t w : ℂ) (hw : w^2=M.eval t)
    (hj : ∀ n, agActual V n r=agRational H (agNum M H S R F n) (2*n+1) t w)
    (js : List ℕ) :
    agActualMon V js r=agRational H (agMon M H S R F js) (agWeight js) t w := by
  induction js with
  | nil => simp [agActualMon,agRational,agMon,agEval,agWeight]
  | cons j js ih =>
    change agActual V j r*agActualMon V js r= _
    rw [hj,ih]
    have he : agWeight (j::js)=2*j+1+agWeight js := by simp [agWeight]; omega
    rw [he]
    simp only [agRational,agMon,ag_eval_mul M _ _ t w hw,pow_add]
    exact div_mul_div_comm _ _ _ _

/-- Clearing the denominator of an actual stationary equation gives the
polynomial pair used in the global obstruction, not a new hypothesis. -/
theorem ag_clear_actual_equation {ι : Type*} (M H S R : Polynomial ℂ) (F : agPair)
    (V : ℝ → ℂ) (r : ℝ) (t w : ℂ) (N : ℕ) (s : Finset ι)
    (js : ι → List ℕ) (c : ι → ℂ)
    (hw : w^2=M.eval t) (hh : H.eval t ≠ 0)
    (hj : ∀ n, agActual V n r=agRational H (agNum M H S R F n) (2*n+1) t w)
    (hweight : ∀ i ∈ s, (js i).length=0 ∧ (js i).sum=0 ∨
      (js i).length=1 ∧ (js i).sum<N ∨
      2≤(js i).length ∧ 2*(js i).length+(js i).sum≤2+N)
    (he : agActual V N r+∑ i ∈ s,c i*agActualMon V (js i) r=0) :
    agEval (agCleared M H S R F N s js c) t w=0 := by
  have h := congrArg (fun q : ℂ => (H.eval t)^(2*N+1)*q) he
  change (H.eval t)^(2*N+1)*(agActual V N r+∑ i ∈ s,c i*agActualMon V (js i) r)=_ at h
  rw [mul_add,Finset.mul_sum,mul_zero,hj] at h
  have hlead : (H.eval t)^(2*N+1)*agRational H (agNum M H S R F N) (2*N+1) t w =
      agEval (agNum M H S R F N) t w := by
    unfold agRational
    field_simp [pow_ne_zero (2*N+1) hh]
  rw [hlead] at h
  unfold agCleared
  rw [ag_eval_add,ag_eval_sum]
  have hsum : (∑ i ∈ s, agEval (agScale (Polynomial.C (c i)*H^(2*N+1-agWeight (js i)))
      (agMon M H S R F (js i))) t w)=
      ∑ i ∈ s, (H.eval t)^(2*N+1)*(c i*agActualMon V (js i) r) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [ag_eval_scale,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,
      ag_actual_monomial M H S R F V r t w hw hj]
    unfold agRational
    have hle := (ag_weight_gap N (js i) (hweight i hi)).le
    have hpow : (H.eval t)^(2*N+1)=(H.eval t)^(2*N+1-agWeight (js i))*(H.eval t)^(agWeight (js i)) := by
      rw [← pow_add,Nat.sub_add_cancel hle]
    rw [hpow]
    field_simp [pow_ne_zero (agWeight (js i)) hh]
  rw [hsum]
  exact h

/-- Physical global weighted obstruction on real time trajectories of the
reduced polynomial vector field. Infinite image and regularity refer to
one nonstationary open interval, not to the collision itself. -/
theorem ag_global_time_equation_obstruction {ι : Type*} (b g L C K : ℂ)
    (hb : b ≠ 0) (hg : g ≠ 0) (hC : C ≠ 0) (hb2 : b^2=1-4*g*L)
    (t w V : ℝ → ℂ) (U : Set ℝ) (hU : IsOpen U)
    (N : ℕ) (s : Finset ι) (js : ι → List ℕ) (c : ι → ℂ)
    (hweight : ∀ i ∈ s, (js i).length=0 ∧ (js i).sum=0 ∨
      (js i).length=1 ∧ (js i).sum<N ∨
      2≤(js i).length ∧ 2*(js i).length+(js i).sum≤2+N)
    (hi : (Set.range (fun r : U => t r)).Infinite)
    (hreg : ∀ r ∈ U, t r ≠ 0 ∧ (agH (4*g*C)).eval (t r) ≠ 0)
    (hcover : ∀ r ∈ U, (w r)^2=t r*(aaCoverNumerator ((b+1)/(4*g*b)) ((1-b)*C/b) K).eval (t r))
    (ht : ∀ r ∈ U, HasDerivAt t ((agS (4*g*C)).eval (t r)*w r/(agH (4*g*C)).eval (t r)) r)
    (hw : ∀ r ∈ U, HasDerivAt w ((agR (4*g*C) ((b+1)/(4*g*b)) ((1-b)*C/b) K).eval (t r)/(agH (4*g*C)).eval (t r)) r)
    (hV : ∀ r ∈ U, V r=agRational (agH (4*g*C)) (agF b g (4*g*C)) 1 (t r) (w r)) :
    ¬ ∀ r ∈ U, agActual V N r+∑ i ∈ s,c i*agActualMon V (js i) r=0 := by
  intro he
  let A := (b+1)/(4*g*b)
  let B := (1-b)*C/b
  let D := 4*g*C
  let M := Polynomial.X*aaCoverNumerator A B K
  let H := agH D
  let S := agS D
  let R := agR D A B K
  let F := agF b g D
  have hm : ∀ r ∈ U, (w r)^2=M.eval (t r) := by
    intro r hr
    simpa [M,Polynomial.eval_mul,Polynomial.eval_X,A,B] using hcover r hr
  have hH : ∀ r ∈ U, H.eval (t r) ≠ 0 := fun r hr => (hreg r hr).2
  have hj := ag_actual_jets M H S R F t w V U hU hm hH ht hw hV
  apply ag_physical_global_obstruction b g L C K hb hg hC hb2 N s js c hweight
  apply hi.mono
  intro x hx
  obtain ⟨r,rfl⟩ := hx
  exact ⟨w r,(hreg r r.property).1,hcover r r.property,
    ag_clear_actual_equation M H S R F V r (t r) (w r) N s js c
      (hm r r.property) (hH r r.property) (fun n => hj n r r.property) hweight (he r r.property)⟩

/-! Connection to the original reduced FLRW profile. No complex-time
analytic continuation is needed in the global polynomial argument. -/

theorem ag_conic_path_derivative (g L C K : ℂ) (u z : ℝ → ℂ)
    (U : Set ℝ) (hU : IsOpen U) (r : ℝ) (du dz : ℂ) (hr : r ∈ U)
    (hu : HasDerivAt u du r) (hz : HasDerivAt z dz r)
    (hf : ∀ x ∈ U, g*((z x)^2+K)^2-u x*((z x)^2+K)+L*(u x)^2+C=0) :
    (2*L*u r-(z r)^2-K)*du+(2*g*((z r)^2+K)-u r)*(2*z r*dz)=0 := by
  let v := fun x => (z x)^2+K
  have hv : HasDerivAt v (2*z r*dz) r := by
    have hh := (hz.pow 2).add_const K
    simpa [v,Pi.pow_apply] using hh
  have hh := ((((hasDerivAt_const r g).mul (hv.pow 2)).sub (hu.mul hv)).add
    ((hasDerivAt_const r L).mul (hu.pow 2))).add (hasDerivAt_const r C)
  have he : ((fun _ : ℝ => g)*v^2-u*v+(fun _ : ℝ => L)*u^2+(fun _ : ℝ => C)) =
      (fun x => g*((z x)^2+K)^2-u x*((z x)^2+K)+L*(u x)^2+C) := by
    funext x
    rfl
  rw [he] at hh
  have he' : (fun _ : ℝ => (0:ℂ)) =ᶠ[𝓝 r]
      (fun x => g*((z x)^2+K)^2-u x*((z x)^2+K)+L*(u x)^2+C) := by
    filter_upwards [hU.mem_nhds hr] with x hx
    exact (hf x hx).symm
  have hzero := (hh.congr_of_eventuallyEq he').unique (hasDerivAt_const r (0:ℂ))
  norm_num [v,Pi.mul_apply,Pi.pow_apply,Pi.add_apply,Pi.sub_apply] at hzero
  linear_combination hzero

/-- Values of the physical denominator and velocity numerator. -/
theorem ag_physical_parameter_values (b g C u W t : ℂ)
    (he : t=W+b*u) (hc : W^2=b^2*u^2-4*g*C) :
    (agH (4*g*C)).eval t=2*t^2*W ∧ (agS (4*g*C)).eval t=4*b*t^2*u := by
  have hp := v_conic_parameter_product b g C u W hc
  have hp' : t*(b*u-W)=4*g*C := by rwa [← he] at hp
  have hm : t^2-4*g*C=2*t*W := by linear_combination t*he+hp'
  have ha : t^2+4*g*C=2*b*t*u := by linear_combination t*he-hp'
  constructor
  · simp only [agH,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_C]
    rw [hm]
    ring
  · simp only [agS,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_C]
    rw [ha]
    ring

/-- Physical potential is the rational function used as initial numerator.
This is an equality, not a new integrability ansatz. -/
theorem ag_physical_potential_value (b g C u W t w V : ℂ)
    (hb : b ≠ 0) (hg : g ≠ 0) (ht : t ≠ 0) (hW : W ≠ 0)
    (he : t=W+b*u) (hc : W^2=b^2*u^2-4*g*C)
    (hV : W*(g*V-u)=b^2*u^2-2*g*C) :
    V=agRational (agH (4*g*C)) (agF b g (4*g*C)) 1 t w := by
  obtain ⟨hH,_⟩ := ag_physical_parameter_values b g C u W t he hc
  have hJ : t^2-4*g*C=2*t*W := by
    have hp := v_conic_parameter_product b g C u W hc
    rw [← he] at hp
    linear_combination t*he+hp
  have hU : t^2+4*g*C=2*b*t*u := by
    have hp := v_conic_parameter_product b g C u W hc
    rw [← he] at hp
    linear_combination t*he-hp
  have hF : agEval (agF b g (4*g*C)) t w=2*t^2*W*V := by
    simp only [agEval,agF,Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,
      Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C,Polynomial.eval_zero,mul_zero,add_zero]
    rw [hU,hJ]
    have h4 : t^4+(4*g*C)^2=4*b^2*t^2*u^2-8*g*C*t^2 := by
      linear_combination (t^2+4*g*C+2*b*t*u)*hU
    rw [h4]
    have hcalc : (1/(2*b*g))*(2*b*t*u)*(2*t*W)+
        (1/(2*g))*(4*b^2*t^2*u^2-8*g*C*t^2) =
        (2*t^2/g)*(u*W+b^2*u^2-2*g*C) := by
      field_simp [hb,hg]
      ring
    rw [hcalc]
    have hN : u*W+b^2*u^2-2*g*C=g*W*V := by linear_combination -hV
    rw [hN]
    field_simp [hg]
  unfold agRational
  rw [pow_one,hF,hH]
  apply (eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 ht)) hW)).2
  ring

/-- Derivative of the polynomial double cover along a regular path. -/
theorem ag_cover_path_derivative (M : Polynomial ℂ) (t w : ℝ → ℂ)
    (U : Set ℝ) (hU : IsOpen U) (r : ℝ) (dt dw : ℂ) (hr : r∈U)
    (ht : HasDerivAt t dt r) (hw : HasDerivAt w dw r)
    (hc : ∀ x∈U, (w x)^2=M.eval (t x)) : 2*w r*dw=M.derivative.eval (t r)*dt := by
  have h1 : HasDerivAt (fun x => (w x)^2) (2*w r*dw) r := by
    have hh := hw.pow 2
    have he : w^2=(fun x => (w x)^2) := by funext x; rfl
    rw [he] at hh
    simpa using hh
  have h2 : HasDerivAt (fun x => M.eval (t x)) (M.derivative.eval (t r)*dt) r :=
    (M.hasDerivAt (t r)).comp r ht
  have he : (fun x => (w x)^2) =ᶠ[𝓝 r] (fun x => M.eval (t x)) := by
    filter_upwards [hU.mem_nhds hr] with x hx
    exact hc x hx
  exact h1.unique (h2.congr_of_eventuallyEq he)

/-- The second component of the scaled polynomial vector field is exactly
half the base velocity coefficient times the derivative of the cover. -/
theorem ag_velocity_polynomial_identity (D A B K t : ℂ) :
    2*(agR D A B K).eval t=(agS D).eval t*(Polynomial.X*aaCoverNumerator A B K).derivative.eval t := by
  simp [agR,agS,aaCoverNumerator,Polynomial.derivative_mul,Polynomial.derivative_add,
    Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C,Polynomial.eval_monomial]
  ring

/-- Global EBOT spectral theorem for the original reduced conic on a
nonstationary regular time interval. V=z'+z²+K. All transformed velocity
and potential equations are derived from the original constraint.
The stationary hierarchy's weight statement is a separate mathematical
input, not a claim about the full coupled semiclassical tensor operator. -/
theorem ag_ebot_global_spectral_rigidity {ι : Type*} (b g L C K : ℂ)
    (hb : b ≠ 0) (hg : g ≠ 0) (hC : C ≠ 0) (hb2 : b^2=1-4*g*L)
    (u z V : ℝ → ℂ) (U : Set ℝ) (hU : IsOpen U)
    (N : ℕ) (s : Finset ι) (js : ι → List ℕ) (c : ι → ℂ)
    (hweight : ∀ i ∈ s, (js i).length=0 ∧ (js i).sum=0 ∨
      (js i).length=1 ∧ (js i).sum<N ∨
      2≤(js i).length ∧ 2*(js i).length+(js i).sum≤2+N)
    (hi : (Set.range (fun r : U => u r)).Infinite)
    (hreg : ∀ r∈U, u r ≠ 0 ∧ z r ≠ 0)
    (hcon : ∀ r∈U, g*((z r)^2+K)^2-u r*((z r)^2+K)+L*(u r)^2+C=0)
    (hu : ∀ r∈U, HasDerivAt u (2*u r*z r) r)
    (hz : ∀ r∈U, HasDerivAt z (V r-(z r)^2-K) r) :
    ¬ ∀ r∈U, agActual V N r+∑ i ∈ s,c i*agActualMon V (js i) r=0 := by
  let W : ℝ → ℂ := fun r => 2*g*((z r)^2+K)-u r
  let t : ℝ → ℂ := fun r => W r+b*u r
  let w : ℝ → ℂ := fun r => t r*z r
  let A := (b+1)/(4*g*b)
  let B := (1-b)*C/b
  let D := 4*g*C
  let M := Polynomial.X*aaCoverNumerator A B K
  let H := agH D
  let S := agS D
  let R := agR D A B K
  let F := agF b g D
  let dz := fun r => V r-(z r)^2-K
  let du := fun r => 2*u r*z r
  let dW := fun r => 4*g*z r*dz r-du r
  let dt := fun r => dW r+b*du r
  let dw := fun r => dt r*z r+t r*dz r
  have hcenter (r : ℝ) (hr : r∈U) : (W r)^2=b^2*(u r)^2-D := by
    simpa [W,D,hb2] using r_complex_centered g L C K (u r) (z r) (hcon r hr)
  have hdiff (r : ℝ) (hr : r∈U) :
      (2*L*u r-(z r)^2-K)*du r+W r*(2*z r*dz r)=0 :=
    ag_conic_path_derivative g L C K u z U hU r _ _ hr (hu r hr) (hz r hr) hcon
  have hWd (r : ℝ) (hr : r∈U) : W r*dW r=b^2*u r*du r := by
    have h := hdiff r hr
    dsimp [dW,W] at h ⊢
    rw [hb2]
    linear_combination 2*g*h
  have hW0 (r : ℝ) (hr : r∈U) : W r ≠ 0 := by
    intro h0
    have he := hWd r hr
    rw [h0,zero_mul] at he
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hb) (hreg r hr).1)
      (mul_ne_zero (mul_ne_zero (by norm_num) (hreg r hr).1) (hreg r hr).2) he.symm
  have ht0 (r : ℝ) (hr : r∈U) : t r ≠ 0 :=
    v_conic_parameter_nonzero b g C (u r) (W r) hg hC (hcenter r hr)
  have hw0 (r : ℝ) (hr : r∈U) : w r ≠ 0 := mul_ne_zero (ht0 r hr) (hreg r hr).2
  have hvalues (r : ℝ) (hr : r∈U) : H.eval (t r)=2*(t r)^2*W r ∧
      S.eval (t r)=4*b*(t r)^2*u r :=
    ag_physical_parameter_values b g C (u r) (W r) (t r) rfl (hcenter r hr)
  have hH (r : ℝ) (hr : r∈U) : H.eval (t r) ≠ 0 := by
    rw [(hvalues r hr).1]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 (ht0 r hr))) (hW0 r hr)
  have hcover (r : ℝ) (hr : r∈U) : (w r)^2=t r*(aaCoverNumerator A B K).eval (t r) :=
    ag_physical_cover b g C K (u r) (W r) (t r) (z r) hb hg (ht0 r hr) rfl (hcenter r hr) rfl
  have hm (r : ℝ) (hr : r∈U) : (w r)^2=M.eval (t r) := by
    simpa [M,Polynomial.eval_mul,Polynomial.eval_X] using hcover r hr
  have htder (r : ℝ) (hr : r∈U) : HasDerivAt t (dt r) r := by
    have hWder : HasDerivAt W (dW r) r := by
      have hv : HasDerivAt (fun x => (z x)^2+K) (2*z r*dz r) r := by
        simpa [Pi.pow_apply,dz] using ((hz r hr).pow 2).add_const K
      have h := ((hasDerivAt_const r (2*g)).mul hv).sub (hu r hr)
      have he : (fun _ : ℝ => 2*g)*(fun x => (z x)^2+K)-u=W := by funext x; rfl
      rw [he] at h
      apply h.congr_deriv
      simp
      dsimp [dW,dz,du]
      ring
    have h := hWder.add ((hasDerivAt_const r b).mul (hu r hr))
    have he : W+(fun _ : ℝ => b)*u=t := by funext x; rfl
    rw [he] at h
    apply h.congr_deriv
    simp [dt,du]
  have hwder (r : ℝ) (hr : r∈U) : HasDerivAt w (dw r) r := by
    have h := (htder r hr).mul (hz r hr)
    have he : t*z=w := by funext x; rfl
    rw [he] at h
    apply h.congr_deriv
    dsimp [dw,dz]
  have hdt (r : ℝ) (hr : r∈U) : H.eval (t r)*dt r=S.eval (t r)*w r := by
    have hp := aa_base_time_jet b (u r) (W r) (t r) (z r) (du r) (dW r) (dt r)
      rfl rfl (hWd r hr) rfl
    rw [(hvalues r hr).1,(hvalues r hr).2]
    dsimp only [w]
    linear_combination 2*(t r)^2*hp
  have hdw (r : ℝ) (hr : r∈U) : H.eval (t r)*dw r=R.eval (t r) := by
    have hd := ag_cover_path_derivative M t w U hU r _ _ hr (htder r hr) (hwder r hr) hm
    have hR : 2*R.eval (t r)=S.eval (t r)*M.derivative.eval (t r) :=
      ag_velocity_polynomial_identity D A B K (t r)
    have he : (2*w r)*(H.eval (t r)*dw r-R.eval (t r))=0 := by
      linear_combination H.eval (t r)*hd+M.derivative.eval (t r)*hdt r hr-w r*hR
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (hw0 r hr)))
  have hV (r : ℝ) (hr : r∈U) : V r=agRational H F 1 (t r) (w r) := by
    have h := r_complex_tensor_centered g L C K (u r) (z r) (du r) (dz r) (V r)
      (hcon r hr) (hreg r hr).2 rfl rfl (hdiff r hr)
    apply ag_physical_potential_value b g C (u r) (W r) (t r) (w r) (V r)
      hb hg (ht0 r hr) (hW0 r hr) rfl (hcenter r hr)
    simpa [W,hb2] using h
  have hti : (Set.range (fun r : U => t r)).Infinite := by
    intro hfin
    apply hi
    apply (hfin.image (fun q : ℂ => (q+D/q)/(2*b))).subset
    intro x hx
    obtain ⟨r,rfl⟩ := hx
    exact ⟨t r,⟨r,rfl⟩,((v_conic_parameter_inverse b g C (u r) (W r) (t r)
      hb (ht0 r r.property) rfl (hcenter r r.property)).1).symm⟩
  apply ag_global_time_equation_obstruction b g L C K hb hg hC hb2 t w V U hU N s js c hweight hti
  · intro r hr
    exact ⟨ht0 r hr,hH r hr⟩
  · exact hcover
  · intro r hr
    apply (htder r hr).congr_deriv
    apply (eq_div_iff (hH r hr)).2
    linear_combination hdt r hr
  · intro r hr
    apply (hwder r hr).congr_deriv
    apply (eq_div_iff (hH r hr)).2
    linear_combination hdw r hr
  · exact hV

/-! AH. Concrete nonlocality and renormalization invariance of the
specified vacuum contribution. No assumptions about arbitrary state
variations, contact terms or the full distributional operator. -/

theorem ah_tail_negative_near_zero (k : ℝ) :
    ∃ ε > 0, ∀ r ∈ Set.Ioo 0 ε, xTensorTail k r < 0 := by
  let F : ℝ → ℝ := fun r => 16*((k^2*r^2-3)*Real.cos (k*r)-3*k*r*Real.sin (k*r))
  have hc : Continuous F := by dsimp [F]; fun_prop
  have h0 : F 0 < 0 := by norm_num [F]
  have he : ∀ᶠ r in 𝓝 (0:ℝ), F r < 0 :=
    hc.continuousAt.eventually_lt (continuousAt_const : ContinuousAt (fun _ : ℝ => (0:ℝ)) 0) h0
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨ε,hε,?_⟩
  intro r hr
  have hmem : r ∈ Metric.ball (0:ℝ) ε := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hr.1]
    exact hr.2
  exact div_neg_of_neg_of_pos (hball hmem) (pow_pos hr.1 5)

/-- Every momentum has a separated history with a nonzero response;
there is no postulated sign restriction on the chosen physical kernel. -/
theorem ah_history_witness_all_momenta (k : ℝ) :
    ∃ a b : ℝ, 0<a ∧ a<b ∧
      abHistoryBump a b =ᶠ[𝓝 (0:ℝ)] (fun _ => 0) ∧
      (∫ r in a..b, xTensorTail k r*abHistoryBump a b r) ≠ 0 := by
  obtain ⟨ε,hε,he⟩ := ah_tail_negative_near_zero k
  have ha : 0<ε/3 := by positivity
  have hab : ε/3<2*ε/3 := by linarith
  refine ⟨ε/3,2*ε/3,ha,hab,ab_history_bump_germ_zero _ _ ha hab,?_⟩
  apply ab_history_response_nonzero k _ _ ha hab
  intro r hr
  exact he r ⟨lt_trans ha hr.1,by linarith [hr.2]⟩

theorem ah_history_operator_not_local (k : ℝ) :
    ∃ a b : ℝ, 0<a ∧ a<b ∧
      ¬ ∀ f g : ℝ → ℝ, f =ᶠ[𝓝 (0:ℝ)] g →
        (∫ r in a..b, xTensorTail k r*f r)=(∫ r in a..b, xTensorTail k r*g r) := by
  obtain ⟨a,b,ha,hab,hg,hn⟩ := ah_history_witness_all_momenta k
  refine ⟨a,b,ha,hab,?_⟩
  intro h
  apply hn
  simpa using h (abHistoryBump a b) (fun _ => 0) hg

/-- The actual flat inverse response, including its zero-frequency value,
is invariant under the prescribed running Weyl counterterm. -/
theorem ah_inverse_scale_invariant (κ b α μ ν x : ℝ) (hμ : 0<μ) (hν : 0<ν) :
    zFlatInverse κ b (α+b*Real.log (ν^2/μ^2)) ν x=zFlatInverse κ b α μ x := by
  by_cases hx : x=0
  · simp [hx,z_null_tensor_mode]
  · have h := y_renormalized_symbol_invariant b α μ ν x hμ hν hx
    unfold zFlatInverse
    push_cast at h ⊢
    linear_combination (κ:ℂ)*h

/-! AI. Real exponential modes at arbitrary momentum of the specified
flat inverse symbol; no claim about complex modes or full FLRW stability. -/

theorem ai_laplace_strict_increase (κ b ys x y : ℝ) (hκ : 0<κ) (hb : 0<b)
    (hs : 0<ys) (hx : ys≤x) (hxy : x<y) :
    zLaplaceFactor κ b ys x<zLaplaceFactor κ b ys y := by
  have hx0 : 0<x := lt_of_lt_of_le hs hx
  have hy0 : 0<y := lt_trans hx0 hxy
  have hn : x/y ≠ 1 := by
    intro he
    have h := (div_eq_iff (ne_of_gt hy0)).mp he
    linarith
  have h := Real.log_lt_sub_one_of_pos (div_pos hx0 hy0) hn
  have hlog : Real.log (x/y)=Real.log (x/ys)-Real.log (y/ys) := by
    rw [Real.log_div (ne_of_gt hx0) (ne_of_gt hy0),Real.log_div (ne_of_gt hx0) (ne_of_gt hs),
      Real.log_div (ne_of_gt hy0) (ne_of_gt hs)]
    ring
  rw [hlog] at h
  have h1 := mul_lt_mul_of_pos_right h hy0
  have hright : (x/y-1)*y=x-y := by
    rw [sub_mul,div_mul_cancel₀ _ (ne_of_gt hy0),one_mul]
  rw [sub_mul,hright] at h1
  have hl : 0≤Real.log (x/ys) := Real.log_nonneg ((le_div_iff₀ hs).2 (by simpa using hx))
  have h2 : 0≤(y-x)*Real.log (x/ys) := mul_nonneg (sub_nonneg.mpr hxy.le) hl
  have h3 : x*(Real.log (x/ys)-1)<y*(Real.log (y/ys)-1) := by
    nlinarith only [h1,h2]
  have h4 := mul_lt_mul_of_pos_left h3 (show 0<2*κ*b by positivity)
  unfold zLaplaceFactor
  nlinarith only [h4]

/-- Above the minimum, a positive growth rate exists iff the value
at the momentum threshold is strictly negative. -/
theorem ai_high_momentum_growth_iff (κ b α μ k : ℝ)
    (hκ : 0<κ) (hb : 0<b) (hμ : 0<μ) (hk : zLaplaceScale b α μ≤k^2) :
    (∃ σ : ℝ, 0<σ ∧ zFlatInverse κ b α μ (-(σ^2+k^2))=0) ↔
      zLaplaceFactor κ b (zLaplaceScale b α μ) (k^2)<0 := by
  let ys := zLaplaceScale b α μ
  have hs : 0<ys := z_laplace_scale_positive b α μ hμ
  have hk0 : 0<k^2 := lt_of_lt_of_le hs hk
  constructor
  · rintro ⟨σ,hσ,he⟩
    have hy : k^2<σ^2+k^2 := by linarith only [pow_pos hσ 2]
    have hy0 := lt_trans hk0 hy
    rw [z_flat_inverse_spacelike_factor κ b α μ _ (ne_of_gt hb) hμ hy0] at he
    have he' : (σ^2+k^2)/2*zLaplaceFactor κ b ys (σ^2+k^2)=0 := by exact_mod_cast he
    have hf := (mul_eq_zero.mp he').resolve_left (div_ne_zero (ne_of_gt hy0) (by norm_num))
    have h := ai_laplace_strict_increase κ b ys (k^2) (σ^2+k^2) hκ hb hs hk hy
    rw [hf] at h
    exact h
  · intro hneg
    let upper := max (k^2+1) (Real.exp 1*ys)
    have hab : k^2<upper := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hpos := ac_large_laplace_positive κ b ys upper hκ hb hs (le_max_right _ _)
    obtain ⟨y,hy,hzero⟩ := intermediate_value_Icc hab.le
      (af_laplace_continuous_positive κ b ys (k^2) upper hk0 hs)
      (show (0:ℝ) ∈ Set.Icc (zLaplaceFactor κ b ys (k^2)) (zLaplaceFactor κ b ys upper) from
        ⟨hneg.le,hpos.le⟩)
    have hgt : k^2<y := by
      refine lt_of_le_of_ne hy.1 ?_
      intro he
      rw [← he] at hzero
      exact (ne_of_lt hneg) hzero
    have hd : 0<y-k^2 := sub_pos.mpr hgt
    refine ⟨Real.sqrt (y-k^2),Real.sqrt_pos.2 hd,?_⟩
    have hsum : (Real.sqrt (y-k^2))^2+k^2=y := by rw [Real.sq_sqrt hd.le]; ring
    rw [hsum,z_flat_inverse_spacelike_factor κ b α μ y (ne_of_gt hb) hμ (lt_trans hk0 hgt)]
    change (((y/2*zLaplaceFactor κ b ys y:ℝ):ℂ))=0
    rw [hzero,mul_zero,Complex.ofReal_zero]

/-- Exact criterion for positive real exponential rates at every momentum.
The cutoff condition is separate from mathematical root existence. -/
theorem ai_all_momentum_real_growth_iff (κ b α μ k : ℝ)
    (hκ : 0<κ) (hb : 0<b) (hμ : 0<μ) :
    (∃ σ : ℝ, 0<σ ∧ zFlatInverse κ b α μ (-(σ^2+k^2))=0) ↔
      (if k^2<zLaplaceScale b α μ then 1≤2*κ*b*zLaplaceScale b α μ
        else zLaplaceFactor κ b (zLaplaceScale b α μ) (k^2)<0) := by
  split_ifs with hk
  · exact af_low_momentum_growth_iff κ b α μ k hκ hb hμ hk
  · exact ai_high_momentum_growth_iff κ b α μ k hκ hb hμ (le_of_not_gt hk)



/-! AJ. All-order grading of the normalized Gel'fand--Dikii recurrence.
The normalization is R=1+sum f_j q^j, with
R²=1+q(2 R R''-(R')²-4 V R²). Thus f_1=-2V.
Lists represent actual differential polynomials, retaining repeated terms
and coefficients (no quotient or cancellation is required for the proof).
The standard equivalence with the stationary KdV/Lax hierarchy is an
external classical theorem, not a new axiom of this file. -/

abbrev ajPoly := List (ℂ × List ℕ)

def ajDMon : List ℕ → List (List ℕ)
  | [] => []
  | j :: js => ((j+1) :: js) :: (ajDMon js).map (fun ks => j :: ks)

noncomputable def ajDiff (p : ajPoly) : ajPoly :=
  p.flatMap (fun x => (ajDMon x.2).map (fun js => (x.1,js)))

noncomputable def ajProd (p q : ajPoly) : ajPoly :=
  p.flatMap (fun x => q.map (fun y => (x.1*y.1,x.2++y.2)))

noncomputable def ajScale (c : ℂ) (p : ajPoly) : ajPoly :=
  p.map (fun x => (c*x.1,x.2))

def ajGrade (k m : ℕ) (p : ajPoly) : Prop :=
  ∀ x ∈ p, k ≤ x.2.length ∧ 2*x.2.length+x.2.sum=m

theorem aj_dmon_stats (js ks : List ℕ) (h : ks ∈ ajDMon js) :
    ks.length=js.length ∧ ks.sum=js.sum+1 := by
  induction js generalizing ks with
  | nil => simp [ajDMon] at h
  | cons j js ih =>
    simp only [ajDMon,List.mem_cons,List.mem_map] at h
    rcases h with h | ⟨ls,hl,rfl⟩
    · subst ks
      constructor
      · rfl
      · change (j+1)+js.sum=j+js.sum+1
        omega
    · obtain ⟨h₁,h₂⟩ := ih ls hl
      simp only [List.length_cons,List.sum_cons]
      omega

theorem aj_grade_append (k m : ℕ) (p q : ajPoly)
    (hp : ajGrade k m p) (hq : ajGrade k m q) : ajGrade k m (p++q) := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact hp x h
  · exact hq x h

theorem aj_grade_weaken (k l m : ℕ) (p : ajPoly) (hkl : k≤l)
    (hp : ajGrade l m p) : ajGrade k m p := by
  intro x hx
  exact ⟨le_trans hkl (hp x hx).1,(hp x hx).2⟩

theorem aj_grade_scale (k m : ℕ) (c : ℂ) (p : ajPoly)
    (hp : ajGrade k m p) : ajGrade k m (ajScale c p) := by
  intro x hx
  unfold ajScale at hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  exact hp y hy

theorem aj_grade_prod (k l m n : ℕ) (p q : ajPoly)
    (hp : ajGrade k m p) (hq : ajGrade l n q) :
    ajGrade (k+l) (m+n) (ajProd p q) := by
  intro x hx
  unfold ajProd at hx
  obtain ⟨y,hy,hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
  obtain ⟨hy₁,hy₂⟩ := hp y hy
  obtain ⟨hz₁,hz₂⟩ := hq z hz
  change k+l ≤ (y.2++z.2).length ∧ 2*(y.2++z.2).length+(y.2++z.2).sum=m+n
  rw [List.length_append,List.sum_append]
  omega

theorem aj_grade_diff (k m : ℕ) (p : ajPoly) (hp : ajGrade k m p) :
    ajGrade k (m+1) (ajDiff p) := by
  intro x hx
  unfold ajDiff at hx
  obtain ⟨y,hy,hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨js,hjs,rfl⟩ := List.mem_map.mp hx
  obtain ⟨hl,hs⟩ := aj_dmon_stats y.2 js hjs
  obtain ⟨hy₁,hy₂⟩ := hp y hy
  change k≤js.length ∧ 2*js.length+js.sum=m+1
  omega

theorem aj_grade_flatMap (k m : ℕ) (is : List ℕ) (f : ℕ → ajPoly)
    (h : ∀ i ∈ is, ajGrade k m (f i)) : ajGrade k m (is.flatMap f) := by
  intro x hx
  obtain ⟨i,hi,hx⟩ := List.mem_flatMap.mp hx
  exact h i hi x hx

theorem aj_diff_cons_linear (c : ℂ) (j : ℕ) (p : ajPoly) :
    ajDiff ((c,[j])::p)=(c,[j+1])::ajDiff p := by
  rfl

theorem aj_grade_linear (j : ℕ) (c : ℂ) : ajGrade 1 (j+2) [(c,[j])] := by
  intro x hx
  have h : x=(c,[j]) := by simpa using hx
  subst x
  simp only [List.length_cons,List.length_nil,List.sum_cons,List.sum_nil]
  omega

noncomputable def ajV : ajPoly := [(1,[0])]

/-- Coefficients other than the two derivatives of f_(n+1) in f_(n+2).
The three inner products come from RR'', (R')², and VR²; the final
convolution comes from R² on the left hand side. -/
noncomputable def ajRest (n : ℕ) (f : ℕ → ajPoly) : ajPoly :=
  (ajScale (-4) (ajProd ajV (f (n+1))) ++
  (List.range n).flatMap (fun i =>
    (ajProd (f (i+1)) (ajDiff (ajDiff (f (n-i)))) ++
    ajScale (-(1:ℂ)/2) (ajProd (ajDiff (f (i+1))) (ajDiff (f (n-i))))) ++
    ajScale (-2) (ajProd ajV (ajProd (f (i+1)) (f (n-i)))))) ++
  (List.range (n+1)).flatMap (fun i =>
    ajScale (-(1:ℂ)/2) (ajProd (f (i+1)) (f (n+1-i))))

noncomputable def ajStep (n : ℕ) (f : ℕ → ajPoly) : ajPoly :=
  ajDiff (ajDiff (f (n+1))) ++ ajRest n f

/-- The normalized coefficient recursion is well-founded: every referenced
coefficient has strictly smaller index. -/
noncomputable def ajGD : ℕ → ajPoly
  | 0 => [(1,[])]
  | 1 => [(-2,[0])]
  | n+2 => ajStep n (fun i => if _h : i<n+2 then ajGD i else [])
termination_by n => n
decreasing_by omega

theorem aj_rest_grade (n : ℕ) (f : ℕ → ajPoly)
    (hf : ∀ i, 0 < i → i≤n+1 → ajGrade 1 (2*i) (f i)) :
    ajGrade 2 (2*(n+2)) (ajRest n f) := by
  have hV : ajGrade 1 2 ajV := by simpa [ajV] using aj_grade_linear 0 (1:ℂ)
  unfold ajRest
  apply aj_grade_append
  · apply aj_grade_append
    · apply aj_grade_scale
      have h := aj_grade_prod 1 1 2 (2*(n+1)) ajV (f (n+1)) hV (hf _ (by omega) (by omega))
      convert h using 1 ; omega
    · apply aj_grade_flatMap
      intro i hi
      have hin := List.mem_range.mp hi
      have h₁ := hf (i+1) (by omega) (by omega)
      have h₂ := hf (n-i) (by omega) (by omega)
      have hd₁ := aj_grade_diff _ _ _ h₁
      have hd₂ := aj_grade_diff _ _ _ h₂
      have hdd₂ := aj_grade_diff _ _ _ hd₂
      apply aj_grade_append
      · apply aj_grade_append
        · have h := aj_grade_prod _ _ _ _ _ _ h₁ hdd₂
          convert h using 1 ; omega
        · apply aj_grade_scale
          have h := aj_grade_prod _ _ _ _ _ _ hd₁ hd₂
          convert h using 1 ; omega
      · apply aj_grade_scale
        have hp := aj_grade_prod _ _ _ _ _ _ h₁ h₂
        have h := aj_grade_prod _ _ _ _ _ _ hV hp
        have h' := aj_grade_weaken 2 3 _ _ (by omega) h
        convert h' using 1 ; omega
  · apply aj_grade_flatMap
    intro i hi
    have hin := List.mem_range.mp hi
    apply aj_grade_scale
    have h := aj_grade_prod _ _ _ _ _ _ (hf (i+1) (by omega) (by omega))
      (hf (n+1-i) (by omega) (by omega))
    convert h using 1 ; omega

/-- Every positive-order coefficient has exactly one syntactic linear term,
with nonzero coefficient -2 and the correct highest derivative; all other
terms are homogeneous nonlinear differential monomials. -/
theorem aj_gd_normal (n : ℕ) (hn : 0<n) :
    ∃ p : ajPoly, ajGD n=(-2,[2*n-2])::p ∧ ajGrade 2 (2*n) p := by
  revert hn
  induction n using Nat.strong_induction_on
  rename_i n ih
  intro hn
  by_cases h1 : n=1
  · subst n
    refine ⟨[],?_,?_⟩
    · simp [ajGD]
    · intro x hx
      simp at hx
  · obtain ⟨k,rfl⟩ : ∃ k : ℕ, n=k+2 := ⟨n-2,by omega⟩
    let f : ℕ → ajPoly := fun i => if _h : i<k+2 then ajGD i else []
    have hfn (i : ℕ) (hi : i≤k+1) : f i=ajGD i := by
      have he : i<k+2 := by omega
      simp [f,he]
    have hf (i : ℕ) (hi : 0 < i) (hil : i≤k+1) : ajGrade 1 (2*i) (f i) := by
      obtain ⟨p,hp,hg⟩ := ih i (by omega) hi
      rw [hfn i hil,hp]
      have hh := aj_grade_linear (2*i-2) (-2:ℂ)
      have hl : 2*i-2+2=2*i := by omega
      rw [hl] at hh
      exact aj_grade_append _ _ [(-2,[2*i-2])] p hh (aj_grade_weaken 1 2 _ _ (by omega) hg)
    obtain ⟨p,hp,hg⟩ := ih (k+1) (by omega) (by omega)
    refine ⟨ajDiff (ajDiff p) ++ ajRest k f,?_,?_⟩
    · rw [ajGD]
      change ajStep k f = _
      unfold ajStep
      rw [hfn (k+1) (by omega),hp,aj_diff_cons_linear,aj_diff_cons_linear]
      have he : 2*(k+1)-2+1+1=2*(k+2)-2 := by omega
      simp only [List.cons_append,he]
    · apply aj_grade_append
      · have h := aj_grade_diff _ _ _ (aj_grade_diff _ _ _ hg)
        convert h using 1 ; omega
      · exact aj_rest_grade k f hf

theorem aj_gd_flow_normal (n : ℕ) (hn : 0<n) :
    ∃ p : ajPoly, ajDiff (ajGD n)=(-2,[2*n-1])::p ∧ ajGrade 2 (2*n+1) p := by
  obtain ⟨p,hp,hg⟩ := aj_gd_normal n hn
  refine ⟨ajDiff p,?_,aj_grade_diff _ _ _ hg⟩
  rw [hp,aj_diff_cons_linear]
  have he : 2*n-2+1=2*n-1 := by omega
  rw [he]

theorem aj_nonlinear_flow_weight (n : ℕ) (p : ajPoly)
    (hg : ajGrade 2 (2*n+1) p) (x : ℂ × List ℕ) (hx : x∈p) :
    2≤x.2.length ∧ 2*x.2.length+x.2.sum≤2+(2*n-1) := by
  obtain ⟨h₁,h₂⟩ := hg x hx
  exact ⟨h₁,by omega⟩

/-- Arbitrary lower homogeneous hierarchy levels, including their nonlinear
terms, satisfy the weight condition of the global obstruction. -/
theorem aj_lower_flow_weight (m n : ℕ) (hm : 0 < m) (hmn : m < n)
    (x : ℂ × List ℕ) (hx : x∈ajDiff (ajGD m)) :
    (x.2.length=1 ∧ x.2.sum<2*n-1) ∨
    (2≤x.2.length ∧ 2*x.2.length+x.2.sum≤2+(2*n-1)) := by
  obtain ⟨p,hp,hg⟩ := aj_gd_flow_normal m hm
  rw [hp] at hx
  rcases List.mem_cons.mp hx with h | h
  · subst x
    left
    simp only [List.length_cons,List.length_nil,List.sum_cons,List.sum_nil,add_zero]
    exact ⟨True.intro, by omega⟩
  · right
    obtain ⟨h₁,h₂⟩ := hg x h
    exact ⟨h₁,by omega⟩

/-! AK. Constructive real nonstationary solution in the nondegenerate
reduced model (g,L,C,K)=(1,1/8,1,0). A globally clipped positive speed is
used only to construct a global inverse clock. On an open neighborhood of
the initial point the clipping is inactive, so the local trajectory solves
the original, unmodified constraint. This is not a construction of a
Hadamard state or a solution of the general higher-derivative theory. -/
open MeasureTheory

noncomputable def akZ (u : ℝ) : ℝ := Real.sqrt ((u-Real.sqrt (u^2/2-4))/2)
noncomputable def akSpeed (u : ℝ) : ℝ := max 1 (min 16 (2*u*akZ u))
noncomputable def akClock (x : ℝ) : ℝ := ∫ t in (0:ℝ)..x, (akSpeed (t+4))⁻¹

theorem ak_z_initial : akZ 4=1 := by
  have h : Real.sqrt ((4:ℝ)^2/2-4)=2 := by norm_num
  unfold akZ
  rw [h]
  norm_num

theorem ak_z_constraint (u : ℝ) (hr : 0≤u^2/2-4)
    (hz : 0≤(u-Real.sqrt (u^2/2-4))/2) : conic 1 (1/8) 1 u ((akZ u)^2+0)=0 := by
  have h₁ := Real.sq_sqrt hr
  have h₂ : (akZ u)^2=(u-Real.sqrt (u^2/2-4))/2 := Real.sq_sqrt hz
  have h₃ : (2*(akZ u)^2-u)^2=u^2/2-4 := by
    calc
      (2*(akZ u)^2-u)^2 = (Real.sqrt (u^2/2-4))^2 := by rw [h₂]; ring
      _ = u^2/2-4 := h₁
  unfold conic
  nlinarith only [h₃]

theorem ak_z_differentiable (u : ℝ) (hr : 0<u^2/2-4)
    (hz : 0<(u-Real.sqrt (u^2/2-4))/2) : DifferentiableAt ℝ akZ u := by
  have h₁ : DifferentiableAt ℝ (fun x : ℝ => x^2/2-4) u := by fun_prop
  have h₂ := h₁.hasDerivAt.sqrt (ne_of_gt hr)
  have h₃ := ((hasDerivAt_id u).sub h₂).div_const 2
  exact (h₃.sqrt (ne_of_gt hz)).differentiableAt

theorem ak_clock_global_inverse (F g : ℝ → ℝ) (lowerBound : ℝ) (hm : 0 < lowerBound)
    (hF : ∀ x, HasDerivAt F (g x) x) (hg : ∀ x, lowerBound ≤ g x) (h0 : F 0=0) :
    ∃ θ : ℝ → ℝ, (∀ t, F (θ t)=t) ∧ (∀ x, θ (F x)=x) ∧ StrictMono θ ∧
      (∀ t, HasDerivAt θ ((g (θ t))⁻¹) t) := by
  have hmono : StrictMono F := strictMono_of_deriv_pos (fun x => by rw [(hF x).deriv]; exact lt_of_lt_of_le hm (hg x))
  have hlin : Monotone (fun x => F x-lowerBound*x) := by
    have hd (x : ℝ) : HasDerivAt (fun t => F t-lowerBound*t) (g x-lowerBound) x :=
      ((hF x).sub ((hasDerivAt_id x).const_mul lowerBound)).congr_deriv (by ring)
    exact monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt)
      (fun x => by rw [(hd x).deriv]; exact sub_nonneg.mpr (hg x))
  have hcont : Continuous F := continuous_iff_continuousAt.2 (fun x => (hF x).continuousAt)
  have hsurj : Function.Surjective F := by
    intro y
    let R := |y|/lowerBound+1
    have hR : 0<R := by dsimp [R]; positivity
    have hRm : lowerBound*R=|y|+lowerBound := by
      dsimp [R]
      calc
        lowerBound * (|y| / lowerBound + 1) = (|y| / lowerBound) * lowerBound + lowerBound := by ring
        _ = |y| + lowerBound := by rw [div_mul_cancel₀ _ (ne_of_gt hm)]
    have hhi := hlin (show (0:ℝ)≤R from hR.le)
    have hlo := hlin (show -R≤(0:ℝ) by linarith)
    dsimp only at hhi hlo
    rw [h0] at hhi hlo
    have hy : y ∈ Set.Icc (F (-R)) (F R) := by
      constructor <;> linarith [le_abs_self y,neg_abs_le y]
    obtain ⟨x,_,hx⟩ := intermediate_value_Icc (show -R≤R by linarith) hcont.continuousOn hy
    exact ⟨x,hx⟩
  let e : ℝ ≃o ℝ :=
    { toEquiv := Equiv.ofBijective F ⟨hmono.injective, hsurj⟩
      map_rel_iff' := by
        intro x y
        exact hmono.le_iff_le }
  let θ : ℝ → ℝ := e.symm
  have hright (t : ℝ) : F (θ t)=t := e.apply_symm_apply t
  have hleft (x : ℝ) : θ (F x)=x := e.symm_apply_apply x
  have hc : Continuous θ := e.symm.continuous
  refine ⟨θ,hright,hleft,e.symm.strictMono,?_⟩
  intro t
  exact HasDerivAt.of_local_left_inverse hc.continuousAt (hF (θ t))
    (ne_of_gt (lt_of_lt_of_le hm (hg (θ t)))) (Eventually.of_forall hright)


theorem ak_clock_solution : ∃ u : ℝ → ℝ, u 0=4 ∧ StrictMono u ∧
    (∀ t, HasDerivAt u (akSpeed (u t)) t) := by
  have hZ : Continuous akZ := by unfold akZ; fun_prop
  have hS : Continuous akSpeed := by
    unfold akSpeed
    exact continuous_const.max (continuous_const.min ((continuous_const.mul continuous_id).mul hZ))
  have hmin (x : ℝ) : 1≤akSpeed x := le_max_left _ _
  have hmax (x : ℝ) : akSpeed x≤16 := max_le (by norm_num) (min_le_left _ _)
  have hpos (x : ℝ) : 0<akSpeed x := lt_of_lt_of_le (by norm_num) (hmin x)
  have hcS : Continuous (fun x : ℝ => akSpeed (x+4)) := hS.comp (continuous_id.add continuous_const)
  have hc : Continuous (fun x : ℝ => (akSpeed (x+4))⁻¹) := hcS.inv₀ (fun x => ne_of_gt (hpos _))
  have hF (x : ℝ) : HasDerivAt akClock ((akSpeed (x+4))⁻¹) x :=
    (intervalIntegral.integral_hasStrictDerivAt_right (hc.intervalIntegrable (μ := volume) 0 x)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).hasDerivAt
  have hF0 : akClock 0=0 := by simp [akClock]
  have hbound (x : ℝ) : (16:ℝ)⁻¹≤(akSpeed (x+4))⁻¹ :=
    (inv_le_inv₀ (by norm_num) (hpos _)).2 (hmax _)
  obtain ⟨θ,_,hl,hm,hd⟩ := ak_clock_global_inverse akClock
    (fun x => (akSpeed (x+4))⁻¹) (16:ℝ)⁻¹ (by norm_num) hF hbound hF0
  have hθ0 : θ 0=0 := by simpa only [hF0] using hl 0
  refine ⟨fun t => θ t+4,by simp [hθ0],?_,?_⟩
  · intro x y hxy
    simpa only [add_comm] using add_lt_add_right (hm hxy) 4
  · intro t
    have h := (hd t).add_const 4
    simpa using h

/-- Strict monotonicity supplies an infinite range, not just two distinct
algebraic samples. -/
theorem ak_strict_mono_infinite_range (u : ℝ → ℝ) (hu : StrictMono u)
    (a b : ℝ) (hab : a<b) : (Set.range (fun r : Set.Ioo a b => u r)).Infinite := by
  have hi : (Set.Ioo a b).Infinite := Set.infinite_coe_iff.mp (Set.Ioo.infinite hab)
  have hj : (u '' Set.Ioo a b).Infinite := hi.image hu.injective.injOn
  apply hj.mono
  rintro y ⟨x,hx,rfl⟩
  exact ⟨⟨x,hx⟩,rfl⟩

/-- Genuine local solution on an open real interval, passing through the
previous regular algebraic witness. -/
theorem ak_regular_dynamic_witness : ∃ (u z : ℝ → ℝ) (ε : ℝ),
    0<ε ∧ u 0=4 ∧ z 0=1 ∧ StrictMono u ∧
    (Set.range (fun t : Set.Ioo (-ε) ε => u t)).Infinite ∧
    (∀ t ∈ Set.Ioo (-ε) ε, 0<u t ∧ 0<z t ∧ 2*(z t)^2<u t ∧
      conic 1 (1/8) 1 (u t) ((z t)^2+0)=0 ∧
      HasDerivAt u (2*u t*z t) t ∧ DifferentiableAt ℝ z t) := by
  obtain ⟨u,hu0,hm,hd⟩ := ak_clock_solution
  let z : ℝ → ℝ := fun t => akZ (u t)
  have hz0 : z 0=1 := by rw [show z 0=akZ (u 0) from rfl,hu0,ak_z_initial]
  have hc : Continuous u := continuous_iff_continuousAt.2 (fun t => (hd t).continuousAt)
  have hZ : Continuous akZ := by unfold akZ; fun_prop
  have hcz : Continuous z := hZ.comp hc
  let rad : ℝ → ℝ := fun t => (u t)^2/2-4
  let inner : ℝ → ℝ := fun t => (u t-Real.sqrt (rad t))/2
  let raw : ℝ → ℝ := fun t => 2*u t*z t
  let gap : ℝ → ℝ := fun t => u t-2*(z t)^2
  have hcr : Continuous rad := by dsimp [rad]; fun_prop
  have hci : Continuous inner := by dsimp [inner]; fun_prop
  have hcw : Continuous raw := by dsimp [raw]; fun_prop
  have hcg : Continuous gap := by dsimp [gap]; fun_prop
  have h₁ : 0<u 0 := by norm_num [hu0]
  have h₂ : 0<z 0 := by norm_num [hz0]
  have h₃ : 0<rad 0 := by norm_num [rad,hu0]
  have h₄ : 0 < inner 0 := by norm_num [inner,rad,hu0]
  have h₅ : 1<raw 0 := by norm_num [raw,hu0,hz0]
  have h₆ : raw 0<16 := by norm_num [raw,hu0,hz0]
  have h₇ : 0<gap 0 := by norm_num [gap,hu0,hz0]
  have he : ∀ᶠ t in 𝓝 (0:ℝ), 0<u t ∧ 0<z t ∧ 0<rad t ∧ 0 < inner t ∧
      1<raw t ∧ raw t<16 ∧ 0<gap t := by
    filter_upwards [continuousAt_const.eventually_lt hc.continuousAt h₁,
      continuousAt_const.eventually_lt hcz.continuousAt h₂,
      continuousAt_const.eventually_lt hcr.continuousAt h₃,
      continuousAt_const.eventually_lt hci.continuousAt h₄,
      continuousAt_const.eventually_lt hcw.continuousAt h₅,
      hcw.continuousAt.eventually_lt continuousAt_const h₆,
      continuousAt_const.eventually_lt hcg.continuousAt h₇] with t a b c d e f g
    exact ⟨a,b,c,d,e,f,g⟩
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨u,z,ε,hε,hu0,hz0,hm,ak_strict_mono_infinite_range u hm _ _ (by linarith),?_⟩
  intro t ht
  have hb : t∈Metric.ball (0:ℝ) ε := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
    exact ht
  obtain ⟨ha,hz,hr,hi,hl,hh,hg⟩ := hball hb
  have hspeed : akSpeed (u t)=2*u t*z t := by
    unfold akSpeed
    change max 1 (min 16 (raw t))=raw t
    rw [min_eq_right hh.le,max_eq_right hl.le]
  refine ⟨ha,hz,by dsimp [gap] at hg; linarith,ak_z_constraint _ hr.le hi.le,?_,?_⟩
  · rw [← hspeed]
    exact hd t
  · exact (ak_z_differentiable (u t) hr hi).comp t (hd t).differentiableAt

/-! AL. GLT uses the reduced tensor spectral parameter T with its curvature
shift included. Its geometric potential is a''/a+K. These statements
identify precisely that test-field operator, not the full nonlocal quantum
response operator. No import of the separately versioned GLT repository. -/

theorem al_tensor_rescale_jet (a v w h dh ddh K T : ℂ) (ha : a≠0) :
    ddh+2*(v/a)*dh+(T-K)*h=0 ↔
    -(w*h+2*v*dh+a*ddh)+(w/a+K)*(a*h)=T*(a*h) := by
  have he : a*(ddh+2*(v/a)*dh+(T-K)*h)=
      T*(a*h)-(-(w*h+2*v*dh+a*ddh)+(w/a+K)*(a*h)) := by
    field_simp [ha]; ring
  constructor
  · intro h₀
    rw [h₀,mul_zero] at he
    exact (sub_eq_zero.mp he.symm).symm
  · intro h₀
    rw [h₀,sub_self] at he
    exact (mul_eq_zero.mp he).resolve_left ha

theorem al_classical_glt_potential (a w K lam : ℂ) (ha : a≠0)
    (hw : w= -K*a-2*lam*a^3) : w/a+K= -2*lam*a^2 := by
  rw [hw]
  field_simp [ha]; ring

/-- The actual scale factor and its first two derivative profiles yield
exactly the hypotheses of the global EBOT theorem. -/
theorem al_glt_global_obstruction {ι : Type*} (b g L C K : ℂ)
    (hb : b≠0) (hg : g≠0) (hC : C≠0) (hb2 : b^2=1-4*g*L)
    (a v w : ℝ → ℂ) (U : Set ℝ) (hU : IsOpen U)
    (N : ℕ) (s : Finset ι) (js : ι → List ℕ) (c : ι → ℂ)
    (hweight : ∀ i ∈ s, (js i).length=0 ∧ (js i).sum=0 ∨
      (js i).length=1 ∧ (js i).sum<N ∨
      2≤(js i).length ∧ 2*(js i).length+(js i).sum≤2+N)
    (hi : (Set.range (fun r : U => (a r)^2)).Infinite)
    (hreg : ∀ r∈U, a r≠0 ∧ v r≠0)
    (ha : ∀ r∈U, HasDerivAt a (v r) r) (hv : ∀ r∈U, HasDerivAt v (w r) r)
    (hcon : ∀ r∈U, g*((v r)^2+K*(a r)^2)^2-(a r)^4*((v r)^2+K*(a r)^2)+
      L*(a r)^8+C*(a r)^4=0) :
    ¬ ∀ r∈U, agActual (fun r => w r/a r+K) N r+
      ∑ i ∈ s,c i*agActualMon (fun r => w r/a r+K) (js i) r=0 := by
  let u : ℝ → ℂ := fun r => (a r)^2
  let z : ℝ → ℂ := fun r => v r/a r
  let V : ℝ → ℂ := fun r => w r/a r+K
  apply ag_ebot_global_spectral_rigidity b g L C K hb hg hC hb2 u z V U hU N s js c hweight hi
  · intro r hr
    exact ⟨pow_ne_zero 2 (hreg r hr).1,div_ne_zero (hreg r hr).2 (hreg r hr).1⟩
  · intro r hr
    have hn := (hreg r hr).1
    have he : (a r)^4*(g*((z r)^2+K)^2-u r*((z r)^2+K)+L*(u r)^2+C)=
        g*((v r)^2+K*(a r)^2)^2-(a r)^4*((v r)^2+K*(a r)^2)+L*(a r)^8+C*(a r)^4 := by
      dsimp [z,u]
      field_simp [hn]
    rw [hcon r hr] at he
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero 4 hn)
  · intro r hr
    have h := (ha r hr).pow 2
    have he : a^2=u := by funext x; rfl
    rw [he] at h
    apply h.congr_deriv
    dsimp [u,z]
    field_simp [(hreg r hr).1]
  · intro r hr
    have h := (hv r hr).div (ha r hr) (hreg r hr).1
    have he : v/a=z := by funext x; rfl
    rw [he] at h
    apply h.congr_deriv
    dsimp [V,z]
    field_simp [(hreg r hr).1]; ring

/-! AM. Exceptional parameter strata of the global obstruction. The
classification concerns the reduced conic, not every higher-derivative
semiclassical solution. -/

theorem am_zero_radiation_root (g L u z K : ℝ) (hu : u≠0)
    (h : conic g L 0 u (z^2+K)=0) :
    g*((z^2+K)/u)^2-(z^2+K)/u+L=0 := by
  have he : u^2*(g*((z^2+K)/u)^2-(z^2+K)/u+L)=conic g L 0 u (z^2+K) := by
    unfold conic
    field_simp [hu]; ring
  rw [h] at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero 2 hu)

theorem am_zero_radiation_two_roots (g L u z K p q : ℝ) (hu : u≠0) (hg : g≠0)
    (hs : g*(p+q)=1) (hp : g*p*q=L)
    (h : conic g L 0 u (z^2+K)=0) : (z^2+K)/u=p ∨ (z^2+K)/u=q := by
  have hr := am_zero_radiation_root g L u z K hu h
  let x := (z^2+K)/u
  have he : g*((x-p)*(x-q))=0 := by
    change g*x^2-x+L=0 at hr
    linear_combination hr-x*hs+hp
  rcases mul_eq_zero.mp ( (mul_eq_zero.mp he).resolve_left hg ) with h₁ | h₂
  · exact Or.inl (sub_eq_zero.mp h₁)
  · exact Or.inr (sub_eq_zero.mp h₂)

theorem am_degenerate_discriminant_iff (g L C u v : ℝ)
    (hd : 1-4*g*L=0) : conic g L C u v=0 ↔ (2*g*v-u)^2= -4*g*C := by
  constructor
  · intro h
    have he := d_conic_discriminant g L C u v h
    rw [hd] at he
    linear_combination he
  · intro h
    have hg : g≠0 := by intro h₀; norm_num [h₀] at hd
    unfold conic
    have he : 4*g*(g*v^2-u*v+L*u^2+C)=0 := by
      linear_combination h-u^2*hd
    exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) hg)

theorem am_degenerate_discriminant_sign (g L C u v : ℝ)
    (hd : 1-4*g*L=0) (h : conic g L C u v=0) : g*C≤0 := by
  have h₁ := (am_degenerate_discriminant_iff g L C u v hd).1 h
  nlinarith only [h₁,sq_nonneg (2*g*v-u)]

theorem am_degenerate_branches (g L C u v : ℝ) (hd : 1-4*g*L=0)
    (h : conic g L C u v=0) :
    v=(u+Real.sqrt (-4*g*C))/(2*g) ∨ v=(u-Real.sqrt (-4*g*C))/(2*g) := by
  have hg : g≠0 := by intro h₀; norm_num [h₀] at hd
  have h₁ := (am_degenerate_discriminant_iff g L C u v hd).1 h
  have hs : 0≤ -4*g*C := by rw [← h₁]; positivity
  have hs2 := Real.sq_sqrt hs
  have he : (2*g*v-u-Real.sqrt (-4*g*C))*(2*g*v-u+Real.sqrt (-4*g*C))=0 := by
    linear_combination h₁-hs2
  rcases mul_eq_zero.mp he with h₁ | h₂
  · left
    apply (eq_div_iff (mul_ne_zero (by norm_num) hg)).2
    nlinarith only [h₁]
  · right
    apply (eq_div_iff (mul_ne_zero (by norm_num) hg)).2
    nlinarith only [h₂]

theorem am_degenerate_velocity_cubic (g K u z du W : ℝ) (hg : g≠0)
    (hW : W=2*g*(z^2+K)-u) (hdu : du=2*u*z) :
    du^2=(2/g)*u^3+(2*W/g-4*K)*u^2 := by
  have hv : z^2+K=(u+W)/(2*g) := by
    apply (eq_div_iff (mul_ne_zero (by norm_num) hg)).2
    linear_combination -hW
  have hz : z^2=(u+W)/(2*g)-K := by linarith
  rw [hdu]
  calc
    (2*u*z)^2=4*u^2*z^2 := by ring
    _= (2/g)*u^3+(2*W/g-4*K)*u^2 := by rw [hz]; ring

/-- The static balance is sufficient as well as necessary for the two
reduced algebraic equations, for a positive radius. -/
theorem am_static_iff (g L C K u : ℝ) (hu : 0<u) :
    (L*u^2-K*u+g*K^2+C=0 ∧ (1-2*g*(K/u))*(0-K/u)= -2*C/u^2) ↔
    (K*u=2*(g*K^2+C) ∧ 2*L*u=K) := by
  constructor
  · rintro ⟨hf,hr⟩
    exact m_static_balance g L C K u hu hf hr
  · rintro ⟨hb,hl⟩
    constructor
    · linear_combination u/2*hl-hb/2
    · have he : (1-2*g*(K/u))*(0-K/u)=(-K*u+2*g*K^2)/u^2 := by
        field_simp [ne_of_gt hu]; ring
      rw [he]
      have hn : -K*u+2*g*K^2= -2*C := by linear_combination -hb
      rw [hn]

theorem am_static_actual_witness : ∃ (a : ℝ → ℝ), (∀ t, 0<a t) ∧
    (∀ t, HasDerivAt a 0 t) ∧
    (∀ t, conic 1 (1/8) 1 ((a t)^2) ((0:ℝ)^2+1)=0) ∧
    (∀ t, (1-2*(1/(a t)^2))*(0-1/(a t)^2)= -2/(a t)^4) := by
  refine ⟨fun _ => 2,?_,?_,?_,?_⟩
  · intro t; norm_num
  · intro t; exact hasDerivAt_const t 2
  · intro t; norm_num [conic]
  · intro t; norm_num

/-! AN. Robustness and hypothesis audit. Renormalization redistribution
is separated from changing the physical total R² coupling. Positivity of
the effective radiation constant is a physical restriction, not a theorem
of QFT. The trace anomaly and the FLRW geometric identities remain stated
physical inputs. -/

theorem an_effective_radiation_condition (κ C D : ℝ) (hκ : 0<κ) :
    0<C+κ*D/3 ↔ -3*C/κ<D := by
  constructor
  · intro h
    apply (div_lt_iff₀ hκ).2
    nlinarith only [h]
  · intro h
    have he := (div_lt_iff₀ hκ).1 h
    nlinarith only [he]

theorem an_R2_redistribution (g L C α β δ a H x R r : ℝ) :
    pConstraint g L C ((α+δ)+(β-δ)) a H x R r=
      pConstraint g L C (α+β) a H x R r := by
  have h : (α+δ)+(β-δ)=α+β := by ring
  rw [h]

theorem an_R2_trace_redistribution (g L α β δ H x y R r q : ℝ) :
    pTraceResidual g L ((α+δ)+(β-δ)) H x y R r q=
      pTraceResidual g L (α+β) H x y R r q := by
  have h : (α+δ)+(β-δ)=α+β := by ring
  rw [h]

theorem an_reduced_sector_not_generic (α β δ : ℝ) (h : α+β=0) (hδ : δ≠0) :
    (α+δ)+β≠0 := by
  intro he
  apply hδ
  linarith

theorem an_scale_invariance_growth (κ b α μ ν k σ : ℝ) (hμ : 0<μ) (hν : 0<ν) :
    zFlatInverse κ b (α+b*Real.log (ν^2/μ^2)) ν (-(σ^2+k^2))=0 ↔
    zFlatInverse κ b α μ (-(σ^2+k^2))=0 := by
  rw [ah_inverse_scale_invariant κ b α μ ν _ hμ hν]

/-- On the original constant-curvature-scalar background even arbitrary
finite R² trace shifts vanish. A constant trace shift cannot compensate
for the radiation-dependent Euler anomaly. -/
theorem an_trace_obstruction_all_local_shifts (g B C l L a b k α β Ha Hb ra rb qa qb : ℝ)
    (hg : g≠0) (hB : B≠0) (hC : C≠0) (ha : 0<a) (hb : 0<b) (hab : a≠b)
    (hra : ra=0) (hrb : rb=0) (hqa : qa=0) (hqb : qb=0)
    (h₁ : traceResidual g B C l L a+k+α*(-qa-3*Ha*ra)=0)
    (h₂ : traceResidual g B C l L b+k+β*(-qb-3*Hb*rb)=0) : False := by
  rw [g_box_constant Ha ra qa hra hqa,mul_zero,add_zero] at h₁
  rw [g_box_constant Hb rb qb hrb hqb,mul_zero,add_zero] at h₂
  exact g_constant_trace_counterterm g B C l L a b k hg hB hC ha hb hab h₁ h₂

/-! AJ/AK final bridges: the generated stationary polynomial is excluded
without taking the AG weight condition as an extra hypothesis. The real
witness is also transported into the complex-valued AG formulation. -/

noncomputable def ajValue (V : ℝ → ℂ) (p : ajPoly) (r : ℝ) : ℂ :=
  (p.map (fun x => x.1*agActualMon V x.2 r)).sum

noncomputable def ajStationary (n : ℕ) (c : ℕ → ℂ) : ajPoly :=
  ajDiff (ajGD n) ++ (List.range (n-1)).flatMap
    (fun i => ajScale (c (i+1)) (ajDiff (ajGD (i+1))))

theorem aj_value_cons (V : ℝ → ℂ) (x : ℂ × List ℕ) (p : ajPoly) (r : ℝ) :
    ajValue V (x::p) r=x.1*agActualMon V x.2 r+ajValue V p r := by
  rfl

theorem aj_value_fin (V : ℝ → ℂ) (p : ajPoly) (r : ℝ) :
    ajValue V p r=∑ i : Fin p.length, (p[i]).1*agActualMon V (p[i]).2 r := by
  induction p with
  | nil => simp [ajValue]
  | cons x p ih =>
    rw [aj_value_cons]
    simp only [List.length_cons,Fin.sum_univ_succ]
    change x.1*agActualMon V x.2 r+ajValue V p r=
      x.1*agActualMon V x.2 r+∑ i : Fin p.length, (p[i]).1*agActualMon V (p[i]).2 r
    rw [ih]

theorem aj_stationary_normal (n : ℕ) (hn : 0<n) (c : ℕ → ℂ) :
    ∃ p : ajPoly, ajStationary n c=(-2,[2*n-1])::p ∧
      ∀ x∈p, (x.2.length=1 ∧ x.2.sum<2*n-1) ∨
        (2≤x.2.length ∧ 2*x.2.length+x.2.sum≤2+(2*n-1)) := by
  obtain ⟨p,hp,hg⟩ := aj_gd_flow_normal n hn
  refine ⟨p++(List.range (n-1)).flatMap (fun i => ajScale (c (i+1)) (ajDiff (ajGD (i+1)))),?_,?_⟩
  · unfold ajStationary
    rw [hp]
    rfl
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact Or.inr (aj_nonlinear_flow_weight n p hg x h)
    · obtain ⟨i,hi,hx⟩ := List.mem_flatMap.mp h
      unfold ajScale at hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      have hin := List.mem_range.mp hi
      exact aj_lower_flow_weight (i+1) n (by omega) (by omega) y hy

/-- All stationary levels of the explicitly generated hierarchy, with
arbitrary lower-flow coefficients, are excluded on a regular nonconstant
reduced trajectory. The weights are a conclusion of AJ, not an assumption. -/
theorem aj_global_stationary_exclusion (b g L C K : ℂ)
    (hb : b≠0) (hg : g≠0) (hC : C≠0) (hb2 : b^2=1-4*g*L)
    (u z V : ℝ → ℂ) (U : Set ℝ) (hU : IsOpen U)
    (n : ℕ) (hn : 0<n) (c : ℕ → ℂ)
    (hi : (Set.range (fun r : U => u r)).Infinite)
    (hreg : ∀ r∈U, u r≠0 ∧ z r≠0)
    (hcon : ∀ r∈U, g*((z r)^2+K)^2-u r*((z r)^2+K)+L*(u r)^2+C=0)
    (hu : ∀ r∈U, HasDerivAt u (2*u r*z r) r)
    (hz : ∀ r∈U, HasDerivAt z (V r-(z r)^2-K) r) :
    ¬ ∀ r∈U, ajValue V (ajStationary n c) r=0 := by
  obtain ⟨p,hp,hw⟩ := aj_stationary_normal n hn c
  let js : Fin p.length → List ℕ := fun i => (p[i]).2
  let cs : Fin p.length → ℂ := fun i => -(1:ℂ)/2*(p[i]).1
  have hweight : ∀ i ∈ (Finset.univ : Finset (Fin p.length)),
      (js i).length=0 ∧ (js i).sum=0 ∨
      (js i).length=1 ∧ (js i).sum<2*n-1 ∨
      2≤(js i).length ∧ 2*(js i).length+(js i).sum≤2+(2*n-1) := by
    intro i _
    exact Or.inr (hw (p[i]) (List.getElem_mem i.isLt))
  have hobs := ag_ebot_global_spectral_rigidity b g L C K hb hg hC hb2 u z V U hU
    (2*n-1) Finset.univ js cs hweight hi hreg hcon hu hz
  intro h
  apply hobs
  intro r hr
  have he := h r hr
  rw [hp,aj_value_cons,aj_value_fin] at he
  simp only [agActualMon,mul_one] at he
  have hsum : (∑ i : Fin p.length, cs i*agActualMon V (js i) r)=
      (-(1:ℂ)/2)*∑ i : Fin p.length, (p[i]).1*agActualMon V (p[i]).2 r := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [cs,js]
    ring
  rw [hsum]
  linear_combination (-(1:ℂ)/2)*he

/-- The real clock witness satisfies the hypotheses of the complex-valued
obstruction theorem with all parameters fixed explicitly. -/
theorem ak_nonvacuous_global_hierarchy : ∃ (u z V : ℝ → ℂ) (ε : ℝ),
    0<ε ∧ u 0=4 ∧ z 0=1 ∧
    (Set.range (fun r : Set.Ioo (-ε) ε => u r)).Infinite ∧
    (∀ r∈Set.Ioo (-ε) ε, u r≠0 ∧ z r≠0 ∧
      (z r)^4-u r*(z r)^2+(1/8)*(u r)^2+1=0 ∧
      HasDerivAt u (2*u r*z r) r ∧ HasDerivAt z (V r-(z r)^2) r) ∧
    ∀ (n : ℕ), 0<n → ∀ c : ℕ → ℂ,
      ¬ ∀ r∈Set.Ioo (-ε) ε, ajValue V (ajStationary n c) r=0 := by
  obtain ⟨ur,zr,ε,hε,hu0,hz0,_,hi,h⟩ := ak_regular_dynamic_witness
  let u : ℝ → ℂ := fun r => (ur r : ℂ)
  let z : ℝ → ℂ := fun r => (zr r : ℂ)
  let V : ℝ → ℂ := fun r => ((deriv zr r : ℝ) : ℂ)+(z r)^2
  let U := Set.Ioo (-ε) ε
  have hU : IsOpen U := isOpen_Ioo
  have hci : (Set.range (fun r : U => u r)).Infinite := by
    have hi' : (Complex.ofReal '' (Set.range (fun r : U => ur r))).Infinite :=
      hi.image Complex.ofReal_injective.injOn
    apply hi'.mono
    rintro x ⟨y,⟨r,rfl⟩,rfl⟩
    exact ⟨r,rfl⟩
  have hreg (r : ℝ) (hr : r∈U) : u r≠0 ∧ z r≠0 := by
    constructor
    · change (↑(ur r):ℂ)≠0
      exact_mod_cast (ne_of_gt (h r hr).1)
    · change (↑(zr r):ℂ)≠0
      exact_mod_cast (ne_of_gt (h r hr).2.1)
  have hcon (r : ℝ) (hr : r∈U) : (z r)^4-u r*(z r)^2+(1/8)*(u r)^2+1=0 := by
    have he := (h r hr).2.2.2.1
    unfold conic at he
    simp only [add_zero,one_mul] at he
    have he' : (zr r)^4-ur r*(zr r)^2+(1/8)*(ur r)^2+1=0 := by
      linear_combination he
    change (↑(zr r):ℂ)^4-↑(ur r)*(↑(zr r):ℂ)^2+(1/8)*(↑(ur r):ℂ)^2+1=0
    have hc := congrArg Complex.ofReal he'
    push_cast at hc
    exact hc
  have hud (r : ℝ) (hr : r∈U) : HasDerivAt u (2*u r*z r) r := by
    have he := ((h r hr).2.2.2.2.1).ofReal_comp
    change HasDerivAt (fun r => (ur r : ℂ)) (2*(ur r : ℂ)*(zr r : ℂ)) r
    push_cast at he
    exact he
  have hzd (r : ℝ) (hr : r∈U) : HasDerivAt z (V r-(z r)^2) r := by
    have he := ((h r hr).2.2.2.2.2).hasDerivAt.ofReal_comp
    change HasDerivAt (fun r => (zr r : ℂ)) (((deriv zr r : ℝ) : ℂ)+(z r)^2-(z r)^2) r
    simpa only [add_sub_cancel_right] using he
  refine ⟨u,z,V,ε,hε,by simp [u,hu0],by simp [z,hz0],hci,?_,?_⟩
  · intro r hr
    exact ⟨(hreg r hr).1,(hreg r hr).2,hcon r hr,hud r hr,hzd r hr⟩
  · intro n hn c
    let b : ℂ := (Real.sqrt (1/2):ℝ)
    have hb : b≠0 := by
      change (↑(Real.sqrt (1/2)):ℂ)≠0
      exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<1/2)))
    have hb2 : b^2=1-4*(1:ℂ)*(1/8) := by
      have he := Real.sq_sqrt (by norm_num : (0:ℝ)≤1/2)
      have hc : b^2=(1/2:ℂ) := by
        change (↑(Real.sqrt (1/2)):ℂ)^2=(1/2:ℂ)
        calc
          (↑(Real.sqrt (1/2)):ℂ)^2 =
              ((Real.sqrt (1/2)^2 : ℝ):ℂ) := (Complex.ofReal_pow _ _).symm
          _ = ((1/2 : ℝ):ℂ) := congrArg Complex.ofReal he
          _ = (1/2:ℂ) := by norm_num
      rw [hc]
      norm_num
    apply aj_global_stationary_exclusion b 1 (1/8) 1 0 hb (by norm_num) (by norm_num) hb2
      u z V U hU n hn c hci hreg
    · intro r hr
      have he := hcon r hr
      simp only [add_zero,one_mul]
      linear_combination he
    · exact hud
    · intro r hr
      simpa using hzd r hr
/-! AJ semantics of the differential-polynomial representation. -/

theorem aj_list_sum_mul {α : Type*} (xs : List α) (f : α → ℂ) (c : ℂ) :
    (xs.map (fun x => c*f x)).sum=c*(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    ring

theorem aj_monomial_derivative (V : ℝ → ℂ) (r : ℝ)
    (h : ∀ j : ℕ, DifferentiableAt ℝ (agActual V j) r) (js : List ℕ) :
    HasDerivAt (agActualMon V js)
      (((ajDMon js).map (fun ks => agActualMon V ks r)).sum) r := by
  induction js with
  | nil =>
    exact hasDerivAt_const r (1:ℂ)
  | cons j js ih =>
    have hd : HasDerivAt (agActual V j) (agActual V (j+1) r) r := (h j).hasDerivAt
    have hm := hd.mul ih
    have he : agActual V j*agActualMon V js=agActualMon V (j::js) := by funext x; rfl
    rw [he] at hm
    apply hm.congr_deriv
    change agActual V (j+1) r*agActualMon V js r+
      agActual V j r*((ajDMon js).map (fun ks => agActualMon V ks r)).sum=
      agActual V (j+1) r*agActualMon V js r+
      (((ajDMon js).map (fun ks => j::ks)).map (fun ks => agActualMon V ks r)).sum
    rw [List.map_map]
    change _=agActual V (j+1) r*agActualMon V js r+
      ((ajDMon js).map (fun ks => agActual V j r*agActualMon V ks r)).sum
    rw [aj_list_sum_mul]

theorem aj_value_append (V : ℝ → ℂ) (p q : ajPoly) (r : ℝ) :
    ajValue V (p++q) r=ajValue V p r+ajValue V q r := by
  unfold ajValue
  rw [List.map_append,List.sum_append]

theorem aj_value_diff (V : ℝ → ℂ) (r : ℝ)
    (h : ∀ j : ℕ, DifferentiableAt ℝ (agActual V j) r) (p : ajPoly) :
    HasDerivAt (fun x => ajValue V p x) (ajValue V (ajDiff p) r) r := by
  induction p with
  | nil => exact hasDerivAt_const r (0:ℂ)
  | cons x p ih =>
    have hd := ((aj_monomial_derivative V r h x.2).const_mul x.1).add ih
    have he : (fun y => x.1*agActualMon V x.2 y)+(fun r => ajValue V p r)=
        (fun r => ajValue V (x::p) r) := by
      funext y
      rfl
    change HasDerivAt ((fun y => x.1*agActualMon V x.2 y)+(fun r => ajValue V p r)) _ r at hd
    rw [he] at hd
    apply hd.congr_deriv
    have hf : ajDiff (x::p)=(ajDMon x.2).map (fun js => (x.1,js))++ajDiff p := by rfl
    rw [hf,aj_value_append]
    have hscale : ajValue V ((ajDMon x.2).map (fun js => (x.1,js))) r=
        x.1*((ajDMon x.2).map (fun ks => agActualMon V ks r)).sum := by
      unfold ajValue
      rw [List.map_map]
      exact aj_list_sum_mul _ _ _
    rw [hscale]

/-! AK. Recover the actual positive scale factor rather than stopping at
an auxiliary u=a² trajectory. The clock construction above is local for
the physical equation; the following theorem does not assert a global
solution of that equation. -/

theorem ak_scale_factor_witness : ∃ (a v w : ℝ → ℝ) (ε : ℝ),
    0<ε ∧ a 0=2 ∧ v 0=2 ∧
    (Set.range (fun r : Set.Ioo (-ε) ε => (a r)^2)).Infinite ∧
    (∀ r∈Set.Ioo (-ε) ε, 0<a r ∧ 0<v r ∧
      HasDerivAt a (v r) r ∧ HasDerivAt v (w r) r ∧
      (v r)^4-(a r)^4*(v r)^2+(1/8)*(a r)^8+(a r)^4=0) := by
  obtain ⟨u,z,ε,hε,hu0,hz0,_,hi,h⟩ := ak_regular_dynamic_witness
  let a : ℝ → ℝ := fun r => Real.sqrt (u r)
  let v : ℝ → ℝ := fun r => a r*z r
  let w : ℝ → ℝ := deriv v
  have ha0 : a 0=2 := by norm_num [a,hu0]
  have hv0 : v 0=2 := by simp [v,ha0,hz0]
  have hs (r : ℝ) (hr : r∈Set.Ioo (-ε) ε) : (a r)^2=u r :=
    Real.sq_sqrt (h r hr).1.le
  have hap (r : ℝ) (hr : r∈Set.Ioo (-ε) ε) : 0<a r := Real.sqrt_pos.2 (h r hr).1
  have had (r : ℝ) (hr : r∈Set.Ioo (-ε) ε) : HasDerivAt a (v r) r := by
    have hd := ((h r hr).2.2.2.2.1).sqrt (ne_of_gt (h r hr).1)
    apply hd.congr_deriv
    change 2*u r*z r/(2*a r)=a r*z r
    rw [← hs r hr]
    field_simp [ne_of_gt (hap r hr)]
  have hvi : (Set.range (fun r : Set.Ioo (-ε) ε => (a r)^2)).Infinite := by
    apply hi.mono
    rintro y ⟨r,rfl⟩
    exact ⟨r,hs r r.property⟩
  refine ⟨a,v,w,ε,hε,ha0,hv0,hvi,?_⟩
  intro r hr
  have hvd : DifferentiableAt ℝ v r :=
    (had r hr).differentiableAt.mul (h r hr).2.2.2.2.2
  refine ⟨hap r hr,mul_pos (hap r hr) (h r hr).2.1,had r hr,hvd.hasDerivAt,?_⟩
  have he := (h r hr).2.2.2.1
  unfold conic at he
  rw [← hs r hr] at he
  dsimp [v]
  linear_combination (a r)^4*he

/-- The GLT potential itself excludes the full generated stationary
hierarchy, with no separately assumed monomial weights. -/
theorem al_glt_stationary_exclusion (b g L C K : ℂ)
    (hb : b≠0) (hg : g≠0) (hC : C≠0) (hb2 : b^2=1-4*g*L)
    (a v w : ℝ → ℂ) (U : Set ℝ) (hU : IsOpen U)
    (n : ℕ) (hn : 0<n) (c : ℕ → ℂ)
    (hi : (Set.range (fun r : U => (a r)^2)).Infinite)
    (hreg : ∀ r∈U, a r≠0 ∧ v r≠0)
    (ha : ∀ r∈U, HasDerivAt a (v r) r) (hv : ∀ r∈U, HasDerivAt v (w r) r)
    (hcon : ∀ r∈U, g*((v r)^2+K*(a r)^2)^2-(a r)^4*((v r)^2+K*(a r)^2)+
      L*(a r)^8+C*(a r)^4=0) :
    ¬ ∀ r∈U, ajValue (fun r => w r/a r+K) (ajStationary n c) r=0 := by
  let V : ℝ → ℂ := fun r => w r/a r+K
  obtain ⟨p,hp,hw⟩ := aj_stationary_normal n hn c
  let js : Fin p.length → List ℕ := fun i => (p[i]).2
  let cs : Fin p.length → ℂ := fun i => -(1:ℂ)/2*(p[i]).1
  have hweight : ∀ i ∈ (Finset.univ : Finset (Fin p.length)),
      (js i).length=0 ∧ (js i).sum=0 ∨
      (js i).length=1 ∧ (js i).sum<2*n-1 ∨
      2≤(js i).length ∧ 2*(js i).length+(js i).sum≤2+(2*n-1) := by
    intro i _
    exact Or.inr (hw (p[i]) (List.getElem_mem i.isLt))
  have hobs := al_glt_global_obstruction b g L C K hb hg hC hb2 a v w U hU
    (2*n-1) Finset.univ js cs hweight hi hreg ha hv hcon
  intro h
  apply hobs
  intro r hr
  change agActual V (2*n-1) r+∑ i : Fin p.length, cs i*agActualMon V (js i) r=0
  have he : ajValue V (ajStationary n c) r=0 := h r hr
  rw [hp,aj_value_cons,aj_value_fin] at he
  simp only [agActualMon,mul_one] at he
  have hsum : (∑ i : Fin p.length, cs i*agActualMon V (js i) r)=
      (-(1:ℂ)/2)*∑ i : Fin p.length, (p[i]).1*agActualMon V (p[i]).2 r := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [cs,js]
    ring
  rw [hsum]
  linear_combination (-(1:ℂ)/2)*he

/-! AM. The zero-anomaly and zero-radiation cases are not counterexamples
inside the generic hypotheses. In each case the reduced constraint has
the classical quartic form (with a constant effective vacuum root in
the second case). -/

theorem am_classical_quartic_iff (L C K a v : ℝ) (ha : a≠0) :
    conic 0 L C (a^2) ((v/a)^2+K)=0 ↔ v^2=C-K*a^2+L*a^4 := by
  have h : conic 0 L C (a^2) ((v/a)^2+K)=C-K*a^2+L*a^4-v^2 := by
    unfold conic
    field_simp [ha]; ring
  rw [h]
  constructor <;> intro he <;> linarith

theorem am_zero_radiation_real_roots (g L u z K : ℝ) (hu : u≠0) (hg : g≠0)
    (h : conic g L 0 u (z^2+K)=0) :
    0≤1-4*g*L ∧ ((z^2+K)/u=(1-Real.sqrt (1-4*g*L))/(2*g) ∨
      (z^2+K)/u=(1+Real.sqrt (1-4*g*L))/(2*g)) := by
  have hr := am_zero_radiation_root g L u z K hu h
  let x := (z^2+K)/u
  change g*x^2-x+L=0 at hr
  have hs : (2*g*x-1)^2=1-4*g*L := by linear_combination 4*g*hr
  have hd : 0≤1-4*g*L := by rw [← hs]; positivity
  refine ⟨hd,?_⟩
  have hsq := Real.sq_sqrt hd
  have hf : (2*g*x-1-Real.sqrt (1-4*g*L))*(2*g*x-1+Real.sqrt (1-4*g*L))=0 := by
    linear_combination hs-hsq
  rcases mul_eq_zero.mp hf with h₁ | h₂
  · right
    apply (eq_div_iff (mul_ne_zero (by norm_num) hg)).2
    linear_combination h₁
  · left
    apply (eq_div_iff (mul_ne_zero (by norm_num) hg)).2
    linear_combination h₂

/-- Static positive radii in the physical sign sector are completely
classified by the double-root condition. -/
theorem am_static_positive_classification (g L C K : ℝ) (hg : 0<g) (hC : 0<C) :
    (∃ u : ℝ, 0<u ∧ L*u^2-K*u+g*K^2+C=0 ∧
      (1-2*g*(K/u))*(0-K/u)= -2*C/u^2) ↔
    0<K ∧ 0<L ∧ K^2=4*L*(g*K^2+C) := by
  constructor
  · rintro ⟨u,hu,hf,hr⟩
    obtain ⟨hb,hl⟩ := m_static_balance g L C K u hu hf hr
    obtain ⟨hk,hL⟩ := m_static_positive_parameters g L C K u hg hC hu hb hl
    exact ⟨hk,hL,by linarith [m_static_discriminant_zero g L C K u hb hl]⟩
  · rintro ⟨hk,hL,he⟩
    let u := K/(2*L)
    have hu : 0<u := div_pos hk (by positivity)
    have hden : 2*L≠0 := mul_ne_zero (by norm_num) (ne_of_gt hL)
    have hl : 2*L*u=K := by dsimp [u]; field_simp [ne_of_gt hL]
    have hb : K*u=2*(g*K^2+C) := by
      dsimp [u]
      rw [← mul_div_assoc]
      apply (div_eq_iff hden).2
      linear_combination he
    obtain ⟨hf,hr⟩ := (am_static_iff g L C K u hu).2 ⟨hb,hl⟩
    exact ⟨u,hu,hf,hr⟩

/-! AO. Resolvent-to-Lax algebra. These statements isolate the exact
cancellation and differential-expression identity. The subsequent coefficient proof uses the actual ajGD definition. -/

theorem ao_resolvent_cancellation {A : Type*} [CommRing A]
    (q R R1 R2 R3 V V1 : A) (hR : IsUnit R) (h2 : IsUnit (2:A))
    (hd : 2*R*R1=q*(2*R1*R2+2*R*R3-2*R1*R2-4*V1*R^2-8*V*R*R1)) :
    R1=q*(R3-4*V*R1-2*V1*R) := by
  have h : (2*R)*(R1-q*(R3-4*V*R1-2*V1*R))=0 := by
    linear_combination hd
  have hu := h2.mul hR
  obtain ⟨u,hu⟩ := hu
  rw [← hu] at h
  have he := congrArg (fun x : A => (↑(u⁻¹):A)*x) h
  exact sub_eq_zero.mp (by simpa [← mul_assoc] using he)

/-- Local commutator [L,A_f], L=-D²+V, A_f=fD-f'/2.
The jet expression on the left is the full Leibniz expansion. -/
theorem ao_lax_commutator_jet (f f1 f2 f3 V V1 ψ ψ1 ψ2 ψ3 : ℂ) :
    -(f2*ψ1+2*f1*ψ2+f*ψ3-(f3*ψ+2*f2*ψ1+f1*ψ2)/2)
      +V*(f*ψ1-f1*ψ/2)
      -(f*(-ψ3+V1*ψ+V*ψ1)-f1*(-ψ2+V*ψ)/2)
    = -2*f1*ψ2+(f3/2-f*V1)*ψ := by ring

theorem ao_lax_eigenfunction_reduction (f f1 f3 V V1 E ψ ψ2 : ℂ)
    (h : ψ2=(V-E)*ψ) :
    -2*f1*ψ2+(f3/2-f*V1)*ψ =
      ((f3-4*V*f1-2*V1*f)/2+2*E*f1)*ψ := by
  rw [h]; ring

/-- A coefficient satisfying the classical normalized Lenard relation gives
exactly the telescoping commutator coefficient with spectral parameter -1/(4q). -/
theorem ao_lenard_lax_step (f f1 f3 V V1 next E : ℂ)
    (h : next=f3-4*V*f1-2*V1*f) :
    (f3/2-f*V1)-2*f1*(V-E)=next/2+2*E*f1 := by rw [h]; ring

theorem ao_lax_telescoping (n : ℕ) (E : ℂ) (d : ℕ → ℂ) (h0 : d 0=0) :
    (∑ j ∈ Finset.range n, (-(4*E))^(n-1-j)*(d (j+1)/2+2*E*d j))=d n/2 := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hsum : (∑ j ∈ Finset.range n, (-(4*E))^(n+1-1-j)*(d (j+1)/2+2*E*d j))=
        (-(4*E))*(∑ j ∈ Finset.range n, (-(4*E))^(n-1-j)*(d (j+1)/2+2*E*d j)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have he : n+1-1-j=(n-1-j)+1 := by omega
      rw [he,pow_succ]; ring
    rw [hsum,ih]
    rw [show n+1-1-n=0 by omega,pow_zero,one_mul]; ring


/-! AO continuation. Evaluate the existing list representation as genuine
commutative differential polynomials, then compare all resolvent
coefficients. No analyticity in the formal parameter is assumed. -/

theorem ao_monomial_append (V : ℝ → ℂ) (xs ys : List ℕ) (r : ℝ) :
    agActualMon V (xs++ys) r=agActualMon V xs r*agActualMon V ys r := by
  induction xs with
  | nil => simp [agActualMon]
  | cons j js ih =>
    change agActual V j r*agActualMon V (js++ys) r=
      (agActual V j r*agActualMon V js r)*agActualMon V ys r
    rw [ih,mul_assoc]

theorem ao_value_scale (V : ℝ → ℂ) (c : ℂ) (p : ajPoly) (r : ℝ) :
    ajValue V (ajScale c p) r=c*ajValue V p r := by
  induction p with
  | nil => simp [ajValue,ajScale]
  | cons x p ih =>
    change ajValue V ((c*x.1,x.2)::ajScale c p) r=c*ajValue V (x::p) r
    rw [aj_value_cons,aj_value_cons,ih]; ring

theorem ao_value_map_prod (V : ℝ → ℂ) (x : ℂ × List ℕ) (p : ajPoly) (r : ℝ) :
    ajValue V (p.map (fun y => (x.1*y.1,x.2++y.2))) r=
      (x.1*agActualMon V x.2 r)*ajValue V p r := by
  induction p with
  | nil => simp [ajValue]
  | cons y p ih =>
    rw [List.map_cons,aj_value_cons,aj_value_cons,ih,ao_monomial_append]; ring

theorem ao_value_prod (V : ℝ → ℂ) (p q : ajPoly) (r : ℝ) :
    ajValue V (ajProd p q) r=ajValue V p r*ajValue V q r := by
  induction p with
  | nil => simp [ajValue,ajProd]
  | cons x p ih =>
    change ajValue V ((q.map (fun y => (x.1*y.1,x.2++y.2)))++ajProd p q) r=
      ajValue V (x::p) r*ajValue V q r
    rw [aj_value_append,ao_value_map_prod,ih,aj_value_cons]; ring

theorem ao_value_flat_range (V : ℝ → ℂ) (f : ℕ → ajPoly) (n : ℕ) (r : ℝ) :
    ajValue V ((List.range n).flatMap f) r=∑ i ∈ Finset.range n, ajValue V (f i) r := by
  induction n with
  | zero => simp [ajValue]
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,aj_value_append,ih,Finset.sum_range_succ]

noncomputable def aoIter (j : ℕ) (p : ajPoly) : ajPoly :=
  match j with
  | 0 => p
  | j+1 => ajDiff (aoIter j p)

noncomputable def aoF (V : ℝ → ℂ) (j n : ℕ) (r : ℝ) : ℂ := ajValue V (aoIter j (ajGD n)) r

theorem ao_f_derivative (V : ℝ → ℂ) (j n : ℕ) (r : ℝ)
    (h : ∀ i : ℕ, DifferentiableAt ℝ (agActual V i) r) :
    HasDerivAt (aoF V j n) (aoF V (j+1) n r) r :=
  aj_value_diff V r h (aoIter j (ajGD n))

theorem ao_f_initial (V : ℝ → ℂ) (r : ℝ) :
    aoF V 0 0 r=1 ∧ aoF V 1 0 r=0 ∧ aoF V 2 0 r=0 ∧ aoF V 3 0 r=0 ∧
    aoF V 0 1 r=-2*V r := by
  simp [aoF,aoIter,ajGD,ajDiff,ajDMon,ajValue,agActualMon,agActual]

noncomputable def aoConv (f g : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (n+1), f i*g (n-i)

theorem ao_conv_split (f g : ℕ → ℂ) (n : ℕ) :
    aoConv f g (n+1)=f 0*g (n+1)+(∑ i ∈ Finset.range n, f (i+1)*g (n-i))+
      f (n+1)*g 0 := by
  unfold aoConv
  rw [Finset.sum_range_succ,Finset.sum_range_succ']
  have he : (∑ i ∈ Finset.range n, f (i+1)*g (n+1-(i+1)))=
      ∑ i ∈ Finset.range n, f (i+1)*g (n-i) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [show n+1-(i+1)=n-i by omega]
  rw [he]
  simp only [Nat.sub_zero,Nat.sub_self]
  ring

set_option maxHeartbeats 4000000 in
/-- Coefficient recursion of the actual AJ list representation after
semantic evaluation. The recursive cut-off is discharged at each index. -/
theorem ao_evaluated_step (V : ℝ → ℂ) (r : ℝ) (n : ℕ) :
    aoF V 0 (n+2) r=aoF V 2 (n+1) r-4*V r*aoF V 0 (n+1) r+
    (∑ i ∈ Finset.range n, (aoF V 0 (i+1) r*aoF V 2 (n-i) r-
      aoF V 1 (i+1) r*aoF V 1 (n-i) r/2-
      2*V r*aoF V 0 (i+1) r*aoF V 0 (n-i) r))-
    (∑ i ∈ Finset.range (n+1), aoF V 0 (i+1) r*aoF V 0 (n+1-i) r)/2 := by
  let f : ℕ → ajPoly := fun i => if i<n+2 then ajGD i else []
  have hf (i : ℕ) (hi : i<n+2) : f i=ajGD i := by simp [f,hi]
  have hV : ajValue V ajV r=V r := by simp [ajV,ajValue,agActualMon,agActual]
  change ajValue V (ajGD (n+2)) r=_
  rw [ajGD]
  change ajValue V (ajStep n f) r=_
  unfold ajStep ajRest
  rw [aj_value_append,aj_value_append,aj_value_append,ao_value_scale,ao_value_prod,hV,hf (n+1) (by omega),
    ao_value_flat_range,ao_value_flat_range]
  have hsum : (∑ i ∈ Finset.range n, ajValue V
      (ajProd (f (i+1)) (ajDiff (ajDiff (f (n-i)))) ++
       ajScale (-(1:ℂ)/2) (ajProd (ajDiff (f (i+1))) (ajDiff (f (n-i)))) ++
       ajScale (-2) (ajProd ajV (ajProd (f (i+1)) (f (n-i))))) r)=
      ∑ i ∈ Finset.range n, (aoF V 0 (i+1) r*aoF V 2 (n-i) r-
      aoF V 1 (i+1) r*aoF V 1 (n-i) r/2-
      2*V r*aoF V 0 (i+1) r*aoF V 0 (n-i) r) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    simp only [aj_value_append,ao_value_scale,ao_value_prod,hV,hf (i+1) (by omega),hf (n-i) (by omega),aoF,aoIter]
    ring
  have hsum₂ : (∑ i ∈ Finset.range (n+1), ajValue V
      (ajScale (-(1:ℂ)/2) (ajProd (f (i+1)) (f (n+1-i)))) r)=
      (-(1:ℂ)/2)*(∑ i ∈ Finset.range (n+1), aoF V 0 (i+1) r*aoF V 0 (n+1-i) r) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [ao_value_scale,ao_value_prod,hf (i+1) (by omega),hf (n+1-i) (by omega)]
    rfl
  rw [hsum,hsum₂]
  simp only [aoF,aoIter]
  ring

/-- The full formal resolvent equation at every positive coefficient.
The zero coefficient is the separate normalized constant f0=1. -/
theorem ao_resolvent_coeff (V : ℝ → ℂ) (r : ℝ) (n : ℕ) :
    aoConv (fun i => aoF V 0 i r) (fun i => aoF V 0 i r) (n+1)=
      2*aoConv (fun i => aoF V 0 i r) (fun i => aoF V 2 i r) n-
      aoConv (fun i => aoF V 1 i r) (fun i => aoF V 1 i r) n-
      4*V r*aoConv (fun i => aoF V 0 i r) (fun i => aoF V 0 i r) n := by
  obtain ⟨h0,h1,h2,_,h01⟩ := ao_f_initial V r
  cases n with
  | zero => simp [aoConv,Finset.sum_range_succ,h0,h1,h2,h01]; ring
  | succ n =>
    rw [ao_conv_split,ao_conv_split,ao_conv_split,ao_conv_split]
    simp only [h0,h1,h2,one_mul,mul_one,mul_zero,zero_mul,add_zero,zero_add]
    have h := ao_evaluated_step V r n
    have hsum : (∑ i ∈ Finset.range n, (aoF V 0 (i+1) r*aoF V 2 (n-i) r-
      aoF V 1 (i+1) r*aoF V 1 (n-i) r/2-
      2*V r*aoF V 0 (i+1) r*aoF V 0 (n-i) r)) =
      (∑ i ∈ Finset.range n, aoF V 0 (i+1) r*aoF V 2 (n-i) r)-
      (∑ i ∈ Finset.range n, aoF V 1 (i+1) r*aoF V 1 (n-i) r)/2-
      2*V r*(∑ i ∈ Finset.range n, aoF V 0 (i+1) r*aoF V 0 (n-i) r) := by
      have hB : (∑ i ∈ Finset.range n, aoF V 1 (i+1) r*aoF V 1 (n-i) r/2)=
          (∑ i ∈ Finset.range n, aoF V 1 (i+1) r*aoF V 1 (n-i) r)/2 := by
        simp only [div_eq_mul_inv,Finset.sum_mul]
      have hC : (∑ i ∈ Finset.range n, 2*V r*aoF V 0 (i+1) r*aoF V 0 (n-i) r)=
          2*V r*(∑ i ∈ Finset.range n, aoF V 0 (i+1) r*aoF V 0 (n-i) r) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _; ring
      rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,hB,hC]
    rw [hsum] at h
    linear_combination 2*h

theorem ao_conv_derivative (V : ℝ → ℂ) (j k n : ℕ) (r : ℝ)
    (h : ∀ i : ℕ, DifferentiableAt ℝ (agActual V i) r) :
    HasDerivAt (fun t => aoConv (fun i => aoF V j i t) (fun i => aoF V k i t) n)
      (aoConv (fun i => aoF V (j+1) i r) (fun i => aoF V k i r) n+
       aoConv (fun i => aoF V j i r) (fun i => aoF V (k+1) i r) n) r := by
  unfold aoConv
  rw [← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  exact (ao_f_derivative V j i r h).mul (ao_f_derivative V k (n-i) r h)

noncomputable def aoSeries (V : ℝ → ℂ) (j : ℕ) (r : ℝ) : PowerSeries ℂ :=
  PowerSeries.mk (fun i => aoF V j i r)

theorem ao_series_conv (V : ℝ → ℂ) (j k n : ℕ) (r : ℝ) :
    PowerSeries.coeff n (aoSeries V j r*aoSeries V k r)=
      aoConv (fun i => aoF V j i r) (fun i => aoF V k i r) n := by
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [aoSeries,aoConv]

/-- Differentiation of the nonlinear resolvent coefficient identity, using
actual derivatives of differential monomials. -/
theorem ao_differentiated_coeff (V : ℝ → ℂ) (r : ℝ) (n : ℕ)
    (h : ∀ i : ℕ, DifferentiableAt ℝ (agActual V i) r) :
    aoConv (fun i => aoF V 1 i r) (fun i => aoF V 0 i r) (n+1)+
    aoConv (fun i => aoF V 0 i r) (fun i => aoF V 1 i r) (n+1)=
    2*(aoConv (fun i => aoF V 1 i r) (fun i => aoF V 2 i r) n+
       aoConv (fun i => aoF V 0 i r) (fun i => aoF V 3 i r) n)-
    (aoConv (fun i => aoF V 2 i r) (fun i => aoF V 1 i r) n+
       aoConv (fun i => aoF V 1 i r) (fun i => aoF V 2 i r) n)-
    (4*agActual V 1 r*aoConv (fun i => aoF V 0 i r) (fun i => aoF V 0 i r) n+
     4*V r*(aoConv (fun i => aoF V 1 i r) (fun i => aoF V 0 i r) n+
       aoConv (fun i => aoF V 0 i r) (fun i => aoF V 1 i r) n)) := by
  have hv : HasDerivAt V (agActual V 1 r) r := (h 0).hasDerivAt
  have hl := ao_conv_derivative V 0 0 (n+1) r h
  have hr := (((ao_conv_derivative V 0 2 n r h).const_mul 2).sub
    (ao_conv_derivative V 1 1 n r h)).sub
      ((hv.const_mul 4).mul (ao_conv_derivative V 0 0 n r h))
  have he : (fun t => aoConv (fun i => aoF V 0 i t) (fun i => aoF V 0 i t) (n+1))=
      (fun t => 2*aoConv (fun i => aoF V 0 i t) (fun i => aoF V 2 i t) n-
      aoConv (fun i => aoF V 1 i t) (fun i => aoF V 1 i t) n-
      4*V t*aoConv (fun i => aoF V 0 i t) (fun i => aoF V 0 i t) n) :=
    funext (fun t => ao_resolvent_coeff V t n)
  change HasDerivAt (fun t => 2*aoConv (fun i => aoF V 0 i t) (fun i => aoF V 2 i t) n-
      aoConv (fun i => aoF V 1 i t) (fun i => aoF V 1 i t) n-
      4*V t*aoConv (fun i => aoF V 0 i t) (fun i => aoF V 0 i t) n) _ r at hr
  rw [← he] at hr
  exact hl.unique hr

/-- All coefficients of the differentiated formal resolvent, including
coefficient zero. Constants are embedded by C, never by analytic summation. -/
theorem ao_differentiated_series (V : ℝ → ℂ) (r : ℝ)
    (h : ∀ i : ℕ, DifferentiableAt ℝ (agActual V i) r) :
    aoSeries V 1 r*aoSeries V 0 r+aoSeries V 0 r*aoSeries V 1 r=
      PowerSeries.X*(PowerSeries.C (2:ℂ)*(aoSeries V 1 r*aoSeries V 2 r+
        aoSeries V 0 r*aoSeries V 3 r)-
        (aoSeries V 2 r*aoSeries V 1 r+aoSeries V 1 r*aoSeries V 2 r)-
        (PowerSeries.C (4*agActual V 1 r)*(aoSeries V 0 r*aoSeries V 0 r)+
        PowerSeries.C (4*V r)*(aoSeries V 1 r*aoSeries V 0 r+
          aoSeries V 0 r*aoSeries V 1 r))) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    have h0 := ao_f_initial V r
    simp [map_add,ao_series_conv,aoConv,h0.1,h0.2.1]
  | succ n =>
    simpa only [map_add,map_sub,PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_C_mul,
      ao_series_conv] using ao_differentiated_coeff V r n h

set_option maxHeartbeats 4000000 in
/-- All-order classical Lenard recursion for the existing AJ coefficients.
This is the coefficient-level bridge rather than an assumed weight rule. -/
theorem ao_lenard_all_orders (V : ℝ → ℂ) (r : ℝ)
    (h : ∀ i : ℕ, DifferentiableAt ℝ (agActual V i) r) (n : ℕ) :
    aoF V 1 (n+1) r=aoF V 3 n r-4*V r*aoF V 1 n r-2*agActual V 1 r*aoF V 0 n r := by
  let R := aoSeries V 0 r
  let R1 := aoSeries V 1 r
  let R3 := aoSeries V 3 r
  let W : PowerSeries ℂ := PowerSeries.C (V r)
  let W1 : PowerSeries ℂ := PowerSeries.C (agActual V 1 r)
  have hd := ao_differentiated_series V r h
  have h4 : PowerSeries.C (4*V r)=4*W := by simp only [W,map_mul,map_ofNat]
  have h4' : PowerSeries.C (4*agActual V 1 r)=4*W1 := by simp only [W1,map_mul,map_ofNat]
  have h2 : PowerSeries.C (2:ℂ)=(2:PowerSeries ℂ) := by simp only [map_ofNat]
  rw [h4,h4',h2] at hd
  have he : (2*R)*(R1-PowerSeries.X*(R3-4*W*R1-2*W1*R))=0 := by
    dsimp [R,R1,R3,W,W1]
    linear_combination hd
  have hR0 : R≠0 := by
    intro hz
    have hc := congrArg (PowerSeries.coeff 0) hz
    have hf := (ao_f_initial V r).1
    simp [R,aoSeries,hf] at hc
  have htwo : (2:PowerSeries ℂ) ≠ 0 := by
    rw [← h2]
    intro hz
    have hc := congrArg (PowerSeries.coeff 0) hz
    simp at hc
  have hr : R1=PowerSeries.X*(R3-4*W*R1-2*W1*R) :=
    sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero htwo hR0))
  have hcoef := congrArg (PowerSeries.coeff (n+1)) hr
  have hw4 : 4*W=PowerSeries.C (4*V r) := h4.symm
  have hw2 : 2*W1=PowerSeries.C (2*agActual V 1 r) := by simp only [W1,map_mul,map_ofNat]
  rw [hw4,hw2] at hcoef
  simpa only [R,R1,R3,aoSeries,PowerSeries.coeff_mk,PowerSeries.coeff_succ_X_mul,
    map_sub,PowerSeries.coeff_C_mul,mul_assoc] using hcoef

/-- The normalized Lax telescoping identity for actual AJ coefficients. -/
theorem ao_actual_lax_telescoping (V : ℝ → ℂ) (E : ℂ) (t : ℝ)
    (h : ∀ i : ℕ, DifferentiableAt ℝ (agActual V i) t) (n : ℕ) :
    (∑ j ∈ Finset.range n, (-(4*E))^(n-1-j)*
      (aoF V 3 j t/2-aoF V 0 j t*agActual V 1 t-
        2*aoF V 1 j t*(V t-E)))=aoF V 1 n t/2 := by
  rw [← ao_lax_telescoping n E (fun j => aoF V 1 j t) (ao_f_initial V t).2.1]
  apply Finset.sum_congr rfl
  intro j _
  rw [ao_lenard_all_orders V t h j]
  ring


/-! AO: operator-ring telescoping, without assuming the multiplication
operators commute with the Schrödinger operator. This supplies the
noncommutative algebra behind the local commutator jet. -/
theorem ao_operator_telescoping {A : Type*} [Ring A] (L : A) (d : ℕ → A)
    (h0 : d 0=0) (n : ℕ) :
    (∑ j ∈ Finset.range n, (d (j+1)+4*d j*L)*(-4*L)^(n-1-j))=d n := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have he : (∑ j ∈ Finset.range n, (d (j+1)+4*d j*L)*(-4*L)^(n+1-1-j))=
        (∑ j ∈ Finset.range n, (d (j+1)+4*d j*L)*(-4*L)^(n-1-j))*(-4*L) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [show n+1-1-j=(n-1-j)+1 by omega,pow_succ]
      exact (mul_assoc _ _ _).symm
    rw [he,ih,show n+1-1-n=0 by omega,pow_zero,mul_one]
    noncomm_ring

theorem ao_operator_power_commute {A : Type*} [Ring A] (L : A) (n : ℕ) :
    (-4*L)^n*L=L*(-4*L)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    calc
      (-4*L)^n*(-4*L)*L = (-4*L)^n*L*(-4*L) := by noncomm_ring
      _ = L*((-4*L)^n*(-4*L)) := by rw [ih,mul_assoc]

theorem ao_operator_lax_sum {A : Type*} [Ring A] (L : A) (P d : ℕ → A)
    (h0 : d 0=0) (n : ℕ)
    (h : ∀ j<n, L*P j-P j*L=d (j+1)+4*d j*L) :
    L*(∑ j ∈ Finset.range n, P j*(-4*L)^(n-1-j))-
      (∑ j ∈ Finset.range n, P j*(-4*L)^(n-1-j))*L=d n := by
  rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib,← ao_operator_telescoping L d h0 n]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← h j (Finset.mem_range.mp hj),mul_assoc,ao_operator_power_commute L (n-1-j),sub_mul]
  noncomm_ring

/-- All actual derivative orders are differentiable on a regular cover,
so the coefficient-level Lenard result applies there. -/
theorem ao_regular_cover_all_jets (M H S R : Polynomial ℂ) (F : agPair)
    (t w V : ℝ → ℂ) (U : Set ℝ) (hU : IsOpen U)
    (hcover : ∀ r∈U, (w r)^2=M.eval (t r))
    (hH : ∀ r∈U, H.eval (t r)≠0)
    (ht : ∀ r∈U, HasDerivAt t (S.eval (t r)*w r/H.eval (t r)) r)
    (hw : ∀ r∈U, HasDerivAt w (R.eval (t r)/H.eval (t r)) r)
    (hV : ∀ r∈U, V r=agRational H F 1 (t r) (w r))
    (r : ℝ) (hr : r∈U) (n : ℕ) : DifferentiableAt ℝ (agActual V n) r := by
  have hdt : H.eval (t r)*(S.eval (t r)*w r/H.eval (t r))=S.eval (t r)*w r := by
    field_simp [hH r hr]
  have hdw : H.eval (t r)*(R.eval (t r)/H.eval (t r))=R.eval (t r) := by
    field_simp [hH r hr]
  have hd := ag_rational_path_derivative M H S R (agNum M H S R F n) t w r _ _ n
    (ht r hr) (hw r hr) (hcover r hr) (hH r hr) hdt hdw
  have he : agActual V n =ᶠ[𝓝 r]
      (fun x => agRational H (agNum M H S R F n) (2*n+1) (t x) (w x)) := by
    filter_upwards [hU.mem_nhds hr] with x hx
    exact ag_actual_jets M H S R F t w V U hU hcover hH ht hw hV n x hx
  exact (hd.congr_of_eventuallyEq he).differentiableAt

/-! AP. Local dynamical existence for any continuous positive speed and
regular classical branch. The global clamped clock is an auxiliary extension,
not a claim about the global physical dynamics. -/

theorem ap_local_positive_ode (F : ℝ → ℝ) (x₀ : ℝ) (hc : Continuous F)
    (hp : 0<F x₀) : ∃ (u : ℝ → ℝ) (ε : ℝ), 0<ε ∧ u 0=x₀ ∧ StrictMono u ∧
      Continuous u ∧ ∀ t∈Set.Ioo (-ε) ε, HasDerivAt u (F (u t)) t := by
  let lo := F x₀/2
  let hi := 2*F x₀
  let S : ℝ → ℝ := fun x => max lo (min hi (F x))
  have hlo : 0<lo := by dsimp [lo]; linarith
  have hhi : 0<hi := by dsimp [hi]; linarith
  have hle : lo≤hi := by dsimp [lo,hi]; linarith
  have hs : Continuous S := continuous_const.max (continuous_const.min hc)
  have hl (x : ℝ) : lo≤S x := le_max_left _ _
  have hh (x : ℝ) : S x≤hi := max_le hle (min_le_left _ _)
  have hpos (x : ℝ) : 0<S x := lt_of_lt_of_le hlo (hl x)
  have hcs : Continuous (fun x : ℝ => (S (x+x₀))⁻¹) :=
    (hs.comp (continuous_id.add continuous_const)).inv₀ (fun x => ne_of_gt (hpos _))
  let T : ℝ → ℝ := fun x => ∫ t in (0:ℝ)..x, (S (t+x₀))⁻¹
  have hd (x : ℝ) : HasDerivAt T ((S (x+x₀))⁻¹) x :=
    (intervalIntegral.integral_hasStrictDerivAt_right (hcs.intervalIntegrable (μ := volume) 0 x)
      (hcs.stronglyMeasurableAtFilter _ _) hcs.continuousAt).hasDerivAt
  have hT : T 0=0 := by simp [T]
  have hb (x : ℝ) : hi⁻¹≤(S (x+x₀))⁻¹ := (inv_le_inv₀ hhi (hpos _)).2 (hh _)
  obtain ⟨θ,_,hleft,hm,hder⟩ := ak_clock_global_inverse T
    (fun x => (S (x+x₀))⁻¹) hi⁻¹ (inv_pos.mpr hhi) hd hb hT
  have hθ : θ 0=0 := by simpa only [hT] using hleft 0
  let u : ℝ → ℝ := fun t => θ t+x₀
  have hu : u 0=x₀ := by simp [u,hθ]
  have hum : StrictMono u := by
    intro x y hxy
    simpa only [u,add_comm] using add_lt_add_right (hm hxy) x₀
  have hud (t : ℝ) : HasDerivAt u (S (u t)) t := by
    simpa [u] using (hder t).add_const x₀
  have huc : Continuous u := continuous_iff_continuousAt.2 (fun t => (hud t).continuousAt)
  have hfc := hc.comp huc
  have hlow : lo<F (u 0) := by rw [hu]; dsimp [lo]; linarith
  have hhigh : F (u 0)<hi := by rw [hu]; dsimp [hi]; linarith
  have he : ∀ᶠ t in 𝓝 (0:ℝ), lo<F (u t) ∧ F (u t)<hi := by
    filter_upwards [continuousAt_const.eventually_lt hfc.continuousAt hlow,
      hfc.continuousAt.eventually_lt continuousAt_const hhigh] with t hl' hh'
    exact ⟨hl',hh'⟩
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨u,ε,hε,hu,hum,huc,?_⟩
  intro t ht
  have ht' : t∈Metric.ball (0:ℝ) ε := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]; exact ht
  obtain ⟨h₁,h₂⟩ := hball ht'
  have heq : S (u t)=F (u t) := by dsimp [S]; rw [min_eq_right h₂.le,max_eq_right h₁.le]
  rw [← heq]; exact hud t

noncomputable def apRad (g L C u : ℝ) : ℝ := (1-4*g*L)*u^2-4*g*C
noncomputable def apInner (g L C K u : ℝ) : ℝ := (u-Real.sqrt (apRad g L C u))/(2*g)-K
noncomputable def apZ (g L C K u : ℝ) : ℝ := Real.sqrt (apInner g L C K u)

theorem ap_branch_constraint (g L C K u : ℝ) (hg : g≠0)
    (hr : 0≤apRad g L C u) (hz : 0≤apInner g L C K u) :
    conic g L C u ((apZ g L C K u)^2+K)=0 := by
  have hs : (apZ g L C K u)^2=apInner g L C K u := Real.sq_sqrt hz
  let v := (apZ g L C K u)^2+K
  have hv : 2*g*v-u= -Real.sqrt (apRad g L C u) := by
    dsimp [v]
    rw [hs]
    unfold apInner
    field_simp [hg]; ring
  have hsq : (2*g*v-u)^2=(1-4*g*L)*u^2-4*g*C := by
    rw [hv,neg_sq]
    exact Real.sq_sqrt hr
  have he : 4*g*conic g L C u v=0 := by
    unfold conic
    linear_combination hsq
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) hg)

theorem ap_branch_differentiable (g L C K u : ℝ) (_hg : g≠0)
    (hr : 0<apRad g L C u) (hz : 0<apInner g L C K u) :
    DifferentiableAt ℝ (apZ g L C K) u := by
  have h₁ : DifferentiableAt ℝ (apRad g L C) u := by unfold apRad; fun_prop
  have h₂ := h₁.hasDerivAt.sqrt (ne_of_gt hr)
  have h₃ := (((hasDerivAt_id u).sub h₂).div_const (2*g)).sub_const K
  exact (h₃.sqrt (ne_of_gt hz)).differentiableAt

/-- Local real classical-branch trajectory for every regular expanding
initial point. No global-in-time or quantum-state assertion is made. -/
theorem ap_general_regular_witness (g L C K u₀ : ℝ) (hg : 0<g) (hu₀ : 0<u₀)
    (hr₀ : 0<apRad g L C u₀) (hz₀ : 0<apInner g L C K u₀) :
    ∃ (u z : ℝ → ℝ) (ε : ℝ), 0<ε ∧ u 0=u₀ ∧ z 0=apZ g L C K u₀ ∧
    StrictMono u ∧ (Set.range (fun t : Set.Ioo (-ε) ε => u t)).Infinite ∧
    ∀ t∈Set.Ioo (-ε) ε, 0<u t ∧ 0<z t ∧
      2*g*((z t)^2+K)<u t ∧ conic g L C (u t) ((z t)^2+K)=0 ∧
      HasDerivAt u (2*u t*z t) t ∧ DifferentiableAt ℝ z t := by
  let Z := apZ g L C K
  have hZ : Continuous Z := by
    change Continuous (fun x => Real.sqrt (apInner g L C K x))
    apply Real.continuous_sqrt.comp
    unfold apInner apRad
    fun_prop
  let F : ℝ → ℝ := fun x => 2*x*Z x
  have hF : Continuous F := (continuous_const.mul continuous_id).mul hZ
  have hF₀ : 0<F u₀ := mul_pos (mul_pos (by norm_num) hu₀) (Real.sqrt_pos.2 hz₀)
  obtain ⟨u,ε,hε,hu,hm,huc,hd⟩ := ap_local_positive_ode F u₀ hF hF₀
  let z := Z ∘ u
  let R := apRad g L C ∘ u
  let J := apInner g L C K ∘ u
  have hR : Continuous R := by dsimp [R,apRad,Function.comp_def]; fun_prop
  have hJ : Continuous J := by dsimp [J,apInner,apRad,Function.comp_def]; fun_prop
  have hR₀ : 0<R 0 := by dsimp [R]; rw [hu]; exact hr₀
  have hJ₀ : 0<J 0 := by dsimp [J]; rw [hu]; exact hz₀
  have hU₀ : 0<u 0 := by rwa [hu]
  have he : ∀ᶠ t in 𝓝 (0:ℝ), 0<u t ∧ 0<R t ∧ 0<J t := by
    filter_upwards [continuousAt_const.eventually_lt huc.continuousAt hU₀,
      continuousAt_const.eventually_lt hR.continuousAt hR₀,
      continuousAt_const.eventually_lt hJ.continuousAt hJ₀] with t a b c
    exact ⟨a,b,c⟩
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp he
  let e := min ε δ
  have hepos : 0<e := lt_min hε hδ
  refine ⟨u,z,e,hepos,hu,by simp [z,Z,hu],hm,ak_strict_mono_infinite_range u hm _ _ (by linarith),?_⟩
  intro t ht
  have htε : t∈Set.Ioo (-ε) ε := ⟨by linarith [ht.1,min_le_left ε δ],by linarith [ht.2,min_le_left ε δ]⟩
  have htδ : t∈Metric.ball (0:ℝ) δ := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
    exact ⟨by linarith [ht.1,min_le_right ε δ],by linarith [ht.2,min_le_right ε δ]⟩
  obtain ⟨ha,hr,hj⟩ := hball htδ
  have hs : (z t)^2=apInner g L C K (u t) := Real.sq_sqrt hj.le
  have hgap : 2*g*((z t)^2+K)=u t-Real.sqrt (apRad g L C (u t)) := by
    rw [hs]; unfold apInner; field_simp [ne_of_gt hg]
    ring
  refine ⟨ha,Real.sqrt_pos.2 hj,by
    rw [hgap]
    have hspos : 0 < Real.sqrt (apRad g L C (u t)) := Real.sqrt_pos.2 hr
    linarith,
    ap_branch_constraint g L C K _ (ne_of_gt hg) hr.le hj.le,hd t htε,?_⟩
  exact (ap_branch_differentiable g L C K _ (ne_of_gt hg) hr hj).comp t (hd t htε).differentiableAt

/-- Arbitrarily weak dimensionless correction at a regular initial point,
for every fixed positive anomaly coupling. L=K=0 and C is positive. -/
theorem ap_weak_initial_data (g η : ℝ) (hg : 0<g) (hη : 0<η) :
    ∃ C u : ℝ, 0<C ∧ 0<u ∧ 0<apRad g 0 C u ∧ 0<apInner g 0 C 0 u ∧
      0<g*(apZ g 0 C 0 u)^2/u ∧ g*(apZ g 0 C 0 u)^2/u<η := by
  let d := min (η/2) (1/4)
  have hd : 0<d := lt_min (by linarith) (by norm_num)
  have hd₁ : d≤1/4 := min_le_right _ _
  have hd₂ : d≤η/2 := min_le_left _ _
  let C := d*(1-d)/g
  have hC : 0<C := div_pos (mul_pos hd (by linarith)) hg
  have hr : apRad g 0 C 1=(1-2*d)^2 := by
    unfold apRad; dsimp [C]; field_simp [ne_of_gt hg]; ring
  have hsq : Real.sqrt (apRad g 0 C 1)=1-2*d := by rw [hr,Real.sqrt_sq (by linarith)]
  have hi : apInner g 0 C 0 1=d/g := by
    unfold apInner; rw [hsq]; field_simp [ne_of_gt hg]; ring
  have hip : 0<apInner g 0 C 0 1 := by rw [hi]; exact div_pos hd hg
  have hz : (apZ g 0 C 0 1)^2=d/g := (Real.sq_sqrt hip.le).trans hi
  refine ⟨C,1,hC,by norm_num,?_,hip,?_,?_⟩
  · rw [hr]; exact pow_pos (by linarith) 2
  · rw [hz]
    have he : g*(d/g)/1=d := by field_simp [ne_of_gt hg]
    rwa [he]
  · rw [hz]
    have he : g*(d/g)/1=d := by field_simp [ne_of_gt hg]
    rw [he]; linarith

/-- The reduced trace follows from the actual differentiated conic on a
nonstationary interval. Here x=(z²+K)/u, y=z'/u (conformal time). -/
theorem ap_trace_from_actual_conic (g L C K : ℝ) (u z : ℝ → ℝ)
    (U : Set ℝ) (hU : IsOpen U) (t dz : ℝ) (ht : t∈U)
    (hu0 : u t≠0) (hz0 : z t≠0)
    (hu : HasDerivAt u (2*u t*z t) t) (hz : HasDerivAt z dz t)
    (hf : ∀ s∈U, conic g L C (u s) ((z s)^2+K)=0) :
    ricci ((z t^2+K)/u t) (dz/u t)-12*L-
      12*g*((z t^2+K)/u t)*(dz/u t)=0 := by
  have h := q_conic_derivative_on_open g L C K u z U hU t _ dz ht hu hz hf
  have he : (2*L*u t-z t^2-K)*u t+(2*g*(z t^2+K)-u t)*dz=0 := by
    have hh : 2*z t*((2*L*u t-z t^2-K)*u t+(2*g*(z t^2+K)-u t)*dz)=0 := by linear_combination h
    exact (mul_eq_zero.mp hh).resolve_left (mul_ne_zero (by norm_num) hz0)
  unfold ricci
  field_simp [hu0]
  linear_combination -6*he

/-! AQ. Spatially flat conformal FLRW in Cartesian coordinates. Explicit
finite-index connection and curvature, with metric jet input a'=v, z=v/a.
No assertion that a general curved spatial chart has been constructed. -/

noncomputable def aqSign (i : Fin 4) : ℝ := if i=0 then -1 else 1
noncomputable def aqDelta (i j : Fin 4) : ℝ := if i=j then 1 else 0
noncomputable def aqEta (i j : Fin 4) : ℝ := aqSign i*aqDelta i j
noncomputable def aqGamma (z : ℝ) (i j k : Fin 4) : ℝ :=
  z*(aqDelta i j*aqDelta k 0+aqDelta i k*aqDelta j 0+aqDelta i 0*aqEta j k)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
/-- Levi-Civita formula from the diagonal conformal metric and its sole
nonzero coordinate derivative, after multiplying by the inverse metric. -/
theorem aq_connection_from_metric_jet (a v : ℝ) (ha : a≠0) (i j k : Fin 4) :
    aqGamma (v/a) i j k = (1/2:ℝ)*∑ m : Fin 4,
      (aqEta i m/a^2)*(2*a*v*(aqDelta j 0*aqEta m k+
        aqDelta k 0*aqEta m j-aqDelta m 0*aqEta j k)) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp (disch := decide) only [aqGamma,aqEta,aqSign,aqDelta,Fin.sum_univ_four,if_pos,if_neg] <;>
    field_simp [ha]
  all_goals ring

noncomputable def aqRiemann (z dz : ℝ) (i j k l : Fin 4) : ℝ :=
  aqDelta k 0*aqGamma dz i l j-aqDelta l 0*aqGamma dz i k j+
  ∑ m : Fin 4, (aqGamma z i k m*aqGamma z m l j-aqGamma z i l m*aqGamma z m k j)

noncomputable def aqRicci (z dz : ℝ) (j l : Fin 4) : ℝ := ∑ i : Fin 4, aqRiemann z dz i j i l

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
theorem aq_ricci_components (z dz : ℝ) (j l : Fin 4) :
    aqRicci z dz j l = if j=l then (if j=0 then -3*dz else dz+2*z^2) else 0 := by
  fin_cases j <;> fin_cases l <;>
    simp (disch := decide) only [aqRicci,aqRiemann,aqGamma,aqEta,aqSign,aqDelta,Fin.sum_univ_four,if_pos,if_neg] <;> ring

set_option maxRecDepth 16384 in
theorem aq_scalar_contraction (a z dz : ℝ) :
    (∑ i : Fin 4, aqSign i*aqRicci z dz i i)/a^2 = ricci (z^2/a^2) (dz/a^2) := by
  simp only [aq_ricci_components]
  simp (disch := decide) only [aqSign,Fin.sum_univ_four,ricci,if_pos,if_neg]
  all_goals ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
theorem aq_ricci_square_contraction (a z dz : ℝ) :
    (∑ i : Fin 4, ∑ j : Fin 4, aqSign i*aqSign j*(aqRicci z dz i j)^2)/a^4 =
      ricciSq (z^2/a^2) (dz/a^2) := by
  by_cases ha : a=0
  · simp [ha,ricciSq]
  · simp only [aq_ricci_components]
    simp (disch := decide) only [aqSign,Fin.sum_univ_four,ricciSq,if_pos,if_neg]
    all_goals (field_simp [ha]; ring)

/-- Orthonormal FLRW curvature tensor in sectional components, valid also
with constant spatial curvature once the warped-product identity is supplied. -/
noncomputable def aqFrameR (x y : ℝ) (i j k l : Fin 4) : ℝ :=
  (if i=0 ∨ j=0 then -y else x)*(aqDelta i k*aqDelta j l-aqDelta i l*aqDelta j k)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem aq_flat_frame_curvature (a z dz : ℝ) (i j k l : Fin 4) :
    aqSign i*aqRiemann z dz i j k l/a^2=aqFrameR (z^2/a^2) (dz/a^2) i j k l := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [aqFrameR,aqRiemann,aqGamma,aqEta,aqSign,aqDelta,Fin.sum_univ_four] <;> ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
theorem aq_riemann_square_contraction (x y : ℝ) :
    (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
      aqSign i*aqSign j*aqSign k*aqSign l*(aqFrameR x y i j k l)^2)=riemannSq x y := by
  simp (disch := decide) only [aqFrameR,aqSign,aqDelta,Fin.sum_univ_four,riemannSq,if_pos,if_neg]
  all_goals ring

noncomputable def aqFrameRicci (x y : ℝ) (j l : Fin 4) : ℝ :=
  ∑ i : Fin 4, aqSign i*aqFrameR x y i j i l

set_option maxRecDepth 16384 in
theorem aq_frame_ricci (x y : ℝ) (j l : Fin 4) :
    aqFrameRicci x y j l=if j=l then (if j=0 then -3*y else y+2*x) else 0 := by
  fin_cases j <;> fin_cases l <;>
    simp (disch := decide) only [aqFrameRicci,aqFrameR,aqDelta,aqSign,Fin.sum_univ_four,if_pos,if_neg] <;> ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem aq_weyl_zero (x y : ℝ) (i j k l : Fin 4) :
    aqFrameR x y i j k l-
      (aqEta i k*aqFrameRicci x y j l-aqEta i l*aqFrameRicci x y j k-
       aqEta j k*aqFrameRicci x y i l+aqEta j l*aqFrameRicci x y i k)/2+
      ricci x y/6*(aqEta i k*aqEta j l-aqEta i l*aqEta j k)=0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [aqFrameR,aq_frame_ricci,aqEta,aqDelta,aqSign,ricci] <;> ring

theorem aq_R2_energy_from_contractions (H x y r q : ℝ) :
    2*ricci x y*(-3*y)+(ricci x y)^2/2+2*(-(-q-3*H*r)-q)=
      oR2Energy H x (ricci x y) r := by unfold ricci oR2Energy; ring

theorem aq_R2_trace_from_contractions (H x y r q : ℝ) :
    2*(ricci x y)^2-2*(ricci x y)^2+6*(-q-3*H*r)=oR2Trace H r q := by
  unfold oR2Trace; ring

/-! AR. Smooth compactly supported separated histories. The distributional
kernel's restriction away from the diagonal is still a physical input. -/
noncomputable def arBump (a b : ℝ) (r : ℝ) : ℝ := expNegInvGlue ((r-a)*(b-r))

theorem ar_bump_smooth (a b : ℝ) : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (arBump a b) := by
  unfold arBump
  exact expNegInvGlue.contDiff.comp (by fun_prop)

theorem ar_bump_positive (a b r : ℝ) (hr : r∈Set.Ioo a b) : 0<arBump a b r :=
  expNegInvGlue.pos_of_pos (mul_pos (sub_pos.mpr hr.1) (sub_pos.mpr hr.2))

theorem ar_bump_zero_outside (a b r : ℝ) (hab : a≤b) (hr : r∉Set.Ioo a b) : arBump a b r=0 := by
  apply expNegInvGlue.zero_of_nonpos
  by_cases h : r≤a
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr (le_trans h hab))
  · have h' : b≤r := le_of_not_gt (fun h' => hr ⟨lt_of_not_ge h,h'⟩)
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (le_of_lt (lt_of_not_ge h))) (sub_nonpos.mpr h')

theorem ar_bump_compact_support (a b : ℝ) (hab : a≤b) : HasCompactSupport (arBump a b) := by
  apply HasCompactSupport.of_support_subset_isCompact (K := Set.Icc a b) isCompact_Icc
  intro r hr
  by_contra hn
  exact hr (ar_bump_zero_outside a b r hab (fun h => hn ⟨h.1.le,h.2.le⟩))

theorem ar_bump_germ_zero (a b : ℝ) (ha : 0<a) (hab : a≤b) :
    arBump a b =ᶠ[𝓝 (0:ℝ)] (fun _ => 0) := by
  have h : ∀ᶠ r : ℝ in 𝓝 0, r<a := Iio_mem_nhds ha
  filter_upwards [h] with r hr
  exact ar_bump_zero_outside a b r hab (fun h' => (not_lt_of_ge hr.le) h'.1)

theorem ar_smooth_history_response (k a b : ℝ) (ha : 0<a) (hab : a<b)
    (hs : ∀ r∈Set.Ioo a b, xTensorTail k r<0) :
    (∫ r in a..b, xTensorTail k r*arBump a b r)<0 := by
  have hc : ContinuousOn (fun r => -(xTensorTail k r*arBump a b r)) (Set.Icc a b) :=
    ((ab_tail_continuous_separated k a b ha).mul (ar_bump_smooth a b).continuous.continuousOn).neg
  have hi := intervalIntegral.intervalIntegral_pos_of_pos_on
    (hc.intervalIntegrable_of_Icc hab.le)
    (fun r hr => neg_pos.mpr (mul_neg_of_neg_of_pos (hs r hr) (ar_bump_positive a b r hr))) hab
  rw [intervalIntegral.integral_neg] at hi
  linarith only [hi]

/-- A smooth compactly supported separated history has a strictly negative
response for every spatial momentum. No contact term can detect its germ. -/
theorem ar_smooth_history_all_momenta (k : ℝ) :
    ∃ (a b : ℝ) (f : ℝ → ℝ), 0<a ∧ a<b ∧ ContDiff ℝ ((⊤ : ENat) : WithTop ENat) f ∧ HasCompactSupport f ∧
      f =ᶠ[𝓝 (0:ℝ)] (fun _ => 0) ∧ (∫ r in a..b, xTensorTail k r*f r)<0 := by
  obtain ⟨ε,hε,he⟩ := ah_tail_negative_near_zero k
  have ha : 0<ε/3 := by positivity
  have hab : ε/3<2*ε/3 := by linarith
  refine ⟨ε/3,2*ε/3,arBump _ _,ha,hab,ar_bump_smooth _ _,ar_bump_compact_support _ _ hab.le,
    ar_bump_germ_zero _ _ ha hab.le,?_⟩
  apply ar_smooth_history_response k _ _ ha hab
  intro r hr
  exact he r ⟨lt_trans ha hr.1,by linarith [hr.2]⟩

theorem ar_smooth_operator_not_germ_local (k : ℝ) :
    ∃ a b : ℝ, 0<a ∧ a<b ∧ ¬ ∀ f g : ℝ → ℝ, ContDiff ℝ ((⊤ : ENat) : WithTop ENat) f → ContDiff ℝ ((⊤ : ENat) : WithTop ENat) g →
      HasCompactSupport f → HasCompactSupport g → f =ᶠ[𝓝 (0:ℝ)] g →
      (∫ r in a..b, xTensorTail k r*f r)=(∫ r in a..b, xTensorTail k r*g r) := by
  obtain ⟨a,b,f,ha,hab,hf,hc,hg,hn⟩ := ar_smooth_history_all_momenta k
  refine ⟨a,b,ha,hab,?_⟩
  intro h
  have hzero : HasCompactSupport (fun _ : ℝ => (0 : ℝ)) :=
    HasCompactSupport.zero
  have he := h f (fun _ => 0) hf contDiff_const hc hzero hg
  have hz : (∫ r in a..b, xTensorTail k r*(0:ℝ))=0 := by simp
  rw [hz] at he
  linarith only [hn,he]

/-! AS. Joint physical parameter realization in the flat, conformal,
free-scalar sector with positive classical radiation and D=0 in the
reference conformal vacuum. Existence of that Hadamard state, and its
renormalized stress tensor with this normalization, are cited QFT inputs,
not Lean constructions. -/

noncomputable def asB : ℝ := -24*yEulerCoefficient
noncomputable def asG (κ : ℝ) : ℝ := κ*asB/12

theorem as_scalar_coupling (κ : ℝ) (hκ : 0<κ) :
    0<asG κ ∧ asG κ= -2*κ*yEulerCoefficient ∧ asG κ=2*κ*ySpin2Coefficient/3 := by
  have he : asG κ= -2*κ*yEulerCoefficient := by unfold asG asB; ring
  have hp := y_background_coupling κ hκ
  refine ⟨?_,he,he.trans hp.2⟩
  rw [he]
  exact hp.1

theorem as_scalar_reduced_friedmann (κ C a x L : ℝ) :
    3*x=3*L+3*C/a^4+κ*(asB*x^2/4) ↔ asG κ*x^2-x+L+C/a^4=0 := by
  simpa [asG] using c_friedmann_reduction κ asB x L C a 0

theorem as_scalar_trace_consistency (κ x y : ℝ) :
    κ*(-asB*x*y) = -12*asG κ*x*y := by unfold asG; ring

theorem as_radiation_realization (κ C : ℝ) (hκ : 0<κ) (hC : 0<C) :
    ∃ ρ₀ : ℝ, 0<ρ₀ ∧ κ*ρ₀/3=C := by
  refine ⟨3*C/κ,div_pos (by positivity) hκ,?_⟩
  field_simp [ne_of_gt hκ]

/-- A positive g from the conformal scalar admits arbitrary weak regular
initial data and a positive classical radiation density. -/
theorem as_joint_weak_initial_data (κ η : ℝ) (hκ : 0<κ) (hη : 0<η) :
    ∃ C u ρ₀ : ℝ, 0<C ∧ 0<u ∧ 0<ρ₀ ∧ κ*ρ₀/3=C ∧
      0<apRad (asG κ) 0 C u ∧ 0<apInner (asG κ) 0 C 0 u ∧
      0<asG κ*(apZ (asG κ) 0 C 0 u)^2/u ∧ asG κ*(apZ (asG κ) 0 C 0 u)^2/u<η := by
  obtain ⟨C,u,hC,hu,hr,hj,hw,hη'⟩ := ap_weak_initial_data (asG κ) η (as_scalar_coupling κ hκ).1 hη
  obtain ⟨ρ₀,hρ,hρ'⟩ := as_radiation_realization κ C hκ hC
  exact ⟨C,u,ρ₀,hC,hu,hρ,hρ',hr,hj,hw,hη'⟩

/-! AP continuation. A reusable real-to-complex bridge with no restriction
on the positive radiation coefficient, and the weak-coupling consequence. -/

noncomputable def apPotential (z : ℝ → ℝ) (K : ℝ) : ℝ → ℂ :=
  fun t => ((deriv z t : ℝ):ℂ)+(z t:ℂ)^2+(K:ℂ)

theorem ap_real_stationary_exclusion (g L C K : ℝ) (hg : 0<g) (hC : 0<C)
    (hb : 0<1-4*g*L) (u z : ℝ → ℝ) (U : Set ℝ) (hU : IsOpen U)
    (hi : (Set.range (fun r : U => u r)).Infinite)
    (hreg : ∀ r∈U, 0<u r ∧ 0<z r)
    (hcon : ∀ r∈U, conic g L C (u r) ((z r)^2+K)=0)
    (hu : ∀ r∈U, HasDerivAt u (2*u r*z r) r)
    (hz : ∀ r∈U, DifferentiableAt ℝ z r) (n : ℕ) (hn : 0<n) (c : ℕ → ℂ) :
    ¬ ∀ r∈U, ajValue (apPotential z K) (ajStationary n c) r=0 := by
  let uc : ℝ → ℂ := fun r => (u r:ℂ)
  let zc : ℝ → ℂ := fun r => (z r:ℂ)
  let b : ℂ := (Real.sqrt (1-4*g*L):ℝ)
  have hb0 : b≠0 := by
    change (↑(Real.sqrt (1-4*g*L)):ℂ)≠0
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 hb))
  have hb2 : b^2=1-4*(g:ℂ)*(L:ℂ) := by
    change (↑(Real.sqrt (1-4*g*L)):ℂ)^2=1-4*(g:ℂ)*(L:ℂ)
    have he := congrArg Complex.ofReal (Real.sq_sqrt hb.le)
    push_cast at he
    exact he
  have hgc : (g:ℂ)≠0 := by exact_mod_cast (ne_of_gt hg)
  have hCc : (C:ℂ)≠0 := by exact_mod_cast (ne_of_gt hC)
  have hic : (Set.range (fun r : U => uc r)).Infinite := by
    have hi' : (Complex.ofReal '' (Set.range (fun r : U => u r))).Infinite :=
      hi.image Complex.ofReal_injective.injOn
    apply hi'.mono
    rintro x ⟨y,⟨r,rfl⟩,rfl⟩
    exact ⟨r,rfl⟩
  apply aj_global_stationary_exclusion b g L C K hb0 hgc hCc hb2 uc zc (apPotential z K) U hU n hn c hic
  · intro r hr
    constructor
    · change (↑(u r):ℂ)≠0
      exact_mod_cast (ne_of_gt (hreg r hr).1)
    · change (↑(z r):ℂ)≠0
      exact_mod_cast (ne_of_gt (hreg r hr).2)
  · intro r hr
    have he := hcon r hr
    unfold conic at he
    have hc := congrArg Complex.ofReal he
    push_cast at hc
    exact hc
  · intro r hr
    have he := (hu r hr).ofReal_comp
    push_cast at he
    exact he
  · intro r hr
    have he := (hz r hr).hasDerivAt.ofReal_comp
    change HasDerivAt (fun t => (z t:ℂ)) (((deriv z r:ℝ):ℂ)+(z r:ℂ)^2+(K:ℂ)-(z r:ℂ)^2-(K:ℂ)) r
    apply he.congr_deriv
    ring

/-- Exact energy and trace balance on the same weak-backreaction trajectory.
The bound here is at the initial point; no global weak-field claim is made. -/
theorem ap_weak_selfconsistent_witness (g η : ℝ) (hg : 0<g) (hη : 0<η) :
    ∃ (C : ℝ) (u z : ℝ → ℝ) (ε : ℝ), 0<C ∧ 0<ε ∧
      0<g*(z 0)^2/u 0 ∧ g*(z 0)^2/u 0<η ∧
      (∀ t∈Set.Ioo (-ε) ε, 0<u t ∧ 0<z t ∧
        HasDerivAt u (2*u t*z t) t ∧ DifferentiableAt ℝ z t ∧
        g*((z t)^2/u t)^2-(z t)^2/u t+C/(u t)^2=0 ∧
        ricci ((z t)^2/u t) (deriv z t/u t)-12*g*((z t)^2/u t)*(deriv z t/u t)=0) ∧
      ∀ n : ℕ, 0<n → ∀ c : ℕ → ℂ,
        ¬ ∀ t∈Set.Ioo (-ε) ε, ajValue (apPotential z 0) (ajStationary n c) t=0 := by
  obtain ⟨C,u₀,hC,hu₀,hr₀,hz₀,hw,hη'⟩ := ap_weak_initial_data g η hg hη
  obtain ⟨u,z,ε,hε,hu,hz,_,hi,hd⟩ := ap_general_regular_witness g 0 C 0 u₀ hg hu₀ hr₀ hz₀
  refine ⟨C,u,z,ε,hC,hε,by rwa [hu,hz],by rwa [hu,hz],?_,?_⟩
  · intro t ht
    obtain ⟨hp,hzp,_,hc,hud,hzd⟩ := hd t ht
    refine ⟨hp,hzp,hud,hzd,?_,?_⟩
    · unfold conic at hc
      have hzero : g*(z t)^4-u t*(z t)^2+C=0 := by
        simp only [add_zero, zero_mul] at hc
        linear_combination hc
      have he : g*((z t)^2/u t)^2-(z t)^2/u t+C/(u t)^2=
          (g*(z t)^4-u t*(z t)^2+C)/(u t)^2 := by
        field_simp [ne_of_gt hp]
      rw [he,hzero,zero_div]
    · have he := ap_trace_from_actual_conic g 0 C 0 u z (Set.Ioo (-ε) ε) isOpen_Ioo t
        (deriv z t) ht (ne_of_gt hp) (ne_of_gt hzp) hud hzd.hasDerivAt
        (fun s hs => (hd s hs).2.2.2.1)
      simpa using he
  · intro n hn c
    apply ap_real_stationary_exclusion g 0 C 0 hg hC (by norm_num) u z _ isOpen_Ioo hi
      (fun t ht => ⟨(hd t ht).1,(hd t ht).2.1⟩) (fun t ht => (hd t ht).2.2.2.1)
      (fun t ht => (hd t ht).2.2.2.2.1) (fun t ht => (hd t ht).2.2.2.2.2) n hn c

/-! AQ continuation. Actual time jets for metric and connection, and the
homogeneous Hessian contraction used by the local curvature counterterm. -/

theorem aq_metric_actual_jet (a : ℝ → ℝ) (t v : ℝ) (ha : HasDerivAt a v t)
    (i j : Fin 4) :
    HasDerivAt (fun r => (a r)^2*aqEta i j) (2*a t*v*aqEta i j) t := by
  apply ((ha.pow 2).mul_const (aqEta i j)).congr_deriv
  norm_num

theorem aq_connection_actual_jet (z : ℝ → ℝ) (t dz : ℝ) (hz : HasDerivAt z dz t)
    (i j k : Fin 4) : HasDerivAt (fun r => aqGamma (z r) i j k) (aqGamma dz i j k) t :=
  hz.mul_const _

noncomputable def aqHessian (z r s : ℝ) (i j : Fin 4) : ℝ :=
  aqDelta i 0*aqDelta j 0*s-aqGamma z 0 i j*r

theorem aq_hessian_frame (a H r q : ℝ) (ha : a≠0) (i j : Fin 4) :
    aqHessian (a*H) (a*r) (a^2*q+a^2*H*r) i j/a^2=
      if i=j then (if i=0 then q else -H*r) else 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [aqHessian,aqGamma,aqEta,aqSign,aqDelta] <;>
    field_simp [ha]
  all_goals ring

set_option maxRecDepth 16384 in
theorem aq_box_homogeneous (a H r q : ℝ) (ha : a≠0) :
    (∑ i : Fin 4, aqSign i*(aqHessian (a*H) (a*r) (a^2*q+a^2*H*r) i i/a^2))=
      -q-3*H*r := by
  simp only [aq_hessian_frame a H r q ha]
  simp (disch := decide) only [aqSign,Fin.sum_univ_four,if_pos,if_neg]
  all_goals ring

set_option maxRecDepth 16384 in
theorem aq_frame_scalar (x y : ℝ) : (∑ i : Fin 4, aqSign i*aqFrameRicci x y i i)=ricci x y := by
  simp only [aq_frame_ricci]
  simp (disch := decide) only [aqSign,Fin.sum_univ_four,ricci,if_pos,if_neg]
  all_goals ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
theorem aq_frame_ricci_square (x y : ℝ) :
    (∑ i : Fin 4, ∑ j : Fin 4, aqSign i*aqSign j*(aqFrameRicci x y i j)^2)=ricciSq x y := by
  simp only [aq_frame_ricci]
  simp (disch := decide) only [aqSign,Fin.sum_univ_four,ricciSq,if_pos,if_neg]
  all_goals ring

theorem aq_frame_euler (x y : ℝ) :
    (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
      aqSign i*aqSign j*aqSign k*aqSign l*(aqFrameR x y i j k l)^2)-
    4*(∑ i : Fin 4, ∑ j : Fin 4, aqSign i*aqSign j*(aqFrameRicci x y i j)^2)+
    (∑ i : Fin 4, aqSign i*aqFrameRicci x y i i)^2=euler x y := by
  rw [aq_riemann_square_contraction,aq_frame_ricci_square,aq_frame_scalar]
  unfold riemannSq ricciSq ricci euler
  ring

/-! AS continuation. The homogeneous Einstein energy and spatial equations
hold together for the reference scalar and classical radiation source.
The state interpretation remains subject to the cited QFT input. -/

noncomputable def asDensity (ρ₀ u x : ℝ) : ℝ := ρ₀/u^2+asB*x^2/4
noncomputable def asPressure (ρ₀ u x y : ℝ) : ℝ := (asDensity ρ₀ u x-asB*x*y)/3

theorem as_both_einstein_components (κ C ρ₀ u x y : ℝ) (_hu : u≠0)
    (hC : κ*ρ₀/3=C)
    (hF : asG κ*x^2-x+C/u^2=0)
    (hT : ricci x y-12*asG κ*x*y=0) :
    3*x=κ*asDensity ρ₀ u x ∧ -(2*y+x)=κ*asPressure ρ₀ u x y := by
  have hE : 3*x=κ*asDensity ρ₀ u x := by
    unfold asG at hF
    unfold asDensity
    rw [← hC] at hF
    linear_combination -3*hF
  refine ⟨hE,?_⟩
  unfold asPressure
  unfold ricci asG at hT
  linear_combination (1:ℝ)/3*hE-(1:ℝ)/3*hT

/-- Joint weak-backreaction solution with a scalar anomaly coefficient,
positive classical radiation, both Einstein equations, and the AJ exclusion
on the very same interval. The value D=0 is a reference-state input. -/
theorem as_scalar_weak_selfconsistent (κ η : ℝ) (hκ : 0<κ) (hη : 0<η) :
    ∃ (ρ₀ : ℝ) (u z : ℝ → ℝ) (ε : ℝ), 0<ρ₀ ∧ 0<ε ∧
      0<asG κ*(z 0)^2/u 0 ∧ asG κ*(z 0)^2/u 0<η ∧
      (∀ t∈Set.Ioo (-ε) ε, 0<u t ∧ 0<z t ∧
        HasDerivAt u (2*u t*z t) t ∧ DifferentiableAt ℝ z t ∧
        3*((z t)^2/u t)=κ*asDensity ρ₀ (u t) ((z t)^2/u t) ∧
        -(2*(deriv z t/u t)+(z t)^2/u t)=κ*asPressure ρ₀ (u t) ((z t)^2/u t) (deriv z t/u t)) ∧
      ∀ n : ℕ, 0<n → ∀ c : ℕ → ℂ,
        ¬ ∀ t∈Set.Ioo (-ε) ε, ajValue (apPotential z 0) (ajStationary n c) t=0 := by
  obtain ⟨C,u,z,ε,hC,hε,hw,hη',hd,hobs⟩ := ap_weak_selfconsistent_witness (asG κ) η (as_scalar_coupling κ hκ).1 hη
  obtain ⟨ρ₀,hρ,hC'⟩ := as_radiation_realization κ C hκ hC
  refine ⟨ρ₀,u,z,ε,hρ,hε,hw,hη',?_,hobs⟩
  intro t ht
  obtain ⟨hu,hz,hud,hzd,hF,hT⟩ := hd t ht
  obtain ⟨hE,hP⟩ := as_both_einstein_components κ C ρ₀ (u t) ((z t)^2/u t) (deriv z t/u t)
    (ne_of_gt hu) hC' hF hT
  exact ⟨hu,hz,hud,hzd,hE,hP⟩


/-! AT: differential expressions acting on actual functions. The common
smooth domain is represented by explicit differentiability of the required
iterated derivatives. No self-adjointness or global finite-gap equivalence
is asserted here. -/

noncomputable def atL (V ψ : ℝ → ℂ) : ℝ → ℂ :=
  fun t => -agActual ψ 2 t+V t*ψ t

noncomputable def atA (f ψ : ℝ → ℂ) : ℝ → ℂ :=
  fun t => f t*agActual ψ 1 t-agActual f 1 t*ψ t/2

theorem at_jet_derivative (f : ℝ → ℂ) (n : ℕ) (t : ℝ)
    (h : DifferentiableAt ℝ (agActual f n) t) :
    HasDerivAt (agActual f n) (agActual f (n+1) t) t := h.hasDerivAt

theorem at_L_derivative (V ψ : ℝ → ℂ) (t : ℝ)
    (hV : DifferentiableAt ℝ V t)
    (hψ : ∀ n : ℕ, DifferentiableAt ℝ (agActual ψ n) t) :
    HasDerivAt (atL V ψ) (-agActual ψ 3 t+agActual V 1 t*ψ t+V t*agActual ψ 1 t) t := by
  have h0 := at_jet_derivative ψ 0 t (hψ 0)
  have h2 := at_jet_derivative ψ 2 t (hψ 2)
  have hv := at_jet_derivative V 0 t hV
  apply (h2.neg.add (hv.mul h0)).congr_deriv
  ring

theorem at_A_derivative (f ψ : ℝ → ℂ) (t : ℝ)
    (hf : ∀ n : ℕ, DifferentiableAt ℝ (agActual f n) t)
    (hp : ∀ n : ℕ, DifferentiableAt ℝ (agActual ψ n) t) :
    HasDerivAt (atA f ψ)
      (agActual f 1 t*agActual ψ 1 t+f t*agActual ψ 2 t-
       (agActual f 2 t*ψ t+agActual f 1 t*agActual ψ 1 t)/2) t := by
  apply (((at_jet_derivative f 0 t (hf 0)).mul (at_jet_derivative ψ 1 t (hp 1))).sub
    (((at_jet_derivative f 1 t (hf 1)).mul (at_jet_derivative ψ 0 t (hp 0))).div_const 2)).congr_deriv
  ring

noncomputable def atA1 (f ψ : ℝ → ℂ) : ℝ → ℂ := fun t =>
  agActual f 1 t*agActual ψ 1 t+f t*agActual ψ 2 t-
    (agActual f 2 t*ψ t+agActual f 1 t*agActual ψ 1 t)/2

theorem at_A1_derivative (f ψ : ℝ → ℂ) (t : ℝ)
    (hf : ∀ n : ℕ, DifferentiableAt ℝ (agActual f n) t)
    (hp : ∀ n : ℕ, DifferentiableAt ℝ (agActual ψ n) t) :
    HasDerivAt (atA1 f ψ)
      (agActual f 2 t*agActual ψ 1 t+2*agActual f 1 t*agActual ψ 2 t+
       f t*agActual ψ 3 t-(agActual f 3 t*ψ t+2*agActual f 2 t*agActual ψ 1 t+
       agActual f 1 t*agActual ψ 2 t)/2) t := by
  have a := (at_jet_derivative f 1 t (hf 1)).mul (at_jet_derivative ψ 1 t (hp 1))
  have b := (at_jet_derivative f 0 t (hf 0)).mul (at_jet_derivative ψ 2 t (hp 2))
  have c := (at_jet_derivative f 2 t (hf 2)).mul (at_jet_derivative ψ 0 t (hp 0))
  apply ((a.add b).sub ((c.add a).div_const 2)).congr_deriv
  change _ = _
  ring

theorem at_A_second (f ψ : ℝ → ℂ) (U : Set ℝ) (hU : IsOpen U) (t : ℝ) (ht : t∈U)
    (hf : ∀ r∈U, ∀ n : ℕ, DifferentiableAt ℝ (agActual f n) r)
    (hp : ∀ r∈U, ∀ n : ℕ, DifferentiableAt ℝ (agActual ψ n) r) :
    agActual (atA f ψ) 2 t =
      agActual f 2 t*agActual ψ 1 t+2*agActual f 1 t*agActual ψ 2 t+
      f t*agActual ψ 3 t-(agActual f 3 t*ψ t+2*agActual f 2 t*agActual ψ 1 t+
      agActual f 1 t*agActual ψ 2 t)/2 := by
  have he : deriv (atA f ψ) =ᶠ[𝓝 t] atA1 f ψ := by
    filter_upwards [hU.mem_nhds ht] with r hr
    exact (at_A_derivative f ψ r (hf r hr) (hp r hr)).deriv
  exact ((at_A1_derivative f ψ t (hf t ht) (hp t ht)).congr_of_eventuallyEq he).deriv

theorem at_actual_commutator (V f ψ : ℝ → ℂ) (U : Set ℝ) (hU : IsOpen U) (t : ℝ) (ht : t∈U)
    (hv : DifferentiableAt ℝ V t)
    (hf : ∀ r∈U, ∀ n : ℕ, DifferentiableAt ℝ (agActual f n) r)
    (hp : ∀ r∈U, ∀ n : ℕ, DifferentiableAt ℝ (agActual ψ n) r) :
    atL V (atA f ψ) t-atA f (atL V ψ) t =
      -2*agActual f 1 t*agActual ψ 2 t+
      (agActual f 3 t/2-f t*agActual V 1 t)*ψ t := by
  have hl : agActual (atL V ψ) 1 t = -agActual ψ 3 t+agActual V 1 t*ψ t+V t*agActual ψ 1 t := (at_L_derivative V ψ t hv (hp t ht)).deriv
  change -agActual (atA f ψ) 2 t+V t*atA f ψ t-
    (f t*agActual (atL V ψ) 1 t-agActual f 1 t*atL V ψ t/2)=_
  rw [at_A_second f ψ U hU t ht hf hp,hl]
  unfold atA atL
  ring

theorem at_eigenfunction_commutator (V f ψ : ℝ → ℂ) (E : ℂ)
    (U : Set ℝ) (hU : IsOpen U) (t : ℝ) (ht : t∈U)
    (hv : DifferentiableAt ℝ V t)
    (hf : ∀ r∈U, ∀ n : ℕ, DifferentiableAt ℝ (agActual f n) r)
    (hp : ∀ r∈U, ∀ n : ℕ, DifferentiableAt ℝ (agActual ψ n) r)
    (he : atL V ψ t=E*ψ t) :
    atL V (atA f ψ) t-atA f (atL V ψ) t =
      ((agActual f 3 t-4*V t*agActual f 1 t-2*agActual V 1 t*f t)/2+
       2*E*agActual f 1 t)*ψ t := by
  rw [at_actual_commutator V f ψ U hU t ht hv hf hp]
  have h : agActual ψ 2 t=(V t-E)*ψ t := by
    unfold atL at he
    linear_combination -he
  exact ao_lax_eigenfunction_reduction (f t) (agActual f 1 t) (agActual f 3 t)
    (V t) (agActual V 1 t) E (ψ t) (agActual ψ 2 t) h

/-! AU: the inverse metric, Einstein tensor and covariant perfect-fluid
components in the conformal coordinate chart. -/

noncomputable def auMetric (u : ℝ) (i j : Fin 4) : ℝ := u*aqEta i j
noncomputable def auInvMetric (u : ℝ) (i j : Fin 4) : ℝ := aqEta i j/u

theorem au_inverse_metric (u : ℝ) (hu : u≠0) (i j : Fin 4) :
    (∑ k : Fin 4, auMetric u i k*auInvMetric u k j)=aqDelta i j := by
  fin_cases i <;> fin_cases j <;>
    simp (disch := decide) only [auMetric,auInvMetric,aqEta,aqSign,aqDelta,Fin.sum_univ_four,if_pos,if_neg] <;>
    field_simp [hu] <;> ring

noncomputable def auEinstein (x y : ℝ) (i j : Fin 4) : ℝ :=
  aqFrameRicci x y i j-ricci x y/2*aqEta i j

theorem au_einstein_components (x y : ℝ) (i j : Fin 4) :
    auEinstein x y i j=if i=j then (if i=0 then 3*x else -(2*y+x)) else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp (disch := decide) only [auEinstein,aq_frame_ricci,ricci,aqEta,aqSign,aqDelta,if_pos,if_neg] <;> ring

noncomputable def auFluid (ρ p : ℝ) (i j : Fin 4) : ℝ :=
  if i=j then (if i=0 then ρ else p) else 0

theorem au_full_frame_equation (κ x y ρ p : ℝ) (hE : 3*x=κ*ρ) (hP : -(2*y+x)=κ*p)
    (i j : Fin 4) : auEinstein x y i j=κ*auFluid ρ p i j := by
  rw [au_einstein_components]
  by_cases hij : i=j
  · by_cases hi : i=0
    · simp [auFluid,hij,hi,hE]
    · simp [auFluid,hij,hi,hP]
  · simp [auFluid,hij]

theorem au_full_coordinate_equation (u κ x y ρ p : ℝ) (hE : 3*x=κ*ρ) (hP : -(2*y+x)=κ*p)
    (i j : Fin 4) : u*auEinstein x y i j=κ*(u*auFluid ρ p i j) := by
  rw [au_full_frame_equation κ x y ρ p hE hP]
  ring

/-! AV: conformal rescaling on finite test families and uniqueness of the
homogeneous renormalized density from trace and conservation. This is not
an implementation of distributions, the CCR algebra or the Hadamard
wavefront-set condition. The trace coefficient remains a QFT input. -/

theorem av_rescaled_positive_form {ι : Type*} [Fintype ι]
    (Q : (ι → ℂ) → ℝ) (hQ : ∀ f, 0≤Q f) (a : ι → ℝ) (f : ι → ℂ) :
    0≤Q (fun i => f i/(a i:ℂ)) := hQ _

theorem av_rescale_inverse {ι : Type*} (a : ι → ℝ) (ha : ∀ i, a i≠0) (f : ι → ℂ) :
    (fun i => (f i/(a i:ℂ))*(a i:ℂ))=f := by
  funext i
  have h : (a i:ℂ)≠0 := by exact_mod_cast ha i
  field_simp [h]

theorem av_rescaled_form_identity {ι : Type*}
    (Q : (ι → ℂ) → ℝ) (a : ι → ℝ) (ha : ∀ i, a i≠0) (f : ι → ℂ) :
    Q (fun i => (f i*(a i:ℂ))/(a i:ℂ))=Q f := by
  congr 1
  funext i
  have h : (a i:ℂ)≠0 := by exact_mod_cast ha i
  field_simp [h]

noncomputable def avVacDensity (x : ℝ) : ℝ := asB*x^2/4
noncomputable def avVacPressure (x y : ℝ) : ℝ := (avVacDensity x-asB*x*y)/3

theorem av_vacuum_trace (x y : ℝ) : -avVacDensity x+3*avVacPressure x y=-asB*x*y := by
  unfold avVacPressure
  ring

theorem av_vacuum_conservation (x y H dx : ℝ) (hx : dx=2*H*(y-x)) :
    asB*x*dx/2+3*H*(avVacDensity x+avVacPressure x y)=0 := by
  rw [hx]
  unfold avVacDensity avVacPressure
  ring

theorem av_weighted_state_difference (a r s : ℝ → ℝ) (U : Set ℝ)
    (ho : IsOpen U) (hc : IsPreconnected U) (v dr ds : ℝ → ℝ)
    (ha : ∀ t∈U, HasDerivAt a (v t) t)
    (hr : ∀ t∈U, HasDerivAt r (dr t) t)
    (hs : ∀ t∈U, HasDerivAt s (ds t) t)
    (h : ∀ t∈U, a t*(dr t-ds t)+4*v t*(r t-s t)=0)
    (t₀ t : ℝ) (h₀ : t₀∈U) (ht : t∈U) :
    (a t)^4*(r t-s t)=(a t₀)^4*(r t₀-s t₀) := by
  have hd (q : ℝ) (hq : q∈U) : HasDerivAt (fun t => (a t)^4*(r t-s t)) 0 q := by
    apply (((ha q hq).pow 4).mul ((hr q hq).sub (hs q hq))).congr_deriv
    linear_combination (a q)^3*(h q hq)
  exact ho.is_const_of_deriv_eq_zero hc
    (fun q hq => (hd q hq).differentiableAt.differentiableWithinAt)
    (fun q hq => (hd q hq).deriv) ht h₀

theorem av_reference_uniqueness (a r s : ℝ → ℝ) (U : Set ℝ)
    (ho : IsOpen U) (hc : IsPreconnected U) (v dr ds : ℝ → ℝ)
    (ha : ∀ t∈U, HasDerivAt a (v t) t)
    (hr : ∀ t∈U, HasDerivAt r (dr t) t)
    (hs : ∀ t∈U, HasDerivAt s (ds t) t)
    (h : ∀ t∈U, a t*(dr t-ds t)+4*v t*(r t-s t)=0)
    (hn : ∀ t∈U, a t≠0) (t₀ : ℝ) (h₀ : t₀∈U) (he : r t₀=s t₀) :
    ∀ t∈U, r t=s t := by
  intro t ht
  have hh := av_weighted_state_difference a r s U ho hc v dr ds ha hr hs h t₀ t h₀ ht
  rw [he,sub_self,mul_zero] at hh
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (pow_ne_zero 4 (hn t ht)))

/-! AW: spectral discontinuity and robustness of the separated response.
The logarithmic response symbol and the separated QFT kernel identification
are not derived from a stress-tensor operator-valued distribution here. -/

theorem aw_positive_spectral_weight (b x : ℝ) (hb : 0<b) (hx : 0<x) :
    0< -wAbsorptive b x := by
  rw [wAbsorptive,if_pos hx]
  have hp : 0<Real.pi := Real.pi_pos
  have h : 0<b*Real.pi*x^2 := by positivity
  linarith

theorem aw_symbol_discontinuity (b μ x : ℝ) (hx : 0<x) :
    (wRetardedSymbol b μ x).im-(-(wRetardedSymbol b μ x).im) = -2*b*Real.pi*x^2 := by
  rw [w_symbol_imaginary_part,wAbsorptive,if_pos hx]
  ring

theorem aw_contact_independent_response (k : ℝ) (J : (ℝ → ℝ) → ℝ)
    (hJ : ∀ f g : ℝ → ℝ, f =ᶠ[𝓝 (0:ℝ)] g → J f=J g) :
    ∃ (a b : ℝ) (f : ℝ → ℝ), 0<a ∧ a<b ∧
      ContDiff ℝ ((⊤ : ENat) : WithTop ENat) f ∧ HasCompactSupport f ∧
      f =ᶠ[𝓝 (0:ℝ)] (fun _ => 0) ∧
      (∫ r in a..b, xTensorTail k r*f r)+J f<J (fun _ => 0) := by
  obtain ⟨a,b,f,ha,hab,hf,hc,hg,hn⟩ := ar_smooth_history_all_momenta k
  refine ⟨a,b,f,ha,hab,hf,hc,hg,?_⟩
  rw [hJ f (fun _ => 0) hg]
  linarith

/-! AX: common witness for the complete frame equation and all stationary
KdV exclusions. QFT state realization and kernel identification are not
encoded as proved facts. No spectral claim outside the local domain. -/

theorem ax_frame_obstruction (κ η : ℝ) (hκ : 0<κ) (hη : 0<η) :
    ∃ (ρ₀ : ℝ) (u z : ℝ → ℝ) (ε : ℝ), 0<ρ₀ ∧ 0<ε ∧
      0<asG κ*(z 0)^2/u 0 ∧ asG κ*(z 0)^2/u 0<η ∧
      (∀ t∈Set.Ioo (-ε) ε, 0<u t ∧ 0<z t ∧
        HasDerivAt u (2*u t*z t) t ∧ DifferentiableAt ℝ z t ∧
        ∀ i j : Fin 4,
          auEinstein ((z t)^2/u t) (deriv z t/u t) i j =
          κ*auFluid (asDensity ρ₀ (u t) ((z t)^2/u t))
            (asPressure ρ₀ (u t) ((z t)^2/u t) (deriv z t/u t)) i j) ∧
      ∀ n : ℕ, 0<n → ∀ c : ℕ → ℂ,
        ¬ ∀ t∈Set.Ioo (-ε) ε, ajValue (apPotential z 0) (ajStationary n c) t=0 := by
  obtain ⟨ρ₀,u,z,ε,hρ,hε,hw,hη',hd,hobs⟩ := as_scalar_weak_selfconsistent κ η hκ hη
  refine ⟨ρ₀,u,z,ε,hρ,hε,hw,hη',?_,hobs⟩
  intro t ht
  obtain ⟨hu,hz,hud,hzd,hE,hP⟩ := hd t ht
  exact ⟨hu,hz,hud,hzd,fun i j => au_full_frame_equation κ _ _ _ _ hE hP i j⟩

end EBP

#print axioms EBP.background_X
#print axioms EBP.background_Y
#print axioms EBP.background_ricci
#print axioms EBP.background_euler
#print axioms EBP.background_ricciSq
#print axioms EBP.background_riemannSq
#print axioms EBP.conformal_weyl_identity
#print axioms EBP.gauss_bonnet_identity
#print axioms EBP.anomaly_from_euler
#print axioms EBP.anomaly_even
#print axioms EBP.anomaly_strict_decrease
#print axioms EBP.anomaly_injective_positive
#print axioms EBP.two_point_obstruction
#print axioms EBP.elliptic_backreaction_obstruction
#print axioms EBP.stress_trace
#print axioms EBP.stress_difference
#print axioms EBP.stress_derivative
#print axioms EBP.stress_conservation_algebra
#print axioms EBP.anomaly_equation_of_state
#print axioms EBP.discriminant_identity
#print axioms EBP.discriminant_nonnegative
#print axioms EBP.restricted_minimum_scale
#print axioms EBP.curve_quotient

#print axioms EBP.b_ricci_from_jets
#print axioms EBP.b_euler_from_jets
#print axioms EBP.b_acceleration_from_first_integral
#print axioms EBP.b_ricci_derivative_zero
#print axioms EBP.b_trace_determines_pressure
#print axioms EBP.b_conservation_trace_equiv
#print axioms EBP.b_reconstruction_weighted_derivative
#print axioms EBP.b_weighted_difference_derivative
#print axioms EBP.b_reconstruction_pointwise
#print axioms EBP.b_reconstruction_constant_unique

#print axioms EBP.c_weighted_difference_constant
#print axioms EBP.c_global_reconstruction
#print axioms EBP.c_geometry_kinematic_identity
#print axioms EBP.c_conformal_stress_trace
#print axioms EBP.c_conformal_conservation
#print axioms EBP.c_friedmann_reduction
#print axioms EBP.c_branch_factorization
#print axioms EBP.c_classical_branch_rationalized
#print axioms EBP.c_branch_collision
#print axioms EBP.c_differentiated_constraint
#print axioms EBP.c_collision_obstructs_finite_derivative
#print axioms EBP.c_acceleration_from_response
#print axioms EBP.d_conic_discriminant
#print axioms EBP.d_conic_smooth_affine
#print axioms EBP.d_conic_centered_form
#print axioms EBP.d_lift_equation
#print axioms EBP.d_lift_even_scale
#print axioms EBP.d_lift_even_velocity
#print axioms EBP.d_zero_scale_fiber
#print axioms EBP.d_no_real_zero_scale_fiber
#print axioms EBP.d_turning_fiber
#print axioms EBP.d_flat_turning_unique
#print axioms EBP.d_time_differential_identity

#print axioms EBP.e_homogeneous
#print axioms EBP.e_euler_gradient
#print axioms EBP.e_affine_gradient_regular
#print axioms EBP.e_infinity_gradient_regular
#print axioms EBP.e_infinity_slope
#print axioms EBP.e_distinct_infinity_slopes
#print axioms EBP.e_collision_nonzero_coordinates
#print axioms EBP.e_collision_simple_projection
#print axioms EBP.e_collision_tangent
#print axioms EBP.f_scale_squared_constraint
#print axioms EBP.f_cubic_coefficients
#print axioms EBP.f_quadratic_three_zeros
#print axioms EBP.f_affine_conic_obstruction
#print axioms EBP.f_velocity_affine
#print axioms EBP.f_restricted_cubic_obstruction
#print axioms EBP.f_collision_jet_obstruction
#print axioms EBP.f_distinct_pole_coefficients
#print axioms EBP.f_squared_discriminant
#print axioms EBP.f_negative_discriminant_witness
#print axioms EBP.f_no_polynomial_velocity_square
#print axioms EBP.f_no_polynomial_first_integral_profile

#print axioms EBP.g_constant_trace_counterterm
#print axioms EBP.g_box_constant
#print axioms EBP.g_counterterm_shift
#print axioms EBP.g_compensating_trace
#print axioms EBP.g_compensator_strict_increase
#print axioms EBP.g_nonincreasing_trace_obstruction
#print axioms EBP.g_bounded_trace_gap
#print axioms EBP.h_exact_response
#print axioms EBP.h_linear_response_unique
#print axioms EBP.h_linear_response_value
#print axioms EBP.h_collision_source_sign
#print axioms EBP.h_collision_no_linear_response
#print axioms EBP.h_sum_conservation
#print axioms EBP.h_compensation_conservation
#print axioms EBP.h_constant_trace_solution
#print axioms EBP.h_compensation_density
#print axioms EBP.h_compensation_negative_near_zero
#print axioms EBP.h_compensating_pressure
#print axioms EBP.h_compensating_nec_identity
#print axioms EBP.h_compensating_nec_obstruction

#print axioms EBP.i_turning_two_roots
#print axioms EBP.i_turning_positive_parameters
#print axioms EBP.i_turning_discriminant
#print axioms EBP.i_no_two_turning_nonpositive_curvature
#print axioms EBP.i_classical_branch_curvature_order
#print axioms EBP.i_quantum_branch_curvature_order
#print axioms EBP.i_regular_response_excludes_collision
#print axioms EBP.i_no_classical_bounce_nonpositive_curvature
#print axioms EBP.j_stationary_turning_equation
#print axioms EBP.j_distinct_stationary_radii_require_closed
#print axioms EBP.j_attained_extrema_require_closed
#print axioms EBP.j_global_extrema_no_go
#print axioms EBP.j_two_turning_gap
#print axioms EBP.j_two_turning_upper_coupling

#print axioms EBP.j_upper_turning_classical
#print axioms EBP.j_regular_upper_turning_acceleration
#print axioms EBP.j_no_regular_two_turning_cycle

#print axioms EBP.k_turning_polynomial_factor
#print axioms EBP.k_turning_polynomial_negative
#print axioms EBP.k_conic_shift_identity
#print axioms EBP.k_classical_branch_turning_polynomial_nonnegative
#print axioms EBP.k_intermediate_radius_quantum_branch
#print axioms EBP.k_upper_fiber_zero_or_gap
#print axioms EBP.k_no_continuous_two_turning_profile
#print axioms EBP.k_no_C1_attained_extrema_cycle
#print axioms EBP.l_constant_sum_product_roots
#print axioms EBP.l_continuous_two_value_profile
#print axioms EBP.l_constant_ricci_euler_profile
#print axioms EBP.l_constant_ricci_trace_rigidity
#print axioms EBP.l_nonstatic_constant_curvature
#print axioms EBP.l_constant_X_excludes_radiation_motion
#print axioms EBP.m_static_balance
#print axioms EBP.m_static_positive_parameters
#print axioms EBP.m_static_discriminant_zero
#print axioms EBP.m_static_radius_unique
#print axioms EBP.m_static_classical_branch
#print axioms EBP.m_static_turning_polynomial_square
#print axioms EBP.m_collision_requires_stationarity
#print axioms EBP.m_collision_stationary_radius

#print axioms EBP.n_periodic_attains_extrema
#print axioms EBP.n_no_positive_periodic_constraint
#print axioms EBP.n_periodic_primitive_nonnegative
#print axioms EBP.o_R2_energy_equivalent
#print axioms EBP.o_R2_constant_scalar
#print axioms EBP.o_R2_stationary_energy
#print axioms EBP.o_R2_conservation_jet
#print axioms EBP.o_modified_stationary_constraint
#print axioms EBP.o_flat_stationary_obstruction
#print axioms EBP.o_weighted_trace_flux_jet
#print axioms EBP.o_trace_flux_derivative
#print axioms EBP.o_trace_bulk_nonnegative
#print axioms EBP.o_zero_bulk_forces_stationarity
#print axioms EBP.o_periodic_trace_no_go
#print axioms EBP.o_weighted_trace_from_geometry
#print axioms EBP.o_geometric_periodic_trace_no_go

#print axioms EBP.p_C1_periodic_constraint
#print axioms EBP.p_periodic_derivative_profile
#print axioms EBP.p_periodic_geometric_trace_chain
#print axioms EBP.p_curvature_period_from_scale
#print axioms EBP.p_trace_no_go_scale_period_only
#print axioms EBP.p_constraint_trace_jet
#print axioms EBP.p_weighted_constraint_propagation
#print axioms EBP.p_R2_energy_derivative
#print axioms EBP.p_constraint_derivative
#print axioms EBP.p_trace_propagates_friedmann
#print axioms EBP.p_constraint_implies_trace_nonstationary
#print axioms EBP.p_static_witness
#print axioms EBP.p_static_linear_acceleration
#print axioms EBP.p_static_positive_linear_coefficient
#print axioms EBP.q_negative_discriminant_interval
#print axioms EBP.q_rational_squared_discriminant
#print axioms EBP.q_no_rational_velocity_square
#print axioms EBP.q_no_rational_first_integral_profile
#print axioms EBP.q_nonstationary_witness
#print axioms EBP.q_tensor_centered_identity
#print axioms EBP.q_tensor_rational_relation
#print axioms EBP.q_no_rational_tensor_relation
#print axioms EBP.q_no_rational_tensor_profile
#print axioms EBP.q_conic_derivative_on_open
#print axioms EBP.q_geometric_tensor_rational_obstruction

#print axioms EBP.r_complex_centered
#print axioms EBP.r_collision_nonzero_discriminant
#print axioms EBP.r_collision_numerator
#print axioms EBP.r_collision_local_factor
#print axioms EBP.r_collision_factor_unit
#print axioms EBP.r_complex_tensor_centered
#print axioms EBP.r_tensor_cannot_be_finite_at_collision
#print axioms EBP.r_stationary_collision_factor
#print axioms EBP.r_ordinary_collision_orders
#print axioms EBP.r_stationary_collision_orders
#print axioms EBP.r_collision_order_excludes_laurent
#print axioms EBP.s_collision_opposite_nonstationary
#print axioms EBP.s_stationary_collision_parameter
#print axioms EBP.s_no_real_discriminant_zero_parameter
#print axioms EBP.s_zero_anomaly_classical
#print axioms EBP.s_zero_radiation_constant_X
#print axioms EBP.s_zero_radiation_conic_factor
#print axioms EBP.s_zero_radiation_affine_potential
#print axioms EBP.s_kdv_nonlinear_order_gap
#print axioms EBP.s_kdv_lower_linear_order_gap
#print axioms EBP.s_collision_derivative_leading_nonzero
#print axioms EBP.s_ordinary_collision_witness
#print axioms EBP.s_stationary_collision_witness

#print axioms EBP.r_time_differential_jet
#print axioms EBP.r_stationary_time_differential_jet
#print axioms EBP.s_generic_regular_witness

#print axioms EBP.t_analytic_factor_order
#print axioms EBP.t_analytic_to_meromorphic_order
#print axioms EBP.t_analytic_unit_order
#print axioms EBP.t_time_order_from_derivative
#print axioms EBP.t_time_order_from_weighted_derivative
#print axioms EBP.t_ordinary_coordinate_order
#print axioms EBP.t_stationary_coordinate_order
#print axioms EBP.t_curve_potential_order
#print axioms EBP.t_ramified_meromorphic_obstruction
#print axioms EBP.t_ordinary_collision_no_meromorphic
#print axioms EBP.t_stationary_collision_no_meromorphic
#print axioms EBP.u_ordinary_complex_collision_exists
#print axioms EBP.u_iterated_time_derivative_order
#print axioms EBP.u_differential_monomial_order
#print axioms EBP.u_zero_germ_order
#print axioms EBP.u_finite_sum_order_above
#print axioms EBP.u_leading_order_no_cancellation
#print axioms EBP.u_weighted_monomial_gap
#print axioms EBP.u_stationary_weighted_equation_obstruction

#print axioms EBP.v_conic_parameter_product
#print axioms EBP.v_conic_parameter_nonzero
#print axioms EBP.v_conic_parameter_inverse
#print axioms EBP.v_conic_parameter_forward
#print axioms EBP.v_double_cover_equation
#print axioms EBP.v_cover_pole_coefficient_nonzero
#print axioms EBP.v_polynomial_identity_transfer
#print axioms EBP.v_ordinary_chart_time_identity
#print axioms EBP.v_ordinary_chart_orders
#print axioms EBP.w_symbol_imaginary_part
#print axioms EBP.w_spacelike_no_absorption
#print axioms EBP.w_timelike_nonzero_absorption
#print axioms EBP.w_absorption_scale_independent
#print axioms EBP.w_no_polynomial_absorptive_symbol
#print axioms EBP.w_no_rational_absorptive_symbol
#print axioms EBP.w_real_local_counterterm_preserves_absorption
#print axioms EBP.w_conformal_weight_preserves_absorption
#print axioms EBP.w_no_rational_frequency_absorption

#print axioms EBP.x_bare_kernel_derivative
#print axioms EBP.x_tensor_tail_jet
#print axioms EBP.x_tensor_tail_scaled
#print axioms EBP.x_tensor_tail_zero_momentum
#print axioms EBP.x_tensor_tail_negative_small
#print axioms EBP.x_scaled_tail_limit
#print axioms EBP.x_weighted_tail_nonzero
#print axioms EBP.x_germ_locality_obstruction
#print axioms EBP.y_scalar_anomaly_ratio
#print axioms EBP.y_spin2_positive
#print axioms EBP.y_background_coupling
#print axioms EBP.y_renormalized_symbol_invariant
#print axioms EBP.y_trace_variation
#print axioms EBP.y_ward_linearization
#print axioms EBP.z_cover_simple_pole
#print axioms EBP.z_no_meromorphic_square_simple_pole
#print axioms EBP.z_cover_not_meromorphic_square
#print axioms EBP.z_flat_inverse_im
#print axioms EBP.z_no_real_timelike_tensor_zero
#print axioms EBP.z_null_tensor_mode
#print axioms EBP.z_laplace_minimum
#print axioms EBP.z_laplace_minimum_attained
#print axioms EBP.z_no_positive_real_laplace_root
#print axioms EBP.z_critical_laplace_root
#print axioms EBP.x_tail_eventually_nonzero
#print axioms EBP.z_cover_some_nonsquare_germ
#print axioms EBP.z_physical_cover_nonsquare_germ
#print axioms EBP.z_laplace_scale_positive
#print axioms EBP.z_flat_inverse_spacelike_factor
#print axioms EBP.z_no_real_exponential_tensor_root
#print axioms EBP.x_cos_quotient_jet
#print axioms EBP.x_sin_quotient_jet
#print axioms EBP.x_kernel_jet1_derivative
#print axioms EBP.x_kernel_jet2_derivative
#print axioms EBP.x_kernel_jet3_derivative
#print axioms EBP.x_kernel_first_jet
#print axioms EBP.x_tensor_tail_actual_jets

#print axioms EBP.aa_cover_numerator_eval
#print axioms EBP.aa_cover_numerator_degree
#print axioms EBP.aa_cover_numerator_trailing
#print axioms EBP.aa_cover_numerator_nonzero
#print axioms EBP.aa_cover_norm_trivial
#print axioms EBP.aa_global_cover_identity
#print axioms EBP.aa_physical_global_identity
#print axioms EBP.aa_base_time_jet
#print axioms EBP.aa_cover_velocity_jet
#print axioms EBP.aa_cover_pair_product
#print axioms EBP.aa_cover_pair_inverse
#print axioms EBP.ab_tail_continuous_separated
#print axioms EBP.ab_separated_tail_integral_negative
#print axioms EBP.ab_zero_momentum_integrated_response
#print axioms EBP.ab_history_bump_germ_zero
#print axioms EBP.ab_history_bump_positive
#print axioms EBP.ab_history_response_nonzero
#print axioms EBP.ac_laplace_scale_invariant
#print axioms EBP.ac_critical_exponential_root
#print axioms EBP.ac_large_laplace_positive
#print axioms EBP.ac_large_momentum_no_real_growth

#print axioms EBP.ad_ward_path_derivative
#print axioms EBP.ad_conserved_family_linearized
#print axioms EBP.ae_no_rational_cover_square
#print axioms EBP.ae_no_rational_square_on_infinite_set
#print axioms EBP.ae_rational_identity_transfer
#print axioms EBP.af_laplace_continuous_positive
#print axioms EBP.af_supercritical_upper_root
#print axioms EBP.af_low_momentum_growth_iff

#print axioms EBP.ag_eval_add
#print axioms EBP.ag_eval_sub
#print axioms EBP.ag_eval_scale
#print axioms EBP.ag_eval_mul
#print axioms EBP.ag_eval_sum
#print axioms EBP.ag_global_pair_identity
#print axioms EBP.ag_collision_jet_nonzero
#print axioms EBP.ag_weight_gap
#print axioms EBP.ag_cleared_collision_nonzero
#print axioms EBP.ag_global_weighted_obstruction
#print axioms EBP.ag_physical_collision_data
#print axioms EBP.ag_physical_cover
#print axioms EBP.ag_physical_global_obstruction
#print axioms EBP.ag_pair_path_derivative
#print axioms EBP.ag_quotient_step_algebra
#print axioms EBP.ag_rational_path_derivative
#print axioms EBP.ag_actual_jets
#print axioms EBP.ag_actual_monomial
#print axioms EBP.ag_clear_actual_equation
#print axioms EBP.ag_global_time_equation_obstruction
#print axioms EBP.ag_conic_path_derivative
#print axioms EBP.ag_physical_parameter_values
#print axioms EBP.ag_physical_potential_value
#print axioms EBP.ag_cover_path_derivative
#print axioms EBP.ag_velocity_polynomial_identity
#print axioms EBP.ag_ebot_global_spectral_rigidity
#print axioms EBP.ah_tail_negative_near_zero
#print axioms EBP.ah_history_witness_all_momenta
#print axioms EBP.ah_history_operator_not_local
#print axioms EBP.ah_inverse_scale_invariant
#print axioms EBP.ai_laplace_strict_increase
#print axioms EBP.ai_high_momentum_growth_iff
#print axioms EBP.ai_all_momentum_real_growth_iff

#print axioms EBP.aj_dmon_stats
#print axioms EBP.aj_grade_append
#print axioms EBP.aj_grade_weaken
#print axioms EBP.aj_grade_scale
#print axioms EBP.aj_grade_prod
#print axioms EBP.aj_grade_diff
#print axioms EBP.aj_grade_flatMap
#print axioms EBP.aj_diff_cons_linear
#print axioms EBP.aj_grade_linear
#print axioms EBP.aj_rest_grade
#print axioms EBP.aj_gd_normal
#print axioms EBP.aj_gd_flow_normal
#print axioms EBP.aj_nonlinear_flow_weight
#print axioms EBP.aj_lower_flow_weight
#print axioms EBP.ak_z_initial
#print axioms EBP.ak_z_constraint
#print axioms EBP.ak_z_differentiable
#print axioms EBP.ak_clock_global_inverse
#print axioms EBP.ak_clock_solution
#print axioms EBP.ak_strict_mono_infinite_range
#print axioms EBP.ak_regular_dynamic_witness
#print axioms EBP.al_tensor_rescale_jet
#print axioms EBP.al_classical_glt_potential
#print axioms EBP.al_glt_global_obstruction
#print axioms EBP.am_zero_radiation_root
#print axioms EBP.am_zero_radiation_two_roots
#print axioms EBP.am_degenerate_discriminant_iff
#print axioms EBP.am_degenerate_discriminant_sign
#print axioms EBP.am_degenerate_branches
#print axioms EBP.am_degenerate_velocity_cubic
#print axioms EBP.am_static_iff
#print axioms EBP.am_static_actual_witness
#print axioms EBP.an_effective_radiation_condition
#print axioms EBP.an_R2_redistribution
#print axioms EBP.an_R2_trace_redistribution
#print axioms EBP.an_reduced_sector_not_generic
#print axioms EBP.an_scale_invariance_growth
#print axioms EBP.an_trace_obstruction_all_local_shifts
#print axioms EBP.aj_value_cons
#print axioms EBP.aj_value_fin
#print axioms EBP.aj_stationary_normal
#print axioms EBP.aj_global_stationary_exclusion
#print axioms EBP.ak_nonvacuous_global_hierarchy
#print axioms EBP.aj_list_sum_mul
#print axioms EBP.aj_monomial_derivative
#print axioms EBP.aj_value_append
#print axioms EBP.aj_value_diff
#print axioms EBP.ak_scale_factor_witness
#print axioms EBP.al_glt_stationary_exclusion
#print axioms EBP.am_classical_quartic_iff
#print axioms EBP.am_zero_radiation_real_roots
#print axioms EBP.am_static_positive_classification

#print axioms EBP.ao_resolvent_cancellation
#print axioms EBP.ao_lax_commutator_jet
#print axioms EBP.ao_lax_eigenfunction_reduction
#print axioms EBP.ao_lenard_lax_step
#print axioms EBP.ao_lax_telescoping
#print axioms EBP.ao_monomial_append
#print axioms EBP.ao_value_scale
#print axioms EBP.ao_value_map_prod
#print axioms EBP.ao_value_prod
#print axioms EBP.ao_value_flat_range
#print axioms EBP.ao_f_derivative
#print axioms EBP.ao_f_initial
#print axioms EBP.ao_conv_split
#print axioms EBP.ao_evaluated_step
#print axioms EBP.ao_resolvent_coeff
#print axioms EBP.ao_conv_derivative
#print axioms EBP.ao_series_conv
#print axioms EBP.ao_differentiated_coeff
#print axioms EBP.ao_differentiated_series
#print axioms EBP.ao_lenard_all_orders
#print axioms EBP.ao_actual_lax_telescoping
#print axioms EBP.ao_operator_telescoping
#print axioms EBP.ao_operator_power_commute
#print axioms EBP.ao_operator_lax_sum
#print axioms EBP.ao_regular_cover_all_jets
#print axioms EBP.ap_local_positive_ode
#print axioms EBP.ap_branch_constraint
#print axioms EBP.ap_branch_differentiable
#print axioms EBP.ap_general_regular_witness
#print axioms EBP.ap_weak_initial_data
#print axioms EBP.ap_trace_from_actual_conic
#print axioms EBP.aq_connection_from_metric_jet
#print axioms EBP.aq_ricci_components
#print axioms EBP.aq_scalar_contraction
#print axioms EBP.aq_ricci_square_contraction
#print axioms EBP.aq_flat_frame_curvature
#print axioms EBP.aq_riemann_square_contraction
#print axioms EBP.aq_frame_ricci
#print axioms EBP.aq_weyl_zero
#print axioms EBP.aq_R2_energy_from_contractions
#print axioms EBP.aq_R2_trace_from_contractions
#print axioms EBP.ar_bump_smooth
#print axioms EBP.ar_bump_positive
#print axioms EBP.ar_bump_zero_outside
#print axioms EBP.ar_bump_compact_support
#print axioms EBP.ar_bump_germ_zero
#print axioms EBP.ar_smooth_history_response
#print axioms EBP.ar_smooth_history_all_momenta
#print axioms EBP.ar_smooth_operator_not_germ_local
#print axioms EBP.as_scalar_coupling
#print axioms EBP.as_scalar_reduced_friedmann
#print axioms EBP.as_scalar_trace_consistency
#print axioms EBP.as_radiation_realization
#print axioms EBP.as_joint_weak_initial_data
#print axioms EBP.ap_real_stationary_exclusion
#print axioms EBP.ap_weak_selfconsistent_witness
#print axioms EBP.aq_metric_actual_jet
#print axioms EBP.aq_connection_actual_jet
#print axioms EBP.aq_hessian_frame
#print axioms EBP.aq_box_homogeneous
#print axioms EBP.aq_frame_scalar
#print axioms EBP.aq_frame_ricci_square
#print axioms EBP.aq_frame_euler
#print axioms EBP.as_both_einstein_components
#print axioms EBP.as_scalar_weak_selfconsistent

#print axioms EBP.at_jet_derivative
#print axioms EBP.at_L_derivative
#print axioms EBP.at_A_derivative
#print axioms EBP.at_A1_derivative
#print axioms EBP.at_A_second
#print axioms EBP.at_actual_commutator
#print axioms EBP.at_eigenfunction_commutator
#print axioms EBP.au_inverse_metric
#print axioms EBP.au_einstein_components
#print axioms EBP.au_full_frame_equation
#print axioms EBP.au_full_coordinate_equation
#print axioms EBP.av_rescaled_positive_form
#print axioms EBP.av_rescale_inverse
#print axioms EBP.av_rescaled_form_identity
#print axioms EBP.av_vacuum_trace
#print axioms EBP.av_vacuum_conservation
#print axioms EBP.av_weighted_state_difference
#print axioms EBP.av_reference_uniqueness
#print axioms EBP.aw_positive_spectral_weight
#print axioms EBP.aw_symbol_discontinuity
#print axioms EBP.aw_contact_independent_response
#print axioms EBP.ax_frame_obstruction
orted GLT or FHT obligations. -/

namespace EBP

noncomputable def X (K a v : ℝ) : ℝ := (v^2 + K*a^2)/a^4
noncomputable def Y (a v w : ℝ) : ℝ := (a*w-v^2)/a^4
noncomputable def ricci (x y : ℝ) : ℝ := 6*(x+y)
noncomputable def euler (x y : ℝ) : ℝ := 24*x*y
noncomputable def ricciSq (x y : ℝ) : ℝ := 12*(x^2+x*y+y^2)
noncomputable def riemannSq (x y : ℝ) : ℝ := 12*(x^2+y^2)
noncomputable def anomaly (B C l a : ℝ) : ℝ := B*(C^2/a^8-l^2)
noncomputable def rho (B C l D a : ℝ) : ℝ := D/a^4+B*C^2/(4*a^8)+B*l^2/4
noncomputable def pressure (B C l D a : ℝ) : ℝ := D/(3*a^4)+5*B*C^2/(12*a^8)-B*l^2/4
noncomputable def traceResidual (g B C l L a : ℝ) : ℝ := 12*l+4*L-g*anomaly B C l a

theorem background_X (C K l a v : ℝ) (ha : a ≠ 0)
    (hf : v^2 = C-K*a^2-l*a^4) : X K a v = C/a^4-l := by
  unfold X
  rw [hf]
  field_simp
  ring

theorem background_Y (C K l a v w : ℝ) (ha : a ≠ 0)
    (hf : v^2 = C-K*a^2-l*a^4) (hw : w = -K*a-2*l*a^3) :
    Y a v w = -C/a^4-l := by
  unfold Y
  rw [hf, hw]
  field_simp
  ring

theorem background_ricci (q l : ℝ) : ricci (q-l) (-q-l) = -12*l := by
  unfold ricci
  ring

theorem background_euler (q l : ℝ) : euler (q-l) (-q-l) = 24*(l^2-q^2) := by
  unfold euler
  ring

theorem background_ricciSq (q l : ℝ) : ricciSq (q-l) (-q-l) = 36*l^2+12*q^2 := by
  unfold ricciSq
  ring

theorem background_riemannSq (q l : ℝ) : riemannSq (q-l) (-q-l) = 24*l^2+24*q^2 := by
  unfold riemannSq
  ring

theorem conformal_weyl_identity (x y : ℝ) :
    riemannSq x y - 2*ricciSq x y + ricci x y^2/3 = 0 := by
  unfold riemannSq ricciSq ricci
  ring

theorem gauss_bonnet_identity (x y : ℝ) :
    riemannSq x y - 4*ricciSq x y + ricci x y^2 = euler x y := by
  unfold riemannSq ricciSq ricci euler
  ring

theorem anomaly_from_euler (B C l a : ℝ) (ha : a ≠ 0) :
    -(B/24)*euler (C/a^4-l) (-C/a^4-l) = anomaly B C l a := by
  unfold euler anomaly
  field_simp
  ring

theorem anomaly_even (B C l a : ℝ) : anomaly B C l (-a) = anomaly B C l a := by
  unfold anomaly
  rw [show (-a)^8 = a^8 by ring]

theorem anomaly_strict_decrease (B C l a b : ℝ) (hB : 0 < B) (hC : C ≠ 0)
    (ha : 0 < a) (hab : a < b) : anomaly B C l b < anomaly B C l a := by
  have hb : 0 < b := lt_trans ha hab
  have hp : a^8 < b^8 := by gcongr
  have hpos : 0 < C^2 := sq_pos_of_ne_zero hC
  have hd : C^2/b^8 < C^2/a^8 := by
    apply (div_lt_div_iff₀ (by positivity : 0 < b^8) (by positivity : 0 < a^8)).2
    exact mul_lt_mul_of_pos_left hp hpos
  unfold anomaly
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right hd _) hB

theorem anomaly_injective_positive (B C l a b : ℝ) (hB : B ≠ 0) (hC : C ≠ 0)
    (ha : 0 < a) (hb : 0 < b) (h : anomaly B C l a = anomaly B C l b) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · exfalso
    rcases lt_or_gt_of_ne hB with hn | hp
    · have hh := anomaly_strict_decrease (-B) C l a b (by linarith) hC ha hab
      have hnEq : anomaly (-B) C l a = anomaly (-B) C l b := by
        calc
          anomaly (-B) C l a = -anomaly B C l a := by unfold anomaly; ring
          _ = -anomaly B C l b := by rw [h]
          _ = anomaly (-B) C l b := by unfold anomaly; ring
      linarith
    · exact (ne_of_lt (anomaly_strict_decrease B C l a b hp hC ha hab)) h.symm
  · exact hab
  · exfalso
    rcases lt_or_gt_of_ne hB with hn | hp
    · have hh := anomaly_strict_decrease (-B) C l b a (by linarith) hC hb hab
      have hnEq : anomaly (-B) C l a = anomaly (-B) C l b := by
        calc
          anomaly (-B) C l a = -anomaly B C l a := by unfold anomaly; ring
          _ = -anomaly B C l b := by rw [h]
          _ = anomaly (-B) C l b := by unfold anomaly; ring
      linarith
    · exact (ne_of_lt (anomaly_strict_decrease B C l b a hp hC hb hab)) h

theorem two_point_obstruction (g B C l L a b : ℝ) (hg : g ≠ 0) (hB : B ≠ 0)
    (hC : C ≠ 0) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (h1 : traceResidual g B C l L a = 0) (h2 : traceResidual g B C l L b = 0) : False := by
  unfold traceResidual at h1 h2
  have hm : g*anomaly B C l a = g*anomaly B C l b := by linarith
  have he : anomaly B C l a = anomaly B C l b := by
    have hz : g*(anomaly B C l a-anomaly B C l b)=0 := by rw [mul_sub, hm, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hg)
  exact hab (anomaly_injective_positive B C l a b hB hC ha hb he)

theorem elliptic_backreaction_obstruction (g B C l L : ℝ) (a : ℝ → ℝ) (s : Set ℝ)
    (hg : g ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (ha : ∀ t ∈ s, 0 < a t)
    (hv : ∃ t ∈ s, ∃ u ∈ s, a t ≠ a u) :
    ¬ ∀ t ∈ s, traceResidual g B C l L (a t) = 0 := by
  intro h
  obtain ⟨t, ht, u, hu, htu⟩ := hv
  exact two_point_obstruction g B C l L (a t) (a u) hg hB hC (ha t ht) (ha u hu) htu (h t ht) (h u hu)

theorem stress_trace (B C l D a : ℝ) (ha : a ≠ 0) :
    -rho B C l D a + 3*pressure B C l D a = anomaly B C l a := by
  unfold rho pressure anomaly
  field_simp
  ring

theorem stress_difference (B C l D E a : ℝ) :
    rho B C l D a-rho B C l E a = (D-E)/a^4 := by
  unfold rho
  rw [sub_div]
  ring

theorem stress_derivative (B C l D a : ℝ) (ha : a ≠ 0) :
    HasDerivAt (rho B C l D) (-4*D/a^5-2*B*C^2/a^9) a := by
  have h₁ := (hasDerivAt_const a D).div ((hasDerivAt_id a).pow 4)
    (pow_ne_zero 4 ha)
  have h₂ := (hasDerivAt_const a (B*C^2)).div
    ((hasDerivAt_const a (4:ℝ)).mul ((hasDerivAt_id a).pow 8))
    (mul_ne_zero (by norm_num) (pow_ne_zero 8 ha))
  have h := (h₁.add h₂).add (hasDerivAt_const a (B*l^2/4))
  have hρ : HasDerivAt (rho B C l D) _ a := h
  simp only [id_eq, zero_mul, zero_add, add_zero, mul_one, zero_sub] at hρ
  have he : -4*D/a^5-2*B*C^2/a^9 =
      -(D*(4*a^3))/(a^4)^2 +
      -(B*C^2*(4*(8*a^7)))/(4*a^8)^2 := by
    field_simp [ha]
    ring
  rw [he]
  exact hρ

theorem stress_conservation_algebra (B C l D a : ℝ) (ha : a ≠ 0) :
    a*(-4*D/a^5-2*B*C^2/a^9)+3*(rho B C l D a+pressure B C l D a)=0 := by
  unfold rho pressure
  field_simp
  ring

theorem anomaly_equation_of_state (B C a : ℝ) (ha : a ≠ 0) :
    5*B*C^2/(12*a^8) = (5/3)*(B*C^2/(4*a^8)) := by
  field_simp
  ring

theorem discriminant_identity (g L C a x : ℝ)
    (h : g*x^2-x+L+C/a^4=0) :
    (1-2*g*x)^2 = 1-4*g*(L+C/a^4) := by
  nlinarith [congrArg (fun z : ℝ => 4*g*z) h]

theorem discriminant_nonnegative (g L C a x : ℝ)
    (h : g*x^2-x+L+C/a^4=0) : 0 ≤ 1-4*g*(L+C/a^4) := by
  rw [← discriminant_identity g L C a x h]
  positivity

theorem restricted_minimum_scale (g L C a x : ℝ) (hg : 0 < g) (hC : 0 < C)
    (ha : a ≠ 0) (h : g*x^2-x+L+C/a^4=0) :
    0 < 1-4*g*L ∧ 4*g*C ≤ (1-4*g*L)*a^4 := by
  have hd := discriminant_nonnegative g L C a x h
  have hp : 0 < a^4 := by positivity
  have hh : 4*g*C ≤ (1-4*g*L)*a^4 := by
    have hh0 : 4*g*(C/a^4) ≤ 1-4*g*L := by linarith
    have hm := mul_le_mul_of_nonneg_right hh0 hp.le
    have he : 4*g*(C/a^4)*a^4 = 4*g*C := by field_simp
    rwa [he] at hm
  constructor
  · by_contra! hn
    have hz := mul_nonpos_of_nonpos_of_nonneg hn hp.le
    have hgc : 0 < 4*g*C := by positivity
    linarith
  · exact hh

theorem curve_quotient (g L C K a y : ℝ) (ha : a ≠ 0) :
    g*(y^2+K*a^2)^2-a^4*(y^2+K*a^2)+L*a^8+C*a^4=0 ↔
    g*((y/a)^2+K)^2-a^2*((y/a)^2+K)+L*(a^2)^2+C=0 := by
  have hp : a^4 ≠ 0 := pow_ne_zero 4 ha
  constructor
  · intro h
    have hz : a^4*(g*((y/a)^2+K)^2-a^2*((y/a)^2+K)+L*(a^2)^2+C)=0 := by
      calc
        a^4*(g*((y/a)^2+K)^2-a^2*((y/a)^2+K)+L*(a^2)^2+C) =
          g*(y^2+K*a^2)^2-a^4*(y^2+K*a^2)+L*a^8+C*a^4 := by field_simp
        _ = 0 := h
    exact (mul_eq_zero.mp hz).resolve_left hp
  · intro h
    calc
      g*(y^2+K*a^2)^2-a^4*(y^2+K*a^2)+L*a^8+C*a^4 =
        a^4*(g*((y/a)^2+K)^2-a^2*((y/a)^2+K)+L*(a^2)^2+C) := by field_simp
      _ = 0 := by rw [h, mul_zero]

/-! Package B: differential identities and uniqueness of conserved isotropic stress.
The reduced FLRW curvature formulas and the trace anomaly remain external physical inputs. -/

theorem b_ricci_from_jets (C K l a v w : ℝ) (ha : a ≠ 0)
    (hf : v^2 = C-K*a^2-l*a^4) (hw : w = -K*a-2*l*a^3) :
    ricci (X K a v) (Y a v w) = -12*l := by
  rw [background_X C K l a v ha hf, background_Y C K l a v w ha hf hw]
  unfold ricci
  ring

theorem b_euler_from_jets (C K l a v w : ℝ) (ha : a ≠ 0)
    (hf : v^2 = C-K*a^2-l*a^4) (hw : w = -K*a-2*l*a^3) :
    euler (X K a v) (Y a v w) = 24*(l^2-C^2/a^8) := by
  rw [background_X C K l a v ha hf, background_Y C K l a v w ha hf hw]
  unfold euler
  field_simp [ha]
  all_goals ring

theorem b_acceleration_from_first_integral (a v : ℝ → ℝ) (C K l t u w : ℝ)
    (ha : HasDerivAt a u t) (hv : HasDerivAt v w t)
    (hu : u = v t) (hn : v t ≠ 0)
    (hf : ∀ s : ℝ, v s ^ 2 + K*a s^2 + l*a s^4 = C) :
    w = -K*a t-2*l*a t^3 := by
  have h := (((hv.pow 2).add ((hasDerivAt_const t K).mul (ha.pow 2))).add
    ((hasDerivAt_const t l).mul (ha.pow 4)))
  have hc : (fun s => v s^2 + K*a s^2 + l*a s^4) = fun _ => C := funext hf
  change HasDerivAt (fun s => v s^2 + K*a s^2 + l*a s^4) _ t at h
  rw [hc] at h
  have hz := h.unique (hasDerivAt_const t C)
  norm_num at hz
  rw [hu] at hz
  have he : 2*v t*(w+K*a t+2*l*a t^3) = 0 := by
    nlinarith [hz]
  have hne : 2*v t ≠ 0 := mul_ne_zero (by norm_num) hn
  have hh := (mul_eq_zero.mp he).resolve_left hne
  linarith

theorem b_ricci_derivative_zero (R : ℝ → ℝ) (l t : ℝ)
    (h : ∀ s, R s = -12*l) : HasDerivAt R 0 t := by
  rw [show R = fun _ => -12*l from funext h]
  exact hasDerivAt_const t _

theorem b_trace_determines_pressure (r p A : ℝ) (h : -r+3*p=A) :
    p = (A+r)/3 := by linarith

theorem b_conservation_trace_equiv (a r p A dr : ℝ) (h : -r+3*p=A) :
    a*dr+3*(r+p)=0 ↔ a*dr+4*r+A=0 := by
  constructor
  · intro hh
    linarith
  · intro hh
    linarith

theorem b_reconstruction_weighted_derivative (B C l D a : ℝ) (ha : a ≠ 0) :
    HasDerivAt (fun x => x^4*rho B C l D x)
      (-a^3*anomaly B C l a) a := by
  have h := ((hasDerivAt_id a).pow 4).mul (stress_derivative B C l D a ha)
  convert h using 1
  all_goals first | rfl | (simp; unfold rho anomaly; field_simp [ha]; all_goals ring)

theorem b_weighted_difference_derivative (r s : ℝ → ℝ) (a dr ds A : ℝ)
    (hr : HasDerivAt r dr a) (hs : HasDerivAt s ds a)
    (h₁ : a*dr+4*r a+A=0) (h₂ : a*ds+4*s a+A=0) :
    HasDerivAt (fun x => x^4*(r x-s x)) 0 a := by
  have h := ((hasDerivAt_id a).pow 4).mul (hr.sub hs)
  have he : (4:ℝ)*a^3*(r a-s a)+a^4*(dr-ds)=0 := by
    linear_combination a^3*(h₁-h₂)
  convert h using 1
  all_goals first | rfl | (simp; nlinarith [he])

theorem b_reconstruction_pointwise (B C l a r p : ℝ) (ha : a ≠ 0)
    (h : -r+3*p=anomaly B C l a) :
    ∃ D : ℝ, r=rho B C l D a ∧ p=pressure B C l D a := by
  let D := a^4*(r-B*C^2/(4*a^8)-B*l^2/4)
  have hr : r=rho B C l D a := by
    dsimp [rho, D]
    field_simp [ha]
    all_goals ring
  refine ⟨D, hr, ?_⟩
  have ht := stress_trace B C l D a ha
  linarith

theorem b_reconstruction_constant_unique (B C l D E a : ℝ) (ha : a ≠ 0)
    (h : rho B C l D a=rho B C l E a) : D=E := by
  have hh := stress_difference B C l D E a
  rw [h, sub_self] at hh
  have hz : D-E=0 := by
    have hd : (D-E)/a^4=0 := hh.symm
    field_simp [ha] at hd
    simpa only [mul_zero] using hd
  exact sub_eq_zero.mp hz


/-! Package C: global reconstruction and reduced self-consistent dynamics.
The general FLRW conformal trace is -B*X*Y in the sector with vanishing
net coefficient of the derivative curvature term. -/

theorem c_weighted_difference_constant (r s : ℝ → ℝ) (U : Set ℝ)
    (ho : IsOpen U) (hc : IsPreconnected U) (dr ds A : ℝ → ℝ)
    (hr : ∀ x ∈ U, HasDerivAt r (dr x) x)
    (hs : ∀ x ∈ U, HasDerivAt s (ds x) x)
    (h₁ : ∀ x ∈ U, x*dr x+4*r x+A x=0)
    (h₂ : ∀ x ∈ U, x*ds x+4*s x+A x=0)
    (x y : ℝ) (hx : x ∈ U) (hy : y ∈ U) :
    x^4*(r x-s x)=y^4*(r y-s y) := by
  have h (z : ℝ) (hz : z ∈ U) : HasDerivAt (fun t => t^4*(r t-s t)) 0 z :=
    b_weighted_difference_derivative r s z (dr z) (ds z) (A z)
      (hr z hz) (hs z hz) (h₁ z hz) (h₂ z hz)
  exact ho.is_const_of_deriv_eq_zero hc
    (fun z hz => (h z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (h z hz).deriv) hx hy

theorem c_global_reconstruction (B C l : ℝ) (r dr : ℝ → ℝ) (U : Set ℝ)
    (ho : IsOpen U) (hc : IsPreconnected U) (x₀ : ℝ) (hx₀ : x₀ ∈ U)
    (hn : ∀ x ∈ U, x ≠ 0) (hr : ∀ x ∈ U, HasDerivAt r (dr x) x)
    (he : ∀ x ∈ U, x*dr x+4*r x+anomaly B C l x=0) :
    ∃! D : ℝ, ∀ x ∈ U, r x=rho B C l D x := by
  let D := x₀^4*(r x₀-rho B C l 0 x₀)
  have hbase (x : ℝ) (hx : x ∈ U) :
      x*(-4*0/x^5-2*B*C^2/x^9)+4*rho B C l 0 x+anomaly B C l x=0 := by
    exact (b_conservation_trace_equiv x (rho B C l 0 x) (pressure B C l 0 x)
      (anomaly B C l x) _ (stress_trace B C l 0 x (hn x hx))).mp
      (stress_conservation_algebra B C l 0 x (hn x hx))
  have hrepr : ∀ x ∈ U, r x=rho B C l D x := by
    intro x hx
    have hh := c_weighted_difference_constant r (rho B C l 0) U ho hc dr
      (fun z => -4*0/z^5-2*B*C^2/z^9) (anomaly B C l) hr
      (fun z hz => stress_derivative B C l 0 z (hn z hz)) he hbase x x₀ hx hx₀
    change x^4*(r x-rho B C l 0 x)=D at hh
    have hd := stress_difference B C l D 0 x
    rw [sub_zero] at hd
    have hq : r x-rho B C l 0 x=D/x^4 :=
      (eq_div_iff (pow_ne_zero 4 (hn x hx))).2 (by simpa only [mul_comm] using hh)
    linarith
  refine ⟨D, hrepr, ?_⟩
  intro E hE
  exact b_reconstruction_constant_unique B C l E D x₀ (hn x₀ hx₀)
    ((hE x₀ hx₀).symm.trans (hrepr x₀ hx₀))

theorem c_geometry_kinematic_identity (H dH k x y : ℝ)
    (hx : x=H^2+k) (hy : y=H^2+dH) :
    2*H*dH-2*H*k=2*H*(y-x) := by
  rw [hx, hy]
  ring

theorem c_conformal_stress_trace (B x y r : ℝ) :
    -r+3*((r-B*x*y)/3) = -B*x*y := by ring

theorem c_conformal_conservation (B H x y a D dx : ℝ) (_ha : a ≠ 0)
    (hx : dx=2*H*(y-x)) :
    B/2*x*dx-4*H*(D/a^4)+4*H*(B*x^2/4+D/a^4)-H*B*x*y=0 := by
  rw [hx]
  ring

theorem c_friedmann_reduction (g B x L C a D : ℝ) :
    3*x=3*L+3*C/a^4+g*(B*x^2/4+D/a^4) ↔
    (g*B/12)*x^2-x+L+(C+g*D/3)/a^4=0 := by
  constructor
  · intro h
    rw [add_div]
    ring_nf at h ⊢
    linarith
  · intro h
    rw [add_div] at h
    ring_nf at h ⊢
    linarith

theorem c_branch_factorization (g L C a x : ℝ) (hg : g ≠ 0)
    (hd : 0 ≤ 1-4*g*(L+C/a^4)) :
    g*x^2-x+L+C/a^4=0 ↔
    x=(1-Real.sqrt (1-4*g*(L+C/a^4)))/(2*g) ∨
    x=(1+Real.sqrt (1-4*g*(L+C/a^4)))/(2*g) := by
  let s := Real.sqrt (1-4*g*(L+C/a^4))
  have hs : s^2=1-4*g*(L+C/a^4) := Real.sq_sqrt hd
  change _ ↔ x=(1-s)/(2*g) ∨ x=(1+s)/(2*g)
  have hn : 2*g ≠ 0 := mul_ne_zero (by norm_num) hg
  constructor
  · intro h
    have hf : (2*g*x-1+s)*(2*g*x-1-s)=0 := by
      nlinarith [congrArg (fun z : ℝ => 4*g*z) h, hs]
    rcases mul_eq_zero.mp hf with h₁ | h₂
    · left
      apply (eq_div_iff hn).2
      nlinarith
    · right
      apply (eq_div_iff hn).2
      nlinarith
  · intro h
    rcases h with h | h
    · have hh := (eq_div_iff hn).1 h
      have hf : (2*g*x-1+s)*(2*g*x-1-s)=0 := by
        have hz : 2*g*x-1+s=0 := by nlinarith
        rw [hz, zero_mul]
      have he : 4*g*(g*x^2-x+L+C/a^4)=0 := by nlinarith [hf, hs]
      exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) hg)
    · have hh := (eq_div_iff hn).1 h
      have hf : (2*g*x-1+s)*(2*g*x-1-s)=0 := by
        have hz : 2*g*x-1-s=0 := by nlinarith
        rw [hz, mul_zero]
      have he : 4*g*(g*x^2-x+L+C/a^4)=0 := by nlinarith [hf, hs]
      exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) hg)

theorem c_classical_branch_rationalized (g q : ℝ) (hg : g ≠ 0)
    (hd : 0 ≤ 1-4*g*q) :
    (1-Real.sqrt (1-4*g*q))/(2*g)=2*q/(1+Real.sqrt (1-4*g*q)) := by
  have hs := Real.sq_sqrt hd
  have hn : 1+Real.sqrt (1-4*g*q) ≠ 0 := by positivity
  apply (div_eq_div_iff (mul_ne_zero (by norm_num) hg) hn).2
  nlinarith

theorem c_branch_collision (g L C a x : ℝ) (hg : g ≠ 0)
    (h : g*x^2-x+L+C/a^4=0) :
    1-4*g*(L+C/a^4)=0 ↔ x=1/(2*g) := by
  rw [← discriminant_identity g L C a x h]
  have hn : 2*g ≠ 0 := mul_ne_zero (by norm_num) hg
  constructor
  · intro hh
    have hz : 1-2*g*x=0 := by nlinarith
    apply (eq_div_iff hn).2
    nlinarith
  · intro hh
    have he := (eq_div_iff hn).1 hh
    have hz : 1-2*g*x=0 := by nlinarith
    rw [hz]
    norm_num

theorem c_differentiated_constraint (a x : ℝ → ℝ) (g L C t da dx : ℝ)
    (ha : HasDerivAt a da t) (hx : HasDerivAt x dx t) (hn : a t ≠ 0)
    (hf : ∀ u, g*x u^2-x u+L+C/a u^4=0) :
    (1-2*g*x t)*dx = -4*C*da/a t^5 := by
  have h := ((((hasDerivAt_const t g).mul (hx.pow 2)).sub hx).add
    (hasDerivAt_const t L)).add ((hasDerivAt_const t C).div (ha.pow 4)
      (pow_ne_zero 4 hn))
  change HasDerivAt (fun u => g*x u^2-x u+L+C/a u^4) _ t at h
  rw [show (fun u => g*x u^2-x u+L+C/a u^4) = fun _ => 0 from funext hf] at h
  have hz := h.unique (hasDerivAt_const t (0:ℝ))
  norm_num at hz
  have hq : -(C*(4*a t^3*da))/(a t^4)^2 = -4*C*da/a t^5 := by
    field_simp [hn]
  -- The derivative of the quotient is normalized independently.
  have hz' : g*(2*x t*dx)-dx + -(C*(4*a t^3*da))/(a t^4)^2=0 := by
    convert hz using 1
  rw [hq] at hz'
  linear_combination -hz' 

theorem c_collision_obstructs_finite_derivative (g C a da dx x : ℝ)
    (hC : C ≠ 0) (ha : a ≠ 0) (hda : da ≠ 0)
    (hc : 1-2*g*x=0)
    (hd : (1-2*g*x)*dx = -4*C*da/a^5) : False := by
  rw [hc, zero_mul] at hd
  have hz : -4*C*da=0 := (div_eq_zero_iff.mp hd.symm).resolve_right (pow_ne_zero 5 ha)
  exact (mul_ne_zero (mul_ne_zero (by norm_num) hC) hda) hz

theorem c_acceleration_from_response (g C a H x y : ℝ)
    (ha : a ≠ 0) (hH : H ≠ 0)
    (h : (1-2*g*x)*(2*H*(y-x)) = -4*C*(H*a)/a^5) :
    (1-2*g*x)*(y-x) = -2*C/a^4 := by
  have hq : -4*C*(H*a)/a^5=2*H*(-2*C/a^4) := by
    field_simp [ha]
    ring
  rw [hq] at h
  have hz : (2*H)*((1-2*g*x)*(y-x)-(-2*C/a^4))=0 := by
    linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left
    (mul_ne_zero (by norm_num) hH))

/-! Package D: conic quotient, double-cover coordinates and exceptional loci.
No claim of a formally established genus or complex uniformization is made. -/

noncomputable def conic (g L C u v : ℝ) : ℝ := g*v^2-u*v+L*u^2+C

theorem d_conic_discriminant (g L C u v : ℝ) (h : conic g L C u v=0) :
    (2*g*v-u)^2=(1-4*g*L)*u^2-4*g*C := by
  unfold conic at h
  nlinarith [congrArg (fun z : ℝ => 4*g*z) h]

theorem d_conic_smooth_affine (g L C u v : ℝ) (hC : C ≠ 0)
    (h : conic g L C u v=0) : ¬ (2*L*u-v=0 ∧ 2*g*v-u=0) := by
  rintro ⟨h₁,h₂⟩
  unfold conic at h
  apply hC
  linear_combination h - u/2*h₁ - v/2*h₂

theorem d_conic_centered_form (g L C u v w : ℝ) (hg : g ≠ 0)
    (hw : w=2*g*v-u) :
    conic g L C u v=0 ↔ w^2=(1-4*g*L)*u^2-4*g*C := by
  constructor
  · intro h
    rw [hw]
    exact d_conic_discriminant g L C u v h
  · intro h
    rw [hw] at h
    have hz : 4*g*conic g L C u v=0 := by
      unfold conic
      nlinarith
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (by norm_num) hg)

theorem d_lift_equation (g L C K a z : ℝ) :
    conic g L C (a^2) (z^2+K)=
      g*z^4+(2*g*K-a^2)*z^2+g*K^2-K*a^2+L*a^4+C := by
  unfold conic
  ring

theorem d_lift_even_scale (g L C K a z : ℝ) :
    conic g L C ((-a)^2) (z^2+K)=conic g L C (a^2) (z^2+K) := by
  rw [show (-a)^2=a^2 by ring]

theorem d_lift_even_velocity (g L C K a z : ℝ) :
    conic g L C (a^2) ((-z)^2+K)=conic g L C (a^2) (z^2+K) := by
  rw [show (-z)^2=z^2 by ring]

theorem d_zero_scale_fiber (g L C K z : ℝ) :
    conic g L C (0^2) (z^2+K)=0 ↔ g*(z^2+K)^2+C=0 := by
  unfold conic
  simp

theorem d_no_real_zero_scale_fiber (g L C K z : ℝ) (hg : 0 < g) (hC : 0 < C) :
    conic g L C (0^2) (z^2+K) ≠ 0 := by
  intro h
  have hh := (d_zero_scale_fiber g L C K z).mp h
  have hn : 0 ≤ g*(z^2+K)^2 := mul_nonneg hg.le (sq_nonneg _)
  linarith

theorem d_turning_fiber (g L C K a : ℝ) :
    conic g L C (a^2) (0^2+K)=0 ↔ L*a^4-K*a^2+g*K^2+C=0 := by
  unfold conic
  constructor
  · intro h
    linear_combination h
  · intro h
    linear_combination h

theorem d_flat_turning_unique (g L C a b : ℝ) (hL : L ≠ 0)
    (ha : 0 < a) (hb : 0 < b)
    (h₁ : conic g L C (a^2) 0=0) (h₂ : conic g L C (b^2) 0=0) : a=b := by
  unfold conic at h₁ h₂
  have hz : L*(a^4-b^4)=0 := by linear_combination h₁-h₂
  have he := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hL)
  rcases lt_trichotomy a b with h | h | h
  · have hh : a^4 < b^4 := by gcongr
    linarith
  · exact h
  · have hh : b^4 < a^4 := by gcongr
    linarith

theorem d_time_differential_identity (a v z : ℝ) (ha : a ≠ 0)
    (hz : z=v/a) : 2*a*v=2*a^2*z := by
  rw [hz]
  field_simp [ha]


/-! Package E: complex projective quartic and exceptional loci.
The gradient calculation is a prerequisite for the plane-curve genus formula,
not a formalization of that formula or of complex uniformization. -/

noncomputable def eQuartic (g L C K a z b : ℂ) : ℂ :=
  g*(z^2+K*b^2)^2-a^2*(z^2+K*b^2)+L*a^4+C*b^4

theorem e_homogeneous (g L C K a z b s : ℂ) :
    eQuartic g L C K (s*a) (s*z) (s*b)=s^4*eQuartic g L C K a z b := by
  unfold eQuartic
  ring

theorem e_euler_gradient (g L C K a z b : ℂ) :
    a*(2*a*(2*L*a^2-z^2-K*b^2))+
    z*(2*z*(2*g*(z^2+K*b^2)-a^2))+
    b*(2*b*(2*g*K*(z^2+K*b^2)-K*a^2+2*C*b^2))=
    4*eQuartic g L C K a z b := by
  unfold eQuartic
  ring

theorem e_affine_gradient_regular (g L C K a z : ℂ)
    (hg : g ≠ 0) (hC : C ≠ 0)
    (h0 : g*K^2+C ≠ 0) (h1 : 4*L*(g*K^2+C)-K^2 ≠ 0)
    (h : eQuartic g L C K a z 1=0) :
    ¬ (2*a*(2*L*a^2-z^2-K)=0 ∧ 2*z*(2*g*(z^2+K)-a^2)=0) := by
  rintro ⟨ha,hz⟩
  have hh : g*(z^2+K)^2-a^2*(z^2+K)+L*a^4+C=0 := by
    simpa [eQuartic] using h
  have hA := (mul_eq_zero.mp ha).resolve_left
  have hZ := (mul_eq_zero.mp hz).resolve_left
  by_cases ha0 : a=0
  · by_cases hz0 : z=0
    · apply h0
      simpa [ha0,hz0] using hh
    · have hv : 2*g*(z^2+K)-a^2=0 := hZ (mul_ne_zero (by norm_num) hz0)
      have hv0 : z^2+K=0 := by
        have ht : (2*g)*(z^2+K)=0 := by linear_combination hv + ha0*a
        exact (mul_eq_zero.mp ht).resolve_left (mul_ne_zero (by norm_num) hg)
      apply hC
      simpa [ha0,hv0] using hh
  · have hu : 2*L*a^2-z^2-K=0 := hA (mul_ne_zero (by norm_num) ha0)
    by_cases hz0 : z=0
    · have hu' : 2*L*a^2-K=0 := by simpa [hz0] using hu
      have hh' : g*K^2-a^2*K+L*a^4+C=0 := by simpa [hz0] using hh
      apply h1
      linear_combination 4*L*hh' - (2*L*a^2-K)*hu'
    · have hv : 2*g*(z^2+K)-a^2=0 := hZ (mul_ne_zero (by norm_num) hz0)
      apply hC
      linear_combination hh - a^2/2*hu - (z^2+K)/2*hv

theorem e_infinity_gradient_regular (g L C K a z : ℂ)
    (hg : g ≠ 0) (hL : L ≠ 0) (hd : 4*g*L-1 ≠ 0)
    (hp : a ≠ 0 ∨ z ≠ 0) (h : eQuartic g L C K a z 0=0) :
    ¬ (2*a*(2*L*a^2-z^2)=0 ∧ 2*z*(2*g*z^2-a^2)=0) := by
  rintro ⟨ha,hz⟩
  have hh : g*z^4-a^2*z^2+L*a^4=0 := by
    unfold eQuartic at h
    linear_combination h
  have ha0 : a ≠ 0 := by
    intro h0
    have hzz : g*z^4=0 := by simpa [h0] using hh
    have hz0 : z=0 := by
      by_contra hn
      exact (pow_ne_zero 4 hn) ((mul_eq_zero.mp hzz).resolve_left hg)
    rcases hp with hp | hp
    · exact hp h0
    · exact hp hz0
  have hz0 : z ≠ 0 := by
    intro h0
    have haa : L*a^4=0 := by simpa [h0] using hh
    exact (pow_ne_zero 4 ha0) ((mul_eq_zero.mp haa).resolve_left hL)
  have hu := (mul_eq_zero.mp ha).resolve_left (mul_ne_zero (by norm_num) ha0)
  have hv := (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (by norm_num) hz0)
  have ht : (4*g*L-1)*a^2=0 := by linear_combination 2*g*hu+hv
  exact (mul_ne_zero hd (pow_ne_zero 2 ha0)) ht

theorem e_infinity_slope (g L C K a z : ℂ) (ha : a ≠ 0)
    (h : eQuartic g L C K a z 0=0) :
    g*(z^2/a^2)^2-z^2/a^2+L=0 := by
  have hh : g*z^4-a^2*z^2+L*a^4=0 := by
    unfold eQuartic at h
    linear_combination h
  have ht : a^4*(g*(z^2/a^2)^2-z^2/a^2+L)=0 := by
    calc
      a^4*(g*(z^2/a^2)^2-z^2/a^2+L) = g*z^4-a^2*z^2+L*a^4 := by
        field_simp [ha]
      _ = 0 := hh
  exact (mul_eq_zero.mp ht).resolve_left (pow_ne_zero 4 ha)

theorem e_distinct_infinity_slopes (g L r s : ℂ)
    (hr : g*r^2-r+L=0) (hs : g*s^2-s+L=0)
    (hne : r ≠ s) : g*(r+s)=1 := by
  have ht : (r-s)*(g*(r+s)-1)=0 := by linear_combination hr-hs
  exact sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left (sub_ne_zero.mpr hne))

theorem e_collision_nonzero_coordinates (g L C u v : ℂ)
    (hg : g ≠ 0) (hC : C ≠ 0)
    (h : g*v^2-u*v+L*u^2+C=0) (hc : 2*g*v-u=0) : u ≠ 0 ∧ v ≠ 0 := by
  have hv : v ≠ 0 := by
    intro hv0
    have hu0 : u=0 := by linear_combination -hc + 2*g*hv0
    apply hC
    simpa [hu0,hv0] using h
  refine ⟨?_,hv⟩
  intro hu0
  have ht : 2*g*v=0 := by linear_combination hc+hu0
  exact (mul_ne_zero (mul_ne_zero (by norm_num) hg) hv) ht

theorem e_collision_simple_projection (g L C u v : ℂ)
    (hC : C ≠ 0) (h : g*v^2-u*v+L*u^2+C=0)
    (hc : 2*g*v-u=0) : 2*L*u-v ≠ 0 := by
  intro hu
  apply hC
  linear_combination h-u/2*hu-v/2*hc

theorem e_collision_tangent (g L C u v du dv : ℂ)
    (hC : C ≠ 0) (h : g*v^2-u*v+L*u^2+C=0)
    (hc : 2*g*v-u=0)
    (ht : (2*L*u-v)*du+(2*g*v-u)*dv=0) : du=0 := by
  rw [hc,zero_mul,add_zero] at ht
  exact (mul_eq_zero.mp ht).resolve_left (e_collision_simple_projection g L C u v hC h hc)

/-! Package F: exact differential constraints and obstruction to polynomial
first integrals for the scale-squared profile. This is not a general
finite-gap classification. -/

theorem f_scale_squared_constraint (g L C K u z du : ℝ)
    (h : conic g L C u (z^2+K)=0) (hd : du=2*u*z) :
    g*du^4-4*u^2*(u-2*g*K)*du^2+16*u^4*(L*u^2-K*u+g*K^2+C)=0 := by
  rw [hd]
  unfold conic at h
  linear_combination 16*u^4*h

theorem f_cubic_coefficients (g L C K A B u : ℝ) :
    conic g L C u (A*u+B+K)=
    (g*A^2-A+L)*u^2+(2*g*A*(B+K)-(B+K))*u+g*(B+K)^2+C := by
  unfold conic
  ring

theorem f_quadratic_three_zeros (A B C x y z : ℝ)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : A*x^2+B*x+C=0) (hy : A*y^2+B*y+C=0)
    (hz : A*z^2+B*z+C=0) : A=0 ∧ B=0 ∧ C=0 := by
  have h₁ : (x-y)*(A*(x+y)+B)=0 := by linear_combination hx-hy
  have h₂ : (x-z)*(A*(x+z)+B)=0 := by linear_combination hx-hz
  have h₃ := (mul_eq_zero.mp h₁).resolve_left (sub_ne_zero.mpr hxy)
  have h₄ := (mul_eq_zero.mp h₂).resolve_left (sub_ne_zero.mpr hxz)
  have h₅ : A*(y-z)=0 := by linear_combination h₃-h₄
  have hA := (mul_eq_zero.mp h₅).resolve_right (sub_ne_zero.mpr hyz)
  have hB : B=0 := by simpa [hA] using h₃
  exact ⟨hA,hB,by simpa [hA,hB] using hx⟩

theorem f_affine_conic_obstruction (g L C K A B x y z : ℝ)
    (hg : 0 < g) (hC : 0 < C) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : conic g L C x (A*x+B+K)=0)
    (hy : conic g L C y (A*y+B+K)=0)
    (hz : conic g L C z (A*z+B+K)=0) : False := by
  rw [f_cubic_coefficients] at hx hy hz
  have hh := f_quadratic_three_zeros (g*A^2-A+L)
    (2*g*A*(B+K)-(B+K)) (g*(B+K)^2+C) x y z hxy hxz hyz
    (by simpa only [add_assoc] using hx)
    (by simpa only [add_assoc] using hy)
    (by simpa only [add_assoc] using hz)
  have hp : 0 ≤ g*(B+K)^2 := mul_nonneg hg.le (sq_nonneg _)
  linarith [hh.2.2]

theorem f_velocity_affine (u z du A B : ℝ) (hu : u ≠ 0)
    (hd : du=2*u*z) (hc : du^2=4*u^2*(A*u+B)) : z^2=A*u+B := by
  rw [hd] at hc
  have hh : (4*u^2)*(z^2-(A*u+B))=0 := by linear_combination hc
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hu)))

theorem f_restricted_cubic_obstruction (g L C K A B : ℝ) (u z du : ℝ → ℝ)
    (hg : 0 < g) (hC : 0 < C)
    (hn : ∀ t, u t ≠ 0) (hd : ∀ t, du t=2*u t*z t)
    (hf : ∀ t, conic g L C (u t) (z t^2+K)=0)
    (hc : ∀ t, du t^2=4*u t^2*(A*u t+B))
    (p q r : ℝ) (hpq : u p ≠ u q) (hpr : u p ≠ u r) (hqr : u q ≠ u r) : False := by
  have h (t : ℝ) : conic g L C (u t) (A*u t+B+K)=0 := by
    rw [← f_velocity_affine (u t) (z t) (du t) A B (hn t) (hd t) (hc t)]
    exact hf t
  exact f_affine_conic_obstruction g L C K A B _ _ _ hg hC hpq hpr hqr (h p) (h q) (h r)

theorem f_collision_jet_obstruction (g L C K u z du dz : ℝ)
    (hC : C ≠ 0) (hu : u ≠ 0) (hz : z ≠ 0)
    (h : conic g L C u (z^2+K)=0) (hc : 2*g*(z^2+K)-u=0)
    (hd : du=2*u*z)
    (ht : (2*L*u-z^2-K)*du+(2*g*(z^2+K)-u)*(2*z*dz)=0) : False := by
  have hv : 2*L*u-(z^2+K) ≠ 0 := by
    intro hv
    unfold conic at h
    apply hC
    linear_combination h-u/2*hv-(z^2+K)/2*hc
  rw [hc,zero_mul,add_zero,hd] at ht
  have hv' : 2*L*u-z^2-K ≠ 0 := by
    intro he
    apply hv
    linear_combination he
  exact (mul_ne_zero hv' (mul_ne_zero (mul_ne_zero (by norm_num) hu) hz)) ht

theorem f_distinct_pole_coefficients (r s A : ℂ)
    (hne : r ≠ s) (hr0 : r ≠ 0) (hs0 : s ≠ 0) (hA : A ≠ 0) :
    A/r ≠ A/s := by
  intro h
  have hh := (div_eq_div_iff hr0 hs0).mp h
  have ht : A*(r-s)=0 := by linear_combination -hh
  exact (mul_ne_zero hA (sub_ne_zero.mpr hne)) ht

theorem f_squared_discriminant (g L C K u q : ℝ)
    (h : g*q^2-4*u^2*(u-2*g*K)*q+16*u^4*(L*u^2-K*u+g*K^2+C)=0) :
    (g*q-2*u^2*(u-2*g*K))^2=4*u^4*((1-4*g*L)*u^2-4*g*C) := by
  linear_combination g*h

theorem f_negative_discriminant_witness (g L C : ℝ) (hg : 0 < g) (hC : 0 < C) :
    ∃ u : ℝ, u ≠ 0 ∧ (1-4*g*L)*u^2-4*g*C < 0 := by
  let d := 1-4*g*L
  let v := 2*g*C/(|d|+1)
  have hb : 0 < |d|+1 := by positivity
  have hv : 0 < v := div_pos (by positivity) hb
  have hs : (Real.sqrt v)^2=v := Real.sq_sqrt hv.le
  have he : (|d|+1)*v=2*g*C := by
    have hv' : v*(|d|+1)=2*g*C := (div_mul_cancel₀ _ (ne_of_gt hb))
    simpa only [mul_comm] using hv'
  have hm := mul_le_mul_of_nonneg_right (le_abs_self d) hv.le
  have hp : 0 < g*C := mul_pos hg hC
  refine ⟨Real.sqrt v, ne_of_gt (Real.sqrt_pos.2 hv), ?_⟩
  change d*(Real.sqrt v)^2-4*g*C < 0
  rw [hs]
  nlinarith

theorem f_no_polynomial_velocity_square (g L C K : ℝ) (P : Polynomial ℝ)
    (hg : 0 < g) (hC : 0 < C)
    (h : {u : ℝ | g*(P.eval u)^2-4*u^2*(u-2*g*K)*P.eval u+
      16*u^4*(L*u^2-K*u+g*K^2+C)=0}.Infinite) : False := by
  let T := Polynomial.X (R := ℝ)
  let Q := Polynomial.C g*P^2-Polynomial.C 4*T^2*(T-Polynomial.C (2*g*K))*P+
    Polynomial.C 16*T^4*(Polynomial.C L*T^2-Polynomial.C K*T+Polynomial.C (g*K^2+C))
  have he (u : ℝ) : Q.eval u = g*(P.eval u)^2-4*u^2*(u-2*g*K)*P.eval u+
      16*u^4*(L*u^2-K*u+g*K^2+C) := by
    simp [Q,T,add_assoc]
  have hroot : {u : ℝ | Q.IsRoot u}.Infinite := by
    apply h.mono
    intro u hu
    change Q.eval u=0
    rw [he]
    exact hu
  have hQ : Q=0 := Polynomial.eq_zero_of_infinite_isRoot Q hroot
  obtain ⟨u,hu,hd⟩ := f_negative_discriminant_witness g L C hg hC
  have hh : g*(P.eval u)^2-4*u^2*(u-2*g*K)*P.eval u+
      16*u^4*(L*u^2-K*u+g*K^2+C)=0 := by
    rw [← he,hQ,Polynomial.eval_zero]
  have hs := f_squared_discriminant g L C K u (P.eval u) hh
  have hp : 0 < 4*u^4 := mul_pos (by norm_num) (by
    rw [show u^4=(u^2)^2 by ring]
    exact sq_pos_of_ne_zero (pow_ne_zero 2 hu))
  have hn := mul_neg_of_pos_of_neg hp hd
  linarith [sq_nonneg (g*P.eval u-2*u^2*(u-2*g*K))]

theorem f_no_polynomial_first_integral_profile (g L C K : ℝ) (P : Polynomial ℝ)
    (u z du : ℝ → ℝ) (hg : 0 < g) (hC : 0 < C)
    (hi : (Set.range u).Infinite)
    (hd : ∀ t, du t=2*u t*z t)
    (hf : ∀ t, conic g L C (u t) (z t^2+K)=0)
    (hc : ∀ t, P.eval (u t)=du t^2) : False := by
  apply f_no_polynomial_velocity_square g L C K P hg hC
  apply hi.mono
  intro x hx
  obtain ⟨t,rfl⟩ := hx
  change g*(P.eval (u t))^2-4*(u t)^2*(u t-2*g*K)*P.eval (u t)+
    16*(u t)^4*(L*(u t)^2-K*u t+g*K^2+C)=0
  rw [hc t]
  linear_combination f_scale_squared_constraint g L C K (u t) (z t) (du t) (hf t) (hd t)

/-! Package G: reduced trace counterterms and compensation. The tensorial
renormalization identities are inputs, not derived here. -/

theorem g_constant_trace_counterterm (g B C l L a b k : ℝ)
    (hg : g ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (h₁ : traceResidual g B C l L a+k=0)
    (h₂ : traceResidual g B C l L b+k=0) : False := by
  apply two_point_obstruction g B C l (L+k/4) a b hg hB hC ha hb hab
  · unfold traceResidual at *
    linarith
  · unfold traceResidual at *
    linarith

theorem g_box_constant (H dR ddR : ℝ) (h₁ : dR=0) (h₂ : ddR=0) :
    -ddR-3*H*dR=0 := by rw [h₁,h₂]; ring

theorem g_counterterm_shift (g B C l L a H dR ddR k : ℝ)
    (h₁ : dR=0) (h₂ : ddR=0) :
    traceResidual g B C l L a+k*(-ddR-3*H*dR)=traceResidual g B C l L a := by
  rw [g_box_constant H dR ddR h₁ h₂, mul_zero, add_zero]

theorem g_compensating_trace (g B C l L a T : ℝ) (hg : g ≠ 0)
    (h : traceResidual g B C l L a-g*T=0) :
    T=(12*l+4*L)/g-anomaly B C l a := by
  unfold traceResidual at h
  have he : g*(T+anomaly B C l a)=12*l+4*L := by nlinarith
  have hq : T+anomaly B C l a=(12*l+4*L)/g :=
    (eq_div_iff hg).2 (by simpa only [mul_comm] using he)
  linarith

theorem g_compensator_strict_increase (g B C l L a b Ta Tb : ℝ)
    (hg : g ≠ 0) (hB : 0 < B) (hC : C ≠ 0) (ha : 0 < a) (hab : a < b)
    (h₁ : traceResidual g B C l L a-g*Ta=0)
    (h₂ : traceResidual g B C l L b-g*Tb=0) : Ta < Tb := by
  rw [g_compensating_trace g B C l L a Ta hg h₁,
    g_compensating_trace g B C l L b Tb hg h₂]
  linarith [anomaly_strict_decrease B C l a b hB hC ha hab]

theorem g_nonincreasing_trace_obstruction (g B C l L a b Ta Tb : ℝ)
    (hg : g ≠ 0) (hB : 0 < B) (hC : C ≠ 0) (ha : 0 < a) (hab : a < b)
    (ht : Tb ≤ Ta) (h₁ : traceResidual g B C l L a-g*Ta=0)
    (h₂ : traceResidual g B C l L b-g*Tb=0) : False := by
  exact (not_lt_of_ge ht) (g_compensator_strict_increase g B C l L a b Ta Tb hg hB hC ha hab h₁ h₂)

theorem g_bounded_trace_gap (g B C l L a b Ta Tb M : ℝ)
    (hg : g ≠ 0) (ht : Tb-Ta ≤ M)
    (h₁ : traceResidual g B C l L a-g*Ta=0)
    (h₂ : traceResidual g B C l L b-g*Tb=0) :
    anomaly B C l a-anomaly B C l b ≤ M := by
  rw [g_compensating_trace g B C l L a Ta hg h₁,
    g_compensating_trace g B C l L b Tb hg h₂] at ht
  linarith

/-! Package H: local response and independent conserved matter compensation.
These are reduced scalar identities, not a nonlocal QFT response kernel. -/

theorem h_exact_response (g L x dx q dq : ℝ)
    (h₁ : g*x^2-x+L+q=0) (h₂ : g*(x+dx)^2-(x+dx)+L+q+dq=0) :
    (1-2*g*x)*dx=g*dx^2+dq := by
  linear_combination -h₂+h₁

theorem h_linear_response_unique (g x dq dx dy : ℝ) (hn : 1-2*g*x ≠ 0)
    (h₁ : (1-2*g*x)*dx=dq) (h₂ : (1-2*g*x)*dy=dq) : dx=dy := by
  have hz : (1-2*g*x)*(dx-dy)=0 := by linear_combination h₁-h₂
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hn)

theorem h_linear_response_value (g x dq dx : ℝ) (hn : 1-2*g*x ≠ 0)
    (h : (1-2*g*x)*dx=dq) : dx=dq/(1-2*g*x) := by
  exact (eq_div_iff hn).2 (by simpa only [mul_comm] using h)

theorem h_collision_source_sign (g x dx dq : ℝ) (hg : 0 < g)
    (hc : 1-2*g*x=0) (h : (1-2*g*x)*dx=g*dx^2+dq) : dq ≤ 0 := by
  rw [hc, zero_mul] at h
  have hp : 0 ≤ g*dx^2 := mul_nonneg hg.le (sq_nonneg dx)
  linarith

theorem h_collision_no_linear_response (g x dx dq : ℝ)
    (hc : 1-2*g*x=0) (hq : dq ≠ 0) (h : (1-2*g*x)*dx=dq) : False := by
  rw [hc, zero_mul] at h
  exact hq h.symm

theorem h_sum_conservation (a r s dr ds A T : ℝ)
    (hr : a*dr+4*r+A=0) (hs : a*ds+4*s+T=0) :
    a*(dr+ds)+4*(r+s)+(A+T)=0 := by linear_combination hr+hs

theorem h_compensation_conservation (a r s dr ds A T Q : ℝ)
    (hr : a*dr+4*r+A=0) (hs : a*ds+4*s+T=0) (ht : A+T=Q) :
    a*(dr+ds)+4*(r+s)+Q=0 := by
  rw [← ht]
  exact h_sum_conservation a r s dr ds A T hr hs

theorem h_constant_trace_solution (Q D a : ℝ) (ha : a ≠ 0) :
    a*(-4*D/a^5)+4*(D/a^4-Q/4)+Q=0 := by
  field_simp [ha]; ring

theorem h_compensation_density (B C l D E Q a : ℝ) :
    rho B C l D a + (E/a^4-Q/4-B*C^2/(4*a^8)-B*l^2/4) =
      (D+E)/a^4-Q/4 := by
  rw [add_div]
  unfold rho
  ring

theorem h_compensation_negative_near_zero (B C l E Q a : ℝ)
    (ha : a ≠ 0) (h : E*a^4 < B*C^2/4)
    (hq : 0 ≤ Q/4+B*l^2/4) :
    E/a^4-Q/4-B*C^2/(4*a^8)-B*l^2/4 < 0 := by
  have hp : 0 < a^8 := by positivity
  have he : (E/a^4-B*C^2/(4*a^8))*a^8=E*a^4-B*C^2/4 := by
    field_simp [ha]
  have hn : E/a^4-B*C^2/(4*a^8)<0 := by
    by_contra! hh
    have hm := mul_nonneg hh hp.le
    rw [he] at hm
    linarith
  linarith

/-! Side branch: independently conserved compensation has a fixed leading
stress coefficient. The following statements are pointwise reduced tests. -/

theorem h_compensating_pressure (B C l E Q a r p : ℝ) (ha : a ≠ 0)
    (hr : r=E/a^4-Q/4-B*C^2/(4*a^8)-B*l^2/4)
    (ht : -r+3*p=Q-anomaly B C l a) :
    p=E/(3*a^4)+Q/4-5*B*C^2/(12*a^8)+B*l^2/4 := by
  unfold anomaly at ht
  -- The rational denominators must be normalized before linear elimination.
  have he : E/(3*a^4)=E/a^4/3 := by field_simp [ha]
  have hb : 5*B*C^2/(12*a^8)=5/3*(B*C^2/(4*a^8)) := by
    field_simp [ha]; ring
  rw [he,hb]
  have hc : B*(C^2/a^8-l^2)=4*(B*C^2/(4*a^8))-B*l^2 := by
    field_simp [ha]
  rw [hc] at ht
  linarith

theorem h_compensating_nec_identity (B C l E Q a : ℝ) (ha : a ≠ 0) :
    (E/a^4-Q/4-B*C^2/(4*a^8)-B*l^2/4)+
    (E/(3*a^4)+Q/4-5*B*C^2/(12*a^8)+B*l^2/4)=
    4*E/(3*a^4)-2*B*C^2/(3*a^8) := by
  field_simp [ha]; ring

theorem h_compensating_nec_obstruction (B C l E Q a : ℝ) (ha : a ≠ 0)
    (h : 2*E*a^4 < B*C^2) :
    (E/a^4-Q/4-B*C^2/(4*a^8)-B*l^2/4)+
    (E/(3*a^4)+Q/4-5*B*C^2/(12*a^8)+B*l^2/4)<0 := by
  rw [h_compensating_nec_identity B C l E Q a ha]
  have hp : 0 < a^8 := by positivity
  have he : (4*E/(3*a^4)-2*B*C^2/(3*a^8))*a^8=
      (2/3)*(2*E*a^4-B*C^2) := by
    field_simp [ha]; ring
  by_contra! hn
  have hm := mul_nonneg hn hp.le
  rw [he] at hm
  linarith

/-! Package I: reduced dynamical rigidity, including a branch-independent
necessary condition for two distinct positive turning radii. -/

theorem i_turning_two_roots (g L C K u v : ℝ) (hne : u ≠ v)
    (hu : L*u^2-K*u+g*K^2+C=0)
    (hv : L*v^2-K*v+g*K^2+C=0) :
    L*(u+v)=K ∧ L*u*v=g*K^2+C := by
  have h : (u-v)*(L*(u+v)-K)=0 := by linear_combination hu-hv
  have hs := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne))
  refine ⟨hs, ?_⟩
  linear_combination -hu + u*hs

theorem i_turning_positive_parameters (g L C K u v : ℝ)
    (hg : 0 < g) (hC : 0 < C) (hu : 0 < u) (hv : 0 < v) (hne : u ≠ v)
    (h₁ : L*u^2-K*u+g*K^2+C=0)
    (h₂ : L*v^2-K*v+g*K^2+C=0) : 0 < L ∧ 0 < K := by
  obtain ⟨hs,hp⟩ := i_turning_two_roots g L C K u v hne h₁ h₂
  have hq : 0 < g*K^2+C := add_pos_of_nonneg_of_pos (mul_nonneg hg.le (sq_nonneg K)) hC
  have hL : 0 < L := by
    by_contra! hn
    have hh := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hn hu.le) hv.le
    linarith
  refine ⟨hL, ?_⟩
  rw [← hs]
  exact mul_pos hL (add_pos hu hv)

theorem i_turning_discriminant (g L C K u v : ℝ) (hne : u ≠ v)
    (h₁ : L*u^2-K*u+g*K^2+C=0)
    (h₂ : L*v^2-K*v+g*K^2+C=0) :
    K^2-4*L*(g*K^2+C)=L^2*(u-v)^2 := by
  obtain ⟨hs,hp⟩ := i_turning_two_roots g L C K u v hne h₁ h₂
  rw [← hp, ← hs]
  ring

theorem i_no_two_turning_nonpositive_curvature (g L C K u v : ℝ)
    (hg : 0 < g) (hC : 0 < C) (hK : K ≤ 0) (hu : 0 < u) (hv : 0 < v)
    (h₁ : L*u^2-K*u+g*K^2+C=0)
    (h₂ : L*v^2-K*v+g*K^2+C=0) : u=v := by
  by_contra hne
  exact (not_lt_of_ge hK) (i_turning_positive_parameters g L C K u v hg hC hu hv hne h₁ h₂).2

theorem i_classical_branch_curvature_order (g C a x y : ℝ)
    (hC : 0 < C) (ha : a ≠ 0) (hb : 0 < 1-2*g*x)
    (hr : (1-2*g*x)*(y-x) = -2*C/a^4) : y < x := by
  have hn : -2*C/a^4 < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
  by_contra! h
  have hp := mul_nonneg hb.le (sub_nonneg.mpr h)
  linarith

theorem i_quantum_branch_curvature_order (g C a x y : ℝ)
    (hC : 0 < C) (ha : a ≠ 0) (hb : 1-2*g*x < 0)
    (hr : (1-2*g*x)*(y-x) = -2*C/a^4) : x < y := by
  have hn : -2*C/a^4 < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
  by_contra! h
  have hp := mul_nonneg_of_nonpos_of_nonpos hb.le (sub_nonpos.mpr h)
  linarith

theorem i_regular_response_excludes_collision (g C a x y : ℝ)
    (hC : 0 < C) (ha : a ≠ 0)
    (hr : (1-2*g*x)*(y-x) = -2*C/a^4) : 1-2*g*x ≠ 0 := by
  intro h
  rw [h, zero_mul] at hr
  have hn : -2*C/a^4 < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
  linarith

theorem i_no_classical_bounce_nonpositive_curvature (g C K a x y : ℝ)
    (hC : 0 < C) (ha : a ≠ 0) (hK : K ≤ 0) (hb : 0 < 1-2*g*x)
    (hx : x=K/a^2) (hr : (1-2*g*x)*(y-x) = -2*C/a^4) : y < 0 := by
  have hx0 : x ≤ 0 := by
    rw [hx]
    exact div_nonpos_of_nonpos_of_nonneg hK (sq_nonneg a)
  exact lt_of_lt_of_le (i_classical_branch_curvature_order g C a x y hC ha hb hr) hx0

/-! Package J: global attained-extrema no-go, with explicit kinematic input.
No periodic-extrema existence or general semiclassical stability is assumed proved. -/

theorem j_stationary_turning_equation (g L C K a v : ℝ) (hv : v=0)
    (hf : conic g L C (a^2) ((v/a)^2+K)=0) :
    L*a^4-K*a^2+g*K^2+C=0 := by
  rw [hv, zero_div] at hf
  exact (d_turning_fiber g L C K a).mp hf

theorem j_distinct_stationary_radii_require_closed (g L C K a b : ℝ)
    (hg : 0 < g) (hC : 0 < C) (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b)
    (h₁ : conic g L C (a^2) (0^2+K)=0)
    (h₂ : conic g L C (b^2) (0^2+K)=0) : 0 < L ∧ 0 < K := by
  have hsq : a^2 ≠ b^2 := by
    intro h
    apply hne
    have hz : (a-b)*(a+b)=0 := by linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (ne_of_gt (add_pos ha hb)))
  apply i_turning_positive_parameters g L C K (a^2) (b^2) hg hC (by positivity) (by positivity) hsq
  · have h := (d_turning_fiber g L C K a).mp h₁
    linear_combination h
  · have h := (d_turning_fiber g L C K b).mp h₂
    linear_combination h

theorem j_attained_extrema_require_closed (g L C K : ℝ) (a : ℝ → ℝ)
    (s t : ℝ) (hg : 0 < g) (hC : 0 < C) (ha : ∀ r, 0 < a r)
    (hmin : IsLocalMin a s) (hmax : IsLocalMax a t) (hne : a s ≠ a t)
    (hf : ∀ r, conic g L C (a r^2) ((deriv a r/a r)^2+K)=0) :
    0 < L ∧ 0 < K := by
  have hs := hf s
  have ht := hf t
  rw [hmin.deriv_eq_zero, zero_div] at hs
  rw [hmax.deriv_eq_zero, zero_div] at ht
  exact j_distinct_stationary_radii_require_closed g L C K (a s) (a t) hg hC (ha s) (ha t) hne hs ht

theorem j_global_extrema_no_go (g L C K : ℝ) (a : ℝ → ℝ) (s t : ℝ)
    (hg : 0 < g) (hC : 0 < C) (hK : K ≤ 0 ∨ L ≤ 0)
    (ha : ∀ r, 0 < a r) (hmin : IsLocalMin a s) (hmax : IsLocalMax a t)
    (hlo : ∀ r, a s ≤ a r) (hhi : ∀ r, a r ≤ a t)
    (hf : ∀ r, conic g L C (a r^2) ((deriv a r/a r)^2+K)=0) :
    ∀ r, a r=a s := by
  have he : a s=a t := by
    by_contra hn
    obtain ⟨hL,hK'⟩ := j_attained_extrema_require_closed g L C K a s t hg hC ha hmin hmax hn hf
    rcases hK with hk | hl
    · exact (not_lt_of_ge hk) hK'
    · exact (not_lt_of_ge hl) hL
  intro r
  apply le_antisymm _ (hlo r)
  rw [he]
  exact hhi r

/-! Side branch: the obstruction has an exact algebraic escape locus.
These are necessary turning conditions, not sufficient existence of a cycle. -/

theorem j_two_turning_gap (g L C K u v : ℝ) (hne : u ≠ v) (hL : L ≠ 0)
    (h₁ : L*u^2-K*u+g*K^2+C=0)
    (h₂ : L*v^2-K*v+g*K^2+C=0) :
    0 < K^2-4*L*(g*K^2+C) := by
  rw [i_turning_discriminant g L C K u v hne h₁ h₂]
  exact mul_pos (sq_pos_of_ne_zero hL) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))

theorem j_two_turning_upper_coupling (g L C K u v : ℝ)
    (hg : 0 < g) (hC : 0 < C) (hu : 0 < u) (hv : 0 < v) (hne : u ≠ v)
    (h₁ : L*u^2-K*u+g*K^2+C=0)
    (h₂ : L*v^2-K*v+g*K^2+C=0) : 4*g*L < 1 := by
  obtain ⟨hL,hK⟩ := i_turning_positive_parameters g L C K u v hg hC hu hv hne h₁ h₂
  have hd := j_two_turning_gap g L C K u v hne (ne_of_gt hL) h₁ h₂
  by_contra! hn
  have hp := mul_nonneg (sub_nonneg.mpr hn) (sq_nonneg K)
  have hc : 0 < 4*L*C := by positivity
  nlinarith only [hd,hp,hc]

/-! Stronger obstruction: the upper turning radius cannot be a regular maximum
when the reduced acceleration equation extends to it. -/

theorem j_upper_turning_classical (g L C K u v : ℝ)
    (hg : 0 < g) (hC : 0 < C) (hu : 0 < u) (huv : u < v)
    (h₁ : L*u^2-K*u+g*K^2+C=0)
    (h₂ : L*v^2-K*v+g*K^2+C=0) : 2*g*K < v := by
  have hv := lt_trans hu huv
  have hne := ne_of_lt huv
  obtain ⟨hL,hK⟩ := i_turning_positive_parameters g L C K u v hg hC hu hv hne h₁ h₂
  obtain ⟨hs,_⟩ := i_turning_two_roots g L C K u v hne h₁ h₂
  have hc := j_two_turning_upper_coupling g L C K u v hg hC hu hv hne h₁ h₂
  have hlt : K < 2*L*v := by
    have hh := mul_lt_mul_of_pos_left huv hL
    nlinarith only [hs,hh]
  have hh := mul_lt_mul_of_pos_left hlt (show 0 < 2*g by positivity)
  have hk := mul_lt_mul_of_pos_right hc hv
  nlinarith only [hh,hk]

theorem j_regular_upper_turning_acceleration (g L C K u v y : ℝ)
    (hg : 0 < g) (hC : 0 < C) (hu : 0 < u) (huv : u < v)
    (h₁ : L*u^2-K*u+g*K^2+C=0)
    (h₂ : L*v^2-K*v+g*K^2+C=0)
    (hr : (1-2*g*(K/v))*(y-K/v) = -2*C/v^2) : 0 < y := by
  have hv := lt_trans hu huv
  have hn := ne_of_gt hv
  have hne := ne_of_lt huv
  obtain ⟨hL,_⟩ := i_turning_positive_parameters g L C K u v hg hC hu hv hne h₁ h₂
  obtain ⟨hs,hp⟩ := i_turning_two_roots g L C K u v hne h₁ h₂
  have hb := j_upper_turning_classical g L C K u v hg hC hu huv h₁ h₂
  have he : (v-2*g*K)*v*y=K*v-2*(g*K^2+C) := by
    have hh := congrArg (fun z : ℝ => z*v^2) hr
    have hleft : (1-2*g*(K/v))*(y-K/v)*v^2 = (v-2*g*K)*(v*y-K) := by
      field_simp [hn]
    have hright : (-2*C/v^2)*v^2 = -2*C := by
      exact div_mul_cancel₀ _ (pow_ne_zero 2 hn)
    change (1-2*g*(K/v))*(y-K/v)*v^2 = (-2*C/v^2)*v^2 at hh
    rw [hleft,hright] at hh
    linear_combination hh
  have he' : K*v-2*(g*K^2+C)=L*v*(v-u) := by
    linear_combination -v*hs+2*hp
  rw [he'] at he
  have hpos : 0 < L*v*(v-u) := mul_pos (mul_pos hL hv) (sub_pos.mpr huv)
  by_contra! hy
  have hnon := mul_nonpos_of_nonneg_of_nonpos (mul_pos (sub_pos.mpr hb) hv).le hy
  linarith

theorem j_no_regular_two_turning_cycle (g L C K u v y : ℝ)
    (hg : 0 < g) (hC : 0 < C) (hu : 0 < u) (huv : u < v)
    (h₁ : L*u^2-K*u+g*K^2+C=0)
    (h₂ : L*v^2-K*v+g*K^2+C=0)
    (hr : (1-2*g*(K/v))*(y-K/v) = -2*C/v^2) (hy : y ≤ 0) : False := by
  exact (not_lt_of_ge hy) (j_regular_upper_turning_acceleration g L C K u v y hg hC hu huv h₁ h₂ hr)

open Filter Topology

/-! Package K: a constraint-only global obstruction. No second derivative,
acceleration equation, or differentiability at a branch collision is used. -/

theorem k_turning_polynomial_factor (g L C K u v r : ℝ) (hne : u ≠ v)
    (hu : L*u^2-K*u+g*K^2+C=0) (hv : L*v^2-K*v+g*K^2+C=0) :
    L*r^2-K*r+g*K^2+C=L*(r-u)*(r-v) := by
  obtain ⟨hs,hp⟩ := i_turning_two_roots g L C K u v hne hu hv
  linear_combination r*hs-hp

theorem k_turning_polynomial_negative (g L C K u v r : ℝ) (hg : 0 < g)
    (hC : 0 < C) (hu : 0 < u) (hur : u < r) (hrv : r < v)
    (h₁ : L*u^2-K*u+g*K^2+C=0) (h₂ : L*v^2-K*v+g*K^2+C=0) :
    L*r^2-K*r+g*K^2+C < 0 := by
  have huv := lt_trans hur hrv
  have hv := lt_trans hu huv
  obtain ⟨hL,_⟩ := i_turning_positive_parameters g L C K u v hg hC hu hv
    (ne_of_lt huv) h₁ h₂
  rw [k_turning_polynomial_factor g L C K u v r (ne_of_lt huv) h₁ h₂]
  exact mul_neg_of_pos_of_neg (mul_pos hL (sub_pos.mpr hur)) (sub_neg.mpr hrv)

theorem k_conic_shift_identity (g L C K r z : ℝ) :
    conic g L C r (z^2+K) =
      (L*r^2-K*r+g*K^2+C)+z^2*(g*z^2+2*g*K-r) := by
  unfold conic
  ring

theorem k_classical_branch_turning_polynomial_nonnegative (g L C K r z : ℝ)
    (hg : 0 < g) (hf : conic g L C r (z^2+K)=0)
    (hb : 2*g*(z^2+K) ≤ r) : 0 ≤ L*r^2-K*r+g*K^2+C := by
  have hp : 0 ≤ g*z^2 := mul_nonneg hg.le (sq_nonneg z)
  have hq : g*z^2+2*g*K-r ≤ 0 := by linarith
  have hn := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg z) hq
  rw [k_conic_shift_identity] at hf
  linarith

theorem k_intermediate_radius_quantum_branch (g L C K u v r z : ℝ)
    (hg : 0 < g) (hC : 0 < C) (hu : 0 < u) (hur : u < r) (hrv : r < v)
    (h₁ : L*u^2-K*u+g*K^2+C=0) (h₂ : L*v^2-K*v+g*K^2+C=0)
    (hf : conic g L C r (z^2+K)=0) : r < 2*g*(z^2+K) := by
  by_contra! hb
  exact (not_lt_of_ge (k_classical_branch_turning_polynomial_nonnegative g L C K r z hg hf hb))
    (k_turning_polynomial_negative g L C K u v r hg hC hu hur hrv h₁ h₂)

theorem k_upper_fiber_zero_or_gap (g L C K v z : ℝ)
    (h : L*v^2-K*v+g*K^2+C=0) (hf : conic g L C v (z^2+K)=0) :
    z=0 ∨ g*z^2=v-2*g*K := by
  rw [k_conic_shift_identity,h,zero_add] at hf
  rcases mul_eq_zero.mp hf with hz | he
  · left
    by_contra hn
    exact (pow_ne_zero 2 hn) hz
  · right
    linarith

/-- A continuous real velocity profile cannot visit two positive turning
radii while attaining the upper radius as a global maximum. -/
theorem k_no_continuous_two_turning_profile (g L C K u v : ℝ) (r z : ℝ → ℝ)
    (hg : 0 < g) (hC : 0 < C) (hu : 0 < u) (huv : u < v)
    (h₁ : L*u^2-K*u+g*K^2+C=0) (h₂ : L*v^2-K*v+g*K^2+C=0)
    (hr : Continuous r) (hz : Continuous z) (hhi : ∀ t, r t ≤ v)
    (hf : ∀ t, conic g L C (r t) (z t^2+K)=0)
    (s t : ℝ) (hs : r s=u) (ht : r t=v) (hzt : z t=0) : False := by
  have hb := j_upper_turning_classical g L C K u v hg hC hu huv h₁ h₂
  let S : Set ℝ := {x | r x=v ∧ z x=0}
  have hclosed : IsClosed S := (isClosed_eq hr continuous_const).inter
    (isClosed_eq hz continuous_const)
  have hgap : Continuous (fun x => 2*g*(z x^2+K)-r x) := by fun_prop
  have hopen : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    change r x=v ∧ z x=0 at hx
    have hU : {y : ℝ | u < r y} ∈ 𝓝 x :=
      (isOpen_lt continuous_const hr).mem_nhds (show u < r x by rw [hx.1]; exact huv)
    have hV : {y : ℝ | 2*g*(z y^2+K)-r y < 0} ∈ 𝓝 x :=
      (isOpen_lt hgap continuous_const).mem_nhds (show 2*g*(z x^2+K)-r x < 0 by
        rw [hx.1,hx.2]
        simpa using sub_neg.mpr hb)
    filter_upwards [hU,hV] with y hy₁ hy₂
    change u < r y at hy₁
    change 2*g*(z y^2+K)-r y < 0 at hy₂
    have hyr : r y=v := by
      by_contra hne
      have hlt := lt_of_le_of_ne (hhi y) hne
      have hq := k_intermediate_radius_quantum_branch g L C K u v (r y) (z y)
        hg hC hu hy₁ hlt h₁ h₂ (hf y)
      linarith
    have hfy := hf y
    rw [hyr] at hfy
    have hyz : z y=0 := by
      rcases k_upper_fiber_zero_or_gap g L C K v (z y) h₂ hfy with h | h
      · exact h
      · rw [hyr] at hy₂
        exfalso
        linarith
    exact ⟨hyr,hyz⟩
  have hcl : IsClopen S := by constructor <;> assumption
  have hall : S=Set.univ := hcl.eq_univ ⟨t,ht,hzt⟩
  have hmem : s∈S := by rw [hall]; exact Set.mem_univ s
  change r s=v ∧ z s=0 at hmem
  linarith [hmem.1]

/-- Global attained-extrema obstruction for a positive C1 scale factor.
The constraint alone is sufficient; no acceleration equation is required. -/
theorem k_no_C1_attained_extrema_cycle (g L C K : ℝ) (a : ℝ → ℝ) (s t : ℝ)
    (hg : 0 < g) (hC : 0 < C) (ha : ∀ x, 0 < a x)
    (hc : Continuous a) (hd : Continuous (deriv a))
    (hmin : IsLocalMin a s) (hmax : IsLocalMax a t)
    (hlo : ∀ x, a s ≤ a x) (hhi : ∀ x, a x ≤ a t)
    (hf : ∀ x, conic g L C (a x^2) ((deriv a x/a x)^2+K)=0) :
    ∀ x, a x=a s := by
  have he : a s=a t := by
    by_contra hne
    have hlt := lt_of_le_of_ne (hlo t) hne
    have hsq : a s^2 < a t^2 := by
      nlinarith only [mul_pos (sub_pos.mpr hlt) (add_pos (ha t) (ha s))]
    have h₁ := j_stationary_turning_equation g L C K (a s) (deriv a s)
      hmin.deriv_eq_zero (hf s)
    have h₂ := j_stationary_turning_equation g L C K (a t) (deriv a t)
      hmax.deriv_eq_zero (hf t)
    have hs : L*(a s^2)^2-K*a s^2+g*K^2+C=0 := by linear_combination h₁
    have ht : L*(a t^2)^2-K*a t^2+g*K^2+C=0 := by linear_combination h₂
    have hcr : Continuous (fun x => a x^2) := hc.pow 2
    have hcz : Continuous (fun x => deriv a x/a x) := hd.div hc (fun x => ne_of_gt (ha x))
    have hbound : ∀ x, a x^2 ≤ a t^2 := by
      intro x
      nlinarith only [mul_nonneg (sub_nonneg.mpr (hhi x)) (add_nonneg (ha t).le (ha x).le)]
    have hzero : deriv a t/a t=0 := by rw [hmax.deriv_eq_zero,zero_div]
    exact k_no_continuous_two_turning_profile g L C K (a s^2) (a t^2)
      (fun x => a x^2) (fun x => deriv a x/a x) hg hC (pow_pos (ha s) 2) hsq hs ht
      hcr hcz hbound hf s t rfl rfl hzero
  intro x
  apply le_antisymm _ (hlo x)
  rw [he]
  exact hhi x

/-! Package L: constant scalar curvature rigidity beyond the original quartic
ansatz. FLRW trace and kinematic identities remain explicit physical inputs. -/

theorem l_constant_sum_product_roots (R E x y p q : ℝ)
    (hs : x+y=R) (hp : x*y=E) (hs' : p+q=R) (hp' : p*q=E) :
    x=p ∨ x=q := by
  have h : (x-p)*(x-q)=0 := by linear_combination x*hs-hp-x*hs'+hp'
  rcases mul_eq_zero.mp h with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h)

theorem l_continuous_two_value_profile (x : ℝ → ℝ) (p q : ℝ)
    (hc : Continuous x) (h : ∀ t, x t=p ∨ x t=q) (s : ℝ) (hs : x s=p) :
    ∀ t, x t=p := by
  by_cases hpq : p=q
  · intro t
    rcases h t with ht | ht
    · exact ht
    · exact ht.trans hpq.symm
  · let S : Set ℝ := {t | x t=p}
    have hclosed : IsClosed S := isClosed_eq hc continuous_const
    have hopen : IsOpen S := by
      have he : S=({t : ℝ | x t=q})ᶜ := by
        ext t
        change x t=p ↔ x t≠q
        constructor
        · intro ht
          rw [ht]
          exact hpq
        · intro ht
          exact (h t).resolve_right ht
      rw [he]
      exact (isClosed_eq hc (continuous_const : Continuous (fun _ : ℝ => q))).isOpen_compl
    have hcl : IsClopen S := by constructor <;> assumption
    have hall : S=Set.univ := hcl.eq_univ ⟨s,hs⟩
    intro t
    have ht : t∈S := by rw [hall]; exact Set.mem_univ t
    exact ht

theorem l_constant_ricci_euler_profile (x y : ℝ → ℝ) (R E : ℝ)
    (hc : Continuous x) (hs : ∀ t, ricci (x t) (y t)=R)
    (he : ∀ t, euler (x t) (y t)=E) (s : ℝ) :
    ∀ t, x t=x s ∧ y t=y s := by
  have hsum (t : ℝ) : x t+y t=R/6 := by
    have hh := hs t
    unfold ricci at hh
    linarith
  have hprod (t : ℝ) : x t*y t=E/24 := by
    have hh := he t
    unfold euler at hh
    linarith
  have htwo (t : ℝ) : x t=x s ∨ x t=y s :=
    l_constant_sum_product_roots (R/6) (E/24) (x t) (y t) (x s) (y s)
      (hsum t) (hprod t) (hsum s) (hprod s)
  have hx := l_continuous_two_value_profile x (x s) (y s) hc htwo s rfl
  intro t
  refine ⟨hx t,?_⟩
  linarith [hsum t,hsum s,hx t]

/-- Constant Ricci scalar and a constant total trace, with a nonzero Euler
anomaly coefficient and no other varying trace, force both reduced curvature
variables to be constant. -/
theorem l_constant_ricci_trace_rigidity (x y : ℝ → ℝ) (R B T A : ℝ)
    (hB : B ≠ 0) (hc : Continuous x) (hs : ∀ t, ricci (x t) (y t)=R)
    (ht : ∀ t, -B*x t*y t+T=A) (s : ℝ) : ∀ t, x t=x s ∧ y t=y s := by
  have he (t : ℝ) : euler (x t) (y t)=euler (x s) (y s) := by
    have hz : B*(x t*y t-x s*y s)=0 := by linear_combination ht s-ht t
    have hp := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hB)
    unfold euler
    rw [show 24*x t*y t=24*(x t*y t) by ring, hp]
    ring
  exact l_constant_ricci_euler_profile x y R (euler (x s) (y s)) hc hs he s

theorem l_nonstatic_constant_curvature (x y H : ℝ → ℝ) (R B T A : ℝ)
    (hB : B ≠ 0) (hc : Continuous x) (hs : ∀ t, ricci (x t) (y t)=R)
    (ht : ∀ t, -B*x t*y t+T=A)
    (hk : ∀ t, HasDerivAt x (2*H t*(y t-x t)) t)
    (s : ℝ) (hn : H s ≠ 0) : ∀ t, x t=R/12 ∧ y t=R/12 := by
  have hconst := l_constant_ricci_trace_rigidity x y R B T A hB hc hs ht s
  have he : x=fun _ => x s := funext (fun t => (hconst t).1)
  have hd := hk s
  have hd' : HasDerivAt (fun _ : ℝ => x s) (2*H s*(y s-x s)) s := by
    rw [← he]
    exact hd
  have hz := hd'.unique (hasDerivAt_const s (x s))
  have hxy : y s=x s := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left
    (mul_ne_zero (by norm_num) hn))
  have hh := hs s
  unfold ricci at hh
  have hx : x s=R/12 := by linarith
  intro t
  exact ⟨(hconst t).1.trans hx,(hconst t).2.trans (hxy.trans hx)⟩

/-- A nonzero radiation integration constant is incompatible with constant
X on a nonconstant positive scale-factor profile in the reduced constraint. -/
theorem l_constant_X_excludes_radiation_motion (g L C x a b : ℝ)
    (hC : C ≠ 0) (ha : 0 < a) (hb : 0 < b)
    (h₁ : g*x^2-x+L+C/a^4=0) (h₂ : g*x^2-x+L+C/b^4=0) : a=b := by
  have he : C/a^4=C/b^4 := by linarith
  have hh := (div_eq_div_iff (pow_ne_zero 4 (ne_of_gt ha))
    (pow_ne_zero 4 (ne_of_gt hb))).mp he
  have hz : C*(b^4-a^4)=0 := by linear_combination hh
  have hpow := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hC)
  rcases lt_trichotomy a b with h | h | h
  · have hp : a^4 < b^4 := by gcongr
    linarith
  · exact h
  · have hp : b^4 < a^4 := by gcongr
    linarith

/-! Package M: exact static escape locus and rigidity of finite branch changes.
These are algebraic conditions, not a stability or existence theorem. -/

theorem m_static_balance (g L C K u : ℝ) (hu : 0 < u)
    (hf : L*u^2-K*u+g*K^2+C=0)
    (hr : (1-2*g*(K/u))*(0-K/u) = -2*C/u^2) :
    K*u=2*(g*K^2+C) ∧ 2*L*u=K := by
  have hn := ne_of_gt hu
  have h : (u-2*g*K)*(-K)= -2*C := by
    have hh := congrArg (fun z : ℝ => z*u^2) hr
    have hleft : (1-2*g*(K/u))*(0-K/u)*u^2=(u-2*g*K)*(-K) := by
      field_simp [hn]
      ring
    have hright : (-2*C/u^2)*u^2 = -2*C := div_mul_cancel₀ _ (pow_ne_zero 2 hn)
    change (1-2*g*(K/u))*(0-K/u)*u^2=(-2*C/u^2)*u^2 at hh
    rw [hleft,hright] at hh
    exact hh
  have hK : K*u=2*(g*K^2+C) := by linear_combination -h
  refine ⟨hK,?_⟩
  have hz : u*(2*L*u-K)=0 := by linear_combination 2*hf+hK
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hn)

theorem m_static_positive_parameters (g L C K u : ℝ)
    (hg : 0 < g) (hC : 0 < C) (hu : 0 < u)
    (hb : K*u=2*(g*K^2+C)) (hl : 2*L*u=K) : 0 < K ∧ 0 < L := by
  have hp : 0 < g*K^2+C := add_pos_of_nonneg_of_pos (mul_nonneg hg.le (sq_nonneg K)) hC
  have hK : 0 < K := by
    by_contra! hn
    have hnon := mul_nonpos_of_nonpos_of_nonneg hn hu.le
    linarith
  refine ⟨hK,?_⟩
  by_contra! hn
  have hnon := mul_nonpos_of_nonpos_of_nonneg (show 2*L ≤ 0 by linarith) hu.le
  linarith

theorem m_static_discriminant_zero (g L C K u : ℝ)
    (hb : K*u=2*(g*K^2+C)) (hl : 2*L*u=K) :
    K^2-4*L*(g*K^2+C)=0 := by linear_combination 2*L*hb-K*hl

theorem m_static_radius_unique (g C K u v : ℝ) (hK : K ≠ 0)
    (hu : K*u=2*(g*K^2+C)) (hv : K*v=2*(g*K^2+C)) : u=v := by
  have hz : K*(u-v)=0 := by linear_combination hu-hv
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hK)

theorem m_static_classical_branch (g C K u : ℝ) (hC : 0 < C) (hK : 0 < K)
    (hb : K*u=2*(g*K^2+C)) : 2*g*K < u := by
  by_contra! hn
  have hh := mul_le_mul_of_nonneg_left hn hK.le
  nlinarith only [hb,hh,hC]

theorem m_static_turning_polynomial_square (g L C K u r : ℝ)
    (hb : K*u=2*(g*K^2+C)) (hl : 2*L*u=K) :
    L*r^2-K*r+g*K^2+C=L*(r-u)^2 := by
  linear_combination (r-u/2)*hl-hb/2

/-- At a smooth collision, a nonzero scale radius forces the Hubble
coordinate to vanish if the differentiated conic constraint holds. -/
theorem m_collision_requires_stationarity (g L C K u z du dz : ℝ)
    (hC : C ≠ 0) (hu : u ≠ 0) (hf : conic g L C u (z^2+K)=0)
    (hc : 2*g*(z^2+K)-u=0) (hd : du=2*u*z)
    (ht : (2*L*u-z^2-K)*du+(2*g*(z^2+K)-u)*(2*z*dz)=0) : z=0 := by
  by_contra hn
  exact f_collision_jet_obstruction g L C K u z du dz hC hu hn hf hc hd ht

theorem m_collision_stationary_radius (g L C K u : ℝ) (hg : 0 < g)
    (hu : 0 < u) (hf : conic g L C u (0^2+K)=0)
    (hc : 2*g*K=u) : 0 < K ∧ (1-4*g*L)*g*K^2=C := by
  have hK : 0 < K := by
    by_contra! hn
    have hh := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*g by positivity) hn
    linarith
  refine ⟨hK,?_⟩
  unfold conic at hf
  norm_num at hf
  rw [← hc] at hf
  linear_combination -hf


/-! Package N: actual periodicity closure and a positive-derivative
obstruction. Package O: reduced R^2 tensor identities and a periodic trace
obstruction independent of the coefficients of Euler and box-R terms.
Proper-time FLRW identities and the covariant trace law remain physical inputs. -/

theorem n_periodic_attains_extrema (a : ℝ → ℝ) (T : ℝ)
    (hT : 0 < T) (hp : Function.Periodic a T) (hc : Continuous a) :
    ∃ s t : ℝ, (∀ x, a s ≤ a x) ∧ (∀ x, a x ≤ a t) := by
  have hne : (Set.Icc (0:ℝ) T).Nonempty := ⟨0,le_rfl,hT.le⟩
  obtain ⟨s,_,hs⟩ := isCompact_Icc.exists_isMinOn hne hc.continuousOn
  obtain ⟨t,_,ht⟩ := isCompact_Icc.exists_isMaxOn hne hc.continuousOn
  refine ⟨s,t,?_,?_⟩
  · intro x
    obtain ⟨y,hy,he⟩ := hp.exists_mem_Ico₀ hT x
    rw [he]
    exact hs ⟨hy.1,hy.2.le⟩
  · intro x
    obtain ⟨y,hy,he⟩ := hp.exists_mem_Ico₀ hT x
    rw [he]
    exact ht ⟨hy.1,hy.2.le⟩

/-- Actual periodicity, rather than assumed attained extrema. -/
theorem n_no_positive_periodic_constraint (g L C K T : ℝ) (a : ℝ → ℝ)
    (hg : 0 < g) (hC : 0 < C) (hT : 0 < T)
    (ha : ∀ x, 0 < a x) (hc : Continuous a) (hd : Continuous (deriv a))
    (hp : Function.Periodic a T)
    (hf : ∀ x, conic g L C (a x^2) ((deriv a x/a x)^2+K)=0) :
    ∀ x, a x=a 0 := by
  obtain ⟨s,t,hs,ht⟩ := n_periodic_attains_extrema a T hT hp hc
  have hmin : IsLocalMin a s := Filter.Eventually.of_forall hs
  have hmax : IsLocalMax a t := Filter.Eventually.of_forall ht
  have h := k_no_C1_attained_extrema_cycle g L C K a s t hg hC ha hc hd
    hmin hmax hs ht hf
  intro x
  exact (h x).trans (h 0).symm

/-- A periodic primitive with continuous nonnegative derivative has zero
 derivative everywhere. The derivative itself need not be assumed periodic. -/
theorem n_periodic_primitive_nonnegative (F f : ℝ → ℝ) (T : ℝ)
    (hT : 0 < T) (hp : Function.Periodic F T) (hc : Continuous f)
    (hd : ∀ t, HasDerivAt F (f t) t) (hn : ∀ t, 0 ≤ f t) : ∀ t, f t=0 := by
  intro t
  have hlt : t < t+T := by linarith
  have hi : (∫ x in t..t+T, f x)=F (t+T)-F t :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (hc.intervalIntegrable t (t+T))
  rw [hp t,sub_self] at hi
  by_contra hne
  have hpos : 0 < f t := lt_of_le_of_ne (hn t) (Ne.symm hne)
  have hI := intervalIntegral.integral_pos hlt hc.continuousOn
    (fun x _ => hn x) ⟨t,⟨le_rfl,hlt.le⟩,hpos⟩
  rw [hi] at hI
  exact (lt_irrefl 0) hI

/-- Reduced R^2 energy component, with convention
H_ab = 2 R R_ab - g_ab R^2/2 + 2(g_ab box R - nabla_a nabla_b R). -/
noncomputable def oR2Energy (H x R dR : ℝ) : ℝ := 6*R*x-R^2/2+6*H*dR
noncomputable def oR2Trace (H dR ddR : ℝ) : ℝ := -6*ddR-18*H*dR

theorem o_R2_energy_equivalent (H x y R dR : ℝ) (hR : R=6*(x+y)) :
    oR2Energy H x R dR = -6*R*y+R^2/2+6*H*dR := by
  unfold oR2Energy
  rw [hR]
  ring

theorem o_R2_constant_scalar (H x y R : ℝ) (hR : R=6*(x+y)) :
    oR2Energy H x R 0=18*(x^2-y^2) := by
  unfold oR2Energy
  rw [hR]
  ring

theorem o_R2_stationary_energy (x y R dR : ℝ) (hR : R=6*(x+y)) :
    oR2Energy 0 x R dR=18*(x^2-y^2) := by
  unfold oR2Energy
  rw [hR]
  ring

theorem o_R2_conservation_jet (H x y R dH dx dR ddR : ℝ)
    (hR : R=6*(x+y)) (hH : dH=y-H^2) (hx : dx=2*H*(y-x)) :
    (6*dR*x+6*R*dx-R*dR+6*dH*dR+6*H*ddR)+
      H*(4*oR2Energy H x R dR+oR2Trace H dR ddR)=0 := by
  unfold oR2Energy oR2Trace
  rw [hR,hH,hx]
  ring

/-- At a stationary point, the R^2 correction changes the former turning
 polynomial by a term depending on acceleration squared. alpha includes
 the chosen normalization and the sign of the gravitational coupling. -/
theorem o_modified_stationary_constraint (g L C K u y alpha dR : ℝ)
    (hu : u ≠ 0)
    (hf : g*(K/u)^2-K/u+L+C/u^2+
      alpha*oR2Energy 0 (K/u) (6*(K/u+y)) dR=0) :
    L*u^2-K*u+g*K^2+C+18*alpha*(K^2-u^2*y^2)=0 := by
  rw [o_R2_stationary_energy _ _ _ _ rfl] at hf
  have he : (g*(K/u)^2-K/u+L+C/u^2+alpha*(18*((K/u)^2-y^2)))*u^2 =
      L*u^2-K*u+g*K^2+C+18*alpha*(K^2-u^2*y^2) := by
    field_simp [hu]
    ring
  rw [hf,zero_mul] at he
  exact he.symm

/-- The old two-root polynomial cannot be reused unchanged for arbitrary
 higher-curvature coupling. This is an exact algebraic escape condition. -/
theorem o_flat_stationary_obstruction (g L C u y alpha dR : ℝ)
    (hu : 0 < u) (hC : 0 < C) (hL : 0 ≤ L) (halpha : alpha ≤ 0)
    (hf : g*(0/u)^2-0/u+L+C/u^2+
      alpha*oR2Energy 0 (0/u) (6*(0/u+y)) dR=0) : False := by
  have hh := o_modified_stationary_constraint g L C 0 u y alpha dR (ne_of_gt hu) hf
  have hp : 0 ≤ L*u^2 := mul_nonneg hL (sq_nonneg u)
  have hq : 0 ≤ (-alpha)*(u^2*y^2) := mul_nonneg (by linarith)
    (mul_nonneg (sq_nonneg u) (sq_nonneg y))
  nlinarith only [hh,hp,hq,hC]

/-- A periodic weighted trace law in proper time. The constants B and beta
 may have either sign. The input is the FLRW trace equation multiplied by a^3:
 R - 4 Lambda = B X Y + beta (ddR + 3 H dR).
 Here v = da/dt, w = dv/dt, r = dR/dt and q = dr/dt. -/
noncomputable def oTraceFlux (B beta K a v r : ℝ) : ℝ :=
  6*a^2*v-B*(v^3/3+K*v)-beta*a^3*r

noncomputable def oTraceBulk (K Lambda a v : ℝ) : ℝ :=
  6*a*v^2-6*K*a+4*Lambda*a^3

theorem o_weighted_trace_flux_jet (B beta K Lambda a v w r q : ℝ)
    (ht : 6*(a^2*w+a*(v^2+K))-4*Lambda*a^3 =
      B*(v^2+K)*w+beta*(a^3*q+3*a^2*v*r)) :
    6*(2*a*v^2+a^2*w)-B*(v^2+K)*w-beta*(a^3*q+3*a^2*v*r)=
      oTraceBulk K Lambda a v := by
  unfold oTraceBulk
  linear_combination ht

/-- Derivative of the complete flux, not just an assumed integrated law. -/
theorem o_trace_flux_derivative (B beta K Lambda : ℝ) (a v w r q : ℝ → ℝ) (t : ℝ)
    (ha : HasDerivAt a (v t) t) (hv : HasDerivAt v (w t) t)
    (hr : HasDerivAt r (q t) t)
    (ht : 6*(a t^2*w t+a t*(v t^2+K))-4*Lambda*a t^3 =
      B*(v t^2+K)*w t+beta*(a t^3*q t+3*a t^2*v t*r t)) :
    HasDerivAt (fun s => oTraceFlux B beta K (a s) (v s) (r s))
      (oTraceBulk K Lambda (a t) (v t)) t := by
  have h1 := (hasDerivAt_const t (6:ℝ)).mul ((ha.pow 2).mul hv)
  have h2 := (hasDerivAt_const t B).mul (((hv.pow 3).div_const 3).add
    ((hasDerivAt_const t K).mul hv))
  have h3 := (hasDerivAt_const t beta).mul ((ha.pow 3).mul hr)
  have h := (h1.sub h2).sub h3
  have hf : ((fun _ : ℝ => (6 : ℝ)) * (a ^ 2 * v) -
      (fun _ : ℝ => B) * ((fun x => (v ^ 3) x / 3) + (fun _ : ℝ => K) * v) -
      (fun _ : ℝ => beta) * (a ^ 3 * r)) =
      (fun s => oTraceFlux B beta K (a s) (v s) (r s)) := by
    funext s
    simp only [oTraceFlux, Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Pi.pow_apply]
    ring
  rw [hf] at h
  have he : oTraceBulk K Lambda (a t) (v t) =
      (0 * (a ^ 2 * v) t + 6 * ((↑(2 : ℕ) : ℝ) * a t ^ (2 - 1) * v t * v t + (a ^ 2) t * w t) -
        (0 * ((fun x => (v ^ 3) x / 3) + (fun _ : ℝ => K) * v) t +
          B * ((↑(3 : ℕ) : ℝ) * v t ^ (3 - 1) * w t / 3 + (0 * v t + K * w t))) -
        (0 * (a ^ 3 * r) t + beta * ((↑(3 : ℕ) : ℝ) * a t ^ (3 - 1) * v t * r t + (a ^ 3) t * q t))) := by
    norm_num [oTraceBulk, Pi.mul_apply, Pi.pow_apply, Pi.add_apply, Pi.sub_apply]
    linear_combination -ht
  rw [he]
  exact h

theorem o_trace_bulk_nonnegative (K Lambda a v : ℝ)
    (ha : 0 < a) (hK : K ≤ 0) (hL : 0 ≤ Lambda) :
    0 ≤ oTraceBulk K Lambda a v := by
  unfold oTraceBulk
  have h1 : 0 ≤ 6*a*v^2 := mul_nonneg (by positivity) (sq_nonneg v)
  have h2 : 0 ≤ -(6*K)*a := mul_nonneg (by linarith) ha.le
  have h3 : 0 ≤ 4*Lambda*a^3 := mul_nonneg (by positivity) (pow_nonneg ha.le 3)
  linarith

theorem o_zero_bulk_forces_stationarity (K Lambda a v : ℝ)
    (ha : 0 < a) (hK : K ≤ 0) (hL : 0 ≤ Lambda)
    (hz : oTraceBulk K Lambda a v=0) : v=0 ∧ K=0 ∧ Lambda=0 := by
  unfold oTraceBulk at hz
  have h1 : 0 ≤ 6*a*v^2 := mul_nonneg (by positivity) (sq_nonneg v)
  have h2 : 0 ≤ -(6*K)*a := mul_nonneg (by linarith) ha.le
  have h3 : 0 ≤ 4*Lambda*a^3 := mul_nonneg (by positivity) (pow_nonneg ha.le 3)
  have hz1 : 6*a*v^2=0 := by linarith
  have hz2 : -(6*K)*a=0 := by linarith
  have hz3 : (4*Lambda)*a^3=0 := by linarith
  have hv := (mul_eq_zero.mp hz1).resolve_left (mul_ne_zero (by norm_num) (ne_of_gt ha))
  have hk := (mul_eq_zero.mp hz2).resolve_right (ne_of_gt ha)
  have hl := (mul_eq_zero.mp hz3).resolve_right (pow_ne_zero 3 (ne_of_gt ha))
  refine ⟨?_,?_,?_⟩
  · nlinarith only [hv]
  · linarith
  · linarith

/-- Coefficient-independent periodic no-go for the weighted trace law.
Unlike the earlier Friedmann-constraint results, beta need not vanish. -/
theorem o_periodic_trace_no_go (B beta K Lambda T : ℝ) (a v w r q : ℝ → ℝ)
    (hT : 0 < T) (hK : K ≤ 0) (hL : 0 ≤ Lambda)
    (hpos : ∀ t, 0 < a t) (ha : ∀ t, HasDerivAt a (v t) t)
    (hv : ∀ t, HasDerivAt v (w t) t) (hr : ∀ t, HasDerivAt r (q t) t)
    (hpa : Function.Periodic a T) (hpv : Function.Periodic v T)
    (hpr : Function.Periodic r T)
    (ht : ∀ t, 6*(a t^2*w t+a t*(v t^2+K))-4*Lambda*a t^3 =
      B*(v t^2+K)*w t+beta*(a t^3*q t+3*a t^2*v t*r t)) :
    (∀ t, v t=0) ∧ K=0 ∧ Lambda=0 := by
  let F := fun t => oTraceFlux B beta K (a t) (v t) (r t)
  let f := fun t => oTraceBulk K Lambda (a t) (v t)
  have hp : Function.Periodic F T := by
    intro t
    change oTraceFlux B beta K (a (t+T)) (v (t+T)) (r (t+T)) = _
    rw [hpa t,hpv t,hpr t]
  have hca : Continuous a := continuous_iff_continuousAt.mpr (fun t => (ha t).continuousAt)
  have hcv : Continuous v := continuous_iff_continuousAt.mpr (fun t => (hv t).continuousAt)
  have hc : Continuous f := by
    dsimp [f,oTraceBulk]
    fun_prop
  have hd : ∀ t, HasDerivAt F (f t) t := fun t =>
    o_trace_flux_derivative B beta K Lambda a v w r q t (ha t) (hv t) (hr t) (ht t)
  have hz := n_periodic_primitive_nonnegative F f T hT hp hc hd
    (fun t => o_trace_bulk_nonnegative K Lambda (a t) (v t) (hpos t) hK hL)
  have he (t : ℝ) := o_zero_bulk_forces_stationarity K Lambda (a t) (v t)
    (hpos t) hK hL (hz t)
  exact ⟨fun t => (he t).1,(he 0).2⟩

/-- Bridge from proper-time FLRW curvature identities to the weighted trace
law. The geometric identities are supplied in denominator-free form. -/
theorem o_weighted_trace_from_geometry (B beta K Lambda a v w H x y R r q : ℝ)
    (hx : a^2*x=v^2+K) (hy : a*y=w) (hH : a*H=v) (hR : R=6*(x+y))
    (ht : R-4*Lambda=B*x*y+beta*(q+3*H*r)) :
    6*(a^2*w+a*(v^2+K))-4*Lambda*a^3 =
      B*(v^2+K)*w+beta*(a^3*q+3*a^2*v*r) := by
  have hxy : a^3*x*y=(v^2+K)*w := by
    rw [← hx,← hy]
    ring
  have hRic : a^3*R=6*(a^2*w+a*(v^2+K)) := by
    rw [hR,← hx,← hy]
    ring
  have hbox : a^3*(q+3*H*r)=a^3*q+3*a^2*v*r := by
    rw [← hH]
    ring
  linear_combination a^3*ht-hRic+B*hxy+beta*hbox

/-- A positive nonconstant scale profile is incompatible with the full
reduced trace law for K <= 0 and Lambda >= 0, even with nonzero box-R
coupling, assuming a common period for a, v and the curvature derivative.
No first integral or spectral ansatz is imposed. -/
theorem o_geometric_periodic_trace_no_go (B beta K Lambda T : ℝ)
    (a v w H x y R r q : ℝ → ℝ) (hT : 0 < T) (hK : K ≤ 0) (hL : 0 ≤ Lambda)
    (hpos : ∀ t, 0 < a t) (ha : ∀ t, HasDerivAt a (v t) t)
    (hv : ∀ t, HasDerivAt v (w t) t) (hr : ∀ t, HasDerivAt r (q t) t)
    (hpa : Function.Periodic a T) (hpv : Function.Periodic v T)
    (hpr : Function.Periodic r T)
    (hx : ∀ t, a t^2*x t=v t^2+K) (hy : ∀ t, a t*y t=w t)
    (hH : ∀ t, a t*H t=v t) (hR : ∀ t, R t=6*(x t+y t))
    (ht : ∀ t, R t-4*Lambda=B*x t*y t+beta*(q t+3*H t*r t)) :
    (∀ t, v t=0) ∧ K=0 ∧ Lambda=0 := by
  apply o_periodic_trace_no_go B beta K Lambda T a v w r q hT hK hL hpos
    ha hv hr hpa hpv hpr
  intro t
  exact o_weighted_trace_from_geometry B beta K Lambda (a t) (v t) (w t)
    (H t) (x t) (y t) (R t) (r t) (q t) (hx t) (hy t) (hH t) (hR t) (ht t)

/-! Package P: explicit physical derivative bridges and compatibility of the
reduced homogeneous constraint and trace equations. The covariant QFT and
tensor identities remain inputs. No nonlocal stability claim is made. -/

/-- A genuine C1 profile, rather than only a continuous totalized deriv. -/
theorem p_C1_periodic_constraint (g L C K T : ℝ) (a v : ℝ → ℝ)
    (hg : 0 < g) (hC : 0 < C) (hT : 0 < T)
    (hpos : ∀ t, 0 < a t) (ha : ∀ t, HasDerivAt a (v t) t)
    (hcv : Continuous v) (hp : Function.Periodic a T)
    (hf : ∀ t, conic g L C (a t^2) ((v t/a t)^2+K)=0) :
    ∀ t, a t=a 0 := by
  have he : deriv a = v := funext (fun t => (ha t).deriv)
  apply n_no_positive_periodic_constraint g L C K T a hg hC hT hpos
    (continuous_iff_continuousAt.mpr (fun t => (ha t).continuousAt))
  · rw [he]
    exact hcv
  · exact hp
  · rw [he]
    exact hf

/-- Differentiation preserves the period for a genuine derivative profile. -/
theorem p_periodic_derivative_profile (f df : ℝ → ℝ) (T : ℝ)
    (hp : Function.Periodic f T) (hd : ∀ t, HasDerivAt f (df t) t) :
    Function.Periodic df T := by
  intro t
  have hc := (hd (t+T)).comp t ((hasDerivAt_id t).add_const T)
  have hc' : HasDerivAt (fun x => f (x+T)) (df (t+T)) t := by
    simpa [Function.comp_def] using hc
  have he : (fun x => f (x+T)) = f := funext hp
  rw [he] at hc'
  exact hc'.unique (hd t)

/-- Explicit curvature derivative chain; periodicity of r is derived from
periodicity of the actual Ricci scalar. -/
theorem p_periodic_geometric_trace_chain (B beta K Lambda T : ℝ)
    (a v w H x y R r q : ℝ → ℝ) (hT : 0 < T) (hK : K ≤ 0) (hL : 0 ≤ Lambda)
    (hpos : ∀ t, 0 < a t) (ha : ∀ t, HasDerivAt a (v t) t)
    (hv : ∀ t, HasDerivAt v (w t) t) (hR' : ∀ t, HasDerivAt R (r t) t)
    (hr : ∀ t, HasDerivAt r (q t) t) (hpa : Function.Periodic a T)
    (hpR : Function.Periodic R T)
    (hx : ∀ t, a t^2*x t=v t^2+K) (hy : ∀ t, a t*y t=w t)
    (hH : ∀ t, a t*H t=v t) (hR : ∀ t, R t=6*(x t+y t))
    (ht : ∀ t, R t-4*Lambda=B*x t*y t+beta*(q t+3*H t*r t)) :
    (∀ t, v t=0) ∧ K=0 ∧ Lambda=0 := by
  exact o_geometric_periodic_trace_no_go B beta K Lambda T a v w H x y R r q
    hT hK hL hpos ha hv hr hpa (p_periodic_derivative_profile a v T hpa ha)
    (p_periodic_derivative_profile R r T hpR hR') hx hy hH hR ht

/-- The curvature period is a consequence of the scale period and its
actual derivatives, not an extra recurrence assumption. -/
theorem p_curvature_period_from_scale (K T : ℝ) (a v w x y R : ℝ → ℝ)
    (hpos : ∀ t, 0 < a t) (ha : ∀ t, HasDerivAt a (v t) t)
    (hv : ∀ t, HasDerivAt v (w t) t) (hp : Function.Periodic a T)
    (hx : ∀ t, a t^2*x t=v t^2+K) (hy : ∀ t, a t*y t=w t)
    (hR : ∀ t, R t=6*(x t+y t)) : Function.Periodic R T := by
  have hpv := p_periodic_derivative_profile a v T hp ha
  have hpw := p_periodic_derivative_profile v w T hpv hv
  intro t
  have hx' := hx (t+T)
  have hy' := hy (t+T)
  rw [hp t,hpv t] at hx'
  rw [hp t,hpw t] at hy'
  have hxe : a t^2*(x (t+T)-x t)=0 := by linear_combination hx'-hx t
  have hye : a t*(y (t+T)-y t)=0 := by linear_combination hy'-hy t
  have hxx := sub_eq_zero.mp ((mul_eq_zero.mp hxe).resolve_left (pow_ne_zero 2 (ne_of_gt (hpos t))))
  have hyy := sub_eq_zero.mp ((mul_eq_zero.mp hye).resolve_left (ne_of_gt (hpos t)))
  rw [hR (t+T),hR t,hxx,hyy]

/-- Full derivative-chain version of the geometric periodic trace no-go.
Only the scale factor is assumed periodic. -/
theorem p_trace_no_go_scale_period_only (B beta K Lambda T : ℝ)
    (a v w H x y R r q : ℝ → ℝ) (hT : 0 < T) (hK : K ≤ 0) (hL : 0 ≤ Lambda)
    (hpos : ∀ t, 0 < a t) (ha : ∀ t, HasDerivAt a (v t) t)
    (hv : ∀ t, HasDerivAt v (w t) t) (hR' : ∀ t, HasDerivAt R (r t) t)
    (hr : ∀ t, HasDerivAt r (q t) t) (hpa : Function.Periodic a T)
    (hx : ∀ t, a t^2*x t=v t^2+K) (hy : ∀ t, a t*y t=w t)
    (hH : ∀ t, a t*H t=v t) (hR : ∀ t, R t=6*(x t+y t))
    (ht : ∀ t, R t-4*Lambda=B*x t*y t+beta*(q t+3*H t*r t)) :
    (∀ t, v t=0) ∧ K=0 ∧ Lambda=0 := by
  exact p_periodic_geometric_trace_chain B beta K Lambda T a v w H x y R r q
    hT hK hL hpos ha hv hR' hr hpa
    (p_curvature_period_from_scale K T a v w x y R hpos ha hv hpa hx hy hR)
    hx hy hH hR ht

noncomputable def pConstraint (g L C alpha a H x R r : ℝ) : ℝ :=
  g*x^2-x+L+C/a^4+alpha*oR2Energy H x R r

noncomputable def pTraceResidual (g L alpha H x y R r q : ℝ) : ℝ :=
  R-12*L-12*g*x*y-18*alpha*(q+3*H*r)

/-- The same alpha and g occur on both sides, with Lambda=3 L.
This is the reduced Bianchi/conservation identity, not a covariant derivation. -/
theorem p_constraint_trace_jet (g L C alpha a H x y R r q dH dx : ℝ)
    (hR : R=6*(x+y)) (hH : dH=y-H^2) (hx : dx=2*H*(y-x)) :
    2*g*x*dx-dx-4*H*(C/a^4)+
      alpha*(6*r*x+6*R*dx-R*r+6*dH*r+6*H*q)+
      4*H*pConstraint g L C alpha a H x R r =
      -(H/3)*pTraceResidual g L alpha H x y R r q := by
  have hc := o_R2_conservation_jet H x y R dH dx r q hR hH hx
  unfold pConstraint pTraceResidual
  rw [hx] at hc ⊢
  unfold oR2Energy oR2Trace at hc
  unfold oR2Energy
  rw [hR] at hc ⊢
  linear_combination alpha*hc

/-- A trace solution propagates the homogeneous constraint, provided its
actual derivative is the reduced conservation jet. -/
theorem p_weighted_constraint_propagation (a F dF H : ℝ → ℝ)
    (ha : ∀ t, HasDerivAt a (a t*H t) t)
    (hF : ∀ t, HasDerivAt F (dF t) t)
    (hjet : ∀ t, dF t+4*H t*F t=0) (t₀ t : ℝ) :
    a t^4*F t=a t₀^4*F t₀ := by
  have hd (s : ℝ) : HasDerivAt (fun z => a z^4*F z) 0 s := by
    have hh := ((ha s).pow 4).mul (hF s)
    have he : 4*a s^3*(a s*H s)*F s+a s^4*dF s=0 := by
      linear_combination a s^4*hjet s
    have hf : a^4*F = (fun z => a z^4*F z) := by
      funext z
      rfl
    rw [hf] at hh
    have hh' : HasDerivAt (fun z => a z^4*F z)
        (4*a s^3*(a s*H s)*F s+a s^4*dF s) s := by
      apply hh.congr_deriv
      norm_num [Pi.pow_apply, Pi.mul_apply]
    rw [he] at hh'
    exact hh'
  exact is_const_of_deriv_eq_zero (fun z => (hd z).differentiableAt)
    (fun z => (hd z).deriv) t t₀

/-- Actual derivative of the reduced R^2 energy, with the curvature
and curvature derivative linked by the supplied derivative chain. -/
theorem p_R2_energy_derivative (H x R r : ℝ → ℝ) (t dH dx q : ℝ)
    (hH : HasDerivAt H dH t) (hx : HasDerivAt x dx t)
    (hR : HasDerivAt R (r t) t) (hr : HasDerivAt r q t) :
    HasDerivAt (fun s => oR2Energy (H s) (x s) (R s) (r s))
      (6*r t*x t+6*R t*dx-R t*r t+6*dH*r t+6*H t*q) t := by
  have h1 := (hasDerivAt_const t (6:ℝ)).mul (hR.mul hx)
  have h2 := (hR.pow 2).div_const 2
  have h3 := (hasDerivAt_const t (6:ℝ)).mul (hH.mul hr)
  have hh := (h1.sub h2).add h3
  have hf : ((fun _ : ℝ => (6:ℝ)) * (R*x) - (fun s => (R^2) s/2) +
      (fun _ : ℝ => (6:ℝ)) * (H*r)) =
      (fun s => oR2Energy (H s) (x s) (R s) (r s)) := by
    funext s
    simp only [oR2Energy,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.pow_apply]
    ring
  rw [hf] at hh
  apply hh.congr_deriv
  norm_num [Pi.mul_apply,Pi.pow_apply]
  ring

/-- Actual derivative of the modified Friedmann residual, not an assumed
constraint derivative. -/
theorem p_constraint_derivative (g L C alpha : ℝ) (a H x R r : ℝ → ℝ)
    (t dH dx q : ℝ) (hn : a t ≠ 0)
    (ha : HasDerivAt a (a t*H t) t) (hH : HasDerivAt H dH t)
    (hx : HasDerivAt x dx t) (hR : HasDerivAt R (r t) t)
    (hr : HasDerivAt r q t) :
    HasDerivAt (fun s => pConstraint g L C alpha (a s) (H s) (x s) (R s) (r s))
      (2*g*x t*dx-dx-4*H t*(C/a t^4)+
        alpha*(6*r t*x t+6*R t*dx-R t*r t+6*dH*r t+6*H t*q)) t := by
  have h1 := ((((hasDerivAt_const t g).mul (hx.pow 2)).sub hx).add
    (hasDerivAt_const t L)).add ((hasDerivAt_const t C).div (ha.pow 4)
      (pow_ne_zero 4 hn))
  have h2 := (hasDerivAt_const t alpha).mul
    (p_R2_energy_derivative H x R r t dH dx q hH hx hR hr)
  have hh := h1.add h2
  have hf : ((fun _ : ℝ => g)*x^2-x+(fun _ : ℝ => L)+
      (fun _ : ℝ => C)/a^4+(fun _ : ℝ => alpha)*
      (fun s => oR2Energy (H s) (x s) (R s) (r s))) =
      (fun s => pConstraint g L C alpha (a s) (H s) (x s) (R s) (r s)) := by
    funext s
    rfl
  rw [hf] at hh
  apply hh.congr_deriv
  norm_num [Pi.mul_apply,Pi.pow_apply,Pi.sub_apply,Pi.add_apply,Pi.div_apply]
  field_simp [hn]
  ring

/-- The full derivative identity gives propagation of an initially satisfied
constraint for a regular trace solution, in this reduced local sector. -/
theorem p_trace_propagates_friedmann (g L C alpha : ℝ)
    (a H x y R r q dH dx : ℝ → ℝ) (t₀ : ℝ)
    (hn : ∀ t, a t ≠ 0) (ha : ∀ t, HasDerivAt a (a t*H t) t)
    (hH' : ∀ t, HasDerivAt H (dH t) t) (hx' : ∀ t, HasDerivAt x (dx t) t)
    (hR' : ∀ t, HasDerivAt R (r t) t) (hr : ∀ t, HasDerivAt r (q t) t)
    (hR : ∀ t, R t=6*(x t+y t)) (hH : ∀ t, dH t=y t-H t^2)
    (hx : ∀ t, dx t=2*H t*(y t-x t))
    (ht : ∀ t, pTraceResidual g L alpha (H t) (x t) (y t) (R t) (r t) (q t)=0)
    (hinit : pConstraint g L C alpha (a t₀) (H t₀) (x t₀) (R t₀) (r t₀)=0) :
    ∀ t, pConstraint g L C alpha (a t) (H t) (x t) (R t) (r t)=0 := by
  let F := fun t => pConstraint g L C alpha (a t) (H t) (x t) (R t) (r t)
  let dF := fun t => 2*g*x t*dx t-dx t-4*H t*(C/a t^4)+
    alpha*(6*r t*x t+6*R t*dx t-R t*r t+6*dH t*r t+6*H t*q t)
  have hd : ∀ t, HasDerivAt F (dF t) t := fun t =>
    p_constraint_derivative g L C alpha a H x R r t (dH t) (dx t) (q t)
      (hn t) (ha t) (hH' t) (hx' t) (hR' t) (hr t)
  have hj : ∀ t, dF t+4*H t*F t=0 := by
    intro t
    have hh := p_constraint_trace_jet g L C alpha (a t) (H t) (x t) (y t)
      (R t) (r t) (q t) (dH t) (dx t) (hR t) (hH t) (hx t)
    rw [ht t,mul_zero] at hh
    exact hh
  intro t
  have he := p_weighted_constraint_propagation a F dF H ha hd hj t₀ t
  have h0 : F t₀=0 := hinit
  rw [h0,mul_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero 4 (hn t))

/-- At a nonstationary point, vanishing constraint and its derivative imply
vanishing trace residual. No claim is made for a static interval. -/
theorem p_constraint_implies_trace_nonstationary (g L C alpha a H x y R r q dH dx : ℝ)
    (hH0 : H ≠ 0) (hR : R=6*(x+y)) (hH : dH=y-H^2) (hx : dx=2*H*(y-x))
    (hf : pConstraint g L C alpha a H x R r=0)
    (hd : 2*g*x*dx-dx-4*H*(C/a^4)+
      alpha*(6*r*x+6*R*dx-R*r+6*dH*r+6*H*q)=0) :
    pTraceResidual g L alpha H x y R r q=0 := by
  have hh := p_constraint_trace_jet g L C alpha a H x y R r q dH dx hR hH hx
  rw [hf,hd,mul_zero,add_zero] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left (by
    exact neg_ne_zero.mpr (div_ne_zero hH0 (by norm_num)))

/-- The algebraic static example is a witness to nonemptiness of the
reduced constraint and response hypotheses; not a quantum state witness. -/
theorem p_static_witness :
    ∃ g L C K u : ℝ, 0 < g ∧ 0 < C ∧ 0 < u ∧
      L*u^2-K*u+g*K^2+C=0 ∧
      (1-2*g*(K/u))*(0-K/u) = -2*C/u^2 := by
  refine ⟨1,1/8,1,1,4,?_⟩
  norm_num

/-- Linearized reduced homogeneous acceleration coefficient at a static
solution. The perturbation equations are explicit jet inputs. -/
theorem p_static_linear_acceleration (g C K u x A dx dy : ℝ)
    (hu : 0 < u) (hx : x=K/u)
    (hb : K*u=2*(g*K^2+C))
    (hdx : u*dx = -2*K*A)
    (hdy : (1-2*g*x)*(dy-dx)+2*g*x*dx=8*C*A/u^2) :
    (1-2*g*x)*dy=2*x*A := by
  have hn := ne_of_gt hu
  have hk : u*x=K := by rw [hx]; field_simp [hn]
  have h1 : u^2*(1-2*g*x)*dy=u^2*(2*x*A) := by
    have h2 : (1-2*g*x)*(dy-dx)*u^2+2*g*x*dx*u^2=8*C*A := by
      have hh := congrArg (fun z : ℝ => z*u^2) hdy
      have he : (8*C*A/u^2)*u^2=8*C*A := div_mul_cancel₀ _ (pow_ne_zero 2 hn)
      change ((1-2*g*x)*(dy-dx)+2*g*x*dx)*u^2=(8*C*A/u^2)*u^2 at hh
      rw [he] at hh
      linear_combination hh
    linear_combination h2+(u-4*g*K)*hdx-4*A*hb+(-4*g*u*dx-2*u*A)*hk
  have h3 : u^2*((1-2*g*x)*dy-2*x*A)=0 := by linear_combination h1
  exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left (pow_ne_zero 2 hn))

/-- Positivity of the reduced static acceleration coefficient. This is a
linear diagnostic, not nonlinear stability or a full QFT response result. -/
theorem p_static_positive_linear_coefficient (g L C K u : ℝ)
    (hg : 0 < g) (hC : 0 < C) (hu : 0 < u)
    (hb : K*u=2*(g*K^2+C)) (hl : 2*L*u=K) :
    0 < (2*(K/u))/(1-2*g*(K/u)) := by
  have hK := (m_static_positive_parameters g L C K u hg hC hu hb hl).1
  have hgap := m_static_classical_branch g C K u hC hK hb
  have hden : 0 < 1-2*g*(K/u) := by
    have he : 1-2*g*(K/u)=(u-2*g*K)/u := by field_simp [ne_of_gt hu]
    rw [he]
    exact div_pos (sub_pos.mpr hgap) hu
  exact div_pos (mul_pos (by norm_num) (div_pos hK hu)) hden

/-! Package Q: rational first-integral obstruction in the same real
reduced conformal sector. No ellipticity or polynomial degree assumption. -/

theorem q_negative_discriminant_interval (g L C : ℝ) (hg : 0 < g) (hC : 0 < C) :
    ∃ b : ℝ, 0 < b ∧ ∀ u ∈ Set.Ioo 0 b,
      (1-4*g*L)*u^2-4*g*C < 0 ∧ (1-4*g*L)*u^2-2*g*C < 0 := by
  let d := 1-4*g*L
  let s := 2*g*C/(|d|+1)
  have hb : 0 < |d|+1 := by positivity
  have hs : 0 < s := div_pos (by positivity) hb
  have he : (|d|+1)*s=2*g*C := by
    have h := div_mul_cancel₀ (2*g*C) (ne_of_gt hb)
    simpa only [s, mul_comm] using h
  refine ⟨Real.sqrt s,Real.sqrt_pos.2 hs,?_⟩
  intro u hu
  have hsq : u^2 ≤ s := by
    have h := mul_le_mul hu.2.le hu.2.le hu.1.le (Real.sqrt_nonneg s)
    rw [← Real.sq_sqrt hs.le]
    simpa only [pow_two] using h
  have h1 := mul_le_mul_of_nonneg_right (le_abs_self d) (sq_nonneg u)
  have h2 := mul_le_mul_of_nonneg_left hsq (abs_nonneg d)
  have hp : 0 < g*C := mul_pos hg hC
  change d*u^2-4*g*C < 0 ∧ d*u^2-2*g*C < 0
  constructor
  · nlinarith only [he,h1,h2,hs,hp]
  · nlinarith only [he,h1,h2,hs,hp]

theorem q_rational_squared_discriminant (g L C K u p q : ℝ)
    (h : g*p^2-4*u^2*(u-2*g*K)*p*q+
      16*u^4*(L*u^2-K*u+g*K^2+C)*q^2=0) :
    (g*p-2*u^2*(u-2*g*K)*q)^2=4*u^4*((1-4*g*L)*u^2-4*g*C)*q^2 := by
  linear_combination g*h

theorem q_no_rational_velocity_square (g L C K : ℝ) (P Q : Polynomial ℝ)
    (hg : 0 < g) (hC : 0 < C) (hQ : Q ≠ 0)
    (h : {u : ℝ | g*(P.eval u)^2-4*u^2*(u-2*g*K)*P.eval u*Q.eval u+
      16*u^4*(L*u^2-K*u+g*K^2+C)*(Q.eval u)^2=0}.Infinite) : False := by
  let T := Polynomial.X (R := ℝ)
  let A := Polynomial.C g*P^2-Polynomial.C 4*T^2*(T-Polynomial.C (2*g*K))*P*Q+
    Polynomial.C 16*T^4*(Polynomial.C L*T^2-Polynomial.C K*T+Polynomial.C (g*K^2+C))*Q^2
  have he (u : ℝ) : A.eval u=g*(P.eval u)^2-4*u^2*(u-2*g*K)*P.eval u*Q.eval u+
      16*u^4*(L*u^2-K*u+g*K^2+C)*(Q.eval u)^2 := by simp [A,T,add_assoc]
  have hroot : {u : ℝ | A.IsRoot u}.Infinite := by
    apply h.mono
    intro u hu
    change A.eval u=0
    rw [he]
    exact hu
  have hA := Polynomial.eq_zero_of_infinite_isRoot A hroot
  obtain ⟨b,hb,hd⟩ := q_negative_discriminant_interval g L C hg hC
  have hroots : {u : ℝ | Q.IsRoot u}.Infinite := by
    have hI : (Set.Ioo (0 : ℝ) b).Infinite :=
      Set.infinite_coe_iff.mp (Set.Ioo.infinite hb)
    apply hI.mono
    intro u hu
    change Q.eval u=0
    by_contra hn
    have hh : g*(P.eval u)^2-4*u^2*(u-2*g*K)*P.eval u*Q.eval u+
        16*u^4*(L*u^2-K*u+g*K^2+C)*(Q.eval u)^2=0 := by
      rw [← he,hA,Polynomial.eval_zero]
    have hs := q_rational_squared_discriminant g L C K u (P.eval u) (Q.eval u) hh
    have hu0 : 0 < u := hu.1
    have hp : 0 < 4*u^4 := by positivity
    have hneg := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hp (hd u hu).1) (sq_pos_of_ne_zero hn)
    linarith [sq_nonneg (g*P.eval u-2*u^2*(u-2*g*K)*Q.eval u)]
  exact hQ (Polynomial.eq_zero_of_infinite_isRoot Q hroots)

theorem q_no_rational_first_integral_profile (g L C K : ℝ) (P Q : Polynomial ℝ)
    (u z du : ℝ → ℝ) (hg : 0 < g) (hC : 0 < C) (hQ : Q ≠ 0)
    (hi : (Set.range u).Infinite) (hd : ∀ t, du t=2*u t*z t)
    (hf : ∀ t, conic g L C (u t) (z t^2+K)=0)
    (hc : ∀ t, P.eval (u t)=du t^2*Q.eval (u t)) : False := by
  apply q_no_rational_velocity_square g L C K P Q hg hC hQ
  apply hi.mono
  intro x hx
  obtain ⟨t,rfl⟩ := hx
  change g*(P.eval (u t))^2-4*(u t)^2*(u t-2*g*K)*P.eval (u t)*Q.eval (u t)+
    16*(u t)^4*(L*(u t)^2-K*u t+g*K^2+C)*(Q.eval (u t))^2=0
  rw [hc t]
  linear_combination (Q.eval (u t))^2*f_scale_squared_constraint g L C K (u t) (z t) (du t) (hf t) (hd t)

/-- A regular nonstationary point on the classical branch: the reduced
algebraic phase space is nonempty away from the static configurations. -/
theorem q_nonstationary_witness :
    ∃ g L C K u z : ℝ, 0 < g ∧ 0 < C ∧ 0 < u ∧ z ≠ 0 ∧
      conic g L C u (z^2+K)=0 ∧ 2*g*(z^2+K)<u := by
  refine ⟨1,0,2,0,3,1,?_⟩
  norm_num [conic]

/-- Conformal geometric test-tensor potential V=z'+z^2+K.
This is not the full linearized semiclassical tensor operator. -/
theorem q_tensor_centered_identity (g L C K u z du dz V : ℝ)
    (hf : conic g L C u (z^2+K)=0) (hn : z ≠ 0)
    (hd : du=2*u*z) (hz : dz=V-z^2-K)
    (ht : (2*L*u-z^2-K)*du+(2*g*(z^2+K)-u)*(2*z*dz)=0) :
    (2*g*(z^2+K)-u)*(g*V-u)=(1-4*g*L)*u^2-2*g*C := by
  rw [hd,hz] at ht
  have h : (2*z)*((2*g*(z^2+K)-u)*V-2*g*(z^2+K)^2+2*L*u^2)=0 := by
    linear_combination ht
  have hv := (mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) hn)
  unfold conic at hf
  linear_combination g*hv+2*g*hf

/-- The squared test-potential relation after clearing a rational denominator. -/
theorem q_tensor_rational_relation (g L C K u z V p q : ℝ)
    (hf : conic g L C u (z^2+K)=0)
    (hv : (2*g*(z^2+K)-u)*(g*V-u)=(1-4*g*L)*u^2-2*g*C)
    (hp : p=V*q) :
    ((1-4*g*L)*u^2-4*g*C)*(g*p-u*q)^2=
      ((1-4*g*L)*u^2-2*g*C)^2*q^2 := by
  rw [hp]
  have hd := d_conic_discriminant g L C u (z^2+K) hf
  rw [← hd]
  calc
    (2*g*(z^2+K)-u)^2*(g*(V*q)-u*q)^2 =
        ((2*g*(z^2+K)-u)*(g*V-u))^2*q^2 := by ring
    _ = _ := by rw [hv]

/-- Real rational test potentials of the scale-squared variable are excluded.
This excludes the original affine GLT tensor ansatz on a nonstationary
reduced branch, not all possible finite-gap potentials. -/
theorem q_no_rational_tensor_relation (g L C : ℝ) (P Q : Polynomial ℝ)
    (hg : 0 < g) (hC : 0 < C) (hQ : Q ≠ 0)
    (h : {u : ℝ | ((1-4*g*L)*u^2-4*g*C)*(g*P.eval u-u*Q.eval u)^2=
      ((1-4*g*L)*u^2-2*g*C)^2*(Q.eval u)^2}.Infinite) : False := by
  let T := Polynomial.X (R := ℝ)
  let D := Polynomial.C (1-4*g*L)*T^2-Polynomial.C (4*g*C)
  let N := Polynomial.C (1-4*g*L)*T^2-Polynomial.C (2*g*C)
  let A := D*(Polynomial.C g*P-T*Q)^2-N^2*Q^2
  have he (u : ℝ) : A.eval u=
      ((1-4*g*L)*u^2-4*g*C)*(g*P.eval u-u*Q.eval u)^2-
      ((1-4*g*L)*u^2-2*g*C)^2*(Q.eval u)^2 := by simp [A,D,N,T]
  have hroot : {u : ℝ | A.IsRoot u}.Infinite := by
    apply h.mono
    intro u hu
    change A.eval u=0
    rw [he]
    exact sub_eq_zero.mpr hu
  have hA := Polynomial.eq_zero_of_infinite_isRoot A hroot
  obtain ⟨b,hb,hd⟩ := q_negative_discriminant_interval g L C hg hC
  have hroots : {u : ℝ | Q.IsRoot u}.Infinite := by
    have hI : (Set.Ioo (0 : ℝ) b).Infinite :=
      Set.infinite_coe_iff.mp (Set.Ioo.infinite hb)
    apply hI.mono
    intro u hu
    change Q.eval u=0
    by_contra hn
    have hh := he u
    rw [hA,Polynomial.eval_zero] at hh
    have hnon := mul_nonpos_of_nonpos_of_nonneg (hd u hu).1.le
      (sq_nonneg (g*P.eval u-u*Q.eval u))
    have hpos := mul_pos (sq_pos_of_ne_zero (ne_of_lt (hd u hu).2))
      (sq_pos_of_ne_zero hn)
    linarith
  exact hQ (Polynomial.eq_zero_of_infinite_isRoot Q hroots)

/-- Abstract nonstationary-patch theorem. The jet assumptions are those
obtained by differentiating the conformal constraint on a regular patch. -/
theorem q_no_rational_tensor_profile (g L C K : ℝ) (P Q : Polynomial ℝ)
    {ι : Type*} (u z du dz V : ι → ℝ)
    (hg : 0 < g) (hC : 0 < C) (hQ : Q ≠ 0) (hi : (Set.range u).Infinite)
    (hn : ∀ t, z t ≠ 0) (hf : ∀ t, conic g L C (u t) (z t^2+K)=0)
    (hd : ∀ t, du t=2*u t*z t) (hz : ∀ t, dz t=V t-z t^2-K)
    (ht : ∀ t, (2*L*u t-z t^2-K)*du t+
      (2*g*(z t^2+K)-u t)*(2*z t*dz t)=0)
    (hP : ∀ t, P.eval (u t)=V t*Q.eval (u t)) : False := by
  apply q_no_rational_tensor_relation g L C P Q hg hC hQ
  apply hi.mono
  intro x hx
  obtain ⟨t,rfl⟩ := hx
  exact q_tensor_rational_relation g L C K (u t) (z t) (V t) (P.eval (u t))
    (Q.eval (u t)) (hf t)
    (q_tensor_centered_identity g L C K (u t) (z t) (du t) (dz t) (V t)
      (hf t) (hn t) (hd t) (hz t) (ht t)) (hP t)

/-- Differentiate the conic on a genuine open time domain. -/
theorem q_conic_derivative_on_open (g L C K : ℝ) (u z : ℝ → ℝ)
    (U : Set ℝ) (hU : IsOpen U) (t du dz : ℝ) (ht : t ∈ U)
    (hu : HasDerivAt u du t) (hz : HasDerivAt z dz t)
    (hf : ∀ s ∈ U, conic g L C (u s) (z s^2+K)=0) :
    (2*L*u t-z t^2-K)*du+(2*g*(z t^2+K)-u t)*(2*z t*dz)=0 := by
  let v := fun s => z s^2+K
  have hv : HasDerivAt v (2*z t*dz) t := by
    have hh := (hz.pow 2).add_const K
    simpa [v,Pi.pow_apply] using hh
  have hh := ((((hasDerivAt_const t g).mul (hv.pow 2)).sub (hu.mul hv)).add
    ((hasDerivAt_const t L).mul (hu.pow 2))).add (hasDerivAt_const t C)
  have he : ((fun _ : ℝ => g)*v^2-u*v+(fun _ : ℝ => L)*u^2+(fun _ : ℝ => C)) =
      (fun s => conic g L C (u s) (z s^2+K)) := by
    funext s
    simp only [conic,v,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.pow_apply]
  rw [he] at hh
  have he' : (fun _ : ℝ => (0:ℝ)) =ᶠ[𝓝 t] (fun s => conic g L C (u s) (z s^2+K)) := by
    filter_upwards [hU.mem_nhds ht] with s hs
    exact (hf s hs).symm
  have hzero := (hh.congr_of_eventuallyEq he').unique (hasDerivAt_const t (0:ℝ))
  norm_num [v,Pi.mul_apply,Pi.pow_apply,Pi.add_apply,Pi.sub_apply] at hzero
  linear_combination hzero

/-- Direct link to the classical GLT affine tensor potential: use the
geometric potential a''/a+K on a genuine regular nonstationary patch. -/
theorem q_geometric_tensor_rational_obstruction (g L C K : ℝ) (P Q : Polynomial ℝ)
    (a v w : ℝ → ℝ) (U : Set ℝ) (hU : IsOpen U)
    (hg : 0 < g) (hC : 0 < C) (hQ : Q ≠ 0)
    (hi : (Set.range (fun t : U => a t^2)).Infinite)
    (hpos : ∀ t ∈ U, 0 < a t) (hn : ∀ t ∈ U, v t ≠ 0)
    (ha : ∀ t ∈ U, HasDerivAt a (v t) t)
    (hv : ∀ t ∈ U, HasDerivAt v (w t) t)
    (hf : ∀ t ∈ U, conic g L C (a t^2) ((v t/a t)^2+K)=0)
    (hP : ∀ t ∈ U, P.eval (a t^2)=(w t/a t+K)*Q.eval (a t^2)) : False := by
  let u := fun t => a t^2
  let z := fun t => v t/a t
  let V := fun t => w t/a t+K
  have hdu (t : ℝ) (ht : t ∈ U) : HasDerivAt u (2*u t*z t) t := by
    have hh : HasDerivAt u (2*a t*v t) t := by
      have hp := (ha t ht).pow 2
      have he : a^2 = u := by
        funext s
        rfl
      rw [he] at hp
      apply hp.congr_deriv
      norm_num
    apply hh.congr_deriv
    dsimp [u,z]
    field_simp [ne_of_gt (hpos t ht)]
  have hdz (t : ℝ) (ht : t ∈ U) : HasDerivAt z (V t-z t^2-K) t := by
    have hh : HasDerivAt z ((w t*a t-v t*v t)/(a t)^2) t :=
      (hv t ht).div (ha t ht) (ne_of_gt (hpos t ht))
    apply hh.congr_deriv
    dsimp [V,z]
    field_simp [ne_of_gt (hpos t ht)]; ring
  apply q_no_rational_tensor_profile g L C K P Q
    (fun t : U => u t) (fun t : U => z t)
    (fun t : U => 2*u t*z t) (fun t : U => V t-z t^2-K) (fun t : U => V t)
    hg hC hQ hi
  · intro t
    exact div_ne_zero (hn t t.property) (ne_of_gt (hpos t t.property))
  · exact fun t => hf t t.property
  · intro t
    rfl
  · intro t
    rfl
  · intro t
    exact q_conic_derivative_on_open g L C K u z U hU t (2*u t*z t)
      (V t-z t^2-K) t.property (hdu t t.property) (hdz t t.property) hf
  · exact fun t => hP t t.property

/-! Package R: complex collision geometry and local order certificates.
Analytic local coordinates, continuation and Laurent valuation rules remain
external. The integer certificates below are not a formalization of them. -/

theorem r_complex_centered (g L C K u z : ℂ)
    (hf : g*(z^2+K)^2-u*(z^2+K)+L*u^2+C=0) :
    (2*g*(z^2+K)-u)^2=(1-4*g*L)*u^2-4*g*C := by
  linear_combination 4*g*hf

theorem r_collision_nonzero_discriminant (g L C u : ℂ)
    (hg : g ≠ 0) (hC : C ≠ 0)
    (h : (1-4*g*L)*u^2=4*g*C) :
    u ≠ 0 ∧ 1-4*g*L ≠ 0 := by
  have hn : 4*g*C ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hg) hC
  constructor
  · intro hu
    apply hn
    rw [hu] at h
    simpa using h.symm
  · intro hd
    apply hn
    rw [hd] at h
    simpa using h.symm

theorem r_collision_numerator (g L C u : ℂ)
    (hg : g ≠ 0) (hC : C ≠ 0)
    (h : (1-4*g*L)*u^2=4*g*C) :
    (1-4*g*L)*u^2-2*g*C=2*g*C ∧ 2*g*C ≠ 0 := by
  constructor
  · linear_combination h
  · exact mul_ne_zero (mul_ne_zero (by norm_num) hg) hC

theorem r_collision_local_factor (g L C u u0 W : ℂ)
    (h : W^2=(1-4*g*L)*u^2-4*g*C)
    (h0 : (1-4*g*L)*u0^2=4*g*C) :
    W^2=(1-4*g*L)*(u-u0)*(u+u0) := by
  linear_combination h+h0

theorem r_collision_factor_unit (g L C u0 : ℂ)
    (hg : g ≠ 0) (hC : C ≠ 0)
    (h : (1-4*g*L)*u0^2=4*g*C) :
    (1-4*g*L)*(u0+u0) ≠ 0 := by
  obtain ⟨hu,hd⟩ := r_collision_nonzero_discriminant g L C u0 hg hC h
  apply mul_ne_zero hd
  intro he
  apply hu
  linear_combination he/2

theorem r_complex_tensor_centered (g L C K u z du dz V : ℂ)
    (hf : g*(z^2+K)^2-u*(z^2+K)+L*u^2+C=0) (hn : z ≠ 0)
    (hd : du=2*u*z) (hz : dz=V-z^2-K)
    (ht : (2*L*u-z^2-K)*du+(2*g*(z^2+K)-u)*(2*z*dz)=0) :
    (2*g*(z^2+K)-u)*(g*V-u)=(1-4*g*L)*u^2-2*g*C := by
  rw [hd,hz] at ht
  have h : (2*z)*((2*g*(z^2+K)-u)*V-2*g*(z^2+K)^2+2*L*u^2)=0 := by
    linear_combination ht
  have hv := (mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) hn)
  linear_combination g*hv+2*g*hf

/-- The potential has a nonremovable pole in the curve coordinate W. -/
theorem r_tensor_cannot_be_finite_at_collision (g L C u V : ℂ)
    (hg : g ≠ 0) (hC : C ≠ 0)
    (h : (1-4*g*L)*u^2=4*g*C)
    (hv : (0:ℂ)*(g*V-u)=(1-4*g*L)*u^2-2*g*C) : False := by
  obtain ⟨he,hn⟩ := r_collision_numerator g L C u hg hC h
  rw [he,zero_mul] at hv
  exact hn hv.symm

/-- At a stationary collision, W and z^2 differ by u-u0. -/
theorem r_stationary_collision_factor (g K u u0 z W : ℂ)
    (h0 : u0=2*g*K) (hW : W=2*g*(z^2+K)-u) :
    W+(u-u0)=2*g*z^2 := by
  linear_combination hW-h0

/-- Orders are in a local coordinate on the normalized curve. The analytic
valuation laws (and the existence of that coordinate) are external inputs.
The time order follows from du/deta=2uz and u0 != 0. -/
theorem r_ordinary_collision_orders (m n k p : ℤ)
    (hm : m=1) (hn : n=2*m) (hk : k=n) (hp : p=m) :
    k=2 ∧ p=1 ∧ ¬ ∃ j : ℤ, k*j=p := by
  have hkk : k=2 := by omega
  have hpp : p=1 := by omega
  refine ⟨hkk,hpp,?_⟩
  rintro ⟨j,hj⟩
  rw [hkk,hpp] at hj
  omega

/-- z is a local coordinate at the stationary collision; W has order two.
The minimum-order law gives ord(W + (u-u0)) = ord(W) since ord(u-u0)=2 ord(W). -/
theorem r_stationary_collision_orders (m n k p : ℤ)
    (hn : n=2*m) (hz : m=2)
    (hk : k=n-1) (hp : p=m) :
    k=3 ∧ p=2 ∧ ¬ ∃ j : ℤ, k*j=p := by
  have hkk : k=3 := by omega
  have hpp : p=2 := by omega
  refine ⟨hkk,hpp,?_⟩
  rintro ⟨j,hj⟩
  rw [hkk,hpp] at hj
  omega

/-- Uniform pole-order test for a meromorphic time germ pulled back by a
ramified time map. No such germ can have either collision pole order. -/
theorem r_collision_order_excludes_laurent (k p : ℤ)
    (h : (k=2 ∧ p=1) ∨ (k=3 ∧ p=2)) :
    ¬ ∃ j : ℤ, k*j=p := by
  rintro ⟨j,hj⟩
  rcases h with ⟨hk,hp⟩ | ⟨hk,hp⟩
  · rw [hk,hp] at hj
    omega
  · rw [hk,hp] at hj
    omega

/-! Package S: robustness, exceptional sectors, and stationary KdV
leading-order certificate. No global analytic-continuation theorem is claimed. -/

theorem s_collision_opposite_nonstationary (g K u : ℂ) (hu : u ≠ 0) :
    u ≠ 2*g*K ∨ -u ≠ 2*g*K := by
  by_cases h : u=2*g*K
  · right
    intro hneg
    apply hu
    linear_combination (h-hneg)/2
  · exact Or.inl h

theorem s_stationary_collision_parameter (g L C K u : ℂ)
    (hg : g ≠ 0) (hu : u=2*g*K)
    (h : (1-4*g*L)*u^2=4*g*C) :
    (1-4*g*L)*g*K^2=C := by
  rw [hu] at h
  have hh : (4*g)*((1-4*g*L)*g*K^2-C)=0 := by linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (mul_ne_zero (by norm_num) hg))

theorem s_no_real_discriminant_zero_parameter (g L C K u z : ℝ)
    (hg : 0 < g) (hC : 0 < C) (hd : 1-4*g*L ≤ 0)
    (hf : conic g L C u (z^2+K)=0) : False := by
  have h := d_conic_discriminant g L C u (z^2+K) hf
  have hp : 0 < g*C := mul_pos hg hC
  have hn := mul_nonpos_of_nonpos_of_nonneg hd (sq_nonneg u)
  linarith [sq_nonneg (2*g*(z^2+K)-u)]

/-- Zero anomaly: the conic reduces to the original affine first integral. -/
theorem s_zero_anomaly_classical (L C K u z : ℝ)
    (hu : u ≠ 0) (hf : conic 0 L C u (z^2+K)=0) :
    z^2+K=L*u+C/u := by
  unfold conic at hf
  have he : (z^2+K)*u=L*u^2+C := by linear_combination -hf
  calc
    z^2+K = ((z^2+K)*u)/u := by field_simp [hu]
    _ = (L*u^2+C)/u := by rw [he]
    _ = L*u+C/u := by field_simp [hu]

/-- Zero radiation is a genuine exceptional sector; constant X solves the
constraint for all positive scale factors when it is a vacuum root. -/
theorem s_zero_radiation_constant_X (g L x a : ℝ)
    (h : g*x^2-x+L=0) : g*x^2-x+L+0/a^4=0 := by
  simpa using h

theorem s_zero_radiation_conic_factor (g L u v x : ℝ)
    (h : g*x^2-x+L=0) : conic g L 0 u v=(v-x*u)*(g*v+(g*x-1)*u) := by
  unfold conic
  linear_combination u^2*h

/-- In the zero-radiation constant-X sector the geometric potential is affine. -/
theorem s_zero_radiation_affine_potential (u x y V : ℝ)
    (hy : y=x) (hV : V=u*(x+y)) : V=2*x*u := by
  rw [hy] at hV
  linear_combination hV

/-- A lower-order differential monomial with f factors of V and total
number d of time derivatives has curve pole order at most f*p+d*k.
At fixed KdV weight, the leading linear derivative dominates all nonlinear
terms when 0 < p < 2*k. -/
theorem s_kdv_nonlinear_order_gap (k p f d N : ℤ)
    (hk : 0 < k) (hgap : p < 2*k)
    (hf : 2 ≤ f) (hw : 2*f+d ≤ 2+N) :
    f*p+d*k < p+N*k := by
  have h1 := mul_pos (show 0 < f-1 by omega) (show 0 < 2*k-p by omega)
  have h2 := mul_nonneg (show 0 ≤ 2+N-2*f-d by omega) hk.le
  nlinarith only [h1,h2]

/-- Lower linear derivatives are also strictly subordinate. -/
theorem s_kdv_lower_linear_order_gap (k p d N : ℤ)
    (hk : 0 < k) (hd : d < N) : p+d*k < p+N*k := by
  have h := mul_pos (sub_pos.mpr hd) hk
  nlinarith only [h]

/-- Leading differentiation coefficient cannot vanish at a positive pole.
Used when differentiating in time through a ramification of order k. -/
theorem s_collision_derivative_leading_nonzero (p k n : ℤ)
    (hp : 0 < p) (hk : 0 < k) (hn : 0 ≤ n) : p+n*k ≠ 0 := by
  have h := mul_nonneg hn hk.le
  omega

/-- Explicit ordinary collision with positive couplings and a real velocity.
It is a boundary point, not a regular physical solution at that point. -/
theorem s_ordinary_collision_witness :
    ∃ g L C K u z : ℝ, 0 < g ∧ 0 < C ∧ 0 < u ∧ z ≠ 0 ∧
      conic g L C u (z^2+K)=0 ∧ 2*g*(z^2+K)-u=0 := by
  refine ⟨1,0,1,0,2,1,?_⟩
  norm_num [conic]

/-- Exceptional stationary collision with positive couplings. -/
theorem s_stationary_collision_witness :
    ∃ g L C K u : ℝ, 0 < g ∧ 0 < C ∧ 0 < u ∧
      conic g L C u K=0 ∧ 2*g*K-u=0 := by
  refine ⟨1,0,1,1,2,?_⟩
  norm_num [conic]


/-- Differentiated discriminant and time differential, in any curve parameter. -/
theorem r_time_differential_jet (d u z W du dW dt : ℂ)
    (h : 2*W*dW=2*d*u*du) (ht : du=2*u*z*dt) :
    W*dW=2*d*u^2*z*dt := by
  rw [ht] at h
  linear_combination h/2

/-- In the stationary chart z, differentiated W=2g(z²+K)-u
and the discriminant eliminate du. -/
theorem r_stationary_time_differential_jet (g d u z W du dW dt : ℂ)
    (h : 2*W*dW=2*d*u*du) (hw : dW=4*g*z-du)
    (ht : du=2*u*z*dt) (hz : z ≠ 0) :
    (W+d*u)*u*dt=2*g*W := by
  rw [hw,ht] at h
  have he : (4*z)*((W+d*u)*u*dt-2*g*W)=0 := by
    linear_combination -h
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) hz))

/-- A point in the smooth-quartic parameter sector, on a real regular
classical branch. The witness is for the reduced equations, not a QFT state. -/
theorem s_generic_regular_witness :
    ∃ g L C K u z : ℝ, 0 < g ∧ 0 < C ∧ 0 < u ∧ z ≠ 0 ∧
      L ≠ 0 ∧ 1-4*g*L ≠ 0 ∧ g*K^2+C ≠ 0 ∧
      4*L*(g*K^2+C)-K^2 ≠ 0 ∧
      conic g L C u (z^2+K)=0 ∧ 2*g*(z^2+K)<u := by
  refine ⟨1,1/8,1,0,4,1,?_⟩
  norm_num [conic]

/-! Package T: analytic and meromorphic orders of actual complex germs.
The charts are local hypotheses; global construction/continuation on the
normalization and the identification with a physical test operator remain
separate obligations. No arbitrary integer valuation is assumed here. -/

theorem t_analytic_factor_order (f h : ℂ → ℂ) (n : ℕ)
    (hf : AnalyticAt ℂ f 0) (hh : AnalyticAt ℂ h 0) (hn : h 0 ≠ 0)
    (he : ∀ᶠ s in 𝓝 (0:ℂ), f s=s^n*h s) :
    analyticOrderAt f 0 = (n:ENat) := by
  apply (hf.analyticOrderAt_eq_natCast).2
  exact ⟨h,hh,hn,by simpa [smul_eq_mul] using he⟩

theorem t_analytic_to_meromorphic_order (f : ℂ → ℂ) (n : ℕ)
    (hf : AnalyticAt ℂ f 0) (ho : analyticOrderAt f 0 = (n:ENat)) :
    meromorphicOrderAt f 0 = ((n:ℤ):WithTop ℤ) := by
  rw [hf.meromorphicOrderAt_eq,ho,ENat.map_coe]

theorem t_analytic_unit_order (f : ℂ → ℂ)
    (hf : AnalyticAt ℂ f 0) (hn : f 0 ≠ 0) :
    meromorphicOrderAt f 0 = 0 := by
  apply (meromorphicOrderAt_eq_int_iff (n := 0) hf.meromorphicAt).2
  exact ⟨f,hf,hn,by simp⟩

/-- Actual analytic time coordinate: a zero of order n in its derivative
produces a zero of order n+1 in the centered time map. -/
theorem t_time_order_from_derivative (tau : ℂ → ℂ) (n : ℕ)
    (ht : AnalyticAt ℂ tau 0)
    (hd : analyticOrderAt (deriv tau) 0 = (n:ENat)) :
    analyticOrderAt (fun s => tau s-tau 0) 0 = ((n+1:ℕ):ENat) := by
  calc
    _ = analyticOrderAt (deriv tau) 0 + 1 := ht.analyticOrderAt_deriv_add_one.symm
    _ = _ := by simp [hd]

/-- A weighted time derivative, with an analytic nonvanishing denominator,
determines the time ramification directly from the collision coordinate. -/
theorem t_time_order_from_weighted_derivative (W D tau : ℂ → ℂ) (c : ℂ) (n : ℕ)
    (hW : AnalyticAt ℂ W 0) (hD : AnalyticAt ℂ D 0) (ht : AnalyticAt ℂ tau 0)
    (hD0 : D 0 ≠ 0) (hc : c ≠ 0)
    (ho : analyticOrderAt W 0 = (n:ENat))
    (he : ∀ᶠ s in 𝓝 (0:ℂ), D s*deriv tau s=c*W s) :
    analyticOrderAt (fun s => tau s-tau 0) 0 = ((n+1:ℕ):ENat) := by
  obtain ⟨q,hq,hq0,hfac⟩ := (hW.analyticOrderAt_eq_natCast).1 ho
  let A : ℂ → ℂ := fun s => c*q s/D s
  have hA : AnalyticAt ℂ A 0 := (analyticAt_const.mul hq).div hD hD0
  have hA0 : A 0 ≠ 0 := div_ne_zero (mul_ne_zero hc hq0) hD0
  apply t_time_order_from_derivative tau n ht
  apply t_analytic_factor_order (deriv tau) A n ht.deriv hA hA0
  filter_upwards [he,hfac,hD.continuousAt.eventually_ne hD0] with s hs hf hn
  have hf' : W s=s^n*q s := by simpa [smul_eq_mul] using hf
  rw [hf'] at hs
  change deriv tau s=s^n*(c*q s/D s)
  rw [← mul_div_assoc]
  apply (eq_div_iff hn).2
  linear_combination hs

/-- The ordinary chart W=s has analytic order one. -/
theorem t_ordinary_coordinate_order :
    analyticOrderAt (fun s : ℂ => s) 0 = (1:ENat) := by
  apply t_analytic_factor_order (fun s : ℂ => s) (fun _ : ℂ => 1) 1
    analyticAt_id analyticAt_const one_ne_zero
  filter_upwards with s
  simp

/-- At a stationary collision z=s the conic identities give a genuine
analytic factor of order two, not just an assigned integer order. -/
theorem t_stationary_coordinate_order (g d u0 : ℂ) (u W : ℂ → ℂ)
    (hg : g ≠ 0) (hd : d ≠ 0) (hu0 : u0 ≠ 0)
    (hu : AnalyticAt ℂ u 0) (hW : AnalyticAt ℂ W 0)
    (huv : u 0=u0) (hW0 : W 0=0)
    (he : ∀ᶠ s in 𝓝 (0:ℂ), W s^2=d*(u s-u0)*(u s+u0))
    (hs : ∀ᶠ s in 𝓝 (0:ℂ), W s+(u s-u0)=2*g*s^2) :
    analyticOrderAt W 0 = (2:ENat) := by
  let D : ℂ → ℂ := fun s => W s+d*(u s+u0)
  let N : ℂ → ℂ := fun s => 2*g*d*(u s+u0)
  have hD : AnalyticAt ℂ D 0 := hW.add (analyticAt_const.mul (hu.add analyticAt_const))
  have hN : AnalyticAt ℂ N 0 := analyticAt_const.mul (hu.add analyticAt_const)
  have hsum : u0+u0 ≠ 0 := by
    intro h
    apply hu0
    linear_combination h/2
  have hD0 : D 0 ≠ 0 := by
    change W 0+d*(u 0+u0) ≠ 0
    rw [hW0,huv,zero_add]
    exact mul_ne_zero hd hsum
  have hN0 : N 0 ≠ 0 := by
    change 2*g*d*(u 0+u0) ≠ 0
    rw [huv]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hg) hd) hsum
  let A : ℂ → ℂ := fun s => N s/D s
  have hA : AnalyticAt ℂ A 0 := hN.div hD hD0
  have hA0 : A 0 ≠ 0 := div_ne_zero hN0 hD0
  apply t_analytic_factor_order W A 2 hW hA hA0
  filter_upwards [he,hs,hD.continuousAt.eventually_ne hD0] with s hf hj hn
  change W s=s^2*(N s/D s)
  rw [← mul_div_assoc]
  apply (eq_div_iff hn).2
  dsimp [D,N]
  linear_combination hf+d*(u s+u0)*hj

noncomputable def tCurvePotential (g d C : ℂ) (u W : ℂ → ℂ) : ℂ → ℂ :=
  fun s => (u s*W s+d*u s^2-2*g*C)/(g*W s)

/-- The curve potential is genuinely meromorphic in the curve chart and
has order minus the order of W; the numerator is an analytic unit. -/
theorem t_curve_potential_order (g d C : ℂ) (u W : ℂ → ℂ) (n : ℕ)
    (hg : g ≠ 0) (hC : C ≠ 0)
    (hu : AnalyticAt ℂ u 0) (hW : AnalyticAt ℂ W 0)
    (hW0 : W 0=0) (hc : d*u 0^2=4*g*C)
    (ho : analyticOrderAt W 0 = (n:ENat)) :
    MeromorphicAt (tCurvePotential g d C u W) 0 ∧
      meromorphicOrderAt (tCurvePotential g d C u W) 0 = ((-(n:ℤ)):WithTop ℤ) := by
  let A : ℂ → ℂ := fun s => u s*W s+d*u s^2-2*g*C
  let D : ℂ → ℂ := fun s => g*W s
  have hA : AnalyticAt ℂ A 0 :=
    ((hu.mul hW).add (analyticAt_const.mul (hu.pow 2))).sub analyticAt_const
  have hG : AnalyticAt ℂ (fun _ : ℂ => g) 0 := analyticAt_const
  have hD : AnalyticAt ℂ D 0 := hG.mul hW
  have hAeq : A 0=2*g*C := by
    change u 0*W 0+d*u 0^2-2*g*C=2*g*C
    rw [hW0]
    linear_combination hc
  have hA0 : A 0 ≠ 0 := by
    rw [hAeq]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hg) hC
  have hAo := t_analytic_unit_order A hA hA0
  have hGo := t_analytic_unit_order (fun _ : ℂ => g) hG hg
  have hWo := t_analytic_to_meromorphic_order W n hW ho
  have hDo : meromorphicOrderAt D 0 = ((n:ℤ):WithTop ℤ) := by
    change meromorphicOrderAt (fun s => g*W s) 0 = _
    rw [fun_meromorphicOrderAt_mul hG.meromorphicAt hW.meromorphicAt,hGo,hWo,zero_add]
  constructor
  · exact hA.meromorphicAt.fun_div hD.meromorphicAt
  · change meromorphicOrderAt (fun s => A s/D s) 0 = _
    have he : (0:WithTop ℤ)-((n:ℤ):WithTop ℤ)=((-(n:ℤ)):WithTop ℤ) := by
      change ((0-(n:ℤ):ℤ):WithTop ℤ)=((-(n:ℤ)):WithTop ℤ)
      simp
    rw [fun_meromorphicOrderAt_div hA.meromorphicAt hD.meromorphicAt,hAo,hDo,he]

/-- The actual order-composition theorem for meromorphic functions gives
an obstruction to descent through a ramified analytic time map. -/
theorem t_ramified_meromorphic_obstruction (V tau : ℂ → ℂ) (k : ℕ) (p : ℤ)
    (hk : k ≠ 0) (hdiv : ¬ ∃ j : ℤ, j*(k:ℤ) = -p)
    (ht : AnalyticAt ℂ tau 0)
    (hto : analyticOrderAt (fun s => tau s-tau 0) 0 = (k:ENat))
    (hVo : meromorphicOrderAt V 0 = ((-p):WithTop ℤ)) :
    ¬ ∃ F : ℂ → ℂ, MeromorphicAt F (tau 0) ∧ (F ∘ tau) =ᶠ[𝓝[≠] (0:ℂ)] V := by
  rintro ⟨F,hF,he⟩
  have hnc : ¬ Filter.EventuallyConst tau (𝓝 (0:ℂ)) := by
    intro hc
    have hh := eventuallyConst_iff_analyticOrderAt_sub_eq_top.mp hc
    rw [hto] at hh
    exact ENat.coe_ne_top k hh
  have hh := hF.meromorphicOrderAt_comp ht hnc
  rw [meromorphicOrderAt_congr he,hVo,hto] at hh
  have hmap : ENat.map (Nat.cast : ℕ → ℤ) (k:ENat)=((k:ℤ):WithTop ℤ) := rfl
  rw [hmap] at hh
  have hk' : (k:ℤ) ≠ 0 := by exact_mod_cast hk
  have hk'' : ((k:ℤ):WithTop ℤ) ≠ 0 := by
    intro h
    exact hk' (WithTop.coe_injective h)
  have hfinite : meromorphicOrderAt F (tau 0) ≠ ⊤ := by
    intro htop
    rw [htop,WithTop.top_mul hk''] at hh
    exact WithTop.coe_ne_top hh
  obtain ⟨j,hj⟩ := WithTop.ne_top_iff_exists.mp hfinite
  rw [← hj,← WithTop.coe_mul] at hh
  exact hdiv ⟨j,(WithTop.coe_injective hh).symm⟩

/-- Ordinary collision: explicit analytic chart W=s and the weighted time
identity imply failure of meromorphic descent. -/
theorem t_ordinary_collision_no_meromorphic (g d C : ℂ) (u z tau : ℂ → ℂ)
    (hg : g ≠ 0) (hC : C ≠ 0) (hd : d ≠ 0) (hu0 : u 0 ≠ 0) (hz0 : z 0 ≠ 0)
    (hu : AnalyticAt ℂ u 0) (hz : AnalyticAt ℂ z 0) (ht : AnalyticAt ℂ tau 0)
    (hc : d*u 0^2=4*g*C)
    (he : ∀ᶠ s in 𝓝 (0:ℂ), 2*d*u s^2*z s*deriv tau s=s) :
    ¬ ∃ F : ℂ → ℂ, MeromorphicAt F (tau 0) ∧
      (F ∘ tau) =ᶠ[𝓝[≠] (0:ℂ)] tCurvePotential g d C u (fun s => s) := by
  let D : ℂ → ℂ := fun s => 2*d*u s^2*z s
  have hD : AnalyticAt ℂ D 0 := (analyticAt_const.mul (hu.pow 2)).mul hz
  have hD0 : D 0 ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hd)
    (pow_ne_zero 2 hu0)) hz0
  have hW : AnalyticAt ℂ (fun s : ℂ => s) 0 := analyticAt_id
  have hto := t_time_order_from_weighted_derivative (fun s : ℂ => s) D tau 1 1
    hW hD ht hD0 one_ne_zero t_ordinary_coordinate_order (by simpa [D] using he)
  have hp := (t_curve_potential_order g d C u (fun s => s) 1 hg hC hu hW rfl hc
    t_ordinary_coordinate_order).2
  apply t_ramified_meromorphic_obstruction _ tau 2 1 (by norm_num) ?_ ht hto hp
  rintro ⟨j,hj⟩
  omega

/-- Stationary collision: z=s, W has order two and the time map order three.
The exceptional stationary point is not an escape from the analytic no-go. -/
theorem t_stationary_collision_no_meromorphic (g d C u0 : ℂ) (u W tau : ℂ → ℂ)
    (hg : g ≠ 0) (hC : C ≠ 0) (hd : d ≠ 0) (hu0 : u0 ≠ 0)
    (hu : AnalyticAt ℂ u 0) (hW : AnalyticAt ℂ W 0) (ht : AnalyticAt ℂ tau 0)
    (huv : u 0=u0) (hW0 : W 0=0) (hc : d*u 0^2=4*g*C)
    (he : ∀ᶠ s in 𝓝 (0:ℂ), W s^2=d*(u s-u0)*(u s+u0))
    (hs : ∀ᶠ s in 𝓝 (0:ℂ), W s+(u s-u0)=2*g*s^2)
    (hj : ∀ᶠ s in 𝓝 (0:ℂ), (W s+d*u s)*u s*deriv tau s=2*g*W s) :
    ¬ ∃ F : ℂ → ℂ, MeromorphicAt F (tau 0) ∧
      (F ∘ tau) =ᶠ[𝓝[≠] (0:ℂ)] tCurvePotential g d C u W := by
  have hWo := t_stationary_coordinate_order g d u0 u W hg hd hu0 hu hW huv hW0 he hs
  let D : ℂ → ℂ := fun s => (W s+d*u s)*u s
  have hD : AnalyticAt ℂ D 0 := (hW.add (analyticAt_const.mul hu)).mul hu
  have hD0 : D 0 ≠ 0 := by
    change (W 0+d*u 0)*u 0 ≠ 0
    rw [hW0,huv,zero_add]
    exact mul_ne_zero (mul_ne_zero hd hu0) hu0
  have hto := t_time_order_from_weighted_derivative W D tau (2*g) 2 hW hD ht hD0
    (mul_ne_zero (by norm_num) hg) hWo hj
  have hp := (t_curve_potential_order g d C u W 2 hg hC hu hW hW0 hc hWo).2
  apply t_ramified_meromorphic_obstruction _ tau 3 2 (by norm_num) ?_ ht hto hp
  rintro ⟨j,hj⟩
  omega

/-! Package U: existence of ordinary complex collisions, exact orders of
iterated time derivatives, and noncancellation of differential monomials.
Global irreducibility, analytic continuation on a normalization and the
finite-gap/KdV correspondence are not being formalized by these lemmas. -/

theorem u_ordinary_complex_collision_exists (g L C K : ℂ)
    (hg : g ≠ 0) (hC : C ≠ 0) (hd : 1-4*g*L ≠ 0) :
    ∃ u z : ℂ, u ≠ 0 ∧ z ≠ 0 ∧
      g*(z^2+K)^2-u*(z^2+K)+L*u^2+C=0 ∧ 2*g*(z^2+K)-u=0 := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (4*g*C/(1-4*g*L)) (n := 2) (by norm_num)
  have hrc : (1-4*g*L)*r^2=4*g*C := by
    rw [hr,← mul_div_assoc,mul_div_cancel_left₀ _ hd]
  have hr0 := (r_collision_nonzero_discriminant g L C r hg hC hrc).1
  have hx : ∃ u : ℂ, (1-4*g*L)*u^2=4*g*C ∧ u ≠ 0 ∧ u ≠ 2*g*K := by
    rcases s_collision_opposite_nonstationary g K r hr0 with h | h
    · exact ⟨r,hrc,hr0,h⟩
    · refine ⟨-r,?_,neg_ne_zero.mpr hr0,h⟩
      simpa using hrc
  obtain ⟨u,hu,hu0,huK⟩ := hx
  have hg2 : 2*g ≠ 0 := mul_ne_zero (by norm_num) hg
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (u/(2*g)-K) (n := 2) (by norm_num)
  have hW : 2*g*(z^2+K)-u=0 := by
    rw [hz,sub_add_cancel,← mul_div_assoc,mul_div_cancel_left₀ u hg2,sub_self]
  have hz0 : z ≠ 0 := by
    intro h
    apply huK
    rw [h] at hW
    linear_combination -hW
  refine ⟨u,z,hu0,hz0,?_,hW⟩
  have h : 4*g*(g*(z^2+K)^2-u*(z^2+K)+L*u^2+C)=0 := by
    linear_combination (2*g*(z^2+K)-u)*hW-hu
  exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) hg)

/-- Iteration of the actual time derivative in a local curve chart. -/
noncomputable def uTimeD (D V : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => V
  | n+1 => fun s => deriv (uTimeD D V n) s / D s

/-- All iterated time derivatives have the predicted exact pole orders.
Here D is the derivative of the time map in the chosen curve coordinate. -/
theorem u_iterated_time_derivative_order (D V : ℂ → ℂ) (k p : ℤ)
    (hk : 0 < k) (hp : 0 < p)
    (hD : MeromorphicAt D 0) (hV : MeromorphicAt V 0)
    (hDo : meromorphicOrderAt D 0 = ((k-1:ℤ):WithTop ℤ))
    (hVo : meromorphicOrderAt V 0 = ((-p:ℤ):WithTop ℤ)) (n : ℕ) :
    MeromorphicAt (uTimeD D V n) 0 ∧
      meromorphicOrderAt (uTimeD D V n) 0 = ((-p-(n:ℤ)*k:ℤ):WithTop ℤ) := by
  induction n with
  | zero => simpa [uTimeD] using And.intro hV hVo
  | succ n ih =>
    have hneg : -p-(n:ℤ)*k < 0 := by
      have h := mul_nonneg (show 0 ≤ (n:ℤ) by positivity) hk.le
      linarith
    have hn : ((-p-(n:ℤ)*k:ℤ):ℂ) ≠ 0 := by
      exact_mod_cast (ne_of_lt hneg)
    have hder := meromorphicOrderAt_deriv_eq_sub_one
      (f := uTimeD D V n) (x := (0:ℂ)) (n := -p-(n:ℤ)*k) hn ih.2
    have hmd := ih.1.deriv
    constructor
    · exact hmd.fun_div hD
    · change meromorphicOrderAt (fun s => deriv (uTimeD D V n) s/D s) 0 = _
      rw [fun_meromorphicOrderAt_div hmd hD,hder,hDo]
      change (((-p-(n:ℤ)*k-1)-(k-1):ℤ):WithTop ℤ)=_
      apply congrArg (fun j : ℤ => (j:WithTop ℤ))
      push_cast
      ring

/-- A differential monomial indexed by a list of derivative orders. -/
noncomputable def uMonomial (D V : ℂ → ℂ) : List ℕ → ℂ → ℂ
  | [] => fun _ => 1
  | j::js => fun s => uTimeD D V j s*uMonomial D V js s

/-- The pole order of every actual differential monomial is the sum of
its constituent pole orders, including the empty constant monomial. -/
theorem u_differential_monomial_order (D V : ℂ → ℂ) (k p : ℤ)
    (hk : 0 < k) (hp : 0 < p)
    (hD : MeromorphicAt D 0) (hV : MeromorphicAt V 0)
    (hDo : meromorphicOrderAt D 0 = ((k-1:ℤ):WithTop ℤ))
    (hVo : meromorphicOrderAt V 0 = ((-p:ℤ):WithTop ℤ)) (js : List ℕ) :
    MeromorphicAt (uMonomial D V js) 0 ∧
      meromorphicOrderAt (uMonomial D V js) 0 =
        ((-(js.length:ℤ)*p-(js.sum:ℤ)*k:ℤ):WithTop ℤ) := by
  induction js with
  | nil =>
    have h : AnalyticAt ℂ (fun _ : ℂ => (1:ℂ)) 0 := analyticAt_const
    have ho := t_analytic_unit_order (fun _ : ℂ => (1:ℂ)) h one_ne_zero
    constructor
    · exact h.meromorphicAt
    · simpa [uMonomial] using ho
  | cons j js ih =>
    obtain ⟨hm,ho⟩ := u_iterated_time_derivative_order D V k p hk hp hD hV hDo hVo j
    constructor
    · exact hm.fun_mul ih.1
    · change meromorphicOrderAt (fun s => uTimeD D V j s*uMonomial D V js s) 0 = _
      rw [fun_meromorphicOrderAt_mul hm ih.1,ho,ih.2]
      change (((-p-(j:ℤ)*k)+(-(js.length:ℤ)*p-(js.sum:ℤ)*k):ℤ):WithTop ℤ)=_
      apply congrArg (fun j : ℤ => (j:WithTop ℤ))
      simp only [List.length_cons,List.sum_cons,Nat.cast_add,Nat.cast_one]
      ring

/-- A complete finite sum with strictly larger orders cannot cancel a
nonzero principal term. This statement concerns actual meromorphic germs. -/
theorem u_zero_germ_order : meromorphicOrderAt (0:ℂ → ℂ) 0 = ⊤ := by
  apply meromorphicOrderAt_eq_top_iff.2
  filter_upwards with s
  rfl

theorem u_finite_sum_order_above {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (b : ℤ) (hm : ∀ i ∈ s, MeromorphicAt (f i) 0)
    (ho : ∀ i ∈ s, (b:WithTop ℤ) < meromorphicOrderAt (f i) 0) :
    MeromorphicAt (s.sum f) 0 ∧ (b:WithTop ℤ) < meromorphicOrderAt (s.sum f) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,u_zero_germ_order]
    exact ⟨by exact (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0:ℂ)) 0).meromorphicAt,
      by simp⟩
  | @insert i s hi ih =>
    have hmi := hm i (Finset.mem_insert_self i s)
    have hoi := ho i (Finset.mem_insert_self i s)
    obtain ⟨hms,hos⟩ := ih (fun j hj => hm j (Finset.mem_insert_of_mem hj))
      (fun j hj => ho j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert hi]
    exact ⟨hmi.add hms,lt_of_lt_of_le (lt_min hoi hos) (meromorphicOrderAt_add hmi hms)⟩

theorem u_leading_order_no_cancellation {ι : Type*} (s : Finset ι)
    (f : ι → ℂ → ℂ) (lead : ℂ → ℂ) (b : ℤ)
    (hl : meromorphicOrderAt lead 0 = (b:WithTop ℤ))
    (hm : ∀ i ∈ s, MeromorphicAt (f i) 0)
    (ho : ∀ i ∈ s, (b:WithTop ℤ) < meromorphicOrderAt (f i) 0) :
    ¬ (lead+s.sum f) =ᶠ[𝓝[≠] (0:ℂ)] (0:ℂ → ℂ) := by
  intro hz
  obtain ⟨hms,hos⟩ := u_finite_sum_order_above s f b hm ho
  have hh : meromorphicOrderAt (lead+s.sum f) 0 = (b:WithTop ℤ) := by
    rw [meromorphicOrderAt_add_eq_left_of_lt hms (by rwa [hl]),hl]
  rw [meromorphicOrderAt_congr hz,u_zero_germ_order] at hh
  exact WithTop.coe_ne_top hh.symm

/-- The order bound for all lower terms of a normalized stationary KdV
polynomial of highest derivative order N. The list records its factors. -/
theorem u_weighted_monomial_gap (k p N f d : ℤ) (hk : 0 < k) (hp : 0 < p)
    (hN : 0 ≤ N) (hgap : p < 2*k)
    (hw : (f=0 ∧ d=0) ∨ (f=1 ∧ d<N) ∨ (2≤f ∧ 2*f+d≤2+N)) :
    f*p+d*k < p+N*k := by
  rcases hw with ⟨hf,hd⟩ | ⟨hf,hd⟩ | ⟨hf,hd⟩
  · rw [hf,hd,zero_mul,zero_mul,zero_add]
    exact add_pos_of_pos_of_nonneg hp (mul_nonneg hN hk.le)
  · rw [hf,one_mul]
    exact s_kdv_lower_linear_order_gap k p d N hk hd
  · exact s_kdv_nonlinear_order_gap k p f d N hk hgap hf hd

/-- An actual differential-polynomial equation with the stationary KdV
weight structure cannot vanish on the punctured curve germ. The leading
coefficient is normalized to one. Zero coefficients are allowed. -/
theorem u_stationary_weighted_equation_obstruction {ι : Type*}
    (D V : ℂ → ℂ) (k p : ℤ) (N : ℕ) (s : Finset ι)
    (js : ι → List ℕ) (c : ι → ℂ)
    (hk : 0 < k) (hp : 0 < p) (hgap : p < 2*k)
    (hD : MeromorphicAt D 0) (hV : MeromorphicAt V 0)
    (hDo : meromorphicOrderAt D 0 = ((k-1:ℤ):WithTop ℤ))
    (hVo : meromorphicOrderAt V 0 = ((-p:ℤ):WithTop ℤ))
    (hw : ∀ i ∈ s, ((js i).length=0 ∧ (js i).sum=0) ∨
      ((js i).length=1 ∧ (js i).sum<N) ∨
      (2≤(js i).length ∧ 2*(js i).length+(js i).sum≤2+N)) :
    ¬ (uTimeD D V N+s.sum (fun i => fun z => c i*uMonomial D V (js i) z))
       =ᶠ[𝓝[≠] (0:ℂ)] (0:ℂ → ℂ) := by
  let f : ι → ℂ → ℂ := fun i z => c i*uMonomial D V (js i) z
  have hlead := (u_iterated_time_derivative_order D V k p hk hp hD hV hDo hVo N).2
  apply u_leading_order_no_cancellation s f (uTimeD D V N) (-p-(N:ℤ)*k) hlead
  · intro i hi
    have hc : AnalyticAt ℂ (fun _ : ℂ => c i) 0 := analyticAt_const
    exact hc.meromorphicAt.fun_mul
      (u_differential_monomial_order D V k p hk hp hD hV hDo hVo (js i)).1
  · intro i hi
    by_cases hci : c i=0
    · have he : f i=0 := by
        funext z
        simp [f,hci]
      rw [he,u_zero_germ_order]
      change ((-p-(N:ℤ)*k:ℤ):WithTop ℤ) < ⊤
      exact WithTop.coe_lt_top _
    · have hc : AnalyticAt ℂ (fun _ : ℂ => c i) 0 := analyticAt_const
      have hco := t_analytic_unit_order (fun _ : ℂ => c i) hc hci
      obtain ⟨hmi,hoi⟩ := u_differential_monomial_order D V k p hk hp hD hV hDo hVo (js i)
      change ((-p-(N:ℤ)*k:ℤ):WithTop ℤ) <
        meromorphicOrderAt (fun z => c i*uMonomial D V (js i) z) 0
      rw [fun_meromorphicOrderAt_mul hc.meromorphicAt hmi,hco,zero_add,hoi]
      apply WithTop.coe_lt_coe.mpr
      have hweight : (((js i).length:ℤ)=0 ∧ ((js i).sum:ℤ)=0) ∨
          (((js i).length:ℤ)=1 ∧ ((js i).sum:ℤ)<(N:ℤ)) ∨
          (2≤((js i).length:ℤ) ∧ 2*((js i).length:ℤ)+((js i).sum:ℤ)≤2+(N:ℤ)) := by
        rcases hw i hi with ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩
        · exact Or.inl ⟨by exact_mod_cast ha,by exact_mod_cast hb⟩
        · exact Or.inr (Or.inl ⟨by exact_mod_cast ha,by exact_mod_cast hb⟩)
        · exact Or.inr (Or.inr ⟨by exact_mod_cast ha,by exact_mod_cast hb⟩)
      have hgap' := u_weighted_monomial_gap k p (N:ℤ) ((js i).length:ℤ)
        ((js i).sum:ℤ) hk hp (by positivity) hgap hweight
      linarith only [hgap']

/-! Package V: global curve reduction and the ordinary collision bridge.
The connected normalization and holomorphic identity theorem argument is
recorded separately in VW-analysis.md. These are its algebraic and local
analytic certificates, not a formalization of Riemann surfaces. -/

theorem v_conic_parameter_product (b g C u W : ℂ)
    (h : W^2=b^2*u^2-4*g*C) : (W+b*u)*(b*u-W)=4*g*C := by
  linear_combination -h

theorem v_conic_parameter_nonzero (b g C u W : ℂ)
    (hg : g ≠ 0) (hC : C ≠ 0) (h : W^2=b^2*u^2-4*g*C) : W+b*u ≠ 0 := by
  intro hz
  have he := v_conic_parameter_product b g C u W h
  rw [hz,zero_mul] at he
  exact (mul_ne_zero (mul_ne_zero (by norm_num : (4:ℂ) ≠ 0) hg) hC) he.symm

theorem v_conic_parameter_inverse (b g C u W t : ℂ)
    (hb : b ≠ 0) (ht : t ≠ 0) (he : t=W+b*u)
    (h : W^2=b^2*u^2-4*g*C) :
    u=(t+4*g*C/t)/(2*b) ∧ W=(t-4*g*C/t)/2 := by
  have hp : t*(b*u-W)=4*g*C := by
    rw [he]
    exact v_conic_parameter_product b g C u W h
  have hq : 4*g*C/t=b*u-W := by
    apply (div_eq_iff ht).2
    linear_combination -hp
  rw [hq,he]
  constructor
  · apply (eq_div_iff (mul_ne_zero (by norm_num) hb)).2
    ring
  · apply (eq_div_iff (by norm_num : (2:ℂ) ≠ 0)).2
    ring

theorem v_conic_parameter_forward (b g C t : ℂ) (hb : b ≠ 0) (ht : t ≠ 0) :
    let u := (t+4*g*C/t)/(2*b)
    let W := (t-4*g*C/t)/2
    W^2=b^2*u^2-4*g*C ∧ W+b*u=t := by
  dsimp
  constructor
  · field_simp [hb,ht]; ring
  · field_simp [hb,ht]; ring

theorem v_double_cover_equation (b g C K u W t z : ℂ)
    (hb : b ≠ 0) (hg : g ≠ 0) (ht : t ≠ 0) (he : t=W+b*u)
    (h : W^2=b^2*u^2-4*g*C) (hz : W=2*g*(z^2+K)-u) :
    z^2=(b+1)*t/(4*g*b)+(1-b)*C/(b*t)-K := by
  obtain ⟨hu,hw⟩ := v_conic_parameter_inverse b g C u W t hb ht he h
  have h1 : 2*g*(z^2+K)=W+u := by linear_combination -hz
  rw [hu,hw] at h1
  have heq : 2*g*((b+1)*t/(4*g*b)+(1-b)*C/(b*t)-K+K)=
      (t-4*g*C/t)/2+(t+4*g*C/t)/(2*b) := by
    field_simp
    ring
  have hp : 2*g*(z^2-((b+1)*t/(4*g*b)+(1-b)*C/(b*t)-K))=0 := by
    linear_combination h1-heq
  exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left (mul_ne_zero (by norm_num) hg))

theorem v_cover_pole_coefficient_nonzero (b g C : ℂ)
    (hb : b ≠ 0) (hg : g ≠ 0) (hC : C ≠ 0) :
    (b+1)/(4*g*b) ≠ 0 ∨ (1-b)*C/b ≠ 0 := by
  by_cases h : b+1=0
  · right
    apply div_ne_zero _ hb
    apply mul_ne_zero _ hC
    intro he
    have hf : (2:ℂ)=0 := by linear_combination h+he
    norm_num at hf
  · exact Or.inl (div_ne_zero h (mul_ne_zero (mul_ne_zero (by norm_num) hg) hb))

/-- A polynomial identity valid for infinitely many base parameters
extends to every parameter, including the collision fiber after clearing
 denominators. This is an algebraic identity certificate. -/
theorem v_polynomial_identity_transfer (P : Polynomial ℂ)
    (h : {t : ℂ | P.IsRoot t}.Infinite) (t : ℂ) : P.eval t=0 := by
  rw [Polynomial.eq_zero_of_infinite_isRoot P h,Polynomial.eval_zero]

/-- Differentiating the ordinary chart W=s and using du/deta=2uz
produces precisely the time identity needed by package T. -/
theorem v_ordinary_chart_time_identity (d u z s du dt : ℂ)
    (h : s=d*u*du) (ht : du=2*u*z*dt) : 2*d*u^2*z*dt=s := by
  rw [ht] at h
  linear_combination -h

theorem v_ordinary_chart_orders (g d C : ℂ) (u z tau : ℂ → ℂ)
    (hg : g ≠ 0) (hC : C ≠ 0) (hd : d ≠ 0) (hu0 : u 0 ≠ 0) (hz0 : z 0 ≠ 0)
    (hu : AnalyticAt ℂ u 0) (hz : AnalyticAt ℂ z 0) (ht : AnalyticAt ℂ tau 0)
    (hc : d*u 0^2=4*g*C)
    (he : ∀ᶠ s in 𝓝 (0:ℂ), 2*d*u s^2*z s*deriv tau s=s) :
    MeromorphicAt (deriv tau) 0 ∧ meromorphicOrderAt (deriv tau) 0=1 ∧
    MeromorphicAt (tCurvePotential g d C u (fun s => s)) 0 ∧
    meromorphicOrderAt (tCurvePotential g d C u (fun s => s)) 0=(-1:WithTop ℤ) := by
  let D : ℂ → ℂ := fun s => 2*d*u s^2*z s
  have hD : AnalyticAt ℂ D 0 := (analyticAt_const.mul (hu.pow 2)).mul hz
  have hD0 : D 0 ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hd)
    (pow_ne_zero 2 hu0)) hz0
  have hfac : ∀ᶠ s in 𝓝 (0:ℂ), deriv tau s=s^1*(1/D s) := by
    filter_upwards [he,hD.continuousAt.eventually_ne hD0] with s hs hn
    rw [pow_one,← mul_div_assoc,mul_one]
    apply (eq_div_iff hn).2
    change 2*d*u s^2*z s*deriv tau s=s at hs
    change deriv tau s*(2*d*u s^2*z s)=s
    linear_combination hs
  have hA : AnalyticAt ℂ (fun s => 1/D s) 0 := analyticAt_const.div hD hD0
  have hA0 : 1/D 0 ≠ 0 := div_ne_zero one_ne_zero hD0
  have ho := t_analytic_factor_order (deriv tau) (fun s => 1/D s) 1 ht.deriv hA hA0 hfac
  have hm := t_analytic_to_meromorphic_order (deriv tau) 1 ht.deriv ho
  have hv := t_curve_potential_order g d C u (fun s => s) 1 hg hC hu analyticAt_id rfl hc
    t_ordinary_coordinate_order
  exact ⟨ht.deriv.meromorphicAt,by simpa using hm,hv.1,by simpa using hv.2⟩

/-! Package W: conformal vacuum retarded response, flat spatial sections.
Physical input: Anderson, Molina-Paris, Mottola, PRD 80 (2009) 084005,
Eq. (3.5)-(3.7), and PRD 67 (2003) 024026. The following is the boundary
value of the log kernel at positive frequency, away from threshold, in
terms of x=omega^2-|k|^2. Overall real nonzero spin-2 normalization is
kept explicit. No claim to formalize the QFT derivation or the entire
coupled FLRW operator. -/

noncomputable def wAbsorptive (b x : ℝ) : ℝ :=
  if 0 < x then -b*Real.pi*x^2 else 0

noncomputable def wRetardedSymbol (b mu x : ℝ) : ℂ :=
  ((b*x^2*Real.log (|x|/mu^2) : ℝ):ℂ) + (wAbsorptive b x : ℂ)*Complex.I

theorem w_symbol_imaginary_part (b mu x : ℝ) :
    (wRetardedSymbol b mu x).im=wAbsorptive b x := by
  simp only [wRetardedSymbol, Complex.add_im, Complex.ofReal_im,
    Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re,
    mul_one, mul_zero, add_zero, zero_add]

theorem w_spacelike_no_absorption (b x : ℝ) (hx : x ≤ 0) : wAbsorptive b x=0 := by
  simp [wAbsorptive,not_lt.mpr hx]

theorem w_timelike_nonzero_absorption (b x : ℝ) (hb : b ≠ 0) (hx : 0 < x) :
    wAbsorptive b x ≠ 0 := by
  rw [wAbsorptive,if_pos hx]
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hb) Real.pi_ne_zero) (pow_ne_zero 2 (ne_of_gt hx))

theorem w_absorption_scale_independent (b mu nu x : ℝ) :
    (wRetardedSymbol b mu x).im=(wRetardedSymbol b nu x).im := by
  rw [w_symbol_imaginary_part,w_symbol_imaginary_part]

/-- No polynomial local symbol can reproduce the absorptive part even on
one spacelike interval and one timelike point. -/
theorem w_no_polynomial_absorptive_symbol (b : ℝ) (P : Polynomial ℝ)
    (hb : b ≠ 0) (h : ∀ x : ℝ, x ≠ 0 → P.eval x=wAbsorptive b x) : False := by
  have hI : (Set.Ioo (-1:ℝ) 0).Infinite :=
    Set.infinite_coe_iff.mp (Set.Ioo.infinite (by norm_num))
  have hr : {x : ℝ | P.IsRoot x}.Infinite := by
    apply hI.mono
    intro x hx
    change P.eval x=0
    rw [h x (ne_of_lt hx.2),w_spacelike_no_absorption b x hx.2.le]
  have hp := Polynomial.eq_zero_of_infinite_isRoot P hr
  have h1 := h 1 (by norm_num)
  rw [hp,Polynomial.eval_zero] at h1
  exact w_timelike_nonzero_absorption b 1 hb (by norm_num) h1.symm

/-- Even a rational finite-dimensional transfer symbol cannot reproduce
this absorptive part across the threshold. No assumption on degree. -/
theorem w_no_rational_absorptive_symbol (b : ℝ) (P Q : Polynomial ℝ)
    (hb : b ≠ 0) (hQ : Q ≠ 0)
    (h : ∀ x : ℝ, x ≠ 0 → P.eval x=wAbsorptive b x*Q.eval x) : False := by
  have hI : (Set.Ioo (-1:ℝ) 0).Infinite :=
    Set.infinite_coe_iff.mp (Set.Ioo.infinite (by norm_num))
  have hr : {x : ℝ | P.IsRoot x}.Infinite := by
    apply hI.mono
    intro x hx
    change P.eval x=0
    rw [h x (ne_of_lt hx.2),w_spacelike_no_absorption b x hx.2.le,zero_mul]
  have hp := Polynomial.eq_zero_of_infinite_isRoot P hr
  have hJ : (Set.Ioo (0:ℝ) 1).Infinite :=
    Set.infinite_coe_iff.mp (Set.Ioo.infinite (by norm_num))
  have hq : {x : ℝ | Q.IsRoot x}.Infinite := by
    apply hJ.mono
    intro x hx
    change Q.eval x=0
    have he := h x (ne_of_gt hx.1)
    rw [hp,Polynomial.eval_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (w_timelike_nonzero_absorption b x hb hx.1)
  exact hQ (Polynomial.eq_zero_of_infinite_isRoot Q hq)

theorem w_real_local_counterterm_preserves_absorption (b mu x r : ℝ) :
    (wRetardedSymbol b mu x+(r:ℂ)).im=wAbsorptive b x := by
  simp [w_symbol_imaginary_part]

theorem w_conformal_weight_preserves_absorption (b mu x a : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hx : 0 < x) :
    ((1/(a:ℂ)^2)*wRetardedSymbol b mu x).im ≠ 0 := by
  have hn : 1/a^2 ≠ 0 := div_ne_zero one_ne_zero (pow_ne_zero 2 ha)
  have he : (1/(a:ℂ)^2)=((1/a^2:ℝ):ℂ) := by norm_cast
  rw [he]
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
    w_symbol_imaginary_part]
  exact mul_ne_zero hn (w_timelike_nonzero_absorption b x hb hx)

/-- The fixed-spatial-momentum frequency symbol also has an irreducible
threshold: the statement is not limited to polynomials of the invariant x. -/
theorem w_no_rational_frequency_absorption (b k : ℝ) (P Q : Polynomial ℝ)
    (hb : b ≠ 0) (hk : 0 < k) (hQ : Q ≠ 0)
    (h : ∀ w : ℝ, 0 < w → w ≠ k →
      P.eval w=wAbsorptive b (w^2-k^2)*Q.eval w) : False := by
  have hI : (Set.Ioo (0:ℝ) k).Infinite :=
    Set.infinite_coe_iff.mp (Set.Ioo.infinite hk)
  have hr : {w : ℝ | P.IsRoot w}.Infinite := by
    apply hI.mono
    intro w hw
    change P.eval w=0
    have hs : w^2-k^2 ≤ 0 := by
      have hh := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hw.2.le)
        (add_nonneg hw.1.le hk.le)
      nlinarith only [hh]
    rw [h w hw.1 (ne_of_lt hw.2),w_spacelike_no_absorption b _ hs,zero_mul]
  have hp := Polynomial.eq_zero_of_infinite_isRoot P hr
  have hJ : (Set.Ioo k (k+1)).Infinite :=
    Set.infinite_coe_iff.mp (Set.Ioo.infinite (by linarith))
  have hq : {w : ℝ | Q.IsRoot w}.Infinite := by
    apply hJ.mono
    intro w hw
    change Q.eval w=0
    have hw0 : 0 < w := lt_trans hk hw.1
    have hs : 0 < w^2-k^2 := by
      have hh := mul_pos (sub_pos.mpr hw.1) (add_pos hw0 hk)
      nlinarith only [hh]
    have he := h w hw0 (ne_of_gt hw.1)
    rw [hp,Polynomial.eval_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (w_timelike_nonzero_absorption b _ hb hs)
  exact hQ (Polynomial.eq_zero_of_infinite_isRoot Q hq)

/-! Package X: nonlocal tensor response. The physical distribution and
its covariant coefficients are imported from the cited linear-response
formula, not derived from an axiomatization of QFT in Lean. -/

noncomputable def xBareKernel (k r : ℝ) : ℝ := -2*Real.cos (k*r)/r

/-- Algebraic combination of the second and fourth derivative jets of the
regular kernel on r>0. The derivative jet values are separately derived
in the research record. -/
noncomputable def xTensorTail (k r : ℝ) : ℝ :=
  16*((k^2*r^2-3)*Real.cos (k*r)-3*k*r*Real.sin (k*r))/r^5

theorem x_bare_kernel_derivative (k r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (xBareKernel k)
      (2*k*Real.sin (k*r)/r+2*Real.cos (k*r)/r^2) r := by
  have hlin : HasDerivAt (fun t : ℝ => k*t) k r := by
    have hh := (hasDerivAt_const r k).mul (hasDerivAt_id r)
    exact hh.congr_deriv (by simp)
  have hc := hlin.cos
  have hh := ((hasDerivAt_const r (-2:ℝ)).mul hc).div (hasDerivAt_id r) hr
  have hf : ((fun _ : ℝ => (-2:ℝ)) * (fun t => Real.cos (k*t))) / (id : ℝ → ℝ) = xBareKernel k := by
    funext t
    rfl
  rw [hf] at hh
  apply hh.congr_deriv
  simp only [Pi.mul_apply, zero_mul, zero_add, id_eq]
  field_simp [hr]
  all_goals ring

theorem x_tensor_tail_jet (k r c s : ℝ) (hr : r ≠ 0) :
    (-2*(k^4*c/r-4*k^3*s/r^2-12*k^2*c/r^3+24*k*s/r^4+24*c/r^5)) +
      2*k^2*(-2*(-k^2*c/r+2*k*s/r^2+2*c/r^3))+k^4*(-2*c/r) =
      16*((k^2*r^2-3)*c-3*k*r*s)/r^5 := by
  field_simp [hr]
  ring

theorem x_tensor_tail_scaled (k r : ℝ) (hr : r ≠ 0) :
    r^5*xTensorTail k r=16*((k^2*r^2-3)*Real.cos (k*r)-3*k*r*Real.sin (k*r)) := by
  unfold xTensorTail
  field_simp [hr]

theorem x_tensor_tail_zero_momentum (r : ℝ) : xTensorTail 0 r = -48/r^5 := by
  simp [xTensorTail]
  all_goals ring

theorem x_tensor_tail_negative_small (k r : ℝ) (hr : 0 < r)
    (hkr : 0 ≤ k*r) (hsmall : k^2*r^2 < 3)
    (hc : 0 < Real.cos (k*r)) (hs : 0 ≤ Real.sin (k*r)) :
    xTensorTail k r < 0 := by
  have h1 := mul_neg_of_neg_of_pos (sub_neg.mpr hsmall) hc
  have h2 := mul_nonneg (show 0 ≤ 3*k*r by linarith only [hkr]) hs
  unfold xTensorTail
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr (lt_of_lt_of_le h1 h2))) (pow_pos hr 5)

/-- The scale-normalized off-diagonal tail has a nonzero continuous
extension to the diagonal. This proves existence of nonzero tails for
arbitrarily small positive separations without any sign hypotheses. -/
theorem x_scaled_tail_limit (k : ℝ) :
    Filter.Tendsto (fun r : ℝ => 16*((k^2*r^2-3)*Real.cos (k*r)-3*k*r*Real.sin (k*r)))
      (𝓝 0) (𝓝 (-48)) := by
  have hc : Continuous (fun r : ℝ => 16*((k^2*r^2-3)*Real.cos (k*r)-3*k*r*Real.sin (k*r))) := by
    fun_prop
  have ht : ContinuousAt _ (0:ℝ) := hc.continuousAt
  norm_num [ContinuousAt] at ht
  exact ht

theorem x_weighted_tail_nonzero (b a r k : ℝ) (hb : b ≠ 0) (ha : a ≠ 0)
    (ht : xTensorTail k r ≠ 0) : b/a^2*xTensorTail k r ≠ 0 := by
  exact mul_ne_zero (div_ne_zero hb (pow_ne_zero 2 ha)) ht

/-- Local operators depend only on the germ at the observation point.
A nonzero response to a perturbation vanishing near that point rules out
any representation by such an operator, of any finite differential order. -/
theorem x_germ_locality_obstruction (L N : (ℝ → ℝ) → ℝ → ℝ) (t : ℝ)
    (hL : ∀ f g, f =ᶠ[𝓝 t] g → L f t=L g t)
    (f : ℝ → ℝ) (hf : f =ᶠ[𝓝 t] (fun _ => 0))
    (hN : N f t ≠ N (fun _ => 0) t) :
    ¬ ∀ g h, g =ᶠ[𝓝 t] h → L g t+N g t=L h t+N h t := by
  intro he
  apply hN
  have hh := he f (fun _ => 0) hf
  rw [hL f (fun _ => 0) hf] at hh
  linarith

/-! Package Y: scale covariance, the Ward identity for the mixed tensor
and common anomaly coefficients. -/

noncomputable def ySpin2Coefficient : ℝ := 1/(120*(4*Real.pi)^2)
noncomputable def yEulerCoefficient : ℝ := -1/(360*(4*Real.pi)^2)

theorem y_scalar_anomaly_ratio : ySpin2Coefficient = -3*yEulerCoefficient := by
  unfold ySpin2Coefficient yEulerCoefficient
  ring

theorem y_spin2_positive : 0 < ySpin2Coefficient := by
  unfold ySpin2Coefficient
  positivity

theorem y_background_coupling (κ : ℝ) (hκ : 0 < κ) :
    0 < -2*κ*yEulerCoefficient ∧ -2*κ*yEulerCoefficient=2*κ*ySpin2Coefficient/3 := by
  have he := y_scalar_anomaly_ratio
  have hp := y_spin2_positive
  constructor <;> nlinarith [mul_pos hκ hp, congrArg (fun x : ℝ => κ*x) he]

/-- The full complex frequency symbol, not only its imaginary part, is
scale invariant when the independent Weyl coefficient runs. -/
theorem y_renormalized_symbol_invariant (b α μ ν x : ℝ)
    (hμ : 0 < μ) (hν : 0 < ν) (hx : x ≠ 0) :
    (((α+b*Real.log (ν^2/μ^2))*x^2:ℝ):ℂ)+wRetardedSymbol b ν x =
      ((α*x^2:ℝ):ℂ)+wRetardedSymbol b μ x := by
  have hlog : Real.log (|x|/ν^2)+Real.log (ν^2/μ^2)=Real.log (|x|/μ^2) := by
    rw [Real.log_div (abs_ne_zero.mpr hx) (pow_ne_zero 2 (ne_of_gt hν)),
      Real.log_div (pow_ne_zero 2 (ne_of_gt hν)) (pow_ne_zero 2 (ne_of_gt hμ)),
      Real.log_div (abs_ne_zero.mpr hx) (pow_ne_zero 2 (ne_of_gt hμ))]
    ring
  unfold wRetardedSymbol
  apply Complex.ext
  · simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero]
    linear_combination b*x^2*hlog
  · simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
      Complex.I_im,Complex.I_re,mul_one,mul_zero,add_zero,zero_add]

/-- The linearized trace of a mixed tensor includes the inverse metric
variation if expressed in covariant components. This is an exact
finite-index contraction certificate, not a covariant derivative proof. -/
theorem y_trace_variation {ι : Type*} [Fintype ι]
    (g dg T dT : ι → ι → ℝ) :
    (∑ i, ∑ j, (dg i j*T i j+g i j*dT i j)) =
      (∑ i, ∑ j, dg i j*T i j)+(∑ i, ∑ j, g i j*dT i j) := by
  simp only [Finset.sum_add_distrib]

/-- Coordinate mixed-tensor divergence evaluated on first-order jets.
The derivative array represents partial derivatives of T, not a connection. -/
def yDivergenceJet {ι : Type*} [Fintype ι]
    (P : ι → ι → ι → ℝ) (G : ι → ι → ι → ℝ)
    (T : ι → ι → ℝ) (j : ι) : ℝ :=
  (∑ i, P i i j) + (∑ i, ∑ l, (G i i l*T l j-G l i j*T i l))

/-- First-order coefficient of the mixed-tensor Ward residual. The
quadratic remainder is retained exactly; this is a coordinate jet identity. -/
theorem y_ward_linearization {ι : Type*} [Fintype ι]
    (P dP G dG : ι → ι → ι → ℝ) (T dT : ι → ι → ℝ) (j : ι) (e : ℝ) :
    yDivergenceJet (fun i l m => P i l m+e*dP i l m)
      (fun i l m => G i l m+e*dG i l m) (fun i l => T i l+e*dT i l) j =
    yDivergenceJet P G T j + e*((∑ i, dP i i j) +
      (∑ i, ∑ l, (dG i i l*T l j+G i i l*dT l j-dG l i j*T i l-G l i j*dT i l))) +
    e^2*(∑ i, ∑ l, (dG i i l*dT l j-dG l i j*dT i l)) := by
  have h (i l : ι) :
      (G i i l+e*dG i i l)*(T l j+e*dT l j)-
        (G l i j+e*dG l i j)*(T i l+e*dT i l) =
      (G i i l*T l j-G l i j*T i l)+
        e*(dG i i l*T l j+G i i l*dT l j-dG l i j*T i l-G l i j*dT i l)+
        e^2*(dG i i l*dT l j-dG l i j*dT i l) := by ring
  unfold yDivergenceJet
  simp only [h,Finset.sum_add_distrib,← Finset.mul_sum]
  all_goals ring

/-! Package Z: complex pole obstruction and physical flat-reference
stability diagnostics. No assertion of full FLRW stability. -/

/-- A rational double-cover function has an actual simple meromorphic
pole at zero if B is nonzero. -/
theorem z_cover_simple_pole (A B K : ℂ) (hB : B ≠ 0) :
    MeromorphicAt (fun t : ℂ => (A*t^2-K*t+B)/t) 0 ∧
    meromorphicOrderAt (fun t : ℂ => (A*t^2-K*t+B)/t) 0 = (-1:WithTop ℤ) := by
  let N : ℂ → ℂ := fun t => A*t^2-K*t+B
  have hN : AnalyticAt ℂ N 0 := ((analyticAt_const.mul (analyticAt_id.pow 2)).sub
    (analyticAt_const.mul analyticAt_id)).add analyticAt_const
  have hN0 : N 0 ≠ 0 := by simpa [N] using hB
  have ht : AnalyticAt ℂ (fun t : ℂ => t) 0 := analyticAt_id
  have ho := t_analytic_to_meromorphic_order (fun t : ℂ => t) 1 ht t_ordinary_coordinate_order
  constructor
  · exact hN.meromorphicAt.fun_div ht.meromorphicAt
  · change meromorphicOrderAt (fun t => N t/t) 0 = _
    rw [fun_meromorphicOrderAt_div hN.meromorphicAt ht.meromorphicAt,
      t_analytic_unit_order N hN hN0,ho]
    change (((0:ℤ)-1:ℤ):WithTop ℤ)=(-1:WithTop ℤ)
    norm_num

/-- No meromorphic germ squares to a function of odd order. -/
theorem z_no_meromorphic_square_simple_pole (F H : ℂ → ℂ)
    (hF : MeromorphicAt F 0) (hH : meromorphicOrderAt H 0 = (-1:WithTop ℤ))
    (he : (fun t => F t*F t) =ᶠ[𝓝[≠] (0:ℂ)] H) : False := by
  have hh := fun_meromorphicOrderAt_mul hF hF
  rw [meromorphicOrderAt_congr he,hH] at hh
  have hn : meromorphicOrderAt F 0 ≠ ⊤ := by
    intro ht
    rw [ht] at hh
    simp at hh
  obtain ⟨j,hj⟩ := WithTop.ne_top_iff_exists.mp hn
  rw [← hj,← WithTop.coe_add] at hh
  have hi : (-1:ℤ)=j+j := WithTop.coe_injective hh
  omega

theorem z_cover_not_meromorphic_square (A B K : ℂ) (hB : B ≠ 0) :
    ¬ ∃ F : ℂ → ℂ, MeromorphicAt F 0 ∧
      (fun t => F t*F t) =ᶠ[𝓝[≠] (0:ℂ)] (fun t => (A*t^2-K*t+B)/t) := by
  rintro ⟨F,hF,he⟩
  exact z_no_meromorphic_square_simple_pole F _ hF (z_cover_simple_pole A B K hB).2 he

/-- The flat TT inverse response symbol in the conventions of AMM (2009)
Eq. 2.19a. x=omega²-k². The sign is fixed by K²=-x. -/
noncomputable def zFlatInverse (κ b α μ x : ℝ) : ℂ :=
  ((-x/2+κ*α*x^2:ℝ):ℂ)+((κ:ℝ):ℂ)*wRetardedSymbol b μ x

theorem z_flat_inverse_im (κ b α μ x : ℝ) :
    (zFlatInverse κ b α μ x).im=κ*wAbsorptive b x := by
  simp only [zFlatInverse,Complex.add_im,Complex.ofReal_im,Complex.mul_im,
    Complex.ofReal_re,zero_mul,add_zero,zero_add,w_symbol_imaginary_part]

theorem z_no_real_timelike_tensor_zero (κ b α μ x : ℝ)
    (hκ : κ ≠ 0) (hb : b ≠ 0) (hx : 0 < x) : zFlatInverse κ b α μ x ≠ 0 := by
  intro he
  have hi := z_flat_inverse_im κ b α μ x
  rw [he,Complex.zero_im] at hi
  exact mul_ne_zero hκ (w_timelike_nonzero_absorption b x hb hx) hi.symm

theorem z_null_tensor_mode (κ b α μ : ℝ) : zFlatInverse κ b α μ 0 = 0 := by
  simp [zFlatInverse,wRetardedSymbol,wAbsorptive]

/-- Exact lower bound for the real positive-Laplace dispersion function.
This does not exclude complex growing roots or establish FLRW stability. -/
noncomputable def zLaplaceFactor (κ b ystar y : ℝ) : ℝ :=
  1+2*κ*b*y*(Real.log (y/ystar)-1)

theorem z_laplace_minimum (κ b ystar y : ℝ) (hκ : 0 < κ) (hb : 0 < b)
    (hs : 0 < ystar) (hy : 0 < y) :
    1-2*κ*b*ystar ≤ zLaplaceFactor κ b ystar y := by
  have h := Real.log_le_sub_one_of_pos (div_pos hs hy)
  have hlog : Real.log (ystar/y) = -Real.log (y/ystar) := by
    rw [Real.log_div (ne_of_gt hs) (ne_of_gt hy),Real.log_div (ne_of_gt hy) (ne_of_gt hs)]
    ring
  rw [hlog] at h
  have h1 : -(y*Real.log (y/ystar)) ≤ ystar-y := by
    have hh := mul_le_mul_of_nonneg_right h hy.le
    have he : ystar/y*y=ystar := div_mul_cancel₀ _ (ne_of_gt hy)
    rw [sub_mul,he,one_mul,neg_mul] at hh
    simpa only [mul_comm] using hh
  have h2 := mul_le_mul_of_nonneg_left (show 0 ≤ y*(Real.log (y/ystar)-1)+ystar by linarith only [h1, show y*(Real.log (y/ystar)-1)=y*Real.log (y/ystar)-y by ring]) (show 0 ≤ 2*κ*b by positivity)
  unfold zLaplaceFactor
  linarith only [h2, show 2*κ*b*(y*(Real.log (y/ystar)-1)+ystar)=2*κ*b*y*(Real.log (y/ystar)-1)+2*κ*b*ystar by ring]

theorem z_laplace_minimum_attained (κ b ystar : ℝ) (hs : 0 < ystar) :
    zLaplaceFactor κ b ystar ystar=1-2*κ*b*ystar := by
  rw [zLaplaceFactor,div_self (ne_of_gt hs),Real.log_one]
  ring

theorem z_no_positive_real_laplace_root (κ b ystar y : ℝ)
    (hκ : 0 < κ) (hb : 0 < b) (hs : 0 < ystar) (hy : 0 < y)
    (hsmall : 2*κ*b*ystar < 1) : zLaplaceFactor κ b ystar y ≠ 0 := by
  exact ne_of_gt (lt_of_lt_of_le (sub_pos.mpr hsmall) (z_laplace_minimum κ b ystar y hκ hb hs hy))

theorem z_critical_laplace_root (κ b ystar : ℝ) (hs : 0 < ystar)
    (he : 2*κ*b*ystar=1) : zLaplaceFactor κ b ystar ystar=0 := by
  rw [z_laplace_minimum_attained κ b ystar hs,he,sub_self]


/-- Nonzero temporal response arbitrarily close to the diagonal: the
scaled tail is continuous and nonzero at zero. This is an actual germ
statement, not a sign assumption on trigonometric functions. -/
theorem x_tail_eventually_nonzero (k : ℝ) :
    ∀ᶠ r in 𝓝[≠] (0:ℝ), xTensorTail k r ≠ 0 := by
  let F : ℝ → ℝ := fun r => 16*((k^2*r^2-3)*Real.cos (k*r)-3*k*r*Real.sin (k*r))
  have hc : Continuous F := by dsimp [F]; fun_prop
  have h0 : F 0 ≠ 0 := by norm_num [F]
  have he : ∀ᶠ r in 𝓝[≠] (0:ℝ), F r ≠ 0 :=
    (hc.continuousAt.eventually_ne h0).filter_mono nhdsWithin_le_nhds
  have hn : ∀ᶠ r in 𝓝[≠] (0:ℝ), r ≠ 0 := self_mem_nhdsWithin
  filter_upwards [he,hn] with r h hr
  exact div_ne_zero h (pow_ne_zero 5 hr)

/-- The opposite coordinate t=1/s changes the pole at infinity into a
simple pole at zero. The two possibilities exhaust the cover in V. -/
theorem z_cover_some_nonsquare_germ (A B K : ℂ) (h : A ≠ 0 ∨ B ≠ 0) :
    (¬ ∃ F : ℂ → ℂ, MeromorphicAt F 0 ∧
      (fun t => F t*F t) =ᶠ[𝓝[≠] (0:ℂ)] (fun t => (A*t^2-K*t+B)/t)) ∨
    (¬ ∃ F : ℂ → ℂ, MeromorphicAt F 0 ∧
      (fun t => F t*F t) =ᶠ[𝓝[≠] (0:ℂ)] (fun t => (B*t^2-K*t+A)/t)) := by
  rcases h with hA | hB
  · exact Or.inr (z_cover_not_meromorphic_square B A K hA)
  · exact Or.inl (z_cover_not_meromorphic_square A B K hB)

/-- Actual cover coefficients from V satisfy the nonsquare germ theorem. -/
theorem z_physical_cover_nonsquare_germ (b g C K : ℂ)
    (hb : b ≠ 0) (hg : g ≠ 0) (hC : C ≠ 0) :
    let A := (b+1)/(4*g*b)
    let B := (1-b)*C/b
    (¬ ∃ F : ℂ → ℂ, MeromorphicAt F 0 ∧
      (fun t => F t*F t) =ᶠ[𝓝[≠] (0:ℂ)] (fun t => (A*t^2-K*t+B)/t)) ∨
    (¬ ∃ F : ℂ → ℂ, MeromorphicAt F 0 ∧
      (fun t => F t*F t) =ᶠ[𝓝[≠] (0:ℂ)] (fun t => (B*t^2-K*t+A)/t)) := by
  dsimp
  exact z_cover_some_nonsquare_germ _ _ K (v_cover_pole_coefficient_nonzero b g C hb hg hC)

/-- Identify the positive Laplace parameter with the spacelike value of
 the flat inverse symbol. y=sigma^2+k^2 for real exponential rate sigma. -/
noncomputable def zLaplaceScale (b α μ : ℝ) : ℝ := μ^2*Real.exp (-1-α/b)

theorem z_laplace_scale_positive (b α μ : ℝ) (hμ : 0 < μ) :
    0 < zLaplaceScale b α μ := by
  unfold zLaplaceScale
  positivity

theorem z_flat_inverse_spacelike_factor (κ b α μ y : ℝ)
    (hb : b ≠ 0) (hμ : 0 < μ) (hy : 0 < y) :
    zFlatInverse κ b α μ (-y) = ((y/2*zLaplaceFactor κ b (zLaplaceScale b α μ) y:ℝ):ℂ) := by
  have hm : μ^2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hμ)
  have hs : zLaplaceScale b α μ ≠ 0 := ne_of_gt (z_laplace_scale_positive b α μ hμ)
  have hl : Real.log (y/zLaplaceScale b α μ) = Real.log (y/μ^2)+1+α/b := by
    rw [Real.log_div (ne_of_gt hy) hs, Real.log_div (ne_of_gt hy) hm, zLaplaceScale,
      Real.log_mul hm (Real.exp_ne_zero _), Real.log_exp]
    ring
  have habs : |(-y)|=y := by rw [abs_neg,abs_of_pos hy]
  unfold zFlatInverse wRetardedSymbol zLaplaceFactor
  rw [habs,hl,w_spacelike_no_absorption b (-y) (by linarith)]
  apply Complex.ext
  · simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,zero_mul,mul_zero,sub_zero,add_zero]
    field_simp [hb]
    all_goals ring
  · simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,
      Complex.I_re,Complex.I_im,zero_mul,mul_zero,add_zero,mul_one]

theorem z_no_real_exponential_tensor_root (κ b α μ σ k : ℝ)
    (hκ : 0 < κ) (hb : 0 < b) (hμ : 0 < μ) (hσ : 0 < σ)
    (hsmall : 2*κ*b*zLaplaceScale b α μ < 1) :
    zFlatInverse κ b α μ (-(σ^2+k^2)) ≠ 0 := by
  have hy : 0 < σ^2+k^2 := add_pos_of_pos_of_nonneg (pow_pos hσ 2) (sq_nonneg k)
  rw [z_flat_inverse_spacelike_factor κ b α μ _ (ne_of_gt hb) hμ hy]
  have hn := z_no_positive_real_laplace_root κ b (zLaplaceScale b α μ) _ hκ hb
    (z_laplace_scale_positive b α μ hμ) hy hsmall
  exact_mod_cast (mul_ne_zero (div_ne_zero (ne_of_gt hy) (by norm_num : (2:ℝ) ≠ 0)) hn)

noncomputable def xKernelJet1 (k r : ℝ) : ℝ :=
  (2:ℝ)*k^1*Real.sin (k*r)/r^1 + (2:ℝ)*k^0*Real.cos (k*r)/r^2

noncomputable def xKernelJet2 (k r : ℝ) : ℝ :=
  (2:ℝ)*k^2*Real.cos (k*r)/r^1 + (-4:ℝ)*k^1*Real.sin (k*r)/r^2 + (-4:ℝ)*k^0*Real.cos (k*r)/r^3

noncomputable def xKernelJet3 (k r : ℝ) : ℝ :=
  (-2:ℝ)*k^3*Real.sin (k*r)/r^1 + (-6:ℝ)*k^2*Real.cos (k*r)/r^2 + (12:ℝ)*k^1*Real.sin (k*r)/r^3 + (12:ℝ)*k^0*Real.cos (k*r)/r^4

noncomputable def xKernelJet4 (k r : ℝ) : ℝ :=
  (-2:ℝ)*k^4*Real.cos (k*r)/r^1 + (8:ℝ)*k^3*Real.sin (k*r)/r^2 + (24:ℝ)*k^2*Real.cos (k*r)/r^3 + (-48:ℝ)*k^1*Real.sin (k*r)/r^4 + (-48:ℝ)*k^0*Real.cos (k*r)/r^5

/-- Derivative of each elementary kernel jet term. -/
theorem x_cos_quotient_jet (c k r : ℝ) (n : ℕ) (hr : r ≠ 0) :
    HasDerivAt (fun t => c*Real.cos (k*t)/t^n)
      ((c*(-Real.sin (k*r)*k)*r^n-c*Real.cos (k*r)*(n*r^(n-1)))/(r^n)^2) r := by
  have hlin : HasDerivAt (fun t : ℝ => k*t) k r := by
    have hh := (hasDerivAt_const r k).mul (hasDerivAt_id r)
    exact hh.congr_deriv (by simp)
  have hh := ((hasDerivAt_const r c).mul hlin.cos).div ((hasDerivAt_id r).pow n) (pow_ne_zero n hr)
  have hf : ((fun _ : ℝ => c)*(fun t => Real.cos (k*t)))/(id : ℝ → ℝ)^n =
      (fun t => c*Real.cos (k*t)/t^n) := by funext t; rfl
  rw [hf] at hh
  apply hh.congr_deriv
  simp [Pi.mul_apply,Pi.pow_apply]

theorem x_sin_quotient_jet (c k r : ℝ) (n : ℕ) (hr : r ≠ 0) :
    HasDerivAt (fun t => c*Real.sin (k*t)/t^n)
      ((c*(Real.cos (k*r)*k)*r^n-c*Real.sin (k*r)*(n*r^(n-1)))/(r^n)^2) r := by
  have hlin : HasDerivAt (fun t : ℝ => k*t) k r := by
    have hh := (hasDerivAt_const r k).mul (hasDerivAt_id r)
    exact hh.congr_deriv (by simp)
  have hh := ((hasDerivAt_const r c).mul hlin.sin).div ((hasDerivAt_id r).pow n) (pow_ne_zero n hr)
  have hf : ((fun _ : ℝ => c)*(fun t => Real.sin (k*t)))/(id : ℝ → ℝ)^n =
      (fun t => c*Real.sin (k*t)/t^n) := by funext t; rfl
  rw [hf] at hh
  apply hh.congr_deriv
  simp [Pi.mul_apply,Pi.pow_apply]

theorem x_kernel_jet1_derivative (k r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (xKernelJet1 k) (xKernelJet2 k r) r := by
  have h0 := x_sin_quotient_jet ((2:ℝ)*k^1) k r 1 hr
  have h1 := x_cos_quotient_jet ((2:ℝ)*k^0) k r 2 hr
  have hh := (h0.add h1)
  have hf : ((fun t : ℝ => (2:ℝ)*k^1*Real.sin (k*t)/t^1) + (fun t : ℝ => (2:ℝ)*k^0*Real.cos (k*t)/t^2)) = xKernelJet1 k := by funext t; rfl
  rw [hf] at hh
  apply hh.congr_deriv
  unfold xKernelJet2
  norm_num
  all_goals field_simp [hr]
  all_goals ring

theorem x_kernel_jet2_derivative (k r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (xKernelJet2 k) (xKernelJet3 k r) r := by
  have h0 := x_cos_quotient_jet ((2:ℝ)*k^2) k r 1 hr
  have h1 := x_sin_quotient_jet ((-4:ℝ)*k^1) k r 2 hr
  have h2 := x_cos_quotient_jet ((-4:ℝ)*k^0) k r 3 hr
  have hh := ((h0.add h1).add h2)
  have hf : ((fun t : ℝ => (2:ℝ)*k^2*Real.cos (k*t)/t^1) + (fun t : ℝ => (-4:ℝ)*k^1*Real.sin (k*t)/t^2) + (fun t : ℝ => (-4:ℝ)*k^0*Real.cos (k*t)/t^3)) = xKernelJet2 k := by funext t; rfl
  rw [hf] at hh
  apply hh.congr_deriv
  unfold xKernelJet3
  norm_num
  all_goals field_simp [hr]
  all_goals ring

theorem x_kernel_jet3_derivative (k r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (xKernelJet3 k) (xKernelJet4 k r) r := by
  have h0 := x_sin_quotient_jet ((-2:ℝ)*k^3) k r 1 hr
  have h1 := x_cos_quotient_jet ((-6:ℝ)*k^2) k r 2 hr
  have h2 := x_sin_quotient_jet ((12:ℝ)*k^1) k r 3 hr
  have h3 := x_cos_quotient_jet ((12:ℝ)*k^0) k r 4 hr
  have hh := (((h0.add h1).add h2).add h3)
  have hf : ((fun t : ℝ => (-2:ℝ)*k^3*Real.sin (k*t)/t^1) + (fun t : ℝ => (-6:ℝ)*k^2*Real.cos (k*t)/t^2) + (fun t : ℝ => (12:ℝ)*k^1*Real.sin (k*t)/t^3) + (fun t : ℝ => (12:ℝ)*k^0*Real.cos (k*t)/t^4)) = xKernelJet3 k := by funext t; rfl
  rw [hf] at hh
  apply hh.congr_deriv
  unfold xKernelJet4
  norm_num
  all_goals field_simp [hr]
  all_goals ring

/-- Identify the first jet with the genuine derivative on the punctured line. -/
theorem x_kernel_first_jet (k r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (xBareKernel k) (xKernelJet1 k r) r := by
  apply (x_bare_kernel_derivative k r hr).congr_deriv
  simp [xKernelJet1]

/-- The explicit genuine derivative chain implies the tensor-tail formula.
The HasDerivAt statements hold away from the diagonal; no distributional
extension is asserted here. -/
theorem x_tensor_tail_actual_jets (k r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (xBareKernel k) (xKernelJet1 k r) r ∧
    HasDerivAt (xKernelJet1 k) (xKernelJet2 k r) r ∧
    HasDerivAt (xKernelJet2 k) (xKernelJet3 k r) r ∧
    HasDerivAt (xKernelJet3 k) (xKernelJet4 k r) r ∧
    xKernelJet4 k r+2*k^2*xKernelJet2 k r+k^4*xBareKernel k r=xTensorTail k r := by
  refine ⟨x_kernel_first_jet k r hr,x_kernel_jet1_derivative k r hr,
    x_kernel_jet2_derivative k r hr,x_kernel_jet3_derivative k r hr,?_⟩
  unfold xKernelJet4 xKernelJet2 xBareKernel xTensorTail
  field_simp [hr]
  all_goals ring

/-! Packages AA–AC. Algebraic global identity transfer on the actual
quadratic cover; separated-history response; scale-invariant flat stability.
The complete distributional response and full FLRW stability remain open. -/

/-- The numerator of the rational double-cover function z²=N(t)/t. -/
noncomputable def aaCoverNumerator (A B K : ℂ) : Polynomial ℂ :=
  Polynomial.monomial 2 A + Polynomial.monomial 1 (-K) + Polynomial.C B

theorem aa_cover_numerator_eval (A B K t : ℂ) :
    (aaCoverNumerator A B K).eval t = A*t^2-K*t+B := by
  simp only [aaCoverNumerator, Polynomial.eval_add, Polynomial.eval_monomial, Polynomial.eval_C, pow_one]
  ring

theorem aa_cover_numerator_degree (A B K : ℂ) (hA : A ≠ 0) :
    (aaCoverNumerator A B K).natDegree = 2 := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · unfold aaCoverNumerator
    have h2 : (Polynomial.monomial 2 A).natDegree ≤ 2 := by
      exact Polynomial.natDegree_monomial_le _
    have h1 : (Polynomial.monomial 1 (-K)).natDegree ≤ 1 := by
      exact Polynomial.natDegree_monomial_le _
    have h0 : (Polynomial.C B).natDegree ≤ 0 := by simp
    have h21 := Polynomial.natDegree_add_le_of_le h2 h1
    have h210 := Polynomial.natDegree_add_le_of_le h21 h0
    simpa using h210
  · simpa [aaCoverNumerator, Polynomial.coeff_monomial] using hA

theorem aa_cover_numerator_trailing (A B K : ℂ) (hB : B ≠ 0) :
    (aaCoverNumerator A B K).natTrailingDegree = 0 := by
  apply Polynomial.natTrailingDegree_eq_zero.mpr
  right
  simpa [aaCoverNumerator, Polynomial.coeff_monomial] using hB

theorem aa_cover_numerator_nonzero (A B K : ℂ) (h : A ≠ 0 ∨ B ≠ 0) :
    aaCoverNumerator A B K ≠ 0 := by
  intro hz
  rcases h with hA | hB
  · have hd := aa_cover_numerator_degree A B K hA
    rw [hz, Polynomial.natDegree_zero] at hd
    omega
  · have hc := congrArg (fun P : Polynomial ℂ => P.coeff 0) hz
    exact hB (by simpa [aaCoverNumerator, Polynomial.coeff_monomial] using hc)

/-- A norm identity t P²=N Q² has only the trivial solution. The two
possible simple poles are treated by degree at infinity or order at zero. -/
theorem aa_cover_norm_trivial (A B K : ℂ) (P Q : Polynomial ℂ)
    (h : A ≠ 0 ∨ B ≠ 0)
    (he : Polynomial.X * P^2 = aaCoverNumerator A B K * Q^2) : P=0 ∧ Q=0 := by
  have hN := aa_cover_numerator_nonzero A B K h
  by_cases hQ : Q=0
  · refine ⟨?_,hQ⟩
    by_contra hP
    have hn := mul_ne_zero (Polynomial.X_ne_zero : (Polynomial.X : Polynomial ℂ) ≠ 0) (pow_ne_zero 2 hP)
    apply hn
    simpa [hQ] using he
  · have hP : P ≠ 0 := by
      intro hp
      apply mul_ne_zero hN (pow_ne_zero 2 hQ)
      simpa [hp] using he.symm
    exfalso
    rcases h with hA | hB
    · have hd := congrArg Polynomial.natDegree he
      rw [Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 hP),
        Polynomial.natDegree_mul hN (pow_ne_zero 2 hQ), Polynomial.natDegree_X,
        Polynomial.natDegree_pow, Polynomial.natDegree_pow,
        aa_cover_numerator_degree A B K hA] at hd
      omega
    · have hd := congrArg Polynomial.natTrailingDegree he
      rw [Polynomial.natTrailingDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 hP),
        Polynomial.natTrailingDegree_mul hN (pow_ne_zero 2 hQ),
        Polynomial.natTrailingDegree_X, aa_cover_numerator_trailing A B K hB] at hd
      rw [pow_two, pow_two, Polynomial.natTrailingDegree_mul hP hP,
        Polynomial.natTrailingDegree_mul hQ hQ] at hd
      omega

/-- A polynomial relation P(t)+z Q(t)=0 on infinitely many base points
of either sheet is identically zero. No connected-surface hypothesis. -/
theorem aa_global_cover_identity (A B K : ℂ) (P Q : Polynomial ℂ)
    (h : A ≠ 0 ∨ B ≠ 0)
    (hi : {t : ℂ | ∃ z : ℂ, t*z^2=(aaCoverNumerator A B K).eval t ∧
      P.eval t+z*Q.eval t=0}.Infinite) : P=0 ∧ Q=0 := by
  let R := Polynomial.X*P^2-aaCoverNumerator A B K*Q^2
  have hr : {t : ℂ | R.IsRoot t}.Infinite := by
    apply hi.mono
    intro t ht
    obtain ⟨z,hz,he⟩ := ht
    change R.eval t=0
    simp only [R, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    have hp : P.eval t = -(z*Q.eval t) := by linear_combination he
    rw [hp, ← hz]
    ring
  have hR := Polynomial.eq_zero_of_infinite_isRoot R hr
  exact aa_cover_norm_trivial A B K P Q h (sub_eq_zero.mp hR)

/-- Physical coefficients of V satisfy the global identity theorem. -/
theorem aa_physical_global_identity (b g C K : ℂ) (P Q : Polynomial ℂ)
    (hb : b ≠ 0) (hg : g ≠ 0) (hC : C ≠ 0)
    (hi : {t : ℂ | ∃ z : ℂ,
      t*z^2=(aaCoverNumerator ((b+1)/(4*g*b)) ((1-b)*C/b) K).eval t ∧
      P.eval t+z*Q.eval t=0}.Infinite) : P=0 ∧ Q=0 := by
  exact aa_global_cover_identity _ _ _ P Q (v_cover_pole_coefficient_nonzero b g C hb hg hC) hi

/-- Time derivation of the rational base parameter t=W+b*u. -/
theorem aa_base_time_jet (b u W t z du dW dt : ℂ)
    (ht : t=W+b*u) (hdu : du=2*u*z)
    (hW : W*dW=b^2*u*du) (hdt : dt=dW+b*du) :
    W*dt=2*b*u*z*t := by
  rw [hdt,ht]
  linear_combination hW + (W+b*u)*b*hdu

/-- Derivative of the cover relation, away from t=0 and z=0. -/
theorem aa_cover_velocity_jet (A B t z dt dz : ℂ)
    (hz : z ≠ 0)
    (he : 2*z*dz=(A-B/t^2)*dt) :
    dz=(A-B/t^2)*dt/(2*z) := by
  apply (eq_div_iff (mul_ne_zero (by norm_num) hz)).2
  linear_combination he

/-- Multiplication stays in the two-dimensional rational-function ansatz. -/
theorem aa_cover_pair_product (p q r s z H : ℂ) (hz : z^2=H) :
    (p+z*q)*(r+z*s)=(p*r+H*q*s)+z*(p*s+q*r) := by
  linear_combination q*s*hz

/-- Inversion stays in the same ansatz wherever its norm is nonzero. -/
theorem aa_cover_pair_inverse (p q z H : ℂ) (hz : z^2=H)
    (hn : p^2-H*q^2 ≠ 0) :
    (p+z*q)*((p-z*q)/(p^2-H*q^2))=1 := by
  have he : (p+z*q)*(p-z*q)=p^2-H*q^2 := by
    linear_combination -q^2*hz
  rw [← mul_div_assoc, he, div_self hn]

/-- Actual off-diagonal tail, restricted to separated time intervals.
No distributional extension at r=0 is used. -/
theorem ab_tail_continuous_separated (k a b : ℝ) (ha : 0 < a) :
    ContinuousOn (xTensorTail k) (Set.Icc a b) := by
  unfold xTensorTail
  apply ContinuousOn.div
  · fun_prop
  · fun_prop
  · intro r hr
    exact pow_ne_zero 5 (ne_of_gt (lt_of_lt_of_le ha hr.1))

/-- A strictly negative kernel on a separated interval gives a genuine
nonzero integrated response, not merely a pointwise certificate. -/
theorem ab_separated_tail_integral_negative (k a b : ℝ) (ha : 0 < a) (hab : a < b)
    (hs : ∀ r ∈ Set.Icc a b, xTensorTail k r < 0) :
    (∫ r in a..b, xTensorTail k r) < 0 := by
  have hc := (ab_tail_continuous_separated k a b ha).neg
  have hi : 0 < (∫ r in a..b, -xTensorTail k r) :=
    intervalIntegral.integral_pos hab hc
      (fun r hr => neg_nonneg.mpr (hs r ⟨hr.1.le, hr.2⟩).le)
      ⟨a,⟨le_rfl,hab.le⟩,neg_pos.mpr (hs a ⟨le_rfl,hab.le⟩)⟩
  rw [intervalIntegral.integral_neg] at hi
  linarith

/-- Zero-momentum integrated response is nonzero for every separated
positive interval. This is an exact reference-sector witness. -/
theorem ab_zero_momentum_integrated_response (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    (∫ r in a..b, xTensorTail 0 r) < 0 := by
  apply ab_separated_tail_integral_negative 0 a b ha hab
  intro r hr
  rw [x_tensor_tail_zero_momentum]
  exact div_neg_of_neg_of_pos (by norm_num) (pow_pos (lt_of_lt_of_le ha hr.1) 5)

/-- A continuous history supported away from the observation time. -/
noncomputable def abHistoryBump (a b r : ℝ) : ℝ := max 0 ((r-a)*(b-r))

theorem ab_history_bump_germ_zero (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    abHistoryBump a b =ᶠ[𝓝 (0:ℝ)] (fun _ => 0) := by
  have h : ∀ᶠ r : ℝ in 𝓝 0, r < a := Iio_mem_nhds ha
  filter_upwards [h] with r hr
  unfold abHistoryBump
  exact max_eq_left (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr.le)
    (sub_nonneg.mpr (lt_trans hr hab).le))

theorem ab_history_bump_positive (a b r : ℝ) (hr : r ∈ Set.Ioo a b) :
    0 < abHistoryBump a b r := by
  unfold abHistoryBump
  exact lt_of_lt_of_le (mul_pos (sub_pos.mpr hr.1) (sub_pos.mpr hr.2)) (le_max_right _ _)

theorem ab_history_response_nonzero (k a b : ℝ) (ha : 0 < a) (hab : a < b)
    (hs : ∀ r ∈ Set.Ioo a b, xTensorTail k r < 0) :
    (∫ r in a..b, xTensorTail k r*abHistoryBump a b r) ≠ 0 := by
  have hc : ContinuousOn (fun r => -(xTensorTail k r*abHistoryBump a b r)) (Set.Icc a b) := by
    apply ContinuousOn.neg
    apply (ab_tail_continuous_separated k a b ha).mul
    unfold abHistoryBump
    fun_prop
  have hi := intervalIntegral.intervalIntegral_pos_of_pos_on
    (hc.intervalIntegrable_of_Icc hab.le)
    (fun r hr => neg_pos.mpr (mul_neg_of_neg_of_pos (hs r hr) (ab_history_bump_positive a b r hr))) hab
  rw [intervalIntegral.integral_neg] at hi
  exact ne_of_lt (by linarith only [hi])

/-- The running Weyl coupling leaves the physically relevant Laplace
scale invariant, so the flat real-mode criterion is scheme covariant. -/
theorem ac_laplace_scale_invariant (b α μ ν : ℝ) (hb : b ≠ 0)
    (hμ : 0 < μ) (hν : 0 < ν) :
    zLaplaceScale b (α+b*Real.log (ν^2/μ^2)) ν = zLaplaceScale b α μ := by
  have hm : μ^2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hμ)
  have hn : ν^2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hν)
  have hq : 0 < ν^2/μ^2 := div_pos (pow_pos hν 2) (pow_pos hμ 2)
  have he : -1-(α+b*Real.log (ν^2/μ^2))/b =
      (-1-α/b) + (-Real.log (ν^2/μ^2)) := by
    field_simp [hb]
    ring
  unfold zLaplaceScale
  rw [he, Real.exp_add, Real.exp_neg, Real.exp_log hq]
  field_simp [hm,hn]

/-- At the critical coupling a real exponential root exists precisely
at the minimum whenever the chosen momentum is below its scale. -/
theorem ac_critical_exponential_root (κ b α μ k : ℝ)
    (hb : 0 < b) (hμ : 0 < μ)
    (hc : 2*κ*b*zLaplaceScale b α μ=1) (hk : k^2 < zLaplaceScale b α μ) :
    ∃ σ : ℝ, 0 < σ ∧ zFlatInverse κ b α μ (-(σ^2+k^2))=0 := by
  let y := zLaplaceScale b α μ
  have hy : 0 < y := z_laplace_scale_positive b α μ hμ
  have hd : 0 < y-k^2 := sub_pos.mpr hk
  refine ⟨Real.sqrt (y-k^2), Real.sqrt_pos.2 hd, ?_⟩
  have he : (Real.sqrt (y-k^2))^2+k^2=y := by
    rw [Real.sq_sqrt hd.le]
    ring
  rw [he, z_flat_inverse_spacelike_factor κ b α μ y (ne_of_gt hb) hμ hy]
  have hz : zLaplaceFactor κ b y y=0 := z_critical_laplace_root κ b y hy hc
  rw [hz, mul_zero, Complex.ofReal_zero]

/-- Large Laplace parameter: the logarithmic response is positive
beyond e times the minimum scale, independent of the critical coupling. -/
theorem ac_large_laplace_positive (κ b ystar y : ℝ) (hκ : 0 < κ) (hb : 0 < b)
    (hs : 0 < ystar) (hy : Real.exp 1*ystar ≤ y) :
    0 < zLaplaceFactor κ b ystar y := by
  have hpos : 0 < y := lt_of_lt_of_le (mul_pos (Real.exp_pos 1) hs) hy
  have hdiv : Real.exp 1 ≤ y/ystar := (le_div_iff₀ hs).2 hy
  have hl := Real.log_le_log (Real.exp_pos 1) hdiv
  rw [Real.log_exp] at hl
  unfold zLaplaceFactor
  have hh : 0 ≤ 2*κ*b*y*(Real.log (y/ystar)-1) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hl)
  linarith

theorem ac_large_momentum_no_real_growth (κ b α μ σ k : ℝ)
    (hκ : 0 < κ) (hb : 0 < b) (hμ : 0 < μ) (hσ : 0 < σ)
    (hk : Real.exp 1*zLaplaceScale b α μ ≤ k^2) :
    zFlatInverse κ b α μ (-(σ^2+k^2)) ≠ 0 := by
  have hy : 0 < σ^2+k^2 := add_pos_of_pos_of_nonneg (pow_pos hσ 2) (sq_nonneg k)
  have hbound : Real.exp 1*zLaplaceScale b α μ ≤ σ^2+k^2 := by
    linarith only [hk, sq_nonneg σ]
  rw [z_flat_inverse_spacelike_factor κ b α μ _ (ne_of_gt hb) hμ hy]
  have hp := ac_large_laplace_positive κ b _ _ hκ hb (z_laplace_scale_positive b α μ hμ) hbound
  exact_mod_cast (mul_ne_zero (div_ne_zero (ne_of_gt hy) (by norm_num : (2:ℝ) ≠ 0)) (ne_of_gt hp))

/-! AD–AF: differentiable Ward paths, global rational cover certificates,
and real exponential roots of the flat reference symbol. -/

/-- Actual derivative of the coordinate Ward residual along a differentiable
family of arrays. This does not construct the renormalized QFT tensor. -/
theorem ad_ward_path_derivative {ι : Type*} [Fintype ι]
    (P G : ℝ → ι → ι → ι → ℝ) (T : ℝ → ι → ι → ℝ)
    (dP dG : ι → ι → ι → ℝ) (dT : ι → ι → ℝ) (s : ℝ) (j : ι)
    (hp : ∀ i l m, HasDerivAt (fun e => P e i l m) (dP i l m) s)
    (hg : ∀ i l m, HasDerivAt (fun e => G e i l m) (dG i l m) s)
    (ht : ∀ i l, HasDerivAt (fun e => T e i l) (dT i l) s) :
    HasDerivAt (fun e => yDivergenceJet (P e) (G e) (T e) j)
      ((∑ i, dP i i j) + ∑ i, ∑ l,
        ((dG i i l*T s l j+G s i i l*dT l j)-
         (dG l i j*T s i l+G s l i j*dT i l))) s := by
  unfold yDivergenceJet
  apply HasDerivAt.add
  · apply HasDerivAt.fun_sum
    intro i hi
    exact hp i i j
  · apply HasDerivAt.fun_sum
    intro i hi
    apply HasDerivAt.fun_sum
    intro l hl
    have hh := ((hg i i l).mul (ht l j)).sub ((hg l i j).mul (ht i l))
    have he : ((fun e => G e i i l) * (fun e => T e l j) -
        (fun e => G e l i j) * (fun e => T e i l)) =
        (fun e => G e i i l * T e l j - G e l i j * T e i l) := by
      funext e
      rfl
    rw [he] at hh
    simpa only [add_comm, mul_comm] using hh

/-- Conservation of the exact family implies the linearized Ward equation. -/
theorem ad_conserved_family_linearized {ι : Type*} [Fintype ι]
    (P G : ℝ → ι → ι → ι → ℝ) (T : ℝ → ι → ι → ℝ)
    (dP dG : ι → ι → ι → ℝ) (dT : ι → ι → ℝ) (s : ℝ) (j : ι)
    (hp : ∀ i l m, HasDerivAt (fun e => P e i l m) (dP i l m) s)
    (hg : ∀ i l m, HasDerivAt (fun e => G e i l m) (dG i l m) s)
    (ht : ∀ i l, HasDerivAt (fun e => T e i l) (dT i l) s)
    (hc : ∀ e, yDivergenceJet (P e) (G e) (T e) j = 0) :
    (∑ i, dP i i j) + ∑ i, ∑ l,
      ((dG i i l*T s l j+G s i i l*dT l j)-
       (dG l i j*T s i l+G s l i j*dT i l)) = 0 := by
  have h := ad_ward_path_derivative P G T dP dG dT s j hp hg ht
  have he : (fun e => yDivergenceJet (P e) (G e) (T e) j) = (fun _ => (0:ℝ)) := funext hc
  rw [he] at h
  exact h.unique (hasDerivAt_const s (0:ℝ))

/-- A global rational square is impossible, including denominators of
arbitrary polynomial degree. -/
theorem ae_no_rational_cover_square (A B K : ℂ) (P Q : Polynomial ℂ)
    (h : A ≠ 0 ∨ B ≠ 0) (hq : Q ≠ 0) :
    Polynomial.X*P^2 ≠ aaCoverNumerator A B K*Q^2 := by
  intro he
  exact hq (aa_cover_norm_trivial A B K P Q h he).2

/-- The rational square cannot even agree on infinitely many base points. -/
theorem ae_no_rational_square_on_infinite_set (A B K : ℂ) (P Q : Polynomial ℂ)
    (h : A ≠ 0 ∨ B ≠ 0) (hq : Q ≠ 0)
    (hi : {t : ℂ | t*(P.eval t)^2=(aaCoverNumerator A B K).eval t*(Q.eval t)^2}.Infinite) : False := by
  let R := Polynomial.X*P^2-aaCoverNumerator A B K*Q^2
  have hr : {t : ℂ | R.IsRoot t}.Infinite := by
    apply hi.mono
    intro t ht
    change t*(P.eval t)^2=(aaCoverNumerator A B K).eval t*(Q.eval t)^2 at ht
    change R.eval t=0
    simp only [R, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    exact sub_eq_zero.mpr ht
  exact ae_no_rational_cover_square A B K P Q h hq
    (sub_eq_zero.mp (Polynomial.eq_zero_of_infinite_isRoot R hr))

/-- Transfer a rational identity (with a common denominator) from infinitely
many regular base points to both sheets, at every regular point. -/
theorem ae_rational_identity_transfer (A B K : ℂ) (P Q S : Polynomial ℂ)
    (h : A ≠ 0 ∨ B ≠ 0)
    (hi : {t : ℂ | ∃ z : ℂ, t*z^2=(aaCoverNumerator A B K).eval t ∧
       S.eval t ≠ 0 ∧ (P.eval t+z*Q.eval t)/S.eval t=0}.Infinite) :
    ∀ t z : ℂ, (P.eval t+z*Q.eval t)/S.eval t=0 := by
  have hj : {t : ℂ | ∃ z : ℂ, t*z^2=(aaCoverNumerator A B K).eval t ∧
      P.eval t+z*Q.eval t=0}.Infinite := by
    apply hi.mono
    intro t ht
    obtain ⟨z,hz,hs,he⟩ := ht
    exact ⟨z,hz,(div_eq_zero_iff.mp he).resolve_right hs⟩
  obtain ⟨hp,hq⟩ := aa_global_cover_identity A B K P Q h hj
  intro t z
  simp [hp,hq]

/-- Continuous dispersion function on every strictly positive interval. -/
theorem af_laplace_continuous_positive (κ b ystar a c : ℝ) (ha : 0 < a) (hs : 0 < ystar) :
    ContinuousOn (zLaplaceFactor κ b ystar) (Set.Icc a c) := by
  unfold zLaplaceFactor
  apply continuousOn_const.add
  apply (continuousOn_const.mul continuousOn_id).mul
  apply ContinuousOn.sub
  · apply ContinuousOn.log
    · exact continuousOn_id.div_const ystar
    · intro y hy
      exact ne_of_gt (div_pos (lt_of_lt_of_le ha hy.1) hs)
  · exact continuousOn_const

/-- Supercritical coupling gives a root strictly above the minimum, below
exp(1) times its location. No asymptotic or numerical root finder is used. -/
theorem af_supercritical_upper_root (κ b ystar : ℝ) (hκ : 0 < κ) (hb : 0 < b)
    (hs : 0 < ystar) (hc : 1 < 2*κ*b*ystar) :
    ∃ y : ℝ, ystar < y ∧ y < Real.exp 1*ystar ∧ zLaplaceFactor κ b ystar y=0 := by
  have hneg : zLaplaceFactor κ b ystar ystar < 0 := by
    rw [z_laplace_minimum_attained κ b ystar hs]
    linarith
  have he : 1 < Real.exp (1:ℝ) := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by norm_num)
  have hab : ystar < Real.exp 1*ystar := by
    nlinarith [mul_pos (sub_pos.mpr he) hs]
  have hpos := ac_large_laplace_positive κ b ystar (Real.exp 1*ystar) hκ hb hs le_rfl
  obtain ⟨y,hy,hzero⟩ := intermediate_value_Icc hab.le
    (af_laplace_continuous_positive κ b ystar ystar (Real.exp 1*ystar) hs hs)
    (show (0:ℝ) ∈ Set.Icc (zLaplaceFactor κ b ystar ystar)
      (zLaplaceFactor κ b ystar (Real.exp 1*ystar)) from ⟨hneg.le,hpos.le⟩)
  refine ⟨y,lt_of_le_of_ne hy.1 ?_,lt_of_le_of_ne hy.2 ?_,hzero⟩
  · intro h
    rw [← h] at hzero
    exact (ne_of_lt hneg) hzero
  · intro h
    rw [h] at hzero
    exact (ne_of_gt hpos) hzero

/-- Exact existence threshold for real positive growth rates at momenta
strictly below the minimum scale, for the specified flat reference symbol. -/
theorem af_low_momentum_growth_iff (κ b α μ k : ℝ)
    (hκ : 0 < κ) (hb : 0 < b) (hμ : 0 < μ)
    (hk : k^2 < zLaplaceScale b α μ) :
    (∃ σ : ℝ, 0 < σ ∧ zFlatInverse κ b α μ (-(σ^2+k^2))=0) ↔
      1 ≤ 2*κ*b*zLaplaceScale b α μ := by
  constructor
  · rintro ⟨σ,hσ,he⟩
    by_contra hn
    exact (z_no_real_exponential_tensor_root κ b α μ σ k hκ hb hμ hσ (lt_of_not_ge hn)) he
  · intro hc
    rcases lt_or_eq_of_le hc with hs | he
    · obtain ⟨y,hy,_,hz⟩ := af_supercritical_upper_root κ b (zLaplaceScale b α μ)
        hκ hb (z_laplace_scale_positive b α μ hμ) hs
      have hd : 0 < y-k^2 := sub_pos.mpr (lt_trans hk hy)
      refine ⟨Real.sqrt (y-k^2),Real.sqrt_pos.2 hd,?_⟩
      have hsum : (Real.sqrt (y-k^2))^2+k^2=y := by
        rw [Real.sq_sqrt hd.le]
        ring
      rw [hsum,z_flat_inverse_spacelike_factor κ b α μ y (ne_of_gt hb) hμ
        (lt_trans (z_laplace_scale_positive b α μ hμ) hy),hz,mul_zero,Complex.ofReal_zero]
    · exact ac_critical_exponential_root κ b α μ k hb hμ he.symm hk

/-! AG. Polynomial jet recurrence for the global spectral obstruction.
Use w=t*z; w²=t*N(t), so no Laurent polynomial normal forms are needed.
The theorem excludes all stationary weighted equations in the precise
algebraic jet representation. The chain-rule bridge below makes the
representation actual on a regular complex-time trajectory. -/

abbrev agPair := Polynomial ℂ × Polynomial ℂ

noncomputable def agEval (F : agPair) (t w : ℂ) : ℂ := F.1.eval t+w*F.2.eval t

noncomputable def agScale (H : Polynomial ℂ) (F : agPair) : agPair := (H*F.1,H*F.2)

noncomputable def agMul (M : Polynomial ℂ) (F G : agPair) : agPair :=
  (F.1*G.1+M*F.2*G.2,F.1*G.2+F.2*G.1)

noncomputable def agDelta (M S R : Polynomial ℂ) (F : agPair) : agPair :=
  (S*M*F.2.derivative+R*F.2,S*F.1.derivative)

noncomputable def agNext (M H S R : Polynomial ℂ) (n : ℕ) (F : agPair) : agPair :=
  agScale H (agDelta M S R F) -
    agScale (Polynomial.C (2*(n:ℂ)+1)) (agMul M (0,H.derivative*S) F)

noncomputable def agNum (M H S R : Polynomial ℂ) (F : agPair) : ℕ → agPair
  | 0 => F
  | n+1 => agNext M H S R n (agNum M H S R F n)

noncomputable def agMon (M H S R : Polynomial ℂ) (F : agPair) : List ℕ → agPair
  | [] => (1,0)
  | j::js => agMul M (agNum M H S R F j) (agMon M H S R F js)

def agWeight (js : List ℕ) : ℕ := js.length+2*js.sum

theorem ag_eval_add (F G : agPair) (t w : ℂ) :
    agEval (F+G) t w=agEval F t w+agEval G t w := by
  change (F.1+G.1).eval t+w*(F.2+G.2).eval t=_
  simp only [Polynomial.eval_add,agEval]
  ring

theorem ag_eval_sub (F G : agPair) (t w : ℂ) :
    agEval (F-G) t w=agEval F t w-agEval G t w := by
  change (F.1-G.1).eval t+w*(F.2-G.2).eval t=_
  simp only [Polynomial.eval_sub,agEval]
  ring

theorem ag_eval_scale (H : Polynomial ℂ) (F : agPair) (t w : ℂ) :
    agEval (agScale H F) t w=H.eval t*agEval F t w := by
  simp only [agEval,agScale,Polynomial.eval_mul]
  ring

theorem ag_eval_mul (M : Polynomial ℂ) (F G : agPair) (t w : ℂ)
    (hw : w^2=M.eval t) :
    agEval (agMul M F G) t w=agEval F t w*agEval G t w := by
  simp only [agEval,agMul,Polynomial.eval_add,Polynomial.eval_mul]
  linear_combination -(F.2.eval t)*(G.2.eval t)*hw

theorem ag_eval_sum {ι : Type*} (s : Finset ι) (F : ι → agPair) (t w : ℂ) :
    agEval (∑ i ∈ s, F i) t w=∑ i ∈ s, agEval (F i) t w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [agEval]
  | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,ag_eval_add,ih]

/-- Global identity transfer for the polynomial coordinate w=t*z. -/
theorem ag_global_pair_identity (A B K : ℂ) (F : agPair)
    (h : A ≠ 0 ∨ B ≠ 0)
    (hi : {t : ℂ | ∃ w : ℂ, t ≠ 0 ∧ w^2=t*(aaCoverNumerator A B K).eval t ∧
      agEval F t w=0}.Infinite) : F=(0,0) := by
  have he : {t : ℂ | ∃ z : ℂ, t*z^2=(aaCoverNumerator A B K).eval t ∧
      F.1.eval t+z*(Polynomial.X*F.2).eval t=0}.Infinite := by
    apply hi.mono
    intro t ht
    obtain ⟨w,ht0,hw,hf⟩ := ht
    refine ⟨w/t,?_,?_⟩
    · have hdiv : w^2/t=(aaCoverNumerator A B K).eval t := by
        apply (div_eq_iff ht0).2
        linear_combination hw
      calc
        t*(w/t)^2=w^2/t := by
          field_simp [ht0]
        _ = _ := hdiv
    · rw [Polynomial.eval_mul,Polynomial.eval_X]
      have hwt : w/t*t=w := div_mul_cancel₀ _ ht0
      calc
        F.1.eval t+w/t*(t*F.2.eval t) = F.1.eval t+(w/t*t)*F.2.eval t := by ring
        _ = 0 := by rw [hwt]; exact hf
  obtain ⟨hp,hq⟩ := aa_global_cover_identity A B K F.1 (Polynomial.X*F.2) h he
  exact Prod.ext hp ((mul_eq_zero.mp hq).resolve_left Polynomial.X_ne_zero)

/-- The principal numerator at a simple pole cannot vanish at any order.
The factor H' S w is the scaled derivative of the denominator. -/
theorem ag_collision_jet_nonzero (M H S R : Polynomial ℂ) (F : agPair) (t w : ℂ)
    (hw : w^2=M.eval t) (hh : H.eval t=0)
    (hd : H.derivative.eval t*S.eval t*w ≠ 0) (hf : agEval F t w ≠ 0) (n : ℕ) :
    agEval (agNum M H S R F n) t w ≠ 0 := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    simp only [agNum,agNext,ag_eval_sub,ag_eval_scale,ag_eval_mul M _ _ t w hw,hh,
      zero_mul,zero_sub,Polynomial.eval_C]
    have he : agEval (0,H.derivative*S) t w = H.derivative.eval t*S.eval t*w := by
      simp [agEval,Polynomial.eval_mul]
      ring
    rw [he]
    have hn : (2*(n:ℂ)+1) ≠ 0 := by exact_mod_cast (show 2*n+1 ≠ 0 by omega)
    exact neg_ne_zero.mpr (mul_ne_zero hn (mul_ne_zero hd ih))

theorem ag_weight_gap (N : ℕ) (js : List ℕ)
    (hw : (js.length=0 ∧ js.sum=0) ∨ (js.length=1 ∧ js.sum<N) ∨
      (2≤js.length ∧ 2*js.length+js.sum≤2+N)) : agWeight js<2*N+1 := by
  unfold agWeight
  omega

/-- All lower terms vanish when the weighted differential equation is
cleared by H^(2*N+1) and evaluated at the collision. -/
noncomputable def agCleared {ι : Type*} (M H S R : Polynomial ℂ) (F : agPair)
    (N : ℕ) (s : Finset ι) (js : ι → List ℕ) (c : ι → ℂ) : agPair :=
  agNum M H S R F N + ∑ i ∈ s,
    agScale (Polynomial.C (c i)*H^(2*N+1-agWeight (js i)))
      (agMon M H S R F (js i))

theorem ag_cleared_collision_nonzero {ι : Type*} (M H S R : Polynomial ℂ) (F : agPair)
    (N : ℕ) (s : Finset ι) (js : ι → List ℕ) (c : ι → ℂ) (t w : ℂ)
    (hw : w^2=M.eval t) (hh : H.eval t=0)
    (hd : H.derivative.eval t*S.eval t*w ≠ 0) (hf : agEval F t w ≠ 0)
    (hweight : ∀ i ∈ s, (js i).length=0 ∧ (js i).sum=0 ∨
      (js i).length=1 ∧ (js i).sum<N ∨
      2≤(js i).length ∧ 2*(js i).length+(js i).sum≤2+N) :
    agEval (agCleared M H S R F N s js c) t w ≠ 0 := by
  unfold agCleared
  rw [ag_eval_add,ag_eval_sum]
  have hs : (∑ i ∈ s, agEval (agScale (Polynomial.C (c i)*H^(2*N+1-agWeight (js i)))
      (agMon M H S R F (js i))) t w)=0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hp : 2*N+1-agWeight (js i) ≠ 0 := by
      have h := ag_weight_gap N (js i) (hweight i hi)
      omega
    rw [ag_eval_scale,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,hh,zero_pow hp,
      mul_zero,zero_mul]
  rw [hs,add_zero]
  exact ag_collision_jet_nonzero M H S R F t w hw hh hd hf N

/-- Global weighted-polynomial obstruction on the actual double cover.
This is a polynomial identity proof, independent of any global time chart. -/
theorem ag_global_weighted_obstruction {ι : Type*} (A B K : ℂ)
    (H S R : Polynomial ℂ) (F : agPair) (N : ℕ) (s : Finset ι)
    (js : ι → List ℕ) (c : ι → ℂ) (t0 w0 : ℂ)
    (hAB : A ≠ 0 ∨ B ≠ 0)
    (hw : w0^2=t0*(aaCoverNumerator A B K).eval t0) (hh : H.eval t0=0)
    (hd : H.derivative.eval t0*S.eval t0*w0 ≠ 0) (hf : agEval F t0 w0 ≠ 0)
    (hweight : ∀ i ∈ s, (js i).length=0 ∧ (js i).sum=0 ∨
      (js i).length=1 ∧ (js i).sum<N ∨
      2≤(js i).length ∧ 2*(js i).length+(js i).sum≤2+N) :
    ¬ {t : ℂ | ∃ w : ℂ, t ≠ 0 ∧ w^2=t*(aaCoverNumerator A B K).eval t ∧
      agEval (agCleared (Polynomial.X*aaCoverNumerator A B K) H S R F N s js c) t w=0}.Infinite := by
  intro hi
  let M := Polynomial.X*aaCoverNumerator A B K
  have hm : w0^2=M.eval t0 := by simpa [M,Polynomial.eval_mul,Polynomial.eval_X] using hw
  have hn := ag_cleared_collision_nonzero M H S R F N s js c t0 w0 hm hh hd hf hweight
  have he := ag_global_pair_identity A B K (agCleared M H S R F N s js c) hAB hi
  rw [he] at hn
  exact hn (by simp [agEval])

/-- Physical cleared denominator and numerator. D=4gC. -/
noncomputable def agH (D : ℂ) : Polynomial ℂ :=
  Polynomial.X*(Polynomial.X^2-Polynomial.C D)
noncomputable def agS (D : ℂ) : Polynomial ℂ :=
  Polynomial.C 2*Polynomial.X*(Polynomial.X^2+Polynomial.C D)
noncomputable def agR (D A B K : ℂ) : Polynomial ℂ :=
  Polynomial.X*(Polynomial.X^2+Polynomial.C D)*
    (Polynomial.C (3*A)*Polynomial.X^2-Polynomial.C (2*K)*Polynomial.X+Polynomial.C B)
noncomputable def agF (b g D : ℂ) : agPair :=
  (Polynomial.C (1/(2*b*g))*(Polynomial.X^2+Polynomial.C D)*(Polynomial.X^2-Polynomial.C D)+
    Polynomial.C (1/(2*g))*(Polynomial.X^4+Polynomial.C (D^2)),0)

theorem ag_physical_collision_data (b g D t w : ℂ)
    (hg : g ≠ 0) (hD : D ≠ 0) (ht : t ≠ 0) (hw : w ≠ 0) (he : t^2=D) :
    (agH D).eval t=0 ∧ (agH D).derivative.eval t*(agS D).eval t*w ≠ 0 ∧
      agEval (agF b g D) t w ≠ 0 := by
  have hH : (agH D).eval t=0 := by simp [agH,he]
  have hHd : (agH D).derivative.eval t=2*D := by
    simp [agH,Polynomial.derivative_mul,Polynomial.derivative_sub,Polynomial.derivative_pow,he]
    linear_combination 2*he
  have hS : (agS D).eval t=4*t*D := by simp [agS,he]; ring
  have hF : agEval (agF b g D) t w=D^2/g := by
    have h4 : t^4=D^2 := by calc
      t^4=(t^2)^2 := by ring
      _=D^2 := by rw [he]
    simp [agEval,agF,he,h4]
    field_simp [hg]
    ring
  refine ⟨hH,?_,?_⟩
  · rw [hHd,hS]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hD)
      (mul_ne_zero (mul_ne_zero (by norm_num) ht) hD)) hw
  · rw [hF]
    exact div_ne_zero (pow_ne_zero 2 hD) hg

/-- Algebraic relation between the physical conic and the polynomial cover. -/
theorem ag_physical_cover (b g C K u W t z : ℂ)
    (hb : b ≠ 0) (hg : g ≠ 0) (ht : t ≠ 0)
    (he : t=W+b*u) (hc : W^2=b^2*u^2-4*g*C) (hz : W=2*g*(z^2+K)-u) :
    (t*z)^2=t*(aaCoverNumerator ((b+1)/(4*g*b)) ((1-b)*C/b) K).eval t := by
  have h := v_double_cover_equation b g C K u W t z hb hg ht he hc hz
  rw [aa_cover_numerator_eval]
  rw [mul_pow,h]
  field_simp [hb,hg,ht]
  ring

/-- Actual physical ordinary collision gives the polynomial obstruction.
All parameters and the pole witness are derived, not freely selected. -/
theorem ag_physical_global_obstruction {ι : Type*} (b g L C K : ℂ)
    (hb : b ≠ 0) (hg : g ≠ 0) (hC : C ≠ 0) (hb2 : b^2=1-4*g*L)
    (N : ℕ) (s : Finset ι) (js : ι → List ℕ) (c : ι → ℂ)
    (hweight : ∀ i ∈ s, (js i).length=0 ∧ (js i).sum=0 ∨
      (js i).length=1 ∧ (js i).sum<N ∨
      2≤(js i).length ∧ 2*(js i).length+(js i).sum≤2+N) :
    let A := (b+1)/(4*g*b)
    let B := (1-b)*C/b
    let D := 4*g*C
    let M := Polynomial.X*aaCoverNumerator A B K
    ¬ {t : ℂ | ∃ w : ℂ, t ≠ 0 ∧ w^2=t*(aaCoverNumerator A B K).eval t ∧
      agEval (agCleared M (agH D) (agS D) (agR D A B K) (agF b g D) N s js c) t w=0}.Infinite := by
  dsimp
  have hd : 1-4*g*L ≠ 0 := by rw [← hb2]; exact pow_ne_zero 2 hb
  obtain ⟨u,z,hu,hz,hcon,hW⟩ := u_ordinary_complex_collision_exists g L C K hg hC hd
  have hc := r_complex_centered g L C K u z hcon
  rw [hW,← hb2] at hc
  have ht2 : (b*u)^2=4*g*C := by linear_combination -hc
  have ht : b*u ≠ 0 := mul_ne_zero hb hu
  have hw : (b*u)*z ≠ 0 := mul_ne_zero ht hz
  have hD : 4*g*C ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hg) hC
  have hcover := ag_physical_cover b g C K u 0 (b*u) z hb hg ht (by ring)
    hc hW.symm
  obtain ⟨hH,hder,hF⟩ := ag_physical_collision_data b g (4*g*C) (b*u) ((b*u)*z) hg hD ht hw ht2
  exact ag_global_weighted_obstruction _ _ _ _ _ _ _ N s js c (b*u) ((b*u)*z)
    (v_cover_pole_coefficient_nonzero b g C hb hg hC) hcover hH hder hF hweight

/-! Actual derivatives of the polynomial-jet representation. The independent
variable is real time, with complex-valued curve coordinates. -/

noncomputable def agRational (H : Polynomial ℂ) (F : agPair) (m : ℕ) (t w : ℂ) : ℂ :=
  agEval F t w/(H.eval t)^m

/-- Chain rule for the polynomial pair on the real time axis. -/
theorem ag_pair_path_derivative (M H S R : Polynomial ℂ) (F : agPair)
    (t w : ℝ → ℂ) (r : ℝ) (dt dw : ℂ)
    (ht : HasDerivAt t dt r) (hw : HasDerivAt w dw r)
    (hcover : (w r)^2=M.eval (t r)) (hH : H.eval (t r) ≠ 0)
    (hdt : H.eval (t r)*dt=S.eval (t r)*w r)
    (hdw : H.eval (t r)*dw=R.eval (t r)) :
    HasDerivAt (fun x => agEval F (t x) (w x))
      (agEval (agDelta M S R F) (t r) (w r)/H.eval (t r)) r := by
  have hp : HasDerivAt (fun x => F.1.eval (t x)) (F.1.derivative.eval (t r)*dt) r :=
    (F.1.hasDerivAt (t r)).comp r ht
  have hq : HasDerivAt (fun x => F.2.eval (t x)) (F.2.derivative.eval (t r)*dt) r :=
    (F.2.hasDerivAt (t r)).comp r ht
  have hh := hp.add (hw.mul hq)
  have he : (fun x => F.1.eval (t x))+w*(fun x => F.2.eval (t x)) =
      (fun x => agEval F (t x) (w x)) := by funext x; rfl
  rw [he] at hh
  apply hh.congr_deriv
  simp [agEval,agDelta,Polynomial.eval_add,Polynomial.eval_mul]
  have hdt' : dt=S.eval (t r)*w r/H.eval (t r) := by
    apply (eq_div_iff hH).2
    linear_combination hdt
  have hdw' : dw=R.eval (t r)/H.eval (t r) := by
    apply (eq_div_iff hH).2
    linear_combination hdw
  rw [hdt',hdw',← hcover]
  field_simp [hH]
  ring

/-- Scalar quotient rule with the common denominator advanced by two
powers at every time derivative. -/
theorem ag_quotient_step_algebra (h a b p : ℂ) (n : ℕ) (hh : h ≠ 0) :
    ((a/h)*h^(2*n+1)-p*((2*(n:ℂ)+1)*h^(2*n)*(b/h)))/(h^(2*n+1))^2 =
      (h*a-(2*(n:ℂ)+1)*b*p)/h^(2*(n+1)+1) := by
  rw [show 2*(n+1)+1=2*n+1+2 by omega,pow_add h (2*n+1) 2,pow_succ h (2*n)]
  field_simp [hh,pow_ne_zero (2*n) hh]

/-- One actual time derivative is exactly the recursive polynomial jet. -/
theorem ag_rational_path_derivative (M H S R : Polynomial ℂ) (F : agPair)
    (t w : ℝ → ℂ) (r : ℝ) (dt dw : ℂ) (n : ℕ)
    (ht : HasDerivAt t dt r) (hw : HasDerivAt w dw r)
    (hcover : (w r)^2=M.eval (t r)) (hH : H.eval (t r) ≠ 0)
    (hdt : H.eval (t r)*dt=S.eval (t r)*w r)
    (hdw : H.eval (t r)*dw=R.eval (t r)) :
    HasDerivAt (fun x => agRational H F (2*n+1) (t x) (w x))
      (agRational H (agNext M H S R n F) (2*(n+1)+1) (t r) (w r)) r := by
  have hp := ag_pair_path_derivative M H S R F t w r dt dw ht hw hcover hH hdt hdw
  have hh : HasDerivAt (fun x => H.eval (t x)) (H.derivative.eval (t r)*dt) r :=
    (H.hasDerivAt (t r)).comp r ht
  have hpow := hh.pow (2*n+1)
  have h := hp.div hpow (pow_ne_zero (2*n+1) hH)
  have he : (fun x => agEval F (t x) (w x))/(fun x => H.eval (t x))^(2*n+1) =
      (fun x => agRational H F (2*n+1) (t x) (w x)) := by funext x; rfl
  rw [he] at h
  apply h.congr_deriv
  have hdt' : dt=S.eval (t r)*w r/H.eval (t r) := by
    apply (eq_div_iff hH).2
    linear_combination hdt
  have hder : H.derivative.eval (t r)*dt=
      (H.derivative.eval (t r)*S.eval (t r)*w r)/H.eval (t r) := by
    rw [hdt']
    ring
  have ha : agEval (0,H.derivative*S) (t r) (w r)=H.derivative.eval (t r)*S.eval (t r)*w r := by
    simp [agEval,Polynomial.eval_mul]
    ring
  have hidx : 2*n+1-1=2*n := by omega
  have hcast : ((2*n+1:ℕ):ℂ)=2*(n:ℂ)+1 := by
    push_cast
    rfl
  simp only [Pi.pow_apply,agRational,agNext,ag_eval_sub,ag_eval_scale,
    ag_eval_mul M _ _ (t r) (w r) hcover,Polynomial.eval_C,ha,hder,hidx,hcast]
  simpa only [mul_assoc] using (ag_quotient_step_algebra (H.eval (t r))
    (agEval (agDelta M S R F) (t r) (w r))
    (H.derivative.eval (t r)*S.eval (t r)*w r)
    (agEval F (t r) (w r)) n hH)

noncomputable def agActual (V : ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0 => V
  | n+1 => deriv (agActual V n)

/-- Actual iterated derivatives on an open regular time domain. -/
theorem ag_actual_jets (M H S R : Polynomial ℂ) (F : agPair)
    (t w V : ℝ → ℂ) (U : Set ℝ) (hU : IsOpen U)
    (hcover : ∀ r ∈ U, (w r)^2=M.eval (t r))
    (hH : ∀ r ∈ U, H.eval (t r) ≠ 0)
    (ht : ∀ r ∈ U, HasDerivAt t (S.eval (t r)*w r/H.eval (t r)) r)
    (hw : ∀ r ∈ U, HasDerivAt w (R.eval (t r)/H.eval (t r)) r)
    (hV : ∀ r ∈ U, V r=agRational H F 1 (t r) (w r)) (n : ℕ) :
    ∀ r ∈ U, agActual V n r=agRational H (agNum M H S R F n) (2*n+1) (t r) (w r) := by
  induction n with
  | zero => exact hV
  | succ n ih =>
    intro r hr
    have hdt : H.eval (t r)*(S.eval (t r)*w r/H.eval (t r))=S.eval (t r)*w r := by
      field_simp [hH r hr]
    have hdw : H.eval (t r)*(R.eval (t r)/H.eval (t r))=R.eval (t r) := by
      field_simp [hH r hr]
    have hd := ag_rational_path_derivative M H S R (agNum M H S R F n) t w r _ _ n
      (ht r hr) (hw r hr) (hcover r hr) (hH r hr) hdt hdw
    have he : agActual V n =ᶠ[𝓝 r]
        (fun x => agRational H (agNum M H S R F n) (2*n+1) (t x) (w x)) := by
      filter_upwards [hU.mem_nhds hr] with x hx
      exact ih x hx
    exact (hd.congr_of_eventuallyEq he).deriv

noncomputable def agActualMon (V : ℝ → ℂ) : List ℕ → ℝ → ℂ
  | [] => fun _ => 1
  | j::js => fun r => agActual V j r*agActualMon V js r

theorem ag_actual_monomial (M H S R : Polynomial ℂ) (F : agPair) (V : ℝ → ℂ)
    (r : ℝ) (t w : ℂ) (hw : w^2=M.eval t)
    (hj : ∀ n, agActual V n r=agRational H (agNum M H S R F n) (2*n+1) t w)
    (js : List ℕ) :
    agActualMon V js r=agRational H (agMon M H S R F js) (agWeight js) t w := by
  induction js with
  | nil => simp [agActualMon,agRational,agMon,agEval,agWeight]
  | cons j js ih =>
    change agActual V j r*agActualMon V js r= _
    rw [hj,ih]
    have he : agWeight (j::js)=2*j+1+agWeight js := by simp [agWeight]; omega
    rw [he]
    simp only [agRational,agMon,ag_eval_mul M _ _ t w hw,pow_add]
    exact div_mul_div_comm _ _ _ _

/-- Clearing the denominator of an actual stationary equation gives the
polynomial pair used in the global obstruction, not a new hypothesis. -/
theorem ag_clear_actual_equation {ι : Type*} (M H S R : Polynomial ℂ) (F : agPair)
    (V : ℝ → ℂ) (r : ℝ) (t w : ℂ) (N : ℕ) (s : Finset ι)
    (js : ι → List ℕ) (c : ι → ℂ)
    (hw : w^2=M.eval t) (hh : H.eval t ≠ 0)
    (hj : ∀ n, agActual V n r=agRational H (agNum M H S R F n) (2*n+1) t w)
    (hweight : ∀ i ∈ s, (js i).length=0 ∧ (js i).sum=0 ∨
      (js i).length=1 ∧ (js i).sum<N ∨
      2≤(js i).length ∧ 2*(js i).length+(js i).sum≤2+N)
    (he : agActual V N r+∑ i ∈ s,c i*agActualMon V (js i) r=0) :
    agEval (agCleared M H S R F N s js c) t w=0 := by
  have h := congrArg (fun q : ℂ => (H.eval t)^(2*N+1)*q) he
  change (H.eval t)^(2*N+1)*(agActual V N r+∑ i ∈ s,c i*agActualMon V (js i) r)=_ at h
  rw [mul_add,Finset.mul_sum,mul_zero,hj] at h
  have hlead : (H.eval t)^(2*N+1)*agRational H (agNum M H S R F N) (2*N+1) t w =
      agEval (agNum M H S R F N) t w := by
    unfold agRational
    field_simp [pow_ne_zero (2*N+1) hh]
  rw [hlead] at h
  unfold agCleared
  rw [ag_eval_add,ag_eval_sum]
  have hsum : (∑ i ∈ s, agEval (agScale (Polynomial.C (c i)*H^(2*N+1-agWeight (js i)))
      (agMon M H S R F (js i))) t w)=
      ∑ i ∈ s, (H.eval t)^(2*N+1)*(c i*agActualMon V (js i) r) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [ag_eval_scale,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,
      ag_actual_monomial M H S R F V r t w hw hj]
    unfold agRational
    have hle := (ag_weight_gap N (js i) (hweight i hi)).le
    have hpow : (H.eval t)^(2*N+1)=(H.eval t)^(2*N+1-agWeight (js i))*(H.eval t)^(agWeight (js i)) := by
      rw [← pow_add,Nat.sub_add_cancel hle]
    rw [hpow]
    field_simp [pow_ne_zero (agWeight (js i)) hh]
  rw [hsum]
  exact h

/-- Physical global weighted obstruction on real time trajectories of the
reduced polynomial vector field. Infinite image and regularity refer to
one nonstationary open interval, not to the collision itself. -/
theorem ag_global_time_equation_obstruction {ι : Type*} (b g L C K : ℂ)
    (hb : b ≠ 0) (hg : g ≠ 0) (hC : C ≠ 0) (hb2 : b^2=1-4*g*L)
    (t w V : ℝ → ℂ) (U : Set ℝ) (hU : IsOpen U)
    (N : ℕ) (s : Finset ι) (js : ι → List ℕ) (c : ι → ℂ)
    (hweight : ∀ i ∈ s, (js i).length=0 ∧ (js i).sum=0 ∨
      (js i).length=1 ∧ (js i).sum<N ∨
      2≤(js i).length ∧ 2*(js i).length+(js i).sum≤2+N)
    (hi : (Set.range (fun r : U => t r)).Infinite)
    (hreg : ∀ r ∈ U, t r ≠ 0 ∧ (agH (4*g*C)).eval (t r) ≠ 0)
    (hcover : ∀ r ∈ U, (w r)^2=t r*(aaCoverNumerator ((b+1)/(4*g*b)) ((1-b)*C/b) K).eval (t r))
    (ht : ∀ r ∈ U, HasDerivAt t ((agS (4*g*C)).eval (t r)*w r/(agH (4*g*C)).eval (t r)) r)
    (hw : ∀ r ∈ U, HasDerivAt w ((agR (4*g*C) ((b+1)/(4*g*b)) ((1-b)*C/b) K).eval (t r)/(agH (4*g*C)).eval (t r)) r)
    (hV : ∀ r ∈ U, V r=agRational (agH (4*g*C)) (agF b g (4*g*C)) 1 (t r) (w r)) :
    ¬ ∀ r ∈ U, agActual V N r+∑ i ∈ s,c i*agActualMon V (js i) r=0 := by
  intro he
  let A := (b+1)/(4*g*b)
  let B := (1-b)*C/b
  let D := 4*g*C
  let M := Polynomial.X*aaCoverNumerator A B K
  let H := agH D
  let S := agS D
  let R := agR D A B K
  let F := agF b g D
  have hm : ∀ r ∈ U, (w r)^2=M.eval (t r) := by
    intro r hr
    simpa [M,Polynomial.eval_mul,Polynomial.eval_X,A,B] using hcover r hr
  have hH : ∀ r ∈ U, H.eval (t r) ≠ 0 := fun r hr => (hreg r hr).2
  have hj := ag_actual_jets M H S R F t w V U hU hm hH ht hw hV
  apply ag_physical_global_obstruction b g L C K hb hg hC hb2 N s js c hweight
  apply hi.mono
  intro x hx
  obtain ⟨r,rfl⟩ := hx
  exact ⟨w r,(hreg r r.property).1,hcover r r.property,
    ag_clear_actual_equation M H S R F V r (t r) (w r) N s js c
      (hm r r.property) (hH r r.property) (fun n => hj n r r.property) hweight (he r r.property)⟩

/-! Connection to the original reduced FLRW profile. No complex-time
analytic continuation is needed in the global polynomial argument. -/

theorem ag_conic_path_derivative (g L C K : ℂ) (u z : ℝ → ℂ)
    (U : Set ℝ) (hU : IsOpen U) (r : ℝ) (du dz : ℂ) (hr : r ∈ U)
    (hu : HasDerivAt u du r) (hz : HasDerivAt z dz r)
    (hf : ∀ x ∈ U, g*((z x)^2+K)^2-u x*((z x)^2+K)+L*(u x)^2+C=0) :
    (2*L*u r-(z r)^2-K)*du+(2*g*((z r)^2+K)-u r)*(2*z r*dz)=0 := by
  let v := fun x => (z x)^2+K
  have hv : HasDerivAt v (2*z r*dz) r := by
    have hh := (hz.pow 2).add_const K
    simpa [v,Pi.pow_apply] using hh
  have hh := ((((hasDerivAt_const r g).mul (hv.pow 2)).sub (hu.mul hv)).add
    ((hasDerivAt_const r L).mul (hu.pow 2))).add (hasDerivAt_const r C)
  have he : ((fun _ : ℝ => g)*v^2-u*v+(fun _ : ℝ => L)*u^2+(fun _ : ℝ => C)) =
      (fun x => g*((z x)^2+K)^2-u x*((z x)^2+K)+L*(u x)^2+C) := by
    funext x
    rfl
  rw [he] at hh
  have he' : (fun _ : ℝ => (0:ℂ)) =ᶠ[𝓝 r]
      (fun x => g*((z x)^2+K)^2-u x*((z x)^2+K)+L*(u x)^2+C) := by
    filter_upwards [hU.mem_nhds hr] with x hx
    exact (hf x hx).symm
  have hzero := (hh.congr_of_eventuallyEq he').unique (hasDerivAt_const r (0:ℂ))
  norm_num [v,Pi.mul_apply,Pi.pow_apply,Pi.add_apply,Pi.sub_apply] at hzero
  linear_combination hzero

/-- Values of the physical denominator and velocity numerator. -/
theorem ag_physical_parameter_values (b g C u W t : ℂ)
    (he : t=W+b*u) (hc : W^2=b^2*u^2-4*g*C) :
    (agH (4*g*C)).eval t=2*t^2*W ∧ (agS (4*g*C)).eval t=4*b*t^2*u := by
  have hp := v_conic_parameter_product b g C u W hc
  have hp' : t*(b*u-W)=4*g*C := by rwa [← he] at hp
  have hm : t^2-4*g*C=2*t*W := by linear_combination t*he+hp'
  have ha : t^2+4*g*C=2*b*t*u := by linear_combination t*he-hp'
  constructor
  · simp only [agH,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_C]
    rw [hm]
    ring
  · simp only [agS,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_C]
    rw [ha]
    ring

/-- Physical potential is the rational function used as initial numerator.
This is an equality, not a new integrability ansatz. -/
theorem ag_physical_potential_value (b g C u W t w V : ℂ)
    (hb : b ≠ 0) (hg : g ≠ 0) (ht : t ≠ 0) (hW : W ≠ 0)
    (he : t=W+b*u) (hc : W^2=b^2*u^2-4*g*C)
    (hV : W*(g*V-u)=b^2*u^2-2*g*C) :
    V=agRational (agH (4*g*C)) (agF b g (4*g*C)) 1 t w := by
  obtain ⟨hH,_⟩ := ag_physical_parameter_values b g C u W t he hc
  have hJ : t^2-4*g*C=2*t*W := by
    have hp := v_conic_parameter_product b g C u W hc
    rw [← he] at hp
    linear_combination t*he+hp
  have hU : t^2+4*g*C=2*b*t*u := by
    have hp := v_conic_parameter_product b g C u W hc
    rw [← he] at hp
    linear_combination t*he-hp
  have hF : agEval (agF b g (4*g*C)) t w=2*t^2*W*V := by
    simp only [agEval,agF,Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,
      Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C,Polynomial.eval_zero,mul_zero,add_zero]
    rw [hU,hJ]
    have h4 : t^4+(4*g*C)^2=4*b^2*t^2*u^2-8*g*C*t^2 := by
      linear_combination (t^2+4*g*C+2*b*t*u)*hU
    rw [h4]
    have hcalc : (1/(2*b*g))*(2*b*t*u)*(2*t*W)+
        (1/(2*g))*(4*b^2*t^2*u^2-8*g*C*t^2) =
        (2*t^2/g)*(u*W+b^2*u^2-2*g*C) := by
      field_simp [hb,hg]
      ring
    rw [hcalc]
    have hN : u*W+b^2*u^2-2*g*C=g*W*V := by linear_combination -hV
    rw [hN]
    field_simp [hg]
  unfold agRational
  rw [pow_one,hF,hH]
  apply (eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 ht)) hW)).2
  ring

/-- Derivative of the polynomial double cover along a regular path. -/
theorem ag_cover_path_derivative (M : Polynomial ℂ) (t w : ℝ → ℂ)
    (U : Set ℝ) (hU : IsOpen U) (r : ℝ) (dt dw : ℂ) (hr : r∈U)
    (ht : HasDerivAt t dt r) (hw : HasDerivAt w dw r)
    (hc : ∀ x∈U, (w x)^2=M.eval (t x)) : 2*w r*dw=M.derivative.eval (t r)*dt := by
  have h1 : HasDerivAt (fun x => (w x)^2) (2*w r*dw) r := by
    have hh := hw.pow 2
    have he : w^2=(fun x => (w x)^2) := by funext x; rfl
    rw [he] at hh
    simpa using hh
  have h2 : HasDerivAt (fun x => M.eval (t x)) (M.derivative.eval (t r)*dt) r :=
    (M.hasDerivAt (t r)).comp r ht
  have he : (fun x => (w x)^2) =ᶠ[𝓝 r] (fun x => M.eval (t x)) := by
    filter_upwards [hU.mem_nhds hr] with x hx
    exact hc x hx
  exact h1.unique (h2.congr_of_eventuallyEq he)

/-- The second component of the scaled polynomial vector field is exactly
half the base velocity coefficient times the derivative of the cover. -/
theorem ag_velocity_polynomial_identity (D A B K t : ℂ) :
    2*(agR D A B K).eval t=(agS D).eval t*(Polynomial.X*aaCoverNumerator A B K).derivative.eval t := by
  simp [agR,agS,aaCoverNumerator,Polynomial.derivative_mul,Polynomial.derivative_add,
    Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C,Polynomial.eval_monomial]
  ring

/-- Global EBOT spectral theorem for the original reduced conic on a
nonstationary regular time interval. V=z'+z²+K. All transformed velocity
and potential equations are derived from the original constraint.
The stationary hierarchy's weight statement is a separate mathematical
input, not a claim about the full coupled semiclassical tensor operator. -/
theorem ag_ebot_global_spectral_rigidity {ι : Type*} (b g L C K : ℂ)
    (hb : b ≠ 0) (hg : g ≠ 0) (hC : C ≠ 0) (hb2 : b^2=1-4*g*L)
    (u z V : ℝ → ℂ) (U : Set ℝ) (hU : IsOpen U)
    (N : ℕ) (s : Finset ι) (js : ι → List ℕ) (c : ι → ℂ)
    (hweight : ∀ i ∈ s, (js i).length=0 ∧ (js i).sum=0 ∨
      (js i).length=1 ∧ (js i).sum<N ∨
      2≤(js i).length ∧ 2*(js i).length+(js i).sum≤2+N)
    (hi : (Set.range (fun r : U => u r)).Infinite)
    (hreg : ∀ r∈U, u r ≠ 0 ∧ z r ≠ 0)
    (hcon : ∀ r∈U, g*((z r)^2+K)^2-u r*((z r)^2+K)+L*(u r)^2+C=0)
    (hu : ∀ r∈U, HasDerivAt u (2*u r*z r) r)
    (hz : ∀ r∈U, HasDerivAt z (V r-(z r)^2-K) r) :
    ¬ ∀ r∈U, agActual V N r+∑ i ∈ s,c i*agActualMon V (js i) r=0 := by
  let W : ℝ → ℂ := fun r => 2*g*((z r)^2+K)-u r
  let t : ℝ → ℂ := fun r => W r+b*u r
  let w : ℝ → ℂ := fun r => t r*z r
  let A := (b+1)/(4*g*b)
  let B := (1-b)*C/b
  let D := 4*g*C
  let M := Polynomial.X*aaCoverNumerator A B K
  let H := agH D
  let S := agS D
  let R := agR D A B K
  let F := agF b g D
  let dz := fun r => V r-(z r)^2-K
  let du := fun r => 2*u r*z r
  let dW := fun r => 4*g*z r*dz r-du r
  let dt := fun r => dW r+b*du r
  let dw := fun r => dt r*z r+t r*dz r
  have hcenter (r : ℝ) (hr : r∈U) : (W r)^2=b^2*(u r)^2-D := by
    simpa [W,D,hb2] using r_complex_centered g L C K (u r) (z r) (hcon r hr)
  have hdiff (r : ℝ) (hr : r∈U) :
      (2*L*u r-(z r)^2-K)*du r+W r*(2*z r*dz r)=0 :=
    ag_conic_path_derivative g L C K u z U hU r _ _ hr (hu r hr) (hz r hr) hcon
  have hWd (r : ℝ) (hr : r∈U) : W r*dW r=b^2*u r*du r := by
    have h := hdiff r hr
    dsimp [dW,W] at h ⊢
    rw [hb2]
    linear_combination 2*g*h
  have hW0 (r : ℝ) (hr : r∈U) : W r ≠ 0 := by
    intro h0
    have he := hWd r hr
    rw [h0,zero_mul] at he
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hb) (hreg r hr).1)
      (mul_ne_zero (mul_ne_zero (by norm_num) (hreg r hr).1) (hreg r hr).2) he.symm
  have ht0 (r : ℝ) (hr : r∈U) : t r ≠ 0 :=
    v_conic_parameter_nonzero b g C (u r) (W r) hg hC (hcenter r hr)
  have hw0 (r : ℝ) (hr : r∈U) : w r ≠ 0 := mul_ne_zero (ht0 r hr) (hreg r hr).2
  have hvalues (r : ℝ) (hr : r∈U) : H.eval (t r)=2*(t r)^2*W r ∧
      S.eval (t r)=4*b*(t r)^2*u r :=
    ag_physical_parameter_values b g C (u r) (W r) (t r) rfl (hcenter r hr)
  have hH (r : ℝ) (hr : r∈U) : H.eval (t r) ≠ 0 := by
    rw [(hvalues r hr).1]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 (ht0 r hr))) (hW0 r hr)
  have hcover (r : ℝ) (hr : r∈U) : (w r)^2=t r*(aaCoverNumerator A B K).eval (t r) :=
    ag_physical_cover b g C K (u r) (W r) (t r) (z r) hb hg (ht0 r hr) rfl (hcenter r hr) rfl
  have hm (r : ℝ) (hr : r∈U) : (w r)^2=M.eval (t r) := by
    simpa [M,Polynomial.eval_mul,Polynomial.eval_X] using hcover r hr
  have htder (r : ℝ) (hr : r∈U) : HasDerivAt t (dt r) r := by
    have hWder : HasDerivAt W (dW r) r := by
      have hv : HasDerivAt (fun x => (z x)^2+K) (2*z r*dz r) r := by
        simpa [Pi.pow_apply,dz] using ((hz r hr).pow 2).add_const K
      have h := ((hasDerivAt_const r (2*g)).mul hv).sub (hu r hr)
      have he : (fun _ : ℝ => 2*g)*(fun x => (z x)^2+K)-u=W := by funext x; rfl
      rw [he] at h
      apply h.congr_deriv
      simp
      dsimp [dW,dz,du]
      ring
    have h := hWder.add ((hasDerivAt_const r b).mul (hu r hr))
    have he : W+(fun _ : ℝ => b)*u=t := by funext x; rfl
    rw [he] at h
    apply h.congr_deriv
    simp [dt,du]
  have hwder (r : ℝ) (hr : r∈U) : HasDerivAt w (dw r) r := by
    have h := (htder r hr).mul (hz r hr)
    have he : t*z=w := by funext x; rfl
    rw [he] at h
    apply h.congr_deriv
    dsimp [dw,dz]
  have hdt (r : ℝ) (hr : r∈U) : H.eval (t r)*dt r=S.eval (t r)*w r := by
    have hp := aa_base_time_jet b (u r) (W r) (t r) (z r) (du r) (dW r) (dt r)
      rfl rfl (hWd r hr) rfl
    rw [(hvalues r hr).1,(hvalues r hr).2]
    dsimp only [w]
    linear_combination 2*(t r)^2*hp
  have hdw (r : ℝ) (hr : r∈U) : H.eval (t r)*dw r=R.eval (t r) := by
    have hd := ag_cover_path_derivative M t w U hU r _ _ hr (htder r hr) (hwder r hr) hm
    have hR : 2*R.eval (t r)=S.eval (t r)*M.derivative.eval (t r) :=
      ag_velocity_polynomial_identity D A B K (t r)
    have he : (2*w r)*(H.eval (t r)*dw r-R.eval (t r))=0 := by
      linear_combination H.eval (t r)*hd+M.derivative.eval (t r)*hdt r hr-w r*hR
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (hw0 r hr)))
  have hV (r : ℝ) (hr : r∈U) : V r=agRational H F 1 (t r) (w r) := by
    have h := r_complex_tensor_centered g L C K (u r) (z r) (du r) (dz r) (V r)
      (hcon r hr) (hreg r hr).2 rfl rfl (hdiff r hr)
    apply ag_physical_potential_value b g C (u r) (W r) (t r) (w r) (V r)
      hb hg (ht0 r hr) (hW0 r hr) rfl (hcenter r hr)
    simpa [W,hb2] using h
  have hti : (Set.range (fun r : U => t r)).Infinite := by
    intro hfin
    apply hi
    apply (hfin.image (fun q : ℂ => (q+D/q)/(2*b))).subset
    intro x hx
    obtain ⟨r,rfl⟩ := hx
    exact ⟨t r,⟨r,rfl⟩,((v_conic_parameter_inverse b g C (u r) (W r) (t r)
      hb (ht0 r r.property) rfl (hcenter r r.property)).1).symm⟩
  apply ag_global_time_equation_obstruction b g L C K hb hg hC hb2 t w V U hU N s js c hweight hti
  · intro r hr
    exact ⟨ht0 r hr,hH r hr⟩
  · exact hcover
  · intro r hr
    apply (htder r hr).congr_deriv
    apply (eq_div_iff (hH r hr)).2
    linear_combination hdt r hr
  · intro r hr
    apply (hwder r hr).congr_deriv
    apply (eq_div_iff (hH r hr)).2
    linear_combination hdw r hr
  · exact hV

/-! AH. Concrete nonlocality and renormalization invariance of the
specified vacuum contribution. No assumptions about arbitrary state
variations, contact terms or the full distributional operator. -/

theorem ah_tail_negative_near_zero (k : ℝ) :
    ∃ ε > 0, ∀ r ∈ Set.Ioo 0 ε, xTensorTail k r < 0 := by
  let F : ℝ → ℝ := fun r => 16*((k^2*r^2-3)*Real.cos (k*r)-3*k*r*Real.sin (k*r))
  have hc : Continuous F := by dsimp [F]; fun_prop
  have h0 : F 0 < 0 := by norm_num [F]
  have he : ∀ᶠ r in 𝓝 (0:ℝ), F r < 0 :=
    hc.continuousAt.eventually_lt (continuousAt_const : ContinuousAt (fun _ : ℝ => (0:ℝ)) 0) h0
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨ε,hε,?_⟩
  intro r hr
  have hmem : r ∈ Metric.ball (0:ℝ) ε := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hr.1]
    exact hr.2
  exact div_neg_of_neg_of_pos (hball hmem) (pow_pos hr.1 5)

/-- Every momentum has a separated history with a nonzero response;
there is no postulated sign restriction on the chosen physical kernel. -/
theorem ah_history_witness_all_momenta (k : ℝ) :
    ∃ a b : ℝ, 0<a ∧ a<b ∧
      abHistoryBump a b =ᶠ[𝓝 (0:ℝ)] (fun _ => 0) ∧
      (∫ r in a..b, xTensorTail k r*abHistoryBump a b r) ≠ 0 := by
  obtain ⟨ε,hε,he⟩ := ah_tail_negative_near_zero k
  have ha : 0<ε/3 := by positivity
  have hab : ε/3<2*ε/3 := by linarith
  refine ⟨ε/3,2*ε/3,ha,hab,ab_history_bump_germ_zero _ _ ha hab,?_⟩
  apply ab_history_response_nonzero k _ _ ha hab
  intro r hr
  exact he r ⟨lt_trans ha hr.1,by linarith [hr.2]⟩

theorem ah_history_operator_not_local (k : ℝ) :
    ∃ a b : ℝ, 0<a ∧ a<b ∧
      ¬ ∀ f g : ℝ → ℝ, f =ᶠ[𝓝 (0:ℝ)] g →
        (∫ r in a..b, xTensorTail k r*f r)=(∫ r in a..b, xTensorTail k r*g r) := by
  obtain ⟨a,b,ha,hab,hg,hn⟩ := ah_history_witness_all_momenta k
  refine ⟨a,b,ha,hab,?_⟩
  intro h
  apply hn
  simpa using h (abHistoryBump a b) (fun _ => 0) hg

/-- The actual flat inverse response, including its zero-frequency value,
is invariant under the prescribed running Weyl counterterm. -/
theorem ah_inverse_scale_invariant (κ b α μ ν x : ℝ) (hμ : 0<μ) (hν : 0<ν) :
    zFlatInverse κ b (α+b*Real.log (ν^2/μ^2)) ν x=zFlatInverse κ b α μ x := by
  by_cases hx : x=0
  · simp [hx,z_null_tensor_mode]
  · have h := y_renormalized_symbol_invariant b α μ ν x hμ hν hx
    unfold zFlatInverse
    push_cast at h ⊢
    linear_combination (κ:ℂ)*h

/-! AI. Real exponential modes at arbitrary momentum of the specified
flat inverse symbol; no claim about complex modes or full FLRW stability. -/

theorem ai_laplace_strict_increase (κ b ys x y : ℝ) (hκ : 0<κ) (hb : 0<b)
    (hs : 0<ys) (hx : ys≤x) (hxy : x<y) :
    zLaplaceFactor κ b ys x<zLaplaceFactor κ b ys y := by
  have hx0 : 0<x := lt_of_lt_of_le hs hx
  have hy0 : 0<y := lt_trans hx0 hxy
  have hn : x/y ≠ 1 := by
    intro he
    have h := (div_eq_iff (ne_of_gt hy0)).mp he
    linarith
  have h := Real.log_lt_sub_one_of_pos (div_pos hx0 hy0) hn
  have hlog : Real.log (x/y)=Real.log (x/ys)-Real.log (y/ys) := by
    rw [Real.log_div (ne_of_gt hx0) (ne_of_gt hy0),Real.log_div (ne_of_gt hx0) (ne_of_gt hs),
      Real.log_div (ne_of_gt hy0) (ne_of_gt hs)]
    ring
  rw [hlog] at h
  have h1 := mul_lt_mul_of_pos_right h hy0
  have hright : (x/y-1)*y=x-y := by
    rw [sub_mul,div_mul_cancel₀ _ (ne_of_gt hy0),one_mul]
  rw [sub_mul,hright] at h1
  have hl : 0≤Real.log (x/ys) := Real.log_nonneg ((le_div_iff₀ hs).2 (by simpa using hx))
  have h2 : 0≤(y-x)*Real.log (x/ys) := mul_nonneg (sub_nonneg.mpr hxy.le) hl
  have h3 : x*(Real.log (x/ys)-1)<y*(Real.log (y/ys)-1) := by
    nlinarith only [h1,h2]
  have h4 := mul_lt_mul_of_pos_left h3 (show 0<2*κ*b by positivity)
  unfold zLaplaceFactor
  nlinarith only [h4]

/-- Above the minimum, a positive growth rate exists iff the value
at the momentum threshold is strictly negative. -/
theorem ai_high_momentum_growth_iff (κ b α μ k : ℝ)
    (hκ : 0<κ) (hb : 0<b) (hμ : 0<μ) (hk : zLaplaceScale b α μ≤k^2) :
    (∃ σ : ℝ, 0<σ ∧ zFlatInverse κ b α μ (-(σ^2+k^2))=0) ↔
      zLaplaceFactor κ b (zLaplaceScale b α μ) (k^2)<0 := by
  let ys := zLaplaceScale b α μ
  have hs : 0<ys := z_laplace_scale_positive b α μ hμ
  have hk0 : 0<k^2 := lt_of_lt_of_le hs hk
  constructor
  · rintro ⟨σ,hσ,he⟩
    have hy : k^2<σ^2+k^2 := by linarith only [pow_pos hσ 2]
    have hy0 := lt_trans hk0 hy
    rw [z_flat_inverse_spacelike_factor κ b α μ _ (ne_of_gt hb) hμ hy0] at he
    have he' : (σ^2+k^2)/2*zLaplaceFactor κ b ys (σ^2+k^2)=0 := by exact_mod_cast he
    have hf := (mul_eq_zero.mp he').resolve_left (div_ne_zero (ne_of_gt hy0) (by norm_num))
    have h := ai_laplace_strict_increase κ b ys (k^2) (σ^2+k^2) hκ hb hs hk hy
    rw [hf] at h
    exact h
  · intro hneg
    let upper := max (k^2+1) (Real.exp 1*ys)
    have hab : k^2<upper := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hpos := ac_large_laplace_positive κ b ys upper hκ hb hs (le_max_right _ _)
    obtain ⟨y,hy,hzero⟩ := intermediate_value_Icc hab.le
      (af_laplace_continuous_positive κ b ys (k^2) upper hk0 hs)
      (show (0:ℝ) ∈ Set.Icc (zLaplaceFactor κ b ys (k^2)) (zLaplaceFactor κ b ys upper) from
        ⟨hneg.le,hpos.le⟩)
    have hgt : k^2<y := by
      refine lt_of_le_of_ne hy.1 ?_
      intro he
      rw [← he] at hzero
      exact (ne_of_lt hneg) hzero
    have hd : 0<y-k^2 := sub_pos.mpr hgt
    refine ⟨Real.sqrt (y-k^2),Real.sqrt_pos.2 hd,?_⟩
    have hsum : (Real.sqrt (y-k^2))^2+k^2=y := by rw [Real.sq_sqrt hd.le]; ring
    rw [hsum,z_flat_inverse_spacelike_factor κ b α μ y (ne_of_gt hb) hμ (lt_trans hk0 hgt)]
    change (((y/2*zLaplaceFactor κ b ys y:ℝ):ℂ))=0
    rw [hzero,mul_zero,Complex.ofReal_zero]

/-- Exact criterion for positive real exponential rates at every momentum.
The cutoff condition is separate from mathematical root existence. -/
theorem ai_all_momentum_real_growth_iff (κ b α μ k : ℝ)
    (hκ : 0<κ) (hb : 0<b) (hμ : 0<μ) :
    (∃ σ : ℝ, 0<σ ∧ zFlatInverse κ b α μ (-(σ^2+k^2))=0) ↔
      (if k^2<zLaplaceScale b α μ then 1≤2*κ*b*zLaplaceScale b α μ
        else zLaplaceFactor κ b (zLaplaceScale b α μ) (k^2)<0) := by
  split_ifs with hk
  · exact af_low_momentum_growth_iff κ b α μ k hκ hb hμ hk
  · exact ai_high_momentum_growth_iff κ b α μ k hκ hb hμ (le_of_not_gt hk)



/-! AJ. All-order grading of the normalized Gel'fand--Dikii recurrence.
The normalization is R=1+sum f_j q^j, with
R²=1+q(2 R R''-(R')²-4 V R²). Thus f_1=-2V.
Lists represent actual differential polynomials, retaining repeated terms
and coefficients (no quotient or cancellation is required for the proof).
The standard equivalence with the stationary KdV/Lax hierarchy is an
external classical theorem, not a new axiom of this file. -/

abbrev ajPoly := List (ℂ × List ℕ)

def ajDMon : List ℕ → List (List ℕ)
  | [] => []
  | j :: js => ((j+1) :: js) :: (ajDMon js).map (fun ks => j :: ks)

noncomputable def ajDiff (p : ajPoly) : ajPoly :=
  p.flatMap (fun x => (ajDMon x.2).map (fun js => (x.1,js)))

noncomputable def ajProd (p q : ajPoly) : ajPoly :=
  p.flatMap (fun x => q.map (fun y => (x.1*y.1,x.2++y.2)))

noncomputable def ajScale (c : ℂ) (p : ajPoly) : ajPoly :=
  p.map (fun x => (c*x.1,x.2))

def ajGrade (k m : ℕ) (p : ajPoly) : Prop :=
  ∀ x ∈ p, k ≤ x.2.length ∧ 2*x.2.length+x.2.sum=m

theorem aj_dmon_stats (js ks : List ℕ) (h : ks ∈ ajDMon js) :
    ks.length=js.length ∧ ks.sum=js.sum+1 := by
  induction js generalizing ks with
  | nil => simp [ajDMon] at h
  | cons j js ih =>
    simp only [ajDMon,List.mem_cons,List.mem_map] at h
    rcases h with h | ⟨ls,hl,rfl⟩
    · subst ks
      constructor
      · rfl
      · change (j+1)+js.sum=j+js.sum+1
        omega
    · obtain ⟨h₁,h₂⟩ := ih ls hl
      simp only [List.length_cons,List.sum_cons]
      omega

theorem aj_grade_append (k m : ℕ) (p q : ajPoly)
    (hp : ajGrade k m p) (hq : ajGrade k m q) : ajGrade k m (p++q) := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact hp x h
  · exact hq x h

theorem aj_grade_weaken (k l m : ℕ) (p : ajPoly) (hkl : k≤l)
    (hp : ajGrade l m p) : ajGrade k m p := by
  intro x hx
  exact ⟨le_trans hkl (hp x hx).1,(hp x hx).2⟩

theorem aj_grade_scale (k m : ℕ) (c : ℂ) (p : ajPoly)
    (hp : ajGrade k m p) : ajGrade k m (ajScale c p) := by
  intro x hx
  unfold ajScale at hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  exact hp y hy

theorem aj_grade_prod (k l m n : ℕ) (p q : ajPoly)
    (hp : ajGrade k m p) (hq : ajGrade l n q) :
    ajGrade (k+l) (m+n) (ajProd p q) := by
  intro x hx
  unfold ajProd at hx
  obtain ⟨y,hy,hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
  obtain ⟨hy₁,hy₂⟩ := hp y hy
  obtain ⟨hz₁,hz₂⟩ := hq z hz
  change k+l ≤ (y.2++z.2).length ∧ 2*(y.2++z.2).length+(y.2++z.2).sum=m+n
  rw [List.length_append,List.sum_append]
  omega

theorem aj_grade_diff (k m : ℕ) (p : ajPoly) (hp : ajGrade k m p) :
    ajGrade k (m+1) (ajDiff p) := by
  intro x hx
  unfold ajDiff at hx
  obtain ⟨y,hy,hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨js,hjs,rfl⟩ := List.mem_map.mp hx
  obtain ⟨hl,hs⟩ := aj_dmon_stats y.2 js hjs
  obtain ⟨hy₁,hy₂⟩ := hp y hy
  change k≤js.length ∧ 2*js.length+js.sum=m+1
  omega

theorem aj_grade_flatMap (k m : ℕ) (is : List ℕ) (f : ℕ → ajPoly)
    (h : ∀ i ∈ is, ajGrade k m (f i)) : ajGrade k m (is.flatMap f) := by
  intro x hx
  obtain ⟨i,hi,hx⟩ := List.mem_flatMap.mp hx
  exact h i hi x hx

theorem aj_diff_cons_linear (c : ℂ) (j : ℕ) (p : ajPoly) :
    ajDiff ((c,[j])::p)=(c,[j+1])::ajDiff p := by
  rfl

theorem aj_grade_linear (j : ℕ) (c : ℂ) : ajGrade 1 (j+2) [(c,[j])] := by
  intro x hx
  have h : x=(c,[j]) := by simpa using hx
  subst x
  simp only [List.length_cons,List.length_nil,List.sum_cons,List.sum_nil]
  omega

noncomputable def ajV : ajPoly := [(1,[0])]

/-- Coefficients other than the two derivatives of f_(n+1) in f_(n+2).
The three inner products come from RR'', (R')², and VR²; the final
convolution comes from R² on the left hand side. -/
noncomputable def ajRest (n : ℕ) (f : ℕ → ajPoly) : ajPoly :=
  (ajScale (-4) (ajProd ajV (f (n+1))) ++
  (List.range n).flatMap (fun i =>
    (ajProd (f (i+1)) (ajDiff (ajDiff (f (n-i)))) ++
    ajScale (-(1:ℂ)/2) (ajProd (ajDiff (f (i+1))) (ajDiff (f (n-i))))) ++
    ajScale (-2) (ajProd ajV (ajProd (f (i+1)) (f (n-i)))))) ++
  (List.range (n+1)).flatMap (fun i =>
    ajScale (-(1:ℂ)/2) (ajProd (f (i+1)) (f (n+1-i))))

noncomputable def ajStep (n : ℕ) (f : ℕ → ajPoly) : ajPoly :=
  ajDiff (ajDiff (f (n+1))) ++ ajRest n f

/-- The normalized coefficient recursion is well-founded: every referenced
coefficient has strictly smaller index. -/
noncomputable def ajGD : ℕ → ajPoly
  | 0 => [(1,[])]
  | 1 => [(-2,[0])]
  | n+2 => ajStep n (fun i => if _h : i<n+2 then ajGD i else [])
termination_by n => n
decreasing_by omega

theorem aj_rest_grade (n : ℕ) (f : ℕ → ajPoly)
    (hf : ∀ i, 0 < i → i≤n+1 → ajGrade 1 (2*i) (f i)) :
    ajGrade 2 (2*(n+2)) (ajRest n f) := by
  have hV : ajGrade 1 2 ajV := by simpa [ajV] using aj_grade_linear 0 (1:ℂ)
  unfold ajRest
  apply aj_grade_append
  · apply aj_grade_append
    · apply aj_grade_scale
      have h := aj_grade_prod 1 1 2 (2*(n+1)) ajV (f (n+1)) hV (hf _ (by omega) (by omega))
      convert h using 1 ; omega
    · apply aj_grade_flatMap
      intro i hi
      have hin := List.mem_range.mp hi
      have h₁ := hf (i+1) (by omega) (by omega)
      have h₂ := hf (n-i) (by omega) (by omega)
      have hd₁ := aj_grade_diff _ _ _ h₁
      have hd₂ := aj_grade_diff _ _ _ h₂
      have hdd₂ := aj_grade_diff _ _ _ hd₂
      apply aj_grade_append
      · apply aj_grade_append
        · have h := aj_grade_prod _ _ _ _ _ _ h₁ hdd₂
          convert h using 1 ; omega
        · apply aj_grade_scale
          have h := aj_grade_prod _ _ _ _ _ _ hd₁ hd₂
          convert h using 1 ; omega
      · apply aj_grade_scale
        have hp := aj_grade_prod _ _ _ _ _ _ h₁ h₂
        have h := aj_grade_prod _ _ _ _ _ _ hV hp
        have h' := aj_grade_weaken 2 3 _ _ (by omega) h
        convert h' using 1 ; omega
  · apply aj_grade_flatMap
    intro i hi
    have hin := List.mem_range.mp hi
    apply aj_grade_scale
    have h := aj_grade_prod _ _ _ _ _ _ (hf (i+1) (by omega) (by omega))
      (hf (n+1-i) (by omega) (by omega))
    convert h using 1 ; omega

/-- Every positive-order coefficient has exactly one syntactic linear term,
with nonzero coefficient -2 and the correct highest derivative; all other
terms are homogeneous nonlinear differential monomials. -/
theorem aj_gd_normal (n : ℕ) (hn : 0<n) :
    ∃ p : ajPoly, ajGD n=(-2,[2*n-2])::p ∧ ajGrade 2 (2*n) p := by
  revert hn
  induction n using Nat.strong_induction_on
  rename_i n ih
  intro hn
  by_cases h1 : n=1
  · subst n
    refine ⟨[],?_,?_⟩
    · simp [ajGD]
    · intro x hx
      simp at hx
  · obtain ⟨k,rfl⟩ : ∃ k : ℕ, n=k+2 := ⟨n-2,by omega⟩
    let f : ℕ → ajPoly := fun i => if _h : i<k+2 then ajGD i else []
    have hfn (i : ℕ) (hi : i≤k+1) : f i=ajGD i := by
      have he : i<k+2 := by omega
      simp [f,he]
    have hf (i : ℕ) (hi : 0 < i) (hil : i≤k+1) : ajGrade 1 (2*i) (f i) := by
      obtain ⟨p,hp,hg⟩ := ih i (by omega) hi
      rw [hfn i hil,hp]
      have hh := aj_grade_linear (2*i-2) (-2:ℂ)
      have hl : 2*i-2+2=2*i := by omega
      rw [hl] at hh
      exact aj_grade_append _ _ [(-2,[2*i-2])] p hh (aj_grade_weaken 1 2 _ _ (by omega) hg)
    obtain ⟨p,hp,hg⟩ := ih (k+1) (by omega) (by omega)
    refine ⟨ajDiff (ajDiff p) ++ ajRest k f,?_,?_⟩
    · rw [ajGD]
      change ajStep k f = _
      unfold ajStep
      rw [hfn (k+1) (by omega),hp,aj_diff_cons_linear,aj_diff_cons_linear]
      have he : 2*(k+1)-2+1+1=2*(k+2)-2 := by omega
      simp only [List.cons_append,he]
    · apply aj_grade_append
      · have h := aj_grade_diff _ _ _ (aj_grade_diff _ _ _ hg)
        convert h using 1 ; omega
      · exact aj_rest_grade k f hf

theorem aj_gd_flow_normal (n : ℕ) (hn : 0<n) :
    ∃ p : ajPoly, ajDiff (ajGD n)=(-2,[2*n-1])::p ∧ ajGrade 2 (2*n+1) p := by
  obtain ⟨p,hp,hg⟩ := aj_gd_normal n hn
  refine ⟨ajDiff p,?_,aj_grade_diff _ _ _ hg⟩
  rw [hp,aj_diff_cons_linear]
  have he : 2*n-2+1=2*n-1 := by omega
  rw [he]

theorem aj_nonlinear_flow_weight (n : ℕ) (p : ajPoly)
    (hg : ajGrade 2 (2*n+1) p) (x : ℂ × List ℕ) (hx : x∈p) :
    2≤x.2.length ∧ 2*x.2.length+x.2.sum≤2+(2*n-1) := by
  obtain ⟨h₁,h₂⟩ := hg x hx
  exact ⟨h₁,by omega⟩

/-- Arbitrary lower homogeneous hierarchy levels, including their nonlinear
terms, satisfy the weight condition of the global obstruction. -/
theorem aj_lower_flow_weight (m n : ℕ) (hm : 0 < m) (hmn : m < n)
    (x : ℂ × List ℕ) (hx : x∈ajDiff (ajGD m)) :
    (x.2.length=1 ∧ x.2.sum<2*n-1) ∨
    (2≤x.2.length ∧ 2*x.2.length+x.2.sum≤2+(2*n-1)) := by
  obtain ⟨p,hp,hg⟩ := aj_gd_flow_normal m hm
  rw [hp] at hx
  rcases List.mem_cons.mp hx with h | h
  · subst x
    left
    simp only [List.length_cons,List.length_nil,List.sum_cons,List.sum_nil,add_zero]
    exact ⟨True.intro, by omega⟩
  · right
    obtain ⟨h₁,h₂⟩ := hg x h
    exact ⟨h₁,by omega⟩

/-! AK. Constructive real nonstationary solution in the nondegenerate
reduced model (g,L,C,K)=(1,1/8,1,0). A globally clipped positive speed is
used only to construct a global inverse clock. On an open neighborhood of
the initial point the clipping is inactive, so the local trajectory solves
the original, unmodified constraint. This is not a construction of a
Hadamard state or a solution of the general higher-derivative theory. -/
open MeasureTheory

noncomputable def akZ (u : ℝ) : ℝ := Real.sqrt ((u-Real.sqrt (u^2/2-4))/2)
noncomputable def akSpeed (u : ℝ) : ℝ := max 1 (min 16 (2*u*akZ u))
noncomputable def akClock (x : ℝ) : ℝ := ∫ t in (0:ℝ)..x, (akSpeed (t+4))⁻¹

theorem ak_z_initial : akZ 4=1 := by
  have h : Real.sqrt ((4:ℝ)^2/2-4)=2 := by norm_num
  unfold akZ
  rw [h]
  norm_num

theorem ak_z_constraint (u : ℝ) (hr : 0≤u^2/2-4)
    (hz : 0≤(u-Real.sqrt (u^2/2-4))/2) : conic 1 (1/8) 1 u ((akZ u)^2+0)=0 := by
  have h₁ := Real.sq_sqrt hr
  have h₂ : (akZ u)^2=(u-Real.sqrt (u^2/2-4))/2 := Real.sq_sqrt hz
  have h₃ : (2*(akZ u)^2-u)^2=u^2/2-4 := by
    calc
      (2*(akZ u)^2-u)^2 = (Real.sqrt (u^2/2-4))^2 := by rw [h₂]; ring
      _ = u^2/2-4 := h₁
  unfold conic
  nlinarith only [h₃]

theorem ak_z_differentiable (u : ℝ) (hr : 0<u^2/2-4)
    (hz : 0<(u-Real.sqrt (u^2/2-4))/2) : DifferentiableAt ℝ akZ u := by
  have h₁ : DifferentiableAt ℝ (fun x : ℝ => x^2/2-4) u := by fun_prop
  have h₂ := h₁.hasDerivAt.sqrt (ne_of_gt hr)
  have h₃ := ((hasDerivAt_id u).sub h₂).div_const 2
  exact (h₃.sqrt (ne_of_gt hz)).differentiableAt

theorem ak_clock_global_inverse (F g : ℝ → ℝ) (lowerBound : ℝ) (hm : 0 < lowerBound)
    (hF : ∀ x, HasDerivAt F (g x) x) (hg : ∀ x, lowerBound ≤ g x) (h0 : F 0=0) :
    ∃ θ : ℝ → ℝ, (∀ t, F (θ t)=t) ∧ (∀ x, θ (F x)=x) ∧ StrictMono θ ∧
      (∀ t, HasDerivAt θ ((g (θ t))⁻¹) t) := by
  have hmono : StrictMono F := strictMono_of_deriv_pos (fun x => by rw [(hF x).deriv]; exact lt_of_lt_of_le hm (hg x))
  have hlin : Monotone (fun x => F x-lowerBound*x) := by
    have hd (x : ℝ) : HasDerivAt (fun t => F t-lowerBound*t) (g x-lowerBound) x :=
      ((hF x).sub ((hasDerivAt_id x).const_mul lowerBound)).congr_deriv (by ring)
    exact monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt)
      (fun x => by rw [(hd x).deriv]; exact sub_nonneg.mpr (hg x))
  have hcont : Continuous F := continuous_iff_continuousAt.2 (fun x => (hF x).continuousAt)
  have hsurj : Function.Surjective F := by
    intro y
    let R := |y|/lowerBound+1
    have hR : 0<R := by dsimp [R]; positivity
    have hRm : lowerBound*R=|y|+lowerBound := by
      dsimp [R]
      calc
        lowerBound * (|y| / lowerBound + 1) = (|y| / lowerBound) * lowerBound + lowerBound := by ring
        _ = |y| + lowerBound := by rw [div_mul_cancel₀ _ (ne_of_gt hm)]
    have hhi := hlin (show (0:ℝ)≤R from hR.le)
    have hlo := hlin (show -R≤(0:ℝ) by linarith)
    dsimp only at hhi hlo
    rw [h0] at hhi hlo
    have hy : y ∈ Set.Icc (F (-R)) (F R) := by
      constructor <;> linarith [le_abs_self y,neg_abs_le y]
    obtain ⟨x,_,hx⟩ := intermediate_value_Icc (show -R≤R by linarith) hcont.continuousOn hy
    exact ⟨x,hx⟩
  let e : ℝ ≃o ℝ :=
    { toEquiv := Equiv.ofBijective F ⟨hmono.injective, hsurj⟩
      map_rel_iff' := by
        intro x y
        exact hmono.le_iff_le }
  let θ : ℝ → ℝ := e.symm
  have hright (t : ℝ) : F (θ t)=t := e.apply_symm_apply t
  have hleft (x : ℝ) : θ (F x)=x := e.symm_apply_apply x
  have hc : Continuous θ := e.symm.continuous
  refine ⟨θ,hright,hleft,e.symm.strictMono,?_⟩
  intro t
  exact HasDerivAt.of_local_left_inverse hc.continuousAt (hF (θ t))
    (ne_of_gt (lt_of_lt_of_le hm (hg (θ t)))) (Eventually.of_forall hright)


theorem ak_clock_solution : ∃ u : ℝ → ℝ, u 0=4 ∧ StrictMono u ∧
    (∀ t, HasDerivAt u (akSpeed (u t)) t) := by
  have hZ : Continuous akZ := by unfold akZ; fun_prop
  have hS : Continuous akSpeed := by
    unfold akSpeed
    exact continuous_const.max (continuous_const.min ((continuous_const.mul continuous_id).mul hZ))
  have hmin (x : ℝ) : 1≤akSpeed x := le_max_left _ _
  have hmax (x : ℝ) : akSpeed x≤16 := max_le (by norm_num) (min_le_left _ _)
  have hpos (x : ℝ) : 0<akSpeed x := lt_of_lt_of_le (by norm_num) (hmin x)
  have hcS : Continuous (fun x : ℝ => akSpeed (x+4)) := hS.comp (continuous_id.add continuous_const)
  have hc : Continuous (fun x : ℝ => (akSpeed (x+4))⁻¹) := hcS.inv₀ (fun x => ne_of_gt (hpos _))
  have hF (x : ℝ) : HasDerivAt akClock ((akSpeed (x+4))⁻¹) x :=
    (intervalIntegral.integral_hasStrictDerivAt_right (hc.intervalIntegrable (μ := volume) 0 x)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).hasDerivAt
  have hF0 : akClock 0=0 := by simp [akClock]
  have hbound (x : ℝ) : (16:ℝ)⁻¹≤(akSpeed (x+4))⁻¹ :=
    (inv_le_inv₀ (by norm_num) (hpos _)).2 (hmax _)
  obtain ⟨θ,_,hl,hm,hd⟩ := ak_clock_global_inverse akClock
    (fun x => (akSpeed (x+4))⁻¹) (16:ℝ)⁻¹ (by norm_num) hF hbound hF0
  have hθ0 : θ 0=0 := by simpa only [hF0] using hl 0
  refine ⟨fun t => θ t+4,by simp [hθ0],?_,?_⟩
  · intro x y hxy
    simpa only [add_comm] using add_lt_add_right (hm hxy) 4
  · intro t
    have h := (hd t).add_const 4
    simpa using h

/-- Strict monotonicity supplies an infinite range, not just two distinct
algebraic samples. -/
theorem ak_strict_mono_infinite_range (u : ℝ → ℝ) (hu : StrictMono u)
    (a b : ℝ) (hab : a<b) : (Set.range (fun r : Set.Ioo a b => u r)).Infinite := by
  have hi : (Set.Ioo a b).Infinite := Set.infinite_coe_iff.mp (Set.Ioo.infinite hab)
  have hj : (u '' Set.Ioo a b).Infinite := hi.image hu.injective.injOn
  apply hj.mono
  rintro y ⟨x,hx,rfl⟩
  exact ⟨⟨x,hx⟩,rfl⟩

/-- Genuine local solution on an open real interval, passing through the
previous regular algebraic witness. -/
theorem ak_regular_dynamic_witness : ∃ (u z : ℝ → ℝ) (ε : ℝ),
    0<ε ∧ u 0=4 ∧ z 0=1 ∧ StrictMono u ∧
    (Set.range (fun t : Set.Ioo (-ε) ε => u t)).Infinite ∧
    (∀ t ∈ Set.Ioo (-ε) ε, 0<u t ∧ 0<z t ∧ 2*(z t)^2<u t ∧
      conic 1 (1/8) 1 (u t) ((z t)^2+0)=0 ∧
      HasDerivAt u (2*u t*z t) t ∧ DifferentiableAt ℝ z t) := by
  obtain ⟨u,hu0,hm,hd⟩ := ak_clock_solution
  let z : ℝ → ℝ := fun t => akZ (u t)
  have hz0 : z 0=1 := by rw [show z 0=akZ (u 0) from rfl,hu0,ak_z_initial]
  have hc : Continuous u := continuous_iff_continuousAt.2 (fun t => (hd t).continuousAt)
  have hZ : Continuous akZ := by unfold akZ; fun_prop
  have hcz : Continuous z := hZ.comp hc
  let rad : ℝ → ℝ := fun t => (u t)^2/2-4
  let inner : ℝ → ℝ := fun t => (u t-Real.sqrt (rad t))/2
  let raw : ℝ → ℝ := fun t => 2*u t*z t
  let gap : ℝ → ℝ := fun t => u t-2*(z t)^2
  have hcr : Continuous rad := by dsimp [rad]; fun_prop
  have hci : Continuous inner := by dsimp [inner]; fun_prop
  have hcw : Continuous raw := by dsimp [raw]; fun_prop
  have hcg : Continuous gap := by dsimp [gap]; fun_prop
  have h₁ : 0<u 0 := by norm_num [hu0]
  have h₂ : 0<z 0 := by norm_num [hz0]
  have h₃ : 0<rad 0 := by norm_num [rad,hu0]
  have h₄ : 0 < inner 0 := by norm_num [inner,rad,hu0]
  have h₅ : 1<raw 0 := by norm_num [raw,hu0,hz0]
  have h₆ : raw 0<16 := by norm_num [raw,hu0,hz0]
  have h₇ : 0<gap 0 := by norm_num [gap,hu0,hz0]
  have he : ∀ᶠ t in 𝓝 (0:ℝ), 0<u t ∧ 0<z t ∧ 0<rad t ∧ 0 < inner t ∧
      1<raw t ∧ raw t<16 ∧ 0<gap t := by
    filter_upwards [continuousAt_const.eventually_lt hc.continuousAt h₁,
      continuousAt_const.eventually_lt hcz.continuousAt h₂,
      continuousAt_const.eventually_lt hcr.continuousAt h₃,
      continuousAt_const.eventually_lt hci.continuousAt h₄,
      continuousAt_const.eventually_lt hcw.continuousAt h₅,
      hcw.continuousAt.eventually_lt continuousAt_const h₆,
      continuousAt_const.eventually_lt hcg.continuousAt h₇] with t a b c d e f g
    exact ⟨a,b,c,d,e,f,g⟩
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨u,z,ε,hε,hu0,hz0,hm,ak_strict_mono_infinite_range u hm _ _ (by linarith),?_⟩
  intro t ht
  have hb : t∈Metric.ball (0:ℝ) ε := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
    exact ht
  obtain ⟨ha,hz,hr,hi,hl,hh,hg⟩ := hball hb
  have hspeed : akSpeed (u t)=2*u t*z t := by
    unfold akSpeed
    change max 1 (min 16 (raw t))=raw t
    rw [min_eq_right hh.le,max_eq_right hl.le]
  refine ⟨ha,hz,by dsimp [gap] at hg; linarith,ak_z_constraint _ hr.le hi.le,?_,?_⟩
  · rw [← hspeed]
    exact hd t
  · exact (ak_z_differentiable (u t) hr hi).comp t (hd t).differentiableAt

/-! AL. GLT uses the reduced tensor spectral parameter T with its curvature
shift included. Its geometric potential is a''/a+K. These statements
identify precisely that test-field operator, not the full nonlocal quantum
response operator. No import of the separately versioned GLT repository. -/

theorem al_tensor_rescale_jet (a v w h dh ddh K T : ℂ) (ha : a≠0) :
    ddh+2*(v/a)*dh+(T-K)*h=0 ↔
    -(w*h+2*v*dh+a*ddh)+(w/a+K)*(a*h)=T*(a*h) := by
  have he : a*(ddh+2*(v/a)*dh+(T-K)*h)=
      T*(a*h)-(-(w*h+2*v*dh+a*ddh)+(w/a+K)*(a*h)) := by
    field_simp [ha]; ring
  constructor
  · intro h₀
    rw [h₀,mul_zero] at he
    exact (sub_eq_zero.mp he.symm).symm
  · intro h₀
    rw [h₀,sub_self] at he
    exact (mul_eq_zero.mp he).resolve_left ha

theorem al_classical_glt_potential (a w K lam : ℂ) (ha : a≠0)
    (hw : w= -K*a-2*lam*a^3) : w/a+K= -2*lam*a^2 := by
  rw [hw]
  field_simp [ha]; ring

/-- The actual scale factor and its first two derivative profiles yield
exactly the hypotheses of the global EBOT theorem. -/
theorem al_glt_global_obstruction {ι : Type*} (b g L C K : ℂ)
    (hb : b≠0) (hg : g≠0) (hC : C≠0) (hb2 : b^2=1-4*g*L)
    (a v w : ℝ → ℂ) (U : Set ℝ) (hU : IsOpen U)
    (N : ℕ) (s : Finset ι) (js : ι → List ℕ) (c : ι → ℂ)
    (hweight : ∀ i ∈ s, (js i).length=0 ∧ (js i).sum=0 ∨
      (js i).length=1 ∧ (js i).sum<N ∨
      2≤(js i).length ∧ 2*(js i).length+(js i).sum≤2+N)
    (hi : (Set.range (fun r : U => (a r)^2)).Infinite)
    (hreg : ∀ r∈U, a r≠0 ∧ v r≠0)
    (ha : ∀ r∈U, HasDerivAt a (v r) r) (hv : ∀ r∈U, HasDerivAt v (w r) r)
    (hcon : ∀ r∈U, g*((v r)^2+K*(a r)^2)^2-(a r)^4*((v r)^2+K*(a r)^2)+
      L*(a r)^8+C*(a r)^4=0) :
    ¬ ∀ r∈U, agActual (fun r => w r/a r+K) N r+
      ∑ i ∈ s,c i*agActualMon (fun r => w r/a r+K) (js i) r=0 := by
  let u : ℝ → ℂ := fun r => (a r)^2
  let z : ℝ → ℂ := fun r => v r/a r
  let V : ℝ → ℂ := fun r => w r/a r+K
  apply ag_ebot_global_spectral_rigidity b g L C K hb hg hC hb2 u z V U hU N s js c hweight hi
  · intro r hr
    exact ⟨pow_ne_zero 2 (hreg r hr).1,div_ne_zero (hreg r hr).2 (hreg r hr).1⟩
  · intro r hr
    have hn := (hreg r hr).1
    have he : (a r)^4*(g*((z r)^2+K)^2-u r*((z r)^2+K)+L*(u r)^2+C)=
        g*((v r)^2+K*(a r)^2)^2-(a r)^4*((v r)^2+K*(a r)^2)+L*(a r)^8+C*(a r)^4 := by
      dsimp [z,u]
      field_simp [hn]
    rw [hcon r hr] at he
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero 4 hn)
  · intro r hr
    have h := (ha r hr).pow 2
    have he : a^2=u := by funext x; rfl
    rw [he] at h
    apply h.congr_deriv
    dsimp [u,z]
    field_simp [(hreg r hr).1]
  · intro r hr
    have h := (hv r hr).div (ha r hr) (hreg r hr).1
    have he : v/a=z := by funext x; rfl
    rw [he] at h
    apply h.congr_deriv
    dsimp [V,z]
    field_simp [(hreg r hr).1]; ring

/-! AM. Exceptional parameter strata of the global obstruction. The
classification concerns the reduced conic, not every higher-derivative
semiclassical solution. -/

theorem am_zero_radiation_root (g L u z K : ℝ) (hu : u≠0)
    (h : conic g L 0 u (z^2+K)=0) :
    g*((z^2+K)/u)^2-(z^2+K)/u+L=0 := by
  have he : u^2*(g*((z^2+K)/u)^2-(z^2+K)/u+L)=conic g L 0 u (z^2+K) := by
    unfold conic
    field_simp [hu]; ring
  rw [h] at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero 2 hu)

theorem am_zero_radiation_two_roots (g L u z K p q : ℝ) (hu : u≠0) (hg : g≠0)
    (hs : g*(p+q)=1) (hp : g*p*q=L)
    (h : conic g L 0 u (z^2+K)=0) : (z^2+K)/u=p ∨ (z^2+K)/u=q := by
  have hr := am_zero_radiation_root g L u z K hu h
  let x := (z^2+K)/u
  have he : g*((x-p)*(x-q))=0 := by
    change g*x^2-x+L=0 at hr
    linear_combination hr-x*hs+hp
  rcases mul_eq_zero.mp ( (mul_eq_zero.mp he).resolve_left hg ) with h₁ | h₂
  · exact Or.inl (sub_eq_zero.mp h₁)
  · exact Or.inr (sub_eq_zero.mp h₂)

theorem am_degenerate_discriminant_iff (g L C u v : ℝ)
    (hd : 1-4*g*L=0) : conic g L C u v=0 ↔ (2*g*v-u)^2= -4*g*C := by
  constructor
  · intro h
    have he := d_conic_discriminant g L C u v h
    rw [hd] at he
    linear_combination he
  · intro h
    have hg : g≠0 := by intro h₀; norm_num [h₀] at hd
    unfold conic
    have he : 4*g*(g*v^2-u*v+L*u^2+C)=0 := by
      linear_combination h-u^2*hd
    exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) hg)

theorem am_degenerate_discriminant_sign (g L C u v : ℝ)
    (hd : 1-4*g*L=0) (h : conic g L C u v=0) : g*C≤0 := by
  have h₁ := (am_degenerate_discriminant_iff g L C u v hd).1 h
  nlinarith only [h₁,sq_nonneg (2*g*v-u)]

theorem am_degenerate_branches (g L C u v : ℝ) (hd : 1-4*g*L=0)
    (h : conic g L C u v=0) :
    v=(u+Real.sqrt (-4*g*C))/(2*g) ∨ v=(u-Real.sqrt (-4*g*C))/(2*g) := by
  have hg : g≠0 := by intro h₀; norm_num [h₀] at hd
  have h₁ := (am_degenerate_discriminant_iff g L C u v hd).1 h
  have hs : 0≤ -4*g*C := by rw [← h₁]; positivity
  have hs2 := Real.sq_sqrt hs
  have he : (2*g*v-u-Real.sqrt (-4*g*C))*(2*g*v-u+Real.sqrt (-4*g*C))=0 := by
    linear_combination h₁-hs2
  rcases mul_eq_zero.mp he with h₁ | h₂
  · left
    apply (eq_div_iff (mul_ne_zero (by norm_num) hg)).2
    nlinarith only [h₁]
  · right
    apply (eq_div_iff (mul_ne_zero (by norm_num) hg)).2
    nlinarith only [h₂]

theorem am_degenerate_velocity_cubic (g K u z du W : ℝ) (hg : g≠0)
    (hW : W=2*g*(z^2+K)-u) (hdu : du=2*u*z) :
    du^2=(2/g)*u^3+(2*W/g-4*K)*u^2 := by
  have hv : z^2+K=(u+W)/(2*g) := by
    apply (eq_div_iff (mul_ne_zero (by norm_num) hg)).2
    linear_combination -hW
  have hz : z^2=(u+W)/(2*g)-K := by linarith
  rw [hdu]
  calc
    (2*u*z)^2=4*u^2*z^2 := by ring
    _= (2/g)*u^3+(2*W/g-4*K)*u^2 := by rw [hz]; ring

/-- The static balance is sufficient as well as necessary for the two
reduced algebraic equations, for a positive radius. -/
theorem am_static_iff (g L C K u : ℝ) (hu : 0<u) :
    (L*u^2-K*u+g*K^2+C=0 ∧ (1-2*g*(K/u))*(0-K/u)= -2*C/u^2) ↔
    (K*u=2*(g*K^2+C) ∧ 2*L*u=K) := by
  constructor
  · rintro ⟨hf,hr⟩
    exact m_static_balance g L C K u hu hf hr
  · rintro ⟨hb,hl⟩
    constructor
    · linear_combination u/2*hl-hb/2
    · have he : (1-2*g*(K/u))*(0-K/u)=(-K*u+2*g*K^2)/u^2 := by
        field_simp [ne_of_gt hu]; ring
      rw [he]
      have hn : -K*u+2*g*K^2= -2*C := by linear_combination -hb
      rw [hn]

theorem am_static_actual_witness : ∃ (a : ℝ → ℝ), (∀ t, 0<a t) ∧
    (∀ t, HasDerivAt a 0 t) ∧
    (∀ t, conic 1 (1/8) 1 ((a t)^2) ((0:ℝ)^2+1)=0) ∧
    (∀ t, (1-2*(1/(a t)^2))*(0-1/(a t)^2)= -2/(a t)^4) := by
  refine ⟨fun _ => 2,?_,?_,?_,?_⟩
  · intro t; norm_num
  · intro t; exact hasDerivAt_const t 2
  · intro t; norm_num [conic]
  · intro t; norm_num

/-! AN. Robustness and hypothesis audit. Renormalization redistribution
is separated from changing the physical total R² coupling. Positivity of
the effective radiation constant is a physical restriction, not a theorem
of QFT. The trace anomaly and the FLRW geometric identities remain stated
physical inputs. -/

theorem an_effective_radiation_condition (κ C D : ℝ) (hκ : 0<κ) :
    0<C+κ*D/3 ↔ -3*C/κ<D := by
  constructor
  · intro h
    apply (div_lt_iff₀ hκ).2
    nlinarith only [h]
  · intro h
    have he := (div_lt_iff₀ hκ).1 h
    nlinarith only [he]

theorem an_R2_redistribution (g L C α β δ a H x R r : ℝ) :
    pConstraint g L C ((α+δ)+(β-δ)) a H x R r=
      pConstraint g L C (α+β) a H x R r := by
  have h : (α+δ)+(β-δ)=α+β := by ring
  rw [h]

theorem an_R2_trace_redistribution (g L α β δ H x y R r q : ℝ) :
    pTraceResidual g L ((α+δ)+(β-δ)) H x y R r q=
      pTraceResidual g L (α+β) H x y R r q := by
  have h : (α+δ)+(β-δ)=α+β := by ring
  rw [h]

theorem an_reduced_sector_not_generic (α β δ : ℝ) (h : α+β=0) (hδ : δ≠0) :
    (α+δ)+β≠0 := by
  intro he
  apply hδ
  linarith

theorem an_scale_invariance_growth (κ b α μ ν k σ : ℝ) (hμ : 0<μ) (hν : 0<ν) :
    zFlatInverse κ b (α+b*Real.log (ν^2/μ^2)) ν (-(σ^2+k^2))=0 ↔
    zFlatInverse κ b α μ (-(σ^2+k^2))=0 := by
  rw [ah_inverse_scale_invariant κ b α μ ν _ hμ hν]

/-- On the original constant-curvature-scalar background even arbitrary
finite R² trace shifts vanish. A constant trace shift cannot compensate
for the radiation-dependent Euler anomaly. -/
theorem an_trace_obstruction_all_local_shifts (g B C l L a b k α β Ha Hb ra rb qa qb : ℝ)
    (hg : g≠0) (hB : B≠0) (hC : C≠0) (ha : 0<a) (hb : 0<b) (hab : a≠b)
    (hra : ra=0) (hrb : rb=0) (hqa : qa=0) (hqb : qb=0)
    (h₁ : traceResidual g B C l L a+k+α*(-qa-3*Ha*ra)=0)
    (h₂ : traceResidual g B C l L b+k+β*(-qb-3*Hb*rb)=0) : False := by
  rw [g_box_constant Ha ra qa hra hqa,mul_zero,add_zero] at h₁
  rw [g_box_constant Hb rb qb hrb hqb,mul_zero,add_zero] at h₂
  exact g_constant_trace_counterterm g B C l L a b k hg hB hC ha hb hab h₁ h₂

/-! AJ/AK final bridges: the generated stationary polynomial is excluded
without taking the AG weight condition as an extra hypothesis. The real
witness is also transported into the complex-valued AG formulation. -/

noncomputable def ajValue (V : ℝ → ℂ) (p : ajPoly) (r : ℝ) : ℂ :=
  (p.map (fun x => x.1*agActualMon V x.2 r)).sum

noncomputable def ajStationary (n : ℕ) (c : ℕ → ℂ) : ajPoly :=
  ajDiff (ajGD n) ++ (List.range (n-1)).flatMap
    (fun i => ajScale (c (i+1)) (ajDiff (ajGD (i+1))))

theorem aj_value_cons (V : ℝ → ℂ) (x : ℂ × List ℕ) (p : ajPoly) (r : ℝ) :
    ajValue V (x::p) r=x.1*agActualMon V x.2 r+ajValue V p r := by
  rfl

theorem aj_value_fin (V : ℝ → ℂ) (p : ajPoly) (r : ℝ) :
    ajValue V p r=∑ i : Fin p.length, (p[i]).1*agActualMon V (p[i]).2 r := by
  induction p with
  | nil => simp [ajValue]
  | cons x p ih =>
    rw [aj_value_cons]
    simp only [List.length_cons,Fin.sum_univ_succ]
    change x.1*agActualMon V x.2 r+ajValue V p r=
      x.1*agActualMon V x.2 r+∑ i : Fin p.length, (p[i]).1*agActualMon V (p[i]).2 r
    rw [ih]

theorem aj_stationary_normal (n : ℕ) (hn : 0<n) (c : ℕ → ℂ) :
    ∃ p : ajPoly, ajStationary n c=(-2,[2*n-1])::p ∧
      ∀ x∈p, (x.2.length=1 ∧ x.2.sum<2*n-1) ∨
        (2≤x.2.length ∧ 2*x.2.length+x.2.sum≤2+(2*n-1)) := by
  obtain ⟨p,hp,hg⟩ := aj_gd_flow_normal n hn
  refine ⟨p++(List.range (n-1)).flatMap (fun i => ajScale (c (i+1)) (ajDiff (ajGD (i+1)))),?_,?_⟩
  · unfold ajStationary
    rw [hp]
    rfl
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact Or.inr (aj_nonlinear_flow_weight n p hg x h)
    · obtain ⟨i,hi,hx⟩ := List.mem_flatMap.mp h
      unfold ajScale at hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      have hin := List.mem_range.mp hi
      exact aj_lower_flow_weight (i+1) n (by omega) (by omega) y hy

/-- All stationary levels of the explicitly generated hierarchy, with
arbitrary lower-flow coefficients, are excluded on a regular nonconstant
reduced trajectory. The weights are a conclusion of AJ, not an assumption. -/
theorem aj_global_stationary_exclusion (b g L C K : ℂ)
    (hb : b≠0) (hg : g≠0) (hC : C≠0) (hb2 : b^2=1-4*g*L)
    (u z V : ℝ → ℂ) (U : Set ℝ) (hU : IsOpen U)
    (n : ℕ) (hn : 0<n) (c : ℕ → ℂ)
    (hi : (Set.range (fun r : U => u r)).Infinite)
    (hreg : ∀ r∈U, u r≠0 ∧ z r≠0)
    (hcon : ∀ r∈U, g*((z r)^2+K)^2-u r*((z r)^2+K)+L*(u r)^2+C=0)
    (hu : ∀ r∈U, HasDerivAt u (2*u r*z r) r)
    (hz : ∀ r∈U, HasDerivAt z (V r-(z r)^2-K) r) :
    ¬ ∀ r∈U, ajValue V (ajStationary n c) r=0 := by
  obtain ⟨p,hp,hw⟩ := aj_stationary_normal n hn c
  let js : Fin p.length → List ℕ := fun i => (p[i]).2
  let cs : Fin p.length → ℂ := fun i => -(1:ℂ)/2*(p[i]).1
  have hweight : ∀ i ∈ (Finset.univ : Finset (Fin p.length)),
      (js i).length=0 ∧ (js i).sum=0 ∨
      (js i).length=1 ∧ (js i).sum<2*n-1 ∨
      2≤(js i).length ∧ 2*(js i).length+(js i).sum≤2+(2*n-1) := by
    intro i _
    exact Or.inr (hw (p[i]) (List.getElem_mem i.isLt))
  have hobs := ag_ebot_global_spectral_rigidity b g L C K hb hg hC hb2 u z V U hU
    (2*n-1) Finset.univ js cs hweight hi hreg hcon hu hz
  intro h
  apply hobs
  intro r hr
  have he := h r hr
  rw [hp,aj_value_cons,aj_value_fin] at he
  simp only [agActualMon,mul_one] at he
  have hsum : (∑ i : Fin p.length, cs i*agActualMon V (js i) r)=
      (-(1:ℂ)/2)*∑ i : Fin p.length, (p[i]).1*agActualMon V (p[i]).2 r := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [cs,js]
    ring
  rw [hsum]
  linear_combination (-(1:ℂ)/2)*he

/-- The real clock witness satisfies the hypotheses of the complex-valued
obstruction theorem with all parameters fixed explicitly. -/
theorem ak_nonvacuous_global_hierarchy : ∃ (u z V : ℝ → ℂ) (ε : ℝ),
    0<ε ∧ u 0=4 ∧ z 0=1 ∧
    (Set.range (fun r : Set.Ioo (-ε) ε => u r)).Infinite ∧
    (∀ r∈Set.Ioo (-ε) ε, u r≠0 ∧ z r≠0 ∧
      (z r)^4-u r*(z r)^2+(1/8)*(u r)^2+1=0 ∧
      HasDerivAt u (2*u r*z r) r ∧ HasDerivAt z (V r-(z r)^2) r) ∧
    ∀ (n : ℕ), 0<n → ∀ c : ℕ → ℂ,
      ¬ ∀ r∈Set.Ioo (-ε) ε, ajValue V (ajStationary n c) r=0 := by
  obtain ⟨ur,zr,ε,hε,hu0,hz0,_,hi,h⟩ := ak_regular_dynamic_witness
  let u : ℝ → ℂ := fun r => (ur r : ℂ)
  let z : ℝ → ℂ := fun r => (zr r : ℂ)
  let V : ℝ → ℂ := fun r => ((deriv zr r : ℝ) : ℂ)+(z r)^2
  let U := Set.Ioo (-ε) ε
  have hU : IsOpen U := isOpen_Ioo
  have hci : (Set.range (fun r : U => u r)).Infinite := by
    have hi' : (Complex.ofReal '' (Set.range (fun r : U => ur r))).Infinite :=
      hi.image Complex.ofReal_injective.injOn
    apply hi'.mono
    rintro x ⟨y,⟨r,rfl⟩,rfl⟩
    exact ⟨r,rfl⟩
  have hreg (r : ℝ) (hr : r∈U) : u r≠0 ∧ z r≠0 := by
    constructor
    · change (↑(ur r):ℂ)≠0
      exact_mod_cast (ne_of_gt (h r hr).1)
    · change (↑(zr r):ℂ)≠0
      exact_mod_cast (ne_of_gt (h r hr).2.1)
  have hcon (r : ℝ) (hr : r∈U) : (z r)^4-u r*(z r)^2+(1/8)*(u r)^2+1=0 := by
    have he := (h r hr).2.2.2.1
    unfold conic at he
    simp only [add_zero,one_mul] at he
    have he' : (zr r)^4-ur r*(zr r)^2+(1/8)*(ur r)^2+1=0 := by
      linear_combination he
    change (↑(zr r):ℂ)^4-↑(ur r)*(↑(zr r):ℂ)^2+(1/8)*(↑(ur r):ℂ)^2+1=0
    have hc := congrArg Complex.ofReal he'
    push_cast at hc
    exact hc
  have hud (r : ℝ) (hr : r∈U) : HasDerivAt u (2*u r*z r) r := by
    have he := ((h r hr).2.2.2.2.1).ofReal_comp
    change HasDerivAt (fun r => (ur r : ℂ)) (2*(ur r : ℂ)*(zr r : ℂ)) r
    push_cast at he
    exact he
  have hzd (r : ℝ) (hr : r∈U) : HasDerivAt z (V r-(z r)^2) r := by
    have he := ((h r hr).2.2.2.2.2).hasDerivAt.ofReal_comp
    change HasDerivAt (fun r => (zr r : ℂ)) (((deriv zr r : ℝ) : ℂ)+(z r)^2-(z r)^2) r
    simpa only [add_sub_cancel_right] using he
  refine ⟨u,z,V,ε,hε,by simp [u,hu0],by simp [z,hz0],hci,?_,?_⟩
  · intro r hr
    exact ⟨(hreg r hr).1,(hreg r hr).2,hcon r hr,hud r hr,hzd r hr⟩
  · intro n hn c
    let b : ℂ := (Real.sqrt (1/2):ℝ)
    have hb : b≠0 := by
      change (↑(Real.sqrt (1/2)):ℂ)≠0
      exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<1/2)))
    have hb2 : b^2=1-4*(1:ℂ)*(1/8) := by
      have he := Real.sq_sqrt (by norm_num : (0:ℝ)≤1/2)
      have hc : b^2=(1/2:ℂ) := by
        change (↑(Real.sqrt (1/2)):ℂ)^2=(1/2:ℂ)
        calc
          (↑(Real.sqrt (1/2)):ℂ)^2 =
              ((Real.sqrt (1/2)^2 : ℝ):ℂ) := (Complex.ofReal_pow _ _).symm
          _ = ((1/2 : ℝ):ℂ) := congrArg Complex.ofReal he
          _ = (1/2:ℂ) := by norm_num
      rw [hc]
      norm_num
    apply aj_global_stationary_exclusion b 1 (1/8) 1 0 hb (by norm_num) (by norm_num) hb2
      u z V U hU n hn c hci hreg
    · intro r hr
      have he := hcon r hr
      simp only [add_zero,one_mul]
      linear_combination he
    · exact hud
    · intro r hr
      simpa using hzd r hr
/-! AJ semantics of the differential-polynomial representation. -/

theorem aj_list_sum_mul {α : Type*} (xs : List α) (f : α → ℂ) (c : ℂ) :
    (xs.map (fun x => c*f x)).sum=c*(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    ring

theorem aj_monomial_derivative (V : ℝ → ℂ) (r : ℝ)
    (h : ∀ j : ℕ, DifferentiableAt ℝ (agActual V j) r) (js : List ℕ) :
    HasDerivAt (agActualMon V js)
      (((ajDMon js).map (fun ks => agActualMon V ks r)).sum) r := by
  induction js with
  | nil =>
    exact hasDerivAt_const r (1:ℂ)
  | cons j js ih =>
    have hd : HasDerivAt (agActual V j) (agActual V (j+1) r) r := (h j).hasDerivAt
    have hm := hd.mul ih
    have he : agActual V j*agActualMon V js=agActualMon V (j::js) := by funext x; rfl
    rw [he] at hm
    apply hm.congr_deriv
    change agActual V (j+1) r*agActualMon V js r+
      agActual V j r*((ajDMon js).map (fun ks => agActualMon V ks r)).sum=
      agActual V (j+1) r*agActualMon V js r+
      (((ajDMon js).map (fun ks => j::ks)).map (fun ks => agActualMon V ks r)).sum
    rw [List.map_map]
    change _=agActual V (j+1) r*agActualMon V js r+
      ((ajDMon js).map (fun ks => agActual V j r*agActualMon V ks r)).sum
    rw [aj_list_sum_mul]

theorem aj_value_append (V : ℝ → ℂ) (p q : ajPoly) (r : ℝ) :
    ajValue V (p++q) r=ajValue V p r+ajValue V q r := by
  unfold ajValue
  rw [List.map_append,List.sum_append]

theorem aj_value_diff (V : ℝ → ℂ) (r : ℝ)
    (h : ∀ j : ℕ, DifferentiableAt ℝ (agActual V j) r) (p : ajPoly) :
    HasDerivAt (fun x => ajValue V p x) (ajValue V (ajDiff p) r) r := by
  induction p with
  | nil => exact hasDerivAt_const r (0:ℂ)
  | cons x p ih =>
    have hd := ((aj_monomial_derivative V r h x.2).const_mul x.1).add ih
    have he : (fun y => x.1*agActualMon V x.2 y)+(fun r => ajValue V p r)=
        (fun r => ajValue V (x::p) r) := by
      funext y
      rfl
    change HasDerivAt ((fun y => x.1*agActualMon V x.2 y)+(fun r => ajValue V p r)) _ r at hd
    rw [he] at hd
    apply hd.congr_deriv
    have hf : ajDiff (x::p)=(ajDMon x.2).map (fun js => (x.1,js))++ajDiff p := by rfl
    rw [hf,aj_value_append]
    have hscale : ajValue V ((ajDMon x.2).map (fun js => (x.1,js))) r=
        x.1*((ajDMon x.2).map (fun ks => agActualMon V ks r)).sum := by
      unfold ajValue
      rw [List.map_map]
      exact aj_list_sum_mul _ _ _
    rw [hscale]

/-! AK. Recover the actual positive scale factor rather than stopping at
an auxiliary u=a² trajectory. The clock construction above is local for
the physical equation; the following theorem does not assert a global
solution of that equation. -/

theorem ak_scale_factor_witness : ∃ (a v w : ℝ → ℝ) (ε : ℝ),
    0<ε ∧ a 0=2 ∧ v 0=2 ∧
    (Set.range (fun r : Set.Ioo (-ε) ε => (a r)^2)).Infinite ∧
    (∀ r∈Set.Ioo (-ε) ε, 0<a r ∧ 0<v r ∧
      HasDerivAt a (v r) r ∧ HasDerivAt v (w r) r ∧
      (v r)^4-(a r)^4*(v r)^2+(1/8)*(a r)^8+(a r)^4=0) := by
  obtain ⟨u,z,ε,hε,hu0,hz0,_,hi,h⟩ := ak_regular_dynamic_witness
  let a : ℝ → ℝ := fun r => Real.sqrt (u r)
  let v : ℝ → ℝ := fun r => a r*z r
  let w : ℝ → ℝ := deriv v
  have ha0 : a 0=2 := by norm_num [a,hu0]
  have hv0 : v 0=2 := by simp [v,ha0,hz0]
  have hs (r : ℝ) (hr : r∈Set.Ioo (-ε) ε) : (a r)^2=u r :=
    Real.sq_sqrt (h r hr).1.le
  have hap (r : ℝ) (hr : r∈Set.Ioo (-ε) ε) : 0<a r := Real.sqrt_pos.2 (h r hr).1
  have had (r : ℝ) (hr : r∈Set.Ioo (-ε) ε) : HasDerivAt a (v r) r := by
    have hd := ((h r hr).2.2.2.2.1).sqrt (ne_of_gt (h r hr).1)
    apply hd.congr_deriv
    change 2*u r*z r/(2*a r)=a r*z r
    rw [← hs r hr]
    field_simp [ne_of_gt (hap r hr)]
  have hvi : (Set.range (fun r : Set.Ioo (-ε) ε => (a r)^2)).Infinite := by
    apply hi.mono
    rintro y ⟨r,rfl⟩
    exact ⟨r,hs r r.property⟩
  refine ⟨a,v,w,ε,hε,ha0,hv0,hvi,?_⟩
  intro r hr
  have hvd : DifferentiableAt ℝ v r :=
    (had r hr).differentiableAt.mul (h r hr).2.2.2.2.2
  refine ⟨hap r hr,mul_pos (hap r hr) (h r hr).2.1,had r hr,hvd.hasDerivAt,?_⟩
  have he := (h r hr).2.2.2.1
  unfold conic at he
  rw [← hs r hr] at he
  dsimp [v]
  linear_combination (a r)^4*he

/-- The GLT potential itself excludes the full generated stationary
hierarchy, with no separately assumed monomial weights. -/
theorem al_glt_stationary_exclusion (b g L C K : ℂ)
    (hb : b≠0) (hg : g≠0) (hC : C≠0) (hb2 : b^2=1-4*g*L)
    (a v w : ℝ → ℂ) (U : Set ℝ) (hU : IsOpen U)
    (n : ℕ) (hn : 0<n) (c : ℕ → ℂ)
    (hi : (Set.range (fun r : U => (a r)^2)).Infinite)
    (hreg : ∀ r∈U, a r≠0 ∧ v r≠0)
    (ha : ∀ r∈U, HasDerivAt a (v r) r) (hv : ∀ r∈U, HasDerivAt v (w r) r)
    (hcon : ∀ r∈U, g*((v r)^2+K*(a r)^2)^2-(a r)^4*((v r)^2+K*(a r)^2)+
      L*(a r)^8+C*(a r)^4=0) :
    ¬ ∀ r∈U, ajValue (fun r => w r/a r+K) (ajStationary n c) r=0 := by
  let V : ℝ → ℂ := fun r => w r/a r+K
  obtain ⟨p,hp,hw⟩ := aj_stationary_normal n hn c
  let js : Fin p.length → List ℕ := fun i => (p[i]).2
  let cs : Fin p.length → ℂ := fun i => -(1:ℂ)/2*(p[i]).1
  have hweight : ∀ i ∈ (Finset.univ : Finset (Fin p.length)),
      (js i).length=0 ∧ (js i).sum=0 ∨
      (js i).length=1 ∧ (js i).sum<2*n-1 ∨
      2≤(js i).length ∧ 2*(js i).length+(js i).sum≤2+(2*n-1) := by
    intro i _
    exact Or.inr (hw (p[i]) (List.getElem_mem i.isLt))
  have hobs := al_glt_global_obstruction b g L C K hb hg hC hb2 a v w U hU
    (2*n-1) Finset.univ js cs hweight hi hreg ha hv hcon
  intro h
  apply hobs
  intro r hr
  change agActual V (2*n-1) r+∑ i : Fin p.length, cs i*agActualMon V (js i) r=0
  have he : ajValue V (ajStationary n c) r=0 := h r hr
  rw [hp,aj_value_cons,aj_value_fin] at he
  simp only [agActualMon,mul_one] at he
  have hsum : (∑ i : Fin p.length, cs i*agActualMon V (js i) r)=
      (-(1:ℂ)/2)*∑ i : Fin p.length, (p[i]).1*agActualMon V (p[i]).2 r := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [cs,js]
    ring
  rw [hsum]
  linear_combination (-(1:ℂ)/2)*he

/-! AM. The zero-anomaly and zero-radiation cases are not counterexamples
inside the generic hypotheses. In each case the reduced constraint has
the classical quartic form (with a constant effective vacuum root in
the second case). -/

theorem am_classical_quartic_iff (L C K a v : ℝ) (ha : a≠0) :
    conic 0 L C (a^2) ((v/a)^2+K)=0 ↔ v^2=C-K*a^2+L*a^4 := by
  have h : conic 0 L C (a^2) ((v/a)^2+K)=C-K*a^2+L*a^4-v^2 := by
    unfold conic
    field_simp [ha]; ring
  rw [h]
  constructor <;> intro he <;> linarith

theorem am_zero_radiation_real_roots (g L u z K : ℝ) (hu : u≠0) (hg : g≠0)
    (h : conic g L 0 u (z^2+K)=0) :
    0≤1-4*g*L ∧ ((z^2+K)/u=(1-Real.sqrt (1-4*g*L))/(2*g) ∨
      (z^2+K)/u=(1+Real.sqrt (1-4*g*L))/(2*g)) := by
  have hr := am_zero_radiation_root g L u z K hu h
  let x := (z^2+K)/u
  change g*x^2-x+L=0 at hr
  have hs : (2*g*x-1)^2=1-4*g*L := by linear_combination 4*g*hr
  have hd : 0≤1-4*g*L := by rw [← hs]; positivity
  refine ⟨hd,?_⟩
  have hsq := Real.sq_sqrt hd
  have hf : (2*g*x-1-Real.sqrt (1-4*g*L))*(2*g*x-1+Real.sqrt (1-4*g*L))=0 := by
    linear_combination hs-hsq
  rcases mul_eq_zero.mp hf with h₁ | h₂
  · right
    apply (eq_div_iff (mul_ne_zero (by norm_num) hg)).2
    linear_combination h₁
  · left
    apply (eq_div_iff (mul_ne_zero (by norm_num) hg)).2
    linear_combination h₂

/-- Static positive radii in the physical sign sector are completely
classified by the double-root condition. -/
theorem am_static_positive_classification (g L C K : ℝ) (hg : 0<g) (hC : 0<C) :
    (∃ u : ℝ, 0<u ∧ L*u^2-K*u+g*K^2+C=0 ∧
      (1-2*g*(K/u))*(0-K/u)= -2*C/u^2) ↔
    0<K ∧ 0<L ∧ K^2=4*L*(g*K^2+C) := by
  constructor
  · rintro ⟨u,hu,hf,hr⟩
    obtain ⟨hb,hl⟩ := m_static_balance g L C K u hu hf hr
    obtain ⟨hk,hL⟩ := m_static_positive_parameters g L C K u hg hC hu hb hl
    exact ⟨hk,hL,by linarith [m_static_discriminant_zero g L C K u hb hl]⟩
  · rintro ⟨hk,hL,he⟩
    let u := K/(2*L)
    have hu : 0<u := div_pos hk (by positivity)
    have hden : 2*L≠0 := mul_ne_zero (by norm_num) (ne_of_gt hL)
    have hl : 2*L*u=K := by dsimp [u]; field_simp [ne_of_gt hL]
    have hb : K*u=2*(g*K^2+C) := by
      dsimp [u]
      rw [← mul_div_assoc]
      apply (div_eq_iff hden).2
      linear_combination he
    obtain ⟨hf,hr⟩ := (am_static_iff g L C K u hu).2 ⟨hb,hl⟩
    exact ⟨u,hu,hf,hr⟩

/-! AO. Resolvent-to-Lax algebra. These statements isolate the exact
cancellation and differential-expression identity. The subsequent coefficient proof uses the actual ajGD definition. -/

theorem ao_resolvent_cancellation {A : Type*} [CommRing A]
    (q R R1 R2 R3 V V1 : A) (hR : IsUnit R) (h2 : IsUnit (2:A))
    (hd : 2*R*R1=q*(2*R1*R2+2*R*R3-2*R1*R2-4*V1*R^2-8*V*R*R1)) :
    R1=q*(R3-4*V*R1-2*V1*R) := by
  have h : (2*R)*(R1-q*(R3-4*V*R1-2*V1*R))=0 := by
    linear_combination hd
  have hu := h2.mul hR
  obtain ⟨u,hu⟩ := hu
  rw [← hu] at h
  have he := congrArg (fun x : A => (↑(u⁻¹):A)*x) h
  exact sub_eq_zero.mp (by simpa [← mul_assoc] using he)

/-- Local commutator [L,A_f], L=-D²+V, A_f=fD-f'/2.
The jet expression on the left is the full Leibniz expansion. -/
theorem ao_lax_commutator_jet (f f1 f2 f3 V V1 ψ ψ1 ψ2 ψ3 : ℂ) :
    -(f2*ψ1+2*f1*ψ2+f*ψ3-(f3*ψ+2*f2*ψ1+f1*ψ2)/2)
      +V*(f*ψ1-f1*ψ/2)
      -(f*(-ψ3+V1*ψ+V*ψ1)-f1*(-ψ2+V*ψ)/2)
    = -2*f1*ψ2+(f3/2-f*V1)*ψ := by ring

theorem ao_lax_eigenfunction_reduction (f f1 f3 V V1 E ψ ψ2 : ℂ)
    (h : ψ2=(V-E)*ψ) :
    -2*f1*ψ2+(f3/2-f*V1)*ψ =
      ((f3-4*V*f1-2*V1*f)/2+2*E*f1)*ψ := by
  rw [h]; ring

/-- A coefficient satisfying the classical normalized Lenard relation gives
exactly the telescoping commutator coefficient with spectral parameter -1/(4q). -/
theorem ao_lenard_lax_step (f f1 f3 V V1 next E : ℂ)
    (h : next=f3-4*V*f1-2*V1*f) :
    (f3/2-f*V1)-2*f1*(V-E)=next/2+2*E*f1 := by rw [h]; ring

theorem ao_lax_telescoping (n : ℕ) (E : ℂ) (d : ℕ → ℂ) (h0 : d 0=0) :
    (∑ j ∈ Finset.range n, (-(4*E))^(n-1-j)*(d (j+1)/2+2*E*d j))=d n/2 := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hsum : (∑ j ∈ Finset.range n, (-(4*E))^(n+1-1-j)*(d (j+1)/2+2*E*d j))=
        (-(4*E))*(∑ j ∈ Finset.range n, (-(4*E))^(n-1-j)*(d (j+1)/2+2*E*d j)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have he : n+1-1-j=(n-1-j)+1 := by omega
      rw [he,pow_succ]; ring
    rw [hsum,ih]
    rw [show n+1-1-n=0 by omega,pow_zero,one_mul]; ring


/-! AO continuation. Evaluate the existing list representation as genuine
commutative differential polynomials, then compare all resolvent
coefficients. No analyticity in the formal parameter is assumed. -/

theorem ao_monomial_append (V : ℝ → ℂ) (xs ys : List ℕ) (r : ℝ) :
    agActualMon V (xs++ys) r=agActualMon V xs r*agActualMon V ys r := by
  induction xs with
  | nil => simp [agActualMon]
  | cons j js ih =>
    change agActual V j r*agActualMon V (js++ys) r=
      (agActual V j r*agActualMon V js r)*agActualMon V ys r
    rw [ih,mul_assoc]

theorem ao_value_scale (V : ℝ → ℂ) (c : ℂ) (p : ajPoly) (r : ℝ) :
    ajValue V (ajScale c p) r=c*ajValue V p r := by
  induction p with
  | nil => simp [ajValue,ajScale]
  | cons x p ih =>
    change ajValue V ((c*x.1,x.2)::ajScale c p) r=c*ajValue V (x::p) r
    rw [aj_value_cons,aj_value_cons,ih]; ring

theorem ao_value_map_prod (V : ℝ → ℂ) (x : ℂ × List ℕ) (p : ajPoly) (r : ℝ) :
    ajValue V (p.map (fun y => (x.1*y.1,x.2++y.2))) r=
      (x.1*agActualMon V x.2 r)*ajValue V p r := by
  induction p with
  | nil => simp [ajValue]
  | cons y p ih =>
    rw [List.map_cons,aj_value_cons,aj_value_cons,ih,ao_monomial_append]; ring

theorem ao_value_prod (V : ℝ → ℂ) (p q : ajPoly) (r : ℝ) :
    ajValue V (ajProd p q) r=ajValue V p r*ajValue V q r := by
  induction p with
  | nil => simp [ajValue,ajProd]
  | cons x p ih =>
    change ajValue V ((q.map (fun y => (x.1*y.1,x.2++y.2)))++ajProd p q) r=
      ajValue V (x::p) r*ajValue V q r
    rw [aj_value_append,ao_value_map_prod,ih,aj_value_cons]; ring

theorem ao_value_flat_range (V : ℝ → ℂ) (f : ℕ → ajPoly) (n : ℕ) (r : ℝ) :
    ajValue V ((List.range n).flatMap f) r=∑ i ∈ Finset.range n, ajValue V (f i) r := by
  induction n with
  | zero => simp [ajValue]
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,aj_value_append,ih,Finset.sum_range_succ]

noncomputable def aoIter (j : ℕ) (p : ajPoly) : ajPoly :=
  match j with
  | 0 => p
  | j+1 => ajDiff (aoIter j p)

noncomputable def aoF (V : ℝ → ℂ) (j n : ℕ) (r : ℝ) : ℂ := ajValue V (aoIter j (ajGD n)) r

theorem ao_f_derivative (V : ℝ → ℂ) (j n : ℕ) (r : ℝ)
    (h : ∀ i : ℕ, DifferentiableAt ℝ (agActual V i) r) :
    HasDerivAt (aoF V j n) (aoF V (j+1) n r) r :=
  aj_value_diff V r h (aoIter j (ajGD n))

theorem ao_f_initial (V : ℝ → ℂ) (r : ℝ) :
    aoF V 0 0 r=1 ∧ aoF V 1 0 r=0 ∧ aoF V 2 0 r=0 ∧ aoF V 3 0 r=0 ∧
    aoF V 0 1 r=-2*V r := by
  simp [aoF,aoIter,ajGD,ajDiff,ajDMon,ajValue,agActualMon,agActual]

noncomputable def aoConv (f g : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (n+1), f i*g (n-i)

theorem ao_conv_split (f g : ℕ → ℂ) (n : ℕ) :
    aoConv f g (n+1)=f 0*g (n+1)+(∑ i ∈ Finset.range n, f (i+1)*g (n-i))+
      f (n+1)*g 0 := by
  unfold aoConv
  rw [Finset.sum_range_succ,Finset.sum_range_succ']
  have he : (∑ i ∈ Finset.range n, f (i+1)*g (n+1-(i+1)))=
      ∑ i ∈ Finset.range n, f (i+1)*g (n-i) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [show n+1-(i+1)=n-i by omega]
  rw [he]
  simp only [Nat.sub_zero,Nat.sub_self]
  ring

set_option maxHeartbeats 4000000 in
/-- Coefficient recursion of the actual AJ list representation after
semantic evaluation. The recursive cut-off is discharged at each index. -/
theorem ao_evaluated_step (V : ℝ → ℂ) (r : ℝ) (n : ℕ) :
    aoF V 0 (n+2) r=aoF V 2 (n+1) r-4*V r*aoF V 0 (n+1) r+
    (∑ i ∈ Finset.range n, (aoF V 0 (i+1) r*aoF V 2 (n-i) r-
      aoF V 1 (i+1) r*aoF V 1 (n-i) r/2-
      2*V r*aoF V 0 (i+1) r*aoF V 0 (n-i) r))-
    (∑ i ∈ Finset.range (n+1), aoF V 0 (i+1) r*aoF V 0 (n+1-i) r)/2 := by
  let f : ℕ → ajPoly := fun i => if i<n+2 then ajGD i else []
  have hf (i : ℕ) (hi : i<n+2) : f i=ajGD i := by simp [f,hi]
  have hV : ajValue V ajV r=V r := by simp [ajV,ajValue,agActualMon,agActual]
  change ajValue V (ajGD (n+2)) r=_
  rw [ajGD]
  change ajValue V (ajStep n f) r=_
  unfold ajStep ajRest
  rw [aj_value_append,aj_value_append,aj_value_append,ao_value_scale,ao_value_prod,hV,hf (n+1) (by omega),
    ao_value_flat_range,ao_value_flat_range]
  have hsum : (∑ i ∈ Finset.range n, ajValue V
      (ajProd (f (i+1)) (ajDiff (ajDiff (f (n-i)))) ++
       ajScale (-(1:ℂ)/2) (ajProd (ajDiff (f (i+1))) (ajDiff (f (n-i)))) ++
       ajScale (-2) (ajProd ajV (ajProd (f (i+1)) (f (n-i))))) r)=
      ∑ i ∈ Finset.range n, (aoF V 0 (i+1) r*aoF V 2 (n-i) r-
      aoF V 1 (i+1) r*aoF V 1 (n-i) r/2-
      2*V r*aoF V 0 (i+1) r*aoF V 0 (n-i) r) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    simp only [aj_value_append,ao_value_scale,ao_value_prod,hV,hf (i+1) (by omega),hf (n-i) (by omega),aoF,aoIter]
    ring
  have hsum₂ : (∑ i ∈ Finset.range (n+1), ajValue V
      (ajScale (-(1:ℂ)/2) (ajProd (f (i+1)) (f (n+1-i)))) r)=
      (-(1:ℂ)/2)*(∑ i ∈ Finset.range (n+1), aoF V 0 (i+1) r*aoF V 0 (n+1-i) r) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [ao_value_scale,ao_value_prod,hf (i+1) (by omega),hf (n+1-i) (by omega)]
    rfl
  rw [hsum,hsum₂]
  simp only [aoF,aoIter]
  ring

/-- The full formal resolvent equation at every positive coefficient.
The zero coefficient is the separate normalized constant f0=1. -/
theorem ao_resolvent_coeff (V : ℝ → ℂ) (r : ℝ) (n : ℕ) :
    aoConv (fun i => aoF V 0 i r) (fun i => aoF V 0 i r) (n+1)=
      2*aoConv (fun i => aoF V 0 i r) (fun i => aoF V 2 i r) n-
      aoConv (fun i => aoF V 1 i r) (fun i => aoF V 1 i r) n-
      4*V r*aoConv (fun i => aoF V 0 i r) (fun i => aoF V 0 i r) n := by
  obtain ⟨h0,h1,h2,_,h01⟩ := ao_f_initial V r
  cases n with
  | zero => simp [aoConv,Finset.sum_range_succ,h0,h1,h2,h01]; ring
  | succ n =>
    rw [ao_conv_split,ao_conv_split,ao_conv_split,ao_conv_split]
    simp only [h0,h1,h2,one_mul,mul_one,mul_zero,zero_mul,add_zero,zero_add]
    have h := ao_evaluated_step V r n
    have hsum : (∑ i ∈ Finset.range n, (aoF V 0 (i+1) r*aoF V 2 (n-i) r-
      aoF V 1 (i+1) r*aoF V 1 (n-i) r/2-
      2*V r*aoF V 0 (i+1) r*aoF V 0 (n-i) r)) =
      (∑ i ∈ Finset.range n, aoF V 0 (i+1) r*aoF V 2 (n-i) r)-
      (∑ i ∈ Finset.range n, aoF V 1 (i+1) r*aoF V 1 (n-i) r)/2-
      2*V r*(∑ i ∈ Finset.range n, aoF V 0 (i+1) r*aoF V 0 (n-i) r) := by
      have hB : (∑ i ∈ Finset.range n, aoF V 1 (i+1) r*aoF V 1 (n-i) r/2)=
          (∑ i ∈ Finset.range n, aoF V 1 (i+1) r*aoF V 1 (n-i) r)/2 := by
        simp only [div_eq_mul_inv,Finset.sum_mul]
      have hC : (∑ i ∈ Finset.range n, 2*V r*aoF V 0 (i+1) r*aoF V 0 (n-i) r)=
          2*V r*(∑ i ∈ Finset.range n, aoF V 0 (i+1) r*aoF V 0 (n-i) r) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _; ring
      rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,hB,hC]
    rw [hsum] at h
    linear_combination 2*h

theorem ao_conv_derivative (V : ℝ → ℂ) (j k n : ℕ) (r : ℝ)
    (h : ∀ i : ℕ, DifferentiableAt ℝ (agActual V i) r) :
    HasDerivAt (fun t => aoConv (fun i => aoF V j i t) (fun i => aoF V k i t) n)
      (aoConv (fun i => aoF V (j+1) i r) (fun i => aoF V k i r) n+
       aoConv (fun i => aoF V j i r) (fun i => aoF V (k+1) i r) n) r := by
  unfold aoConv
  rw [← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  exact (ao_f_derivative V j i r h).mul (ao_f_derivative V k (n-i) r h)

noncomputable def aoSeries (V : ℝ → ℂ) (j : ℕ) (r : ℝ) : PowerSeries ℂ :=
  PowerSeries.mk (fun i => aoF V j i r)

theorem ao_series_conv (V : ℝ → ℂ) (j k n : ℕ) (r : ℝ) :
    PowerSeries.coeff n (aoSeries V j r*aoSeries V k r)=
      aoConv (fun i => aoF V j i r) (fun i => aoF V k i r) n := by
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [aoSeries,aoConv]

/-- Differentiation of the nonlinear resolvent coefficient identity, using
actual derivatives of differential monomials. -/
theorem ao_differentiated_coeff (V : ℝ → ℂ) (r : ℝ) (n : ℕ)
    (h : ∀ i : ℕ, DifferentiableAt ℝ (agActual V i) r) :
    aoConv (fun i => aoF V 1 i r) (fun i => aoF V 0 i r) (n+1)+
    aoConv (fun i => aoF V 0 i r) (fun i => aoF V 1 i r) (n+1)=
    2*(aoConv (fun i => aoF V 1 i r) (fun i => aoF V 2 i r) n+
       aoConv (fun i => aoF V 0 i r) (fun i => aoF V 3 i r) n)-
    (aoConv (fun i => aoF V 2 i r) (fun i => aoF V 1 i r) n+
       aoConv (fun i => aoF V 1 i r) (fun i => aoF V 2 i r) n)-
    (4*agActual V 1 r*aoConv (fun i => aoF V 0 i r) (fun i => aoF V 0 i r) n+
     4*V r*(aoConv (fun i => aoF V 1 i r) (fun i => aoF V 0 i r) n+
       aoConv (fun i => aoF V 0 i r) (fun i => aoF V 1 i r) n)) := by
  have hv : HasDerivAt V (agActual V 1 r) r := (h 0).hasDerivAt
  have hl := ao_conv_derivative V 0 0 (n+1) r h
  have hr := (((ao_conv_derivative V 0 2 n r h).const_mul 2).sub
    (ao_conv_derivative V 1 1 n r h)).sub
      ((hv.const_mul 4).mul (ao_conv_derivative V 0 0 n r h))
  have he : (fun t => aoConv (fun i => aoF V 0 i t) (fun i => aoF V 0 i t) (n+1))=
      (fun t => 2*aoConv (fun i => aoF V 0 i t) (fun i => aoF V 2 i t) n-
      aoConv (fun i => aoF V 1 i t) (fun i => aoF V 1 i t) n-
      4*V t*aoConv (fun i => aoF V 0 i t) (fun i => aoF V 0 i t) n) :=
    funext (fun t => ao_resolvent_coeff V t n)
  change HasDerivAt (fun t => 2*aoConv (fun i => aoF V 0 i t) (fun i => aoF V 2 i t) n-
      aoConv (fun i => aoF V 1 i t) (fun i => aoF V 1 i t) n-
      4*V t*aoConv (fun i => aoF V 0 i t) (fun i => aoF V 0 i t) n) _ r at hr
  rw [← he] at hr
  exact hl.unique hr

/-- All coefficients of the differentiated formal resolvent, including
coefficient zero. Constants are embedded by C, never by analytic summation. -/
theorem ao_differentiated_series (V : ℝ → ℂ) (r : ℝ)
    (h : ∀ i : ℕ, DifferentiableAt ℝ (agActual V i) r) :
    aoSeries V 1 r*aoSeries V 0 r+aoSeries V 0 r*aoSeries V 1 r=
      PowerSeries.X*(PowerSeries.C (2:ℂ)*(aoSeries V 1 r*aoSeries V 2 r+
        aoSeries V 0 r*aoSeries V 3 r)-
        (aoSeries V 2 r*aoSeries V 1 r+aoSeries V 1 r*aoSeries V 2 r)-
        (PowerSeries.C (4*agActual V 1 r)*(aoSeries V 0 r*aoSeries V 0 r)+
        PowerSeries.C (4*V r)*(aoSeries V 1 r*aoSeries V 0 r+
          aoSeries V 0 r*aoSeries V 1 r))) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    have h0 := ao_f_initial V r
    simp [map_add,ao_series_conv,aoConv,h0.1,h0.2.1]
  | succ n =>
    simpa only [map_add,map_sub,PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_C_mul,
      ao_series_conv] using ao_differentiated_coeff V r n h

set_option maxHeartbeats 4000000 in
/-- All-order classical Lenard recursion for the existing AJ coefficients.
This is the coefficient-level bridge rather than an assumed weight rule. -/
theorem ao_lenard_all_orders (V : ℝ → ℂ) (r : ℝ)
    (h : ∀ i : ℕ, DifferentiableAt ℝ (agActual V i) r) (n : ℕ) :
    aoF V 1 (n+1) r=aoF V 3 n r-4*V r*aoF V 1 n r-2*agActual V 1 r*aoF V 0 n r := by
  let R := aoSeries V 0 r
  let R1 := aoSeries V 1 r
  let R3 := aoSeries V 3 r
  let W : PowerSeries ℂ := PowerSeries.C (V r)
  let W1 : PowerSeries ℂ := PowerSeries.C (agActual V 1 r)
  have hd := ao_differentiated_series V r h
  have h4 : PowerSeries.C (4*V r)=4*W := by simp only [W,map_mul,map_ofNat]
  have h4' : PowerSeries.C (4*agActual V 1 r)=4*W1 := by simp only [W1,map_mul,map_ofNat]
  have h2 : PowerSeries.C (2:ℂ)=(2:PowerSeries ℂ) := by simp only [map_ofNat]
  rw [h4,h4',h2] at hd
  have he : (2*R)*(R1-PowerSeries.X*(R3-4*W*R1-2*W1*R))=0 := by
    dsimp [R,R1,R3,W,W1]
    linear_combination hd
  have hR0 : R≠0 := by
    intro hz
    have hc := congrArg (PowerSeries.coeff 0) hz
    have hf := (ao_f_initial V r).1
    simp [R,aoSeries,hf] at hc
  have htwo : (2:PowerSeries ℂ) ≠ 0 := by
    rw [← h2]
    intro hz
    have hc := congrArg (PowerSeries.coeff 0) hz
    simp at hc
  have hr : R1=PowerSeries.X*(R3-4*W*R1-2*W1*R) :=
    sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero htwo hR0))
  have hcoef := congrArg (PowerSeries.coeff (n+1)) hr
  have hw4 : 4*W=PowerSeries.C (4*V r) := h4.symm
  have hw2 : 2*W1=PowerSeries.C (2*agActual V 1 r) := by simp only [W1,map_mul,map_ofNat]
  rw [hw4,hw2] at hcoef
  simpa only [R,R1,R3,aoSeries,PowerSeries.coeff_mk,PowerSeries.coeff_succ_X_mul,
    map_sub,PowerSeries.coeff_C_mul,mul_assoc] using hcoef

/-- The normalized Lax telescoping identity for actual AJ coefficients. -/
theorem ao_actual_lax_telescoping (V : ℝ → ℂ) (E : ℂ) (t : ℝ)
    (h : ∀ i : ℕ, DifferentiableAt ℝ (agActual V i) t) (n : ℕ) :
    (∑ j ∈ Finset.range n, (-(4*E))^(n-1-j)*
      (aoF V 3 j t/2-aoF V 0 j t*agActual V 1 t-
        2*aoF V 1 j t*(V t-E)))=aoF V 1 n t/2 := by
  rw [← ao_lax_telescoping n E (fun j => aoF V 1 j t) (ao_f_initial V t).2.1]
  apply Finset.sum_congr rfl
  intro j _
  rw [ao_lenard_all_orders V t h j]
  ring


/-! AO: operator-ring telescoping, without assuming the multiplication
operators commute with the Schrödinger operator. This supplies the
noncommutative algebra behind the local commutator jet. -/
theorem ao_operator_telescoping {A : Type*} [Ring A] (L : A) (d : ℕ → A)
    (h0 : d 0=0) (n : ℕ) :
    (∑ j ∈ Finset.range n, (d (j+1)+4*d j*L)*(-4*L)^(n-1-j))=d n := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have he : (∑ j ∈ Finset.range n, (d (j+1)+4*d j*L)*(-4*L)^(n+1-1-j))=
        (∑ j ∈ Finset.range n, (d (j+1)+4*d j*L)*(-4*L)^(n-1-j))*(-4*L) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [show n+1-1-j=(n-1-j)+1 by omega,pow_succ]
      exact (mul_assoc _ _ _).symm
    rw [he,ih,show n+1-1-n=0 by omega,pow_zero,mul_one]
    noncomm_ring

theorem ao_operator_power_commute {A : Type*} [Ring A] (L : A) (n : ℕ) :
    (-4*L)^n*L=L*(-4*L)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    calc
      (-4*L)^n*(-4*L)*L = (-4*L)^n*L*(-4*L) := by noncomm_ring
      _ = L*((-4*L)^n*(-4*L)) := by rw [ih,mul_assoc]

theorem ao_operator_lax_sum {A : Type*} [Ring A] (L : A) (P d : ℕ → A)
    (h0 : d 0=0) (n : ℕ)
    (h : ∀ j<n, L*P j-P j*L=d (j+1)+4*d j*L) :
    L*(∑ j ∈ Finset.range n, P j*(-4*L)^(n-1-j))-
      (∑ j ∈ Finset.range n, P j*(-4*L)^(n-1-j))*L=d n := by
  rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib,← ao_operator_telescoping L d h0 n]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← h j (Finset.mem_range.mp hj),mul_assoc,ao_operator_power_commute L (n-1-j),sub_mul]
  noncomm_ring

/-- All actual derivative orders are differentiable on a regular cover,
so the coefficient-level Lenard result applies there. -/
theorem ao_regular_cover_all_jets (M H S R : Polynomial ℂ) (F : agPair)
    (t w V : ℝ → ℂ) (U : Set ℝ) (hU : IsOpen U)
    (hcover : ∀ r∈U, (w r)^2=M.eval (t r))
    (hH : ∀ r∈U, H.eval (t r)≠0)
    (ht : ∀ r∈U, HasDerivAt t (S.eval (t r)*w r/H.eval (t r)) r)
    (hw : ∀ r∈U, HasDerivAt w (R.eval (t r)/H.eval (t r)) r)
    (hV : ∀ r∈U, V r=agRational H F 1 (t r) (w r))
    (r : ℝ) (hr : r∈U) (n : ℕ) : DifferentiableAt ℝ (agActual V n) r := by
  have hdt : H.eval (t r)*(S.eval (t r)*w r/H.eval (t r))=S.eval (t r)*w r := by
    field_simp [hH r hr]
  have hdw : H.eval (t r)*(R.eval (t r)/H.eval (t r))=R.eval (t r) := by
    field_simp [hH r hr]
  have hd := ag_rational_path_derivative M H S R (agNum M H S R F n) t w r _ _ n
    (ht r hr) (hw r hr) (hcover r hr) (hH r hr) hdt hdw
  have he : agActual V n =ᶠ[𝓝 r]
      (fun x => agRational H (agNum M H S R F n) (2*n+1) (t x) (w x)) := by
    filter_upwards [hU.mem_nhds hr] with x hx
    exact ag_actual_jets M H S R F t w V U hU hcover hH ht hw hV n x hx
  exact (hd.congr_of_eventuallyEq he).differentiableAt

/-! AP. Local dynamical existence for any continuous positive speed and
regular classical branch. The global clamped clock is an auxiliary extension,
not a claim about the global physical dynamics. -/

theorem ap_local_positive_ode (F : ℝ → ℝ) (x₀ : ℝ) (hc : Continuous F)
    (hp : 0<F x₀) : ∃ (u : ℝ → ℝ) (ε : ℝ), 0<ε ∧ u 0=x₀ ∧ StrictMono u ∧
      Continuous u ∧ ∀ t∈Set.Ioo (-ε) ε, HasDerivAt u (F (u t)) t := by
  let lo := F x₀/2
  let hi := 2*F x₀
  let S : ℝ → ℝ := fun x => max lo (min hi (F x))
  have hlo : 0<lo := by dsimp [lo]; linarith
  have hhi : 0<hi := by dsimp [hi]; linarith
  have hle : lo≤hi := by dsimp [lo,hi]; linarith
  have hs : Continuous S := continuous_const.max (continuous_const.min hc)
  have hl (x : ℝ) : lo≤S x := le_max_left _ _
  have hh (x : ℝ) : S x≤hi := max_le hle (min_le_left _ _)
  have hpos (x : ℝ) : 0<S x := lt_of_lt_of_le hlo (hl x)
  have hcs : Continuous (fun x : ℝ => (S (x+x₀))⁻¹) :=
    (hs.comp (continuous_id.add continuous_const)).inv₀ (fun x => ne_of_gt (hpos _))
  let T : ℝ → ℝ := fun x => ∫ t in (0:ℝ)..x, (S (t+x₀))⁻¹
  have hd (x : ℝ) : HasDerivAt T ((S (x+x₀))⁻¹) x :=
    (intervalIntegral.integral_hasStrictDerivAt_right (hcs.intervalIntegrable (μ := volume) 0 x)
      (hcs.stronglyMeasurableAtFilter _ _) hcs.continuousAt).hasDerivAt
  have hT : T 0=0 := by simp [T]
  have hb (x : ℝ) : hi⁻¹≤(S (x+x₀))⁻¹ := (inv_le_inv₀ hhi (hpos _)).2 (hh _)
  obtain ⟨θ,_,hleft,hm,hder⟩ := ak_clock_global_inverse T
    (fun x => (S (x+x₀))⁻¹) hi⁻¹ (inv_pos.mpr hhi) hd hb hT
  have hθ : θ 0=0 := by simpa only [hT] using hleft 0
  let u : ℝ → ℝ := fun t => θ t+x₀
  have hu : u 0=x₀ := by simp [u,hθ]
  have hum : StrictMono u := by
    intro x y hxy
    simpa only [u,add_comm] using add_lt_add_right (hm hxy) x₀
  have hud (t : ℝ) : HasDerivAt u (S (u t)) t := by
    simpa [u] using (hder t).add_const x₀
  have huc : Continuous u := continuous_iff_continuousAt.2 (fun t => (hud t).continuousAt)
  have hfc := hc.comp huc
  have hlow : lo<F (u 0) := by rw [hu]; dsimp [lo]; linarith
  have hhigh : F (u 0)<hi := by rw [hu]; dsimp [hi]; linarith
  have he : ∀ᶠ t in 𝓝 (0:ℝ), lo<F (u t) ∧ F (u t)<hi := by
    filter_upwards [continuousAt_const.eventually_lt hfc.continuousAt hlow,
      hfc.continuousAt.eventually_lt continuousAt_const hhigh] with t hl' hh'
    exact ⟨hl',hh'⟩
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨u,ε,hε,hu,hum,huc,?_⟩
  intro t ht
  have ht' : t∈Metric.ball (0:ℝ) ε := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]; exact ht
  obtain ⟨h₁,h₂⟩ := hball ht'
  have heq : S (u t)=F (u t) := by dsimp [S]; rw [min_eq_right h₂.le,max_eq_right h₁.le]
  rw [← heq]; exact hud t

noncomputable def apRad (g L C u : ℝ) : ℝ := (1-4*g*L)*u^2-4*g*C
noncomputable def apInner (g L C K u : ℝ) : ℝ := (u-Real.sqrt (apRad g L C u))/(2*g)-K
noncomputable def apZ (g L C K u : ℝ) : ℝ := Real.sqrt (apInner g L C K u)

theorem ap_branch_constraint (g L C K u : ℝ) (hg : g≠0)
    (hr : 0≤apRad g L C u) (hz : 0≤apInner g L C K u) :
    conic g L C u ((apZ g L C K u)^2+K)=0 := by
  have hs : (apZ g L C K u)^2=apInner g L C K u := Real.sq_sqrt hz
  let v := (apZ g L C K u)^2+K
  have hv : 2*g*v-u= -Real.sqrt (apRad g L C u) := by
    dsimp [v]
    rw [hs]
    unfold apInner
    field_simp [hg]; ring
  have hsq : (2*g*v-u)^2=(1-4*g*L)*u^2-4*g*C := by
    rw [hv,neg_sq]
    exact Real.sq_sqrt hr
  have he : 4*g*conic g L C u v=0 := by
    unfold conic
    linear_combination hsq
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) hg)

theorem ap_branch_differentiable (g L C K u : ℝ) (_hg : g≠0)
    (hr : 0<apRad g L C u) (hz : 0<apInner g L C K u) :
    DifferentiableAt ℝ (apZ g L C K) u := by
  have h₁ : DifferentiableAt ℝ (apRad g L C) u := by unfold apRad; fun_prop
  have h₂ := h₁.hasDerivAt.sqrt (ne_of_gt hr)
  have h₃ := (((hasDerivAt_id u).sub h₂).div_const (2*g)).sub_const K
  exact (h₃.sqrt (ne_of_gt hz)).differentiableAt

/-- Local real classical-branch trajectory for every regular expanding
initial point. No global-in-time or quantum-state assertion is made. -/
theorem ap_general_regular_witness (g L C K u₀ : ℝ) (hg : 0<g) (hu₀ : 0<u₀)
    (hr₀ : 0<apRad g L C u₀) (hz₀ : 0<apInner g L C K u₀) :
    ∃ (u z : ℝ → ℝ) (ε : ℝ), 0<ε ∧ u 0=u₀ ∧ z 0=apZ g L C K u₀ ∧
    StrictMono u ∧ (Set.range (fun t : Set.Ioo (-ε) ε => u t)).Infinite ∧
    ∀ t∈Set.Ioo (-ε) ε, 0<u t ∧ 0<z t ∧
      2*g*((z t)^2+K)<u t ∧ conic g L C (u t) ((z t)^2+K)=0 ∧
      HasDerivAt u (2*u t*z t) t ∧ DifferentiableAt ℝ z t := by
  let Z := apZ g L C K
  have hZ : Continuous Z := by
    change Continuous (fun x => Real.sqrt (apInner g L C K x))
    apply Real.continuous_sqrt.comp
    unfold apInner apRad
    fun_prop
  let F : ℝ → ℝ := fun x => 2*x*Z x
  have hF : Continuous F := (continuous_const.mul continuous_id).mul hZ
  have hF₀ : 0<F u₀ := mul_pos (mul_pos (by norm_num) hu₀) (Real.sqrt_pos.2 hz₀)
  obtain ⟨u,ε,hε,hu,hm,huc,hd⟩ := ap_local_positive_ode F u₀ hF hF₀
  let z := Z ∘ u
  let R := apRad g L C ∘ u
  let J := apInner g L C K ∘ u
  have hR : Continuous R := by dsimp [R,apRad,Function.comp_def]; fun_prop
  have hJ : Continuous J := by dsimp [J,apInner,apRad,Function.comp_def]; fun_prop
  have hR₀ : 0<R 0 := by dsimp [R]; rw [hu]; exact hr₀
  have hJ₀ : 0<J 0 := by dsimp [J]; rw [hu]; exact hz₀
  have hU₀ : 0<u 0 := by rwa [hu]
  have he : ∀ᶠ t in 𝓝 (0:ℝ), 0<u t ∧ 0<R t ∧ 0<J t := by
    filter_upwards [continuousAt_const.eventually_lt huc.continuousAt hU₀,
      continuousAt_const.eventually_lt hR.continuousAt hR₀,
      continuousAt_const.eventually_lt hJ.continuousAt hJ₀] with t a b c
    exact ⟨a,b,c⟩
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp he
  let e := min ε δ
  have hepos : 0<e := lt_min hε hδ
  refine ⟨u,z,e,hepos,hu,by simp [z,Z,hu],hm,ak_strict_mono_infinite_range u hm _ _ (by linarith),?_⟩
  intro t ht
  have htε : t∈Set.Ioo (-ε) ε := ⟨by linarith [ht.1,min_le_left ε δ],by linarith [ht.2,min_le_left ε δ]⟩
  have htδ : t∈Metric.ball (0:ℝ) δ := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
    exact ⟨by linarith [ht.1,min_le_right ε δ],by linarith [ht.2,min_le_right ε δ]⟩
  obtain ⟨ha,hr,hj⟩ := hball htδ
  have hs : (z t)^2=apInner g L C K (u t) := Real.sq_sqrt hj.le
  have hgap : 2*g*((z t)^2+K)=u t-Real.sqrt (apRad g L C (u t)) := by
    rw [hs]; unfold apInner; field_simp [ne_of_gt hg]
    ring
  refine ⟨ha,Real.sqrt_pos.2 hj,by
    rw [hgap]
    have hspos : 0 < Real.sqrt (apRad g L C (u t)) := Real.sqrt_pos.2 hr
    linarith,
    ap_branch_constraint g L C K _ (ne_of_gt hg) hr.le hj.le,hd t htε,?_⟩
  exact (ap_branch_differentiable g L C K _ (ne_of_gt hg) hr hj).comp t (hd t htε).differentiableAt

/-- Arbitrarily weak dimensionless correction at a regular initial point,
for every fixed positive anomaly coupling. L=K=0 and C is positive. -/
theorem ap_weak_initial_data (g η : ℝ) (hg : 0<g) (hη : 0<η) :
    ∃ C u : ℝ, 0<C ∧ 0<u ∧ 0<apRad g 0 C u ∧ 0<apInner g 0 C 0 u ∧
      0<g*(apZ g 0 C 0 u)^2/u ∧ g*(apZ g 0 C 0 u)^2/u<η := by
  let d := min (η/2) (1/4)
  have hd : 0<d := lt_min (by linarith) (by norm_num)
  have hd₁ : d≤1/4 := min_le_right _ _
  have hd₂ : d≤η/2 := min_le_left _ _
  let C := d*(1-d)/g
  have hC : 0<C := div_pos (mul_pos hd (by linarith)) hg
  have hr : apRad g 0 C 1=(1-2*d)^2 := by
    unfold apRad; dsimp [C]; field_simp [ne_of_gt hg]; ring
  have hsq : Real.sqrt (apRad g 0 C 1)=1-2*d := by rw [hr,Real.sqrt_sq (by linarith)]
  have hi : apInner g 0 C 0 1=d/g := by
    unfold apInner; rw [hsq]; field_simp [ne_of_gt hg]; ring
  have hip : 0<apInner g 0 C 0 1 := by rw [hi]; exact div_pos hd hg
  have hz : (apZ g 0 C 0 1)^2=d/g := (Real.sq_sqrt hip.le).trans hi
  refine ⟨C,1,hC,by norm_num,?_,hip,?_,?_⟩
  · rw [hr]; exact pow_pos (by linarith) 2
  · rw [hz]
    have he : g*(d/g)/1=d := by field_simp [ne_of_gt hg]
    rwa [he]
  · rw [hz]
    have he : g*(d/g)/1=d := by field_simp [ne_of_gt hg]
    rw [he]; linarith

/-- The reduced trace follows from the actual differentiated conic on a
nonstationary interval. Here x=(z²+K)/u, y=z'/u (conformal time). -/
theorem ap_trace_from_actual_conic (g L C K : ℝ) (u z : ℝ → ℝ)
    (U : Set ℝ) (hU : IsOpen U) (t dz : ℝ) (ht : t∈U)
    (hu0 : u t≠0) (hz0 : z t≠0)
    (hu : HasDerivAt u (2*u t*z t) t) (hz : HasDerivAt z dz t)
    (hf : ∀ s∈U, conic g L C (u s) ((z s)^2+K)=0) :
    ricci ((z t^2+K)/u t) (dz/u t)-12*L-
      12*g*((z t^2+K)/u t)*(dz/u t)=0 := by
  have h := q_conic_derivative_on_open g L C K u z U hU t _ dz ht hu hz hf
  have he : (2*L*u t-z t^2-K)*u t+(2*g*(z t^2+K)-u t)*dz=0 := by
    have hh : 2*z t*((2*L*u t-z t^2-K)*u t+(2*g*(z t^2+K)-u t)*dz)=0 := by linear_combination h
    exact (mul_eq_zero.mp hh).resolve_left (mul_ne_zero (by norm_num) hz0)
  unfold ricci
  field_simp [hu0]
  linear_combination -6*he

/-! AQ. Spatially flat conformal FLRW in Cartesian coordinates. Explicit
finite-index connection and curvature, with metric jet input a'=v, z=v/a.
No assertion that a general curved spatial chart has been constructed. -/

noncomputable def aqSign (i : Fin 4) : ℝ := if i=0 then -1 else 1
noncomputable def aqDelta (i j : Fin 4) : ℝ := if i=j then 1 else 0
noncomputable def aqEta (i j : Fin 4) : ℝ := aqSign i*aqDelta i j
noncomputable def aqGamma (z : ℝ) (i j k : Fin 4) : ℝ :=
  z*(aqDelta i j*aqDelta k 0+aqDelta i k*aqDelta j 0+aqDelta i 0*aqEta j k)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
/-- Levi-Civita formula from the diagonal conformal metric and its sole
nonzero coordinate derivative, after multiplying by the inverse metric. -/
theorem aq_connection_from_metric_jet (a v : ℝ) (ha : a≠0) (i j k : Fin 4) :
    aqGamma (v/a) i j k = (1/2:ℝ)*∑ m : Fin 4,
      (aqEta i m/a^2)*(2*a*v*(aqDelta j 0*aqEta m k+
        aqDelta k 0*aqEta m j-aqDelta m 0*aqEta j k)) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp (disch := decide) only [aqGamma,aqEta,aqSign,aqDelta,Fin.sum_univ_four,if_pos,if_neg] <;>
    field_simp [ha]
  all_goals ring

noncomputable def aqRiemann (z dz : ℝ) (i j k l : Fin 4) : ℝ :=
  aqDelta k 0*aqGamma dz i l j-aqDelta l 0*aqGamma dz i k j+
  ∑ m : Fin 4, (aqGamma z i k m*aqGamma z m l j-aqGamma z i l m*aqGamma z m k j)

noncomputable def aqRicci (z dz : ℝ) (j l : Fin 4) : ℝ := ∑ i : Fin 4, aqRiemann z dz i j i l

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
theorem aq_ricci_components (z dz : ℝ) (j l : Fin 4) :
    aqRicci z dz j l = if j=l then (if j=0 then -3*dz else dz+2*z^2) else 0 := by
  fin_cases j <;> fin_cases l <;>
    simp (disch := decide) only [aqRicci,aqRiemann,aqGamma,aqEta,aqSign,aqDelta,Fin.sum_univ_four,if_pos,if_neg] <;> ring

set_option maxRecDepth 16384 in
theorem aq_scalar_contraction (a z dz : ℝ) :
    (∑ i : Fin 4, aqSign i*aqRicci z dz i i)/a^2 = ricci (z^2/a^2) (dz/a^2) := by
  simp only [aq_ricci_components]
  simp (disch := decide) only [aqSign,Fin.sum_univ_four,ricci,if_pos,if_neg]
  all_goals ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
theorem aq_ricci_square_contraction (a z dz : ℝ) :
    (∑ i : Fin 4, ∑ j : Fin 4, aqSign i*aqSign j*(aqRicci z dz i j)^2)/a^4 =
      ricciSq (z^2/a^2) (dz/a^2) := by
  by_cases ha : a=0
  · simp [ha,ricciSq]
  · simp only [aq_ricci_components]
    simp (disch := decide) only [aqSign,Fin.sum_univ_four,ricciSq,if_pos,if_neg]
    all_goals (field_simp [ha]; ring)

/-- Orthonormal FLRW curvature tensor in sectional components, valid also
with constant spatial curvature once the warped-product identity is supplied. -/
noncomputable def aqFrameR (x y : ℝ) (i j k l : Fin 4) : ℝ :=
  (if i=0 ∨ j=0 then -y else x)*(aqDelta i k*aqDelta j l-aqDelta i l*aqDelta j k)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem aq_flat_frame_curvature (a z dz : ℝ) (i j k l : Fin 4) :
    aqSign i*aqRiemann z dz i j k l/a^2=aqFrameR (z^2/a^2) (dz/a^2) i j k l := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [aqFrameR,aqRiemann,aqGamma,aqEta,aqSign,aqDelta,Fin.sum_univ_four] <;> ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
theorem aq_riemann_square_contraction (x y : ℝ) :
    (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
      aqSign i*aqSign j*aqSign k*aqSign l*(aqFrameR x y i j k l)^2)=riemannSq x y := by
  simp (disch := decide) only [aqFrameR,aqSign,aqDelta,Fin.sum_univ_four,riemannSq,if_pos,if_neg]
  all_goals ring

noncomputable def aqFrameRicci (x y : ℝ) (j l : Fin 4) : ℝ :=
  ∑ i : Fin 4, aqSign i*aqFrameR x y i j i l

set_option maxRecDepth 16384 in
theorem aq_frame_ricci (x y : ℝ) (j l : Fin 4) :
    aqFrameRicci x y j l=if j=l then (if j=0 then -3*y else y+2*x) else 0 := by
  fin_cases j <;> fin_cases l <;>
    simp (disch := decide) only [aqFrameRicci,aqFrameR,aqDelta,aqSign,Fin.sum_univ_four,if_pos,if_neg] <;> ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem aq_weyl_zero (x y : ℝ) (i j k l : Fin 4) :
    aqFrameR x y i j k l-
      (aqEta i k*aqFrameRicci x y j l-aqEta i l*aqFrameRicci x y j k-
       aqEta j k*aqFrameRicci x y i l+aqEta j l*aqFrameRicci x y i k)/2+
      ricci x y/6*(aqEta i k*aqEta j l-aqEta i l*aqEta j k)=0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [aqFrameR,aq_frame_ricci,aqEta,aqDelta,aqSign,ricci] <;> ring

theorem aq_R2_energy_from_contractions (H x y r q : ℝ) :
    2*ricci x y*(-3*y)+(ricci x y)^2/2+2*(-(-q-3*H*r)-q)=
      oR2Energy H x (ricci x y) r := by unfold ricci oR2Energy; ring

theorem aq_R2_trace_from_contractions (H x y r q : ℝ) :
    2*(ricci x y)^2-2*(ricci x y)^2+6*(-q-3*H*r)=oR2Trace H r q := by
  unfold oR2Trace; ring

/-! AR. Smooth compactly supported separated histories. The distributional
kernel's restriction away from the diagonal is still a physical input. -/
noncomputable def arBump (a b : ℝ) (r : ℝ) : ℝ := expNegInvGlue ((r-a)*(b-r))

theorem ar_bump_smooth (a b : ℝ) : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (arBump a b) := by
  unfold arBump
  exact expNegInvGlue.contDiff.comp (by fun_prop)

theorem ar_bump_positive (a b r : ℝ) (hr : r∈Set.Ioo a b) : 0<arBump a b r :=
  expNegInvGlue.pos_of_pos (mul_pos (sub_pos.mpr hr.1) (sub_pos.mpr hr.2))

theorem ar_bump_zero_outside (a b r : ℝ) (hab : a≤b) (hr : r∉Set.Ioo a b) : arBump a b r=0 := by
  apply expNegInvGlue.zero_of_nonpos
  by_cases h : r≤a
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr (le_trans h hab))
  · have h' : b≤r := le_of_not_gt (fun h' => hr ⟨lt_of_not_ge h,h'⟩)
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (le_of_lt (lt_of_not_ge h))) (sub_nonpos.mpr h')

theorem ar_bump_compact_support (a b : ℝ) (hab : a≤b) : HasCompactSupport (arBump a b) := by
  apply HasCompactSupport.of_support_subset_isCompact (K := Set.Icc a b) isCompact_Icc
  intro r hr
  by_contra hn
  exact hr (ar_bump_zero_outside a b r hab (fun h => hn ⟨h.1.le,h.2.le⟩))

theorem ar_bump_germ_zero (a b : ℝ) (ha : 0<a) (hab : a≤b) :
    arBump a b =ᶠ[𝓝 (0:ℝ)] (fun _ => 0) := by
  have h : ∀ᶠ r : ℝ in 𝓝 0, r<a := Iio_mem_nhds ha
  filter_upwards [h] with r hr
  exact ar_bump_zero_outside a b r hab (fun h' => (not_lt_of_ge hr.le) h'.1)

theorem ar_smooth_history_response (k a b : ℝ) (ha : 0<a) (hab : a<b)
    (hs : ∀ r∈Set.Ioo a b, xTensorTail k r<0) :
    (∫ r in a..b, xTensorTail k r*arBump a b r)<0 := by
  have hc : ContinuousOn (fun r => -(xTensorTail k r*arBump a b r)) (Set.Icc a b) :=
    ((ab_tail_continuous_separated k a b ha).mul (ar_bump_smooth a b).continuous.continuousOn).neg
  have hi := intervalIntegral.intervalIntegral_pos_of_pos_on
    (hc.intervalIntegrable_of_Icc hab.le)
    (fun r hr => neg_pos.mpr (mul_neg_of_neg_of_pos (hs r hr) (ar_bump_positive a b r hr))) hab
  rw [intervalIntegral.integral_neg] at hi
  linarith only [hi]

/-- A smooth compactly supported separated history has a strictly negative
response for every spatial momentum. No contact term can detect its germ. -/
theorem ar_smooth_history_all_momenta (k : ℝ) :
    ∃ (a b : ℝ) (f : ℝ → ℝ), 0<a ∧ a<b ∧ ContDiff ℝ ((⊤ : ENat) : WithTop ENat) f ∧ HasCompactSupport f ∧
      f =ᶠ[𝓝 (0:ℝ)] (fun _ => 0) ∧ (∫ r in a..b, xTensorTail k r*f r)<0 := by
  obtain ⟨ε,hε,he⟩ := ah_tail_negative_near_zero k
  have ha : 0<ε/3 := by positivity
  have hab : ε/3<2*ε/3 := by linarith
  refine ⟨ε/3,2*ε/3,arBump _ _,ha,hab,ar_bump_smooth _ _,ar_bump_compact_support _ _ hab.le,
    ar_bump_germ_zero _ _ ha hab.le,?_⟩
  apply ar_smooth_history_response k _ _ ha hab
  intro r hr
  exact he r ⟨lt_trans ha hr.1,by linarith [hr.2]⟩

theorem ar_smooth_operator_not_germ_local (k : ℝ) :
    ∃ a b : ℝ, 0<a ∧ a<b ∧ ¬ ∀ f g : ℝ → ℝ, ContDiff ℝ ((⊤ : ENat) : WithTop ENat) f → ContDiff ℝ ((⊤ : ENat) : WithTop ENat) g →
      HasCompactSupport f → HasCompactSupport g → f =ᶠ[𝓝 (0:ℝ)] g →
      (∫ r in a..b, xTensorTail k r*f r)=(∫ r in a..b, xTensorTail k r*g r) := by
  obtain ⟨a,b,f,ha,hab,hf,hc,hg,hn⟩ := ar_smooth_history_all_momenta k
  refine ⟨a,b,ha,hab,?_⟩
  intro h
  have hzero : HasCompactSupport (fun _ : ℝ => (0 : ℝ)) :=
    HasCompactSupport.zero
  have he := h f (fun _ => 0) hf contDiff_const hc hzero hg
  have hz : (∫ r in a..b, xTensorTail k r*(0:ℝ))=0 := by simp
  rw [hz] at he
  linarith only [hn,he]

/-! AS. Joint physical parameter realization in the flat, conformal,
free-scalar sector with positive classical radiation and D=0 in the
reference conformal vacuum. Existence of that Hadamard state, and its
renormalized stress tensor with this normalization, are cited QFT inputs,
not Lean constructions. -/

noncomputable def asB : ℝ := -24*yEulerCoefficient
noncomputable def asG (κ : ℝ) : ℝ := κ*asB/12

theorem as_scalar_coupling (κ : ℝ) (hκ : 0<κ) :
    0<asG κ ∧ asG κ= -2*κ*yEulerCoefficient ∧ asG κ=2*κ*ySpin2Coefficient/3 := by
  have he : asG κ= -2*κ*yEulerCoefficient := by unfold asG asB; ring
  have hp := y_background_coupling κ hκ
  refine ⟨?_,he,he.trans hp.2⟩
  rw [he]
  exact hp.1

theorem as_scalar_reduced_friedmann (κ C a x L : ℝ) :
    3*x=3*L+3*C/a^4+κ*(asB*x^2/4) ↔ asG κ*x^2-x+L+C/a^4=0 := by
  simpa [asG] using c_friedmann_reduction κ asB x L C a 0

theorem as_scalar_trace_consistency (κ x y : ℝ) :
    κ*(-asB*x*y) = -12*asG κ*x*y := by unfold asG; ring

theorem as_radiation_realization (κ C : ℝ) (hκ : 0<κ) (hC : 0<C) :
    ∃ ρ₀ : ℝ, 0<ρ₀ ∧ κ*ρ₀/3=C := by
  refine ⟨3*C/κ,div_pos (by positivity) hκ,?_⟩
  field_simp [ne_of_gt hκ]

/-- A positive g from the conformal scalar admits arbitrary weak regular
initial data and a positive classical radiation density. -/
theorem as_joint_weak_initial_data (κ η : ℝ) (hκ : 0<κ) (hη : 0<η) :
    ∃ C u ρ₀ : ℝ, 0<C ∧ 0<u ∧ 0<ρ₀ ∧ κ*ρ₀/3=C ∧
      0<apRad (asG κ) 0 C u ∧ 0<apInner (asG κ) 0 C 0 u ∧
      0<asG κ*(apZ (asG κ) 0 C 0 u)^2/u ∧ asG κ*(apZ (asG κ) 0 C 0 u)^2/u<η := by
  obtain ⟨C,u,hC,hu,hr,hj,hw,hη'⟩ := ap_weak_initial_data (asG κ) η (as_scalar_coupling κ hκ).1 hη
  obtain ⟨ρ₀,hρ,hρ'⟩ := as_radiation_realization κ C hκ hC
  exact ⟨C,u,ρ₀,hC,hu,hρ,hρ',hr,hj,hw,hη'⟩

/-! AP continuation. A reusable real-to-complex bridge with no restriction
on the positive radiation coefficient, and the weak-coupling consequence. -/

noncomputable def apPotential (z : ℝ → ℝ) (K : ℝ) : ℝ → ℂ :=
  fun t => ((deriv z t : ℝ):ℂ)+(z t:ℂ)^2+(K:ℂ)

theorem ap_real_stationary_exclusion (g L C K : ℝ) (hg : 0<g) (hC : 0<C)
    (hb : 0<1-4*g*L) (u z : ℝ → ℝ) (U : Set ℝ) (hU : IsOpen U)
    (hi : (Set.range (fun r : U => u r)).Infinite)
    (hreg : ∀ r∈U, 0<u r ∧ 0<z r)
    (hcon : ∀ r∈U, conic g L C (u r) ((z r)^2+K)=0)
    (hu : ∀ r∈U, HasDerivAt u (2*u r*z r) r)
    (hz : ∀ r∈U, DifferentiableAt ℝ z r) (n : ℕ) (hn : 0<n) (c : ℕ → ℂ) :
    ¬ ∀ r∈U, ajValue (apPotential z K) (ajStationary n c) r=0 := by
  let uc : ℝ → ℂ := fun r => (u r:ℂ)
  let zc : ℝ → ℂ := fun r => (z r:ℂ)
  let b : ℂ := (Real.sqrt (1-4*g*L):ℝ)
  have hb0 : b≠0 := by
    change (↑(Real.sqrt (1-4*g*L)):ℂ)≠0
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 hb))
  have hb2 : b^2=1-4*(g:ℂ)*(L:ℂ) := by
    change (↑(Real.sqrt (1-4*g*L)):ℂ)^2=1-4*(g:ℂ)*(L:ℂ)
    have he := congrArg Complex.ofReal (Real.sq_sqrt hb.le)
    push_cast at he
    exact he
  have hgc : (g:ℂ)≠0 := by exact_mod_cast (ne_of_gt hg)
  have hCc : (C:ℂ)≠0 := by exact_mod_cast (ne_of_gt hC)
  have hic : (Set.range (fun r : U => uc r)).Infinite := by
    have hi' : (Complex.ofReal '' (Set.range (fun r : U => u r))).Infinite :=
      hi.image Complex.ofReal_injective.injOn
    apply hi'.mono
    rintro x ⟨y,⟨r,rfl⟩,rfl⟩
    exact ⟨r,rfl⟩
  apply aj_global_stationary_exclusion b g L C K hb0 hgc hCc hb2 uc zc (apPotential z K) U hU n hn c hic
  · intro r hr
    constructor
    · change (↑(u r):ℂ)≠0
      exact_mod_cast (ne_of_gt (hreg r hr).1)
    · change (↑(z r):ℂ)≠0
      exact_mod_cast (ne_of_gt (hreg r hr).2)
  · intro r hr
    have he := hcon r hr
    unfold conic at he
    have hc := congrArg Complex.ofReal he
    push_cast at hc
    exact hc
  · intro r hr
    have he := (hu r hr).ofReal_comp
    push_cast at he
    exact he
  · intro r hr
    have he := (hz r hr).hasDerivAt.ofReal_comp
    change HasDerivAt (fun t => (z t:ℂ)) (((deriv z r:ℝ):ℂ)+(z r:ℂ)^2+(K:ℂ)-(z r:ℂ)^2-(K:ℂ)) r
    apply he.congr_deriv
    ring

/-- Exact energy and trace balance on the same weak-backreaction trajectory.
The bound here is at the initial point; no global weak-field claim is made. -/
theorem ap_weak_selfconsistent_witness (g η : ℝ) (hg : 0<g) (hη : 0<η) :
    ∃ (C : ℝ) (u z : ℝ → ℝ) (ε : ℝ), 0<C ∧ 0<ε ∧
      0<g*(z 0)^2/u 0 ∧ g*(z 0)^2/u 0<η ∧
      (∀ t∈Set.Ioo (-ε) ε, 0<u t ∧ 0<z t ∧
        HasDerivAt u (2*u t*z t) t ∧ DifferentiableAt ℝ z t ∧
        g*((z t)^2/u t)^2-(z t)^2/u t+C/(u t)^2=0 ∧
        ricci ((z t)^2/u t) (deriv z t/u t)-12*g*((z t)^2/u t)*(deriv z t/u t)=0) ∧
      ∀ n : ℕ, 0<n → ∀ c : ℕ → ℂ,
        ¬ ∀ t∈Set.Ioo (-ε) ε, ajValue (apPotential z 0) (ajStationary n c) t=0 := by
  obtain ⟨C,u₀,hC,hu₀,hr₀,hz₀,hw,hη'⟩ := ap_weak_initial_data g η hg hη
  obtain ⟨u,z,ε,hε,hu,hz,_,hi,hd⟩ := ap_general_regular_witness g 0 C 0 u₀ hg hu₀ hr₀ hz₀
  refine ⟨C,u,z,ε,hC,hε,by rwa [hu,hz],by rwa [hu,hz],?_,?_⟩
  · intro t ht
    obtain ⟨hp,hzp,_,hc,hud,hzd⟩ := hd t ht
    refine ⟨hp,hzp,hud,hzd,?_,?_⟩
    · unfold conic at hc
      have hzero : g*(z t)^4-u t*(z t)^2+C=0 := by
        simp only [add_zero, zero_mul] at hc
        linear_combination hc
      have he : g*((z t)^2/u t)^2-(z t)^2/u t+C/(u t)^2=
          (g*(z t)^4-u t*(z t)^2+C)/(u t)^2 := by
        field_simp [ne_of_gt hp]
      rw [he,hzero,zero_div]
    · have he := ap_trace_from_actual_conic g 0 C 0 u z (Set.Ioo (-ε) ε) isOpen_Ioo t
        (deriv z t) ht (ne_of_gt hp) (ne_of_gt hzp) hud hzd.hasDerivAt
        (fun s hs => (hd s hs).2.2.2.1)
      simpa using he
  · intro n hn c
    apply ap_real_stationary_exclusion g 0 C 0 hg hC (by norm_num) u z _ isOpen_Ioo hi
      (fun t ht => ⟨(hd t ht).1,(hd t ht).2.1⟩) (fun t ht => (hd t ht).2.2.2.1)
      (fun t ht => (hd t ht).2.2.2.2.1) (fun t ht => (hd t ht).2.2.2.2.2) n hn c

/-! AQ continuation. Actual time jets for metric and connection, and the
homogeneous Hessian contraction used by the local curvature counterterm. -/

theorem aq_metric_actual_jet (a : ℝ → ℝ) (t v : ℝ) (ha : HasDerivAt a v t)
    (i j : Fin 4) :
    HasDerivAt (fun r => (a r)^2*aqEta i j) (2*a t*v*aqEta i j) t := by
  apply ((ha.pow 2).mul_const (aqEta i j)).congr_deriv
  norm_num

theorem aq_connection_actual_jet (z : ℝ → ℝ) (t dz : ℝ) (hz : HasDerivAt z dz t)
    (i j k : Fin 4) : HasDerivAt (fun r => aqGamma (z r) i j k) (aqGamma dz i j k) t :=
  hz.mul_const _

noncomputable def aqHessian (z r s : ℝ) (i j : Fin 4) : ℝ :=
  aqDelta i 0*aqDelta j 0*s-aqGamma z 0 i j*r

theorem aq_hessian_frame (a H r q : ℝ) (ha : a≠0) (i j : Fin 4) :
    aqHessian (a*H) (a*r) (a^2*q+a^2*H*r) i j/a^2=
      if i=j then (if i=0 then q else -H*r) else 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [aqHessian,aqGamma,aqEta,aqSign,aqDelta] <;>
    field_simp [ha]
  all_goals ring

set_option maxRecDepth 16384 in
theorem aq_box_homogeneous (a H r q : ℝ) (ha : a≠0) :
    (∑ i : Fin 4, aqSign i*(aqHessian (a*H) (a*r) (a^2*q+a^2*H*r) i i/a^2))=
      -q-3*H*r := by
  simp only [aq_hessian_frame a H r q ha]
  simp (disch := decide) only [aqSign,Fin.sum_univ_four,if_pos,if_neg]
  all_goals ring

set_option maxRecDepth 16384 in
theorem aq_frame_scalar (x y : ℝ) : (∑ i : Fin 4, aqSign i*aqFrameRicci x y i i)=ricci x y := by
  simp only [aq_frame_ricci]
  simp (disch := decide) only [aqSign,Fin.sum_univ_four,ricci,if_pos,if_neg]
  all_goals ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
theorem aq_frame_ricci_square (x y : ℝ) :
    (∑ i : Fin 4, ∑ j : Fin 4, aqSign i*aqSign j*(aqFrameRicci x y i j)^2)=ricciSq x y := by
  simp only [aq_frame_ricci]
  simp (disch := decide) only [aqSign,Fin.sum_univ_four,ricciSq,if_pos,if_neg]
  all_goals ring

theorem aq_frame_euler (x y : ℝ) :
    (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
      aqSign i*aqSign j*aqSign k*aqSign l*(aqFrameR x y i j k l)^2)-
    4*(∑ i : Fin 4, ∑ j : Fin 4, aqSign i*aqSign j*(aqFrameRicci x y i j)^2)+
    (∑ i : Fin 4, aqSign i*aqFrameRicci x y i i)^2=euler x y := by
  rw [aq_riemann_square_contraction,aq_frame_ricci_square,aq_frame_scalar]
  unfold riemannSq ricciSq ricci euler
  ring

/-! AS continuation. The homogeneous Einstein energy and spatial equations
hold together for the reference scalar and classical radiation source.
The state interpretation remains subject to the cited QFT input. -/

noncomputable def asDensity (ρ₀ u x : ℝ) : ℝ := ρ₀/u^2+asB*x^2/4
noncomputable def asPressure (ρ₀ u x y : ℝ) : ℝ := (asDensity ρ₀ u x-asB*x*y)/3

theorem as_both_einstein_components (κ C ρ₀ u x y : ℝ) (_hu : u≠0)
    (hC : κ*ρ₀/3=C)
    (hF : asG κ*x^2-x+C/u^2=0)
    (hT : ricci x y-12*asG κ*x*y=0) :
    3*x=κ*asDensity ρ₀ u x ∧ -(2*y+x)=κ*asPressure ρ₀ u x y := by
  have hE : 3*x=κ*asDensity ρ₀ u x := by
    unfold asG at hF
    unfold asDensity
    rw [← hC] at hF
    linear_combination -3*hF
  refine ⟨hE,?_⟩
  unfold asPressure
  unfold ricci asG at hT
  linear_combination (1:ℝ)/3*hE-(1:ℝ)/3*hT

/-- Joint weak-backreaction solution with a scalar anomaly coefficient,
positive classical radiation, both Einstein equations, and the AJ exclusion
on the very same interval. The value D=0 is a reference-state input. -/
theorem as_scalar_weak_selfconsistent (κ η : ℝ) (hκ : 0<κ) (hη : 0<η) :
    ∃ (ρ₀ : ℝ) (u z : ℝ → ℝ) (ε : ℝ), 0<ρ₀ ∧ 0<ε ∧
      0<asG κ*(z 0)^2/u 0 ∧ asG κ*(z 0)^2/u 0<η ∧
      (∀ t∈Set.Ioo (-ε) ε, 0<u t ∧ 0<z t ∧
        HasDerivAt u (2*u t*z t) t ∧ DifferentiableAt ℝ z t ∧
        3*((z t)^2/u t)=κ*asDensity ρ₀ (u t) ((z t)^2/u t) ∧
        -(2*(deriv z t/u t)+(z t)^2/u t)=κ*asPressure ρ₀ (u t) ((z t)^2/u t) (deriv z t/u t)) ∧
      ∀ n : ℕ, 0<n → ∀ c : ℕ → ℂ,
        ¬ ∀ t∈Set.Ioo (-ε) ε, ajValue (apPotential z 0) (ajStationary n c) t=0 := by
  obtain ⟨C,u,z,ε,hC,hε,hw,hη',hd,hobs⟩ := ap_weak_selfconsistent_witness (asG κ) η (as_scalar_coupling κ hκ).1 hη
  obtain ⟨ρ₀,hρ,hC'⟩ := as_radiation_realization κ C hκ hC
  refine ⟨ρ₀,u,z,ε,hρ,hε,hw,hη',?_,hobs⟩
  intro t ht
  obtain ⟨hu,hz,hud,hzd,hF,hT⟩ := hd t ht
  obtain ⟨hE,hP⟩ := as_both_einstein_components κ C ρ₀ (u t) ((z t)^2/u t) (deriv z t/u t)
    (ne_of_gt hu) hC' hF hT
  exact ⟨hu,hz,hud,hzd,hE,hP⟩


end EBP

#print axioms EBP.background_X
#print axioms EBP.background_Y
#print axioms EBP.background_ricci
#print axioms EBP.background_euler
#print axioms EBP.background_ricciSq
#print axioms EBP.background_riemannSq
#print axioms EBP.conformal_weyl_identity
#print axioms EBP.gauss_bonnet_identity
#print axioms EBP.anomaly_from_euler
#print axioms EBP.anomaly_even
#print axioms EBP.anomaly_strict_decrease
#print axioms EBP.anomaly_injective_positive
#print axioms EBP.two_point_obstruction
#print axioms EBP.elliptic_backreaction_obstruction
#print axioms EBP.stress_trace
#print axioms EBP.stress_difference
#print axioms EBP.stress_derivative
#print axioms EBP.stress_conservation_algebra
#print axioms EBP.anomaly_equation_of_state
#print axioms EBP.discriminant_identity
#print axioms EBP.discriminant_nonnegative
#print axioms EBP.restricted_minimum_scale
#print axioms EBP.curve_quotient

#print axioms EBP.b_ricci_from_jets
#print axioms EBP.b_euler_from_jets
#print axioms EBP.b_acceleration_from_first_integral
#print axioms EBP.b_ricci_derivative_zero
#print axioms EBP.b_trace_determines_pressure
#print axioms EBP.b_conservation_trace_equiv
#print axioms EBP.b_reconstruction_weighted_derivative
#print axioms EBP.b_weighted_difference_derivative
#print axioms EBP.b_reconstruction_pointwise
#print axioms EBP.b_reconstruction_constant_unique

#print axioms EBP.c_weighted_difference_constant
#print axioms EBP.c_global_reconstruction
#print axioms EBP.c_geometry_kinematic_identity
#print axioms EBP.c_conformal_stress_trace
#print axioms EBP.c_conformal_conservation
#print axioms EBP.c_friedmann_reduction
#print axioms EBP.c_branch_factorization
#print axioms EBP.c_classical_branch_rationalized
#print axioms EBP.c_branch_collision
#print axioms EBP.c_differentiated_constraint
#print axioms EBP.c_collision_obstructs_finite_derivative
#print axioms EBP.c_acceleration_from_response
#print axioms EBP.d_conic_discriminant
#print axioms EBP.d_conic_smooth_affine
#print axioms EBP.d_conic_centered_form
#print axioms EBP.d_lift_equation
#print axioms EBP.d_lift_even_scale
#print axioms EBP.d_lift_even_velocity
#print axioms EBP.d_zero_scale_fiber
#print axioms EBP.d_no_real_zero_scale_fiber
#print axioms EBP.d_turning_fiber
#print axioms EBP.d_flat_turning_unique
#print axioms EBP.d_time_differential_identity

#print axioms EBP.e_homogeneous
#print axioms EBP.e_euler_gradient
#print axioms EBP.e_affine_gradient_regular
#print axioms EBP.e_infinity_gradient_regular
#print axioms EBP.e_infinity_slope
#print axioms EBP.e_distinct_infinity_slopes
#print axioms EBP.e_collision_nonzero_coordinates
#print axioms EBP.e_collision_simple_projection
#print axioms EBP.e_collision_tangent
#print axioms EBP.f_scale_squared_constraint
#print axioms EBP.f_cubic_coefficients
#print axioms EBP.f_quadratic_three_zeros
#print axioms EBP.f_affine_conic_obstruction
#print axioms EBP.f_velocity_affine
#print axioms EBP.f_restricted_cubic_obstruction
#print axioms EBP.f_collision_jet_obstruction
#print axioms EBP.f_distinct_pole_coefficients
#print axioms EBP.f_squared_discriminant
#print axioms EBP.f_negative_discriminant_witness
#print axioms EBP.f_no_polynomial_velocity_square
#print axioms EBP.f_no_polynomial_first_integral_profile

#print axioms EBP.g_constant_trace_counterterm
#print axioms EBP.g_box_constant
#print axioms EBP.g_counterterm_shift
#print axioms EBP.g_compensating_trace
#print axioms EBP.g_compensator_strict_increase
#print axioms EBP.g_nonincreasing_trace_obstruction
#print axioms EBP.g_bounded_trace_gap
#print axioms EBP.h_exact_response
#print axioms EBP.h_linear_response_unique
#print axioms EBP.h_linear_response_value
#print axioms EBP.h_collision_source_sign
#print axioms EBP.h_collision_no_linear_response
#print axioms EBP.h_sum_conservation
#print axioms EBP.h_compensation_conservation
#print axioms EBP.h_constant_trace_solution
#print axioms EBP.h_compensation_density
#print axioms EBP.h_compensation_negative_near_zero
#print axioms EBP.h_compensating_pressure
#print axioms EBP.h_compensating_nec_identity
#print axioms EBP.h_compensating_nec_obstruction

#print axioms EBP.i_turning_two_roots
#print axioms EBP.i_turning_positive_parameters
#print axioms EBP.i_turning_discriminant
#print axioms EBP.i_no_two_turning_nonpositive_curvature
#print axioms EBP.i_classical_branch_curvature_order
#print axioms EBP.i_quantum_branch_curvature_order
#print axioms EBP.i_regular_response_excludes_collision
#print axioms EBP.i_no_classical_bounce_nonpositive_curvature
#print axioms EBP.j_stationary_turning_equation
#print axioms EBP.j_distinct_stationary_radii_require_closed
#print axioms EBP.j_attained_extrema_require_closed
#print axioms EBP.j_global_extrema_no_go
#print axioms EBP.j_two_turning_gap
#print axioms EBP.j_two_turning_upper_coupling

#print axioms EBP.j_upper_turning_classical
#print axioms EBP.j_regular_upper_turning_acceleration
#print axioms EBP.j_no_regular_two_turning_cycle

#print axioms EBP.k_turning_polynomial_factor
#print axioms EBP.k_turning_polynomial_negative
#print axioms EBP.k_conic_shift_identity
#print axioms EBP.k_classical_branch_turning_polynomial_nonnegative
#print axioms EBP.k_intermediate_radius_quantum_branch
#print axioms EBP.k_upper_fiber_zero_or_gap
#print axioms EBP.k_no_continuous_two_turning_profile
#print axioms EBP.k_no_C1_attained_extrema_cycle
#print axioms EBP.l_constant_sum_product_roots
#print axioms EBP.l_continuous_two_value_profile
#print axioms EBP.l_constant_ricci_euler_profile
#print axioms EBP.l_constant_ricci_trace_rigidity
#print axioms EBP.l_nonstatic_constant_curvature
#print axioms EBP.l_constant_X_excludes_radiation_motion
#print axioms EBP.m_static_balance
#print axioms EBP.m_static_positive_parameters
#print axioms EBP.m_static_discriminant_zero
#print axioms EBP.m_static_radius_unique
#print axioms EBP.m_static_classical_branch
#print axioms EBP.m_static_turning_polynomial_square
#print axioms EBP.m_collision_requires_stationarity
#print axioms EBP.m_collision_stationary_radius

#print axioms EBP.n_periodic_attains_extrema
#print axioms EBP.n_no_positive_periodic_constraint
#print axioms EBP.n_periodic_primitive_nonnegative
#print axioms EBP.o_R2_energy_equivalent
#print axioms EBP.o_R2_constant_scalar
#print axioms EBP.o_R2_stationary_energy
#print axioms EBP.o_R2_conservation_jet
#print axioms EBP.o_modified_stationary_constraint
#print axioms EBP.o_flat_stationary_obstruction
#print axioms EBP.o_weighted_trace_flux_jet
#print axioms EBP.o_trace_flux_derivative
#print axioms EBP.o_trace_bulk_nonnegative
#print axioms EBP.o_zero_bulk_forces_stationarity
#print axioms EBP.o_periodic_trace_no_go
#print axioms EBP.o_weighted_trace_from_geometry
#print axioms EBP.o_geometric_periodic_trace_no_go

#print axioms EBP.p_C1_periodic_constraint
#print axioms EBP.p_periodic_derivative_profile
#print axioms EBP.p_periodic_geometric_trace_chain
#print axioms EBP.p_curvature_period_from_scale
#print axioms EBP.p_trace_no_go_scale_period_only
#print axioms EBP.p_constraint_trace_jet
#print axioms EBP.p_weighted_constraint_propagation
#print axioms EBP.p_R2_energy_derivative
#print axioms EBP.p_constraint_derivative
#print axioms EBP.p_trace_propagates_friedmann
#print axioms EBP.p_constraint_implies_trace_nonstationary
#print axioms EBP.p_static_witness
#print axioms EBP.p_static_linear_acceleration
#print axioms EBP.p_static_positive_linear_coefficient
#print axioms EBP.q_negative_discriminant_interval
#print axioms EBP.q_rational_squared_discriminant
#print axioms EBP.q_no_rational_velocity_square
#print axioms EBP.q_no_rational_first_integral_profile
#print axioms EBP.q_nonstationary_witness
#print axioms EBP.q_tensor_centered_identity
#print axioms EBP.q_tensor_rational_relation
#print axioms EBP.q_no_rational_tensor_relation
#print axioms EBP.q_no_rational_tensor_profile
#print axioms EBP.q_conic_derivative_on_open
#print axioms EBP.q_geometric_tensor_rational_obstruction

#print axioms EBP.r_complex_centered
#print axioms EBP.r_collision_nonzero_discriminant
#print axioms EBP.r_collision_numerator
#print axioms EBP.r_collision_local_factor
#print axioms EBP.r_collision_factor_unit
#print axioms EBP.r_complex_tensor_centered
#print axioms EBP.r_tensor_cannot_be_finite_at_collision
#print axioms EBP.r_stationary_collision_factor
#print axioms EBP.r_ordinary_collision_orders
#print axioms EBP.r_stationary_collision_orders
#print axioms EBP.r_collision_order_excludes_laurent
#print axioms EBP.s_collision_opposite_nonstationary
#print axioms EBP.s_stationary_collision_parameter
#print axioms EBP.s_no_real_discriminant_zero_parameter
#print axioms EBP.s_zero_anomaly_classical
#print axioms EBP.s_zero_radiation_constant_X
#print axioms EBP.s_zero_radiation_conic_factor
#print axioms EBP.s_zero_radiation_affine_potential
#print axioms EBP.s_kdv_nonlinear_order_gap
#print axioms EBP.s_kdv_lower_linear_order_gap
#print axioms EBP.s_collision_derivative_leading_nonzero
#print axioms EBP.s_ordinary_collision_witness
#print axioms EBP.s_stationary_collision_witness

#print axioms EBP.r_time_differential_jet
#print axioms EBP.r_stationary_time_differential_jet
#print axioms EBP.s_generic_regular_witness

#print axioms EBP.t_analytic_factor_order
#print axioms EBP.t_analytic_to_meromorphic_order
#print axioms EBP.t_analytic_unit_order
#print axioms EBP.t_time_order_from_derivative
#print axioms EBP.t_time_order_from_weighted_derivative
#print axioms EBP.t_ordinary_coordinate_order
#print axioms EBP.t_stationary_coordinate_order
#print axioms EBP.t_curve_potential_order
#print axioms EBP.t_ramified_meromorphic_obstruction
#print axioms EBP.t_ordinary_collision_no_meromorphic
#print axioms EBP.t_stationary_collision_no_meromorphic
#print axioms EBP.u_ordinary_complex_collision_exists
#print axioms EBP.u_iterated_time_derivative_order
#print axioms EBP.u_differential_monomial_order
#print axioms EBP.u_zero_germ_order
#print axioms EBP.u_finite_sum_order_above
#print axioms EBP.u_leading_order_no_cancellation
#print axioms EBP.u_weighted_monomial_gap
#print axioms EBP.u_stationary_weighted_equation_obstruction

#print axioms EBP.v_conic_parameter_product
#print axioms EBP.v_conic_parameter_nonzero
#print axioms EBP.v_conic_parameter_inverse
#print axioms EBP.v_conic_parameter_forward
#print axioms EBP.v_double_cover_equation
#print axioms EBP.v_cover_pole_coefficient_nonzero
#print axioms EBP.v_polynomial_identity_transfer
#print axioms EBP.v_ordinary_chart_time_identity
#print axioms EBP.v_ordinary_chart_orders
#print axioms EBP.w_symbol_imaginary_part
#print axioms EBP.w_spacelike_no_absorption
#print axioms EBP.w_timelike_nonzero_absorption
#print axioms EBP.w_absorption_scale_independent
#print axioms EBP.w_no_polynomial_absorptive_symbol
#print axioms EBP.w_no_rational_absorptive_symbol
#print axioms EBP.w_real_local_counterterm_preserves_absorption
#print axioms EBP.w_conformal_weight_preserves_absorption
#print axioms EBP.w_no_rational_frequency_absorption

#print axioms EBP.x_bare_kernel_derivative
#print axioms EBP.x_tensor_tail_jet
#print axioms EBP.x_tensor_tail_scaled
#print axioms EBP.x_tensor_tail_zero_momentum
#print axioms EBP.x_tensor_tail_negative_small
#print axioms EBP.x_scaled_tail_limit
#print axioms EBP.x_weighted_tail_nonzero
#print axioms EBP.x_germ_locality_obstruction
#print axioms EBP.y_scalar_anomaly_ratio
#print axioms EBP.y_spin2_positive
#print axioms EBP.y_background_coupling
#print axioms EBP.y_renormalized_symbol_invariant
#print axioms EBP.y_trace_variation
#print axioms EBP.y_ward_linearization
#print axioms EBP.z_cover_simple_pole
#print axioms EBP.z_no_meromorphic_square_simple_pole
#print axioms EBP.z_cover_not_meromorphic_square
#print axioms EBP.z_flat_inverse_im
#print axioms EBP.z_no_real_timelike_tensor_zero
#print axioms EBP.z_null_tensor_mode
#print axioms EBP.z_laplace_minimum
#print axioms EBP.z_laplace_minimum_attained
#print axioms EBP.z_no_positive_real_laplace_root
#print axioms EBP.z_critical_laplace_root
#print axioms EBP.x_tail_eventually_nonzero
#print axioms EBP.z_cover_some_nonsquare_germ
#print axioms EBP.z_physical_cover_nonsquare_germ
#print axioms EBP.z_laplace_scale_positive
#print axioms EBP.z_flat_inverse_spacelike_factor
#print axioms EBP.z_no_real_exponential_tensor_root
#print axioms EBP.x_cos_quotient_jet
#print axioms EBP.x_sin_quotient_jet
#print axioms EBP.x_kernel_jet1_derivative
#print axioms EBP.x_kernel_jet2_derivative
#print axioms EBP.x_kernel_jet3_derivative
#print axioms EBP.x_kernel_first_jet
#print axioms EBP.x_tensor_tail_actual_jets

#print axioms EBP.aa_cover_numerator_eval
#print axioms EBP.aa_cover_numerator_degree
#print axioms EBP.aa_cover_numerator_trailing
#print axioms EBP.aa_cover_numerator_nonzero
#print axioms EBP.aa_cover_norm_trivial
#print axioms EBP.aa_global_cover_identity
#print axioms EBP.aa_physical_global_identity
#print axioms EBP.aa_base_time_jet
#print axioms EBP.aa_cover_velocity_jet
#print axioms EBP.aa_cover_pair_product
#print axioms EBP.aa_cover_pair_inverse
#print axioms EBP.ab_tail_continuous_separated
#print axioms EBP.ab_separated_tail_integral_negative
#print axioms EBP.ab_zero_momentum_integrated_response
#print axioms EBP.ab_history_bump_germ_zero
#print axioms EBP.ab_history_bump_positive
#print axioms EBP.ab_history_response_nonzero
#print axioms EBP.ac_laplace_scale_invariant
#print axioms EBP.ac_critical_exponential_root
#print axioms EBP.ac_large_laplace_positive
#print axioms EBP.ac_large_momentum_no_real_growth

#print axioms EBP.ad_ward_path_derivative
#print axioms EBP.ad_conserved_family_linearized
#print axioms EBP.ae_no_rational_cover_square
#print axioms EBP.ae_no_rational_square_on_infinite_set
#print axioms EBP.ae_rational_identity_transfer
#print axioms EBP.af_laplace_continuous_positive
#print axioms EBP.af_supercritical_upper_root
#print axioms EBP.af_low_momentum_growth_iff

#print axioms EBP.ag_eval_add
#print axioms EBP.ag_eval_sub
#print axioms EBP.ag_eval_scale
#print axioms EBP.ag_eval_mul
#print axioms EBP.ag_eval_sum
#print axioms EBP.ag_global_pair_identity
#print axioms EBP.ag_collision_jet_nonzero
#print axioms EBP.ag_weight_gap
#print axioms EBP.ag_cleared_collision_nonzero
#print axioms EBP.ag_global_weighted_obstruction
#print axioms EBP.ag_physical_collision_data
#print axioms EBP.ag_physical_cover
#print axioms EBP.ag_physical_global_obstruction
#print axioms EBP.ag_pair_path_derivative
#print axioms EBP.ag_quotient_step_algebra
#print axioms EBP.ag_rational_path_derivative
#print axioms EBP.ag_actual_jets
#print axioms EBP.ag_actual_monomial
#print axioms EBP.ag_clear_actual_equation
#print axioms EBP.ag_global_time_equation_obstruction
#print axioms EBP.ag_conic_path_derivative
#print axioms EBP.ag_physical_parameter_values
#print axioms EBP.ag_physical_potential_value
#print axioms EBP.ag_cover_path_derivative
#print axioms EBP.ag_velocity_polynomial_identity
#print axioms EBP.ag_ebot_global_spectral_rigidity
#print axioms EBP.ah_tail_negative_near_zero
#print axioms EBP.ah_history_witness_all_momenta
#print axioms EBP.ah_history_operator_not_local
#print axioms EBP.ah_inverse_scale_invariant
#print axioms EBP.ai_laplace_strict_increase
#print axioms EBP.ai_high_momentum_growth_iff
#print axioms EBP.ai_all_momentum_real_growth_iff

#print axioms EBP.aj_dmon_stats
#print axioms EBP.aj_grade_append
#print axioms EBP.aj_grade_weaken
#print axioms EBP.aj_grade_scale
#print axioms EBP.aj_grade_prod
#print axioms EBP.aj_grade_diff
#print axioms EBP.aj_grade_flatMap
#print axioms EBP.aj_diff_cons_linear
#print axioms EBP.aj_grade_linear
#print axioms EBP.aj_rest_grade
#print axioms EBP.aj_gd_normal
#print axioms EBP.aj_gd_flow_normal
#print axioms EBP.aj_nonlinear_flow_weight
#print axioms EBP.aj_lower_flow_weight
#print axioms EBP.ak_z_initial
#print axioms EBP.ak_z_constraint
#print axioms EBP.ak_z_differentiable
#print axioms EBP.ak_clock_global_inverse
#print axioms EBP.ak_clock_solution
#print axioms EBP.ak_strict_mono_infinite_range
#print axioms EBP.ak_regular_dynamic_witness
#print axioms EBP.al_tensor_rescale_jet
#print axioms EBP.al_classical_glt_potential
#print axioms EBP.al_glt_global_obstruction
#print axioms EBP.am_zero_radiation_root
#print axioms EBP.am_zero_radiation_two_roots
#print axioms EBP.am_degenerate_discriminant_iff
#print axioms EBP.am_degenerate_discriminant_sign
#print axioms EBP.am_degenerate_branches
#print axioms EBP.am_degenerate_velocity_cubic
#print axioms EBP.am_static_iff
#print axioms EBP.am_static_actual_witness
#print axioms EBP.an_effective_radiation_condition
#print axioms EBP.an_R2_redistribution
#print axioms EBP.an_R2_trace_redistribution
#print axioms EBP.an_reduced_sector_not_generic
#print axioms EBP.an_scale_invariance_growth
#print axioms EBP.an_trace_obstruction_all_local_shifts
#print axioms EBP.aj_value_cons
#print axioms EBP.aj_value_fin
#print axioms EBP.aj_stationary_normal
#print axioms EBP.aj_global_stationary_exclusion
#print axioms EBP.ak_nonvacuous_global_hierarchy
#print axioms EBP.aj_list_sum_mul
#print axioms EBP.aj_monomial_derivative
#print axioms EBP.aj_value_append
#print axioms EBP.aj_value_diff
#print axioms EBP.ak_scale_factor_witness
#print axioms EBP.al_glt_stationary_exclusion
#print axioms EBP.am_classical_quartic_iff
#print axioms EBP.am_zero_radiation_real_roots
#print axioms EBP.am_static_positive_classification

#print axioms EBP.ao_resolvent_cancellation
#print axioms EBP.ao_lax_commutator_jet
#print axioms EBP.ao_lax_eigenfunction_reduction
#print axioms EBP.ao_lenard_lax_step
#print axioms EBP.ao_lax_telescoping
#print axioms EBP.ao_monomial_append
#print axioms EBP.ao_value_scale
#print axioms EBP.ao_value_map_prod
#print axioms EBP.ao_value_prod
#print axioms EBP.ao_value_flat_range
#print axioms EBP.ao_f_derivative
#print axioms EBP.ao_f_initial
#print axioms EBP.ao_conv_split
#print axioms EBP.ao_evaluated_step
#print axioms EBP.ao_resolvent_coeff
#print axioms EBP.ao_conv_derivative
#print axioms EBP.ao_series_conv
#print axioms EBP.ao_differentiated_coeff
#print axioms EBP.ao_differentiated_series
#print axioms EBP.ao_lenard_all_orders
#print axioms EBP.ao_actual_lax_telescoping
#print axioms EBP.ao_operator_telescoping
#print axioms EBP.ao_operator_power_commute
#print axioms EBP.ao_operator_lax_sum
#print axioms EBP.ao_regular_cover_all_jets
#print axioms EBP.ap_local_positive_ode
#print axioms EBP.ap_branch_constraint
#print axioms EBP.ap_branch_differentiable
#print axioms EBP.ap_general_regular_witness
#print axioms EBP.ap_weak_initial_data
#print axioms EBP.ap_trace_from_actual_conic
#print axioms EBP.aq_connection_from_metric_jet
#print axioms EBP.aq_ricci_components
#print axioms EBP.aq_scalar_contraction
#print axioms EBP.aq_ricci_square_contraction
#print axioms EBP.aq_flat_frame_curvature
#print axioms EBP.aq_riemann_square_contraction
#print axioms EBP.aq_frame_ricci
#print axioms EBP.aq_weyl_zero
#print axioms EBP.aq_R2_energy_from_contractions
#print axioms EBP.aq_R2_trace_from_contractions
#print axioms EBP.ar_bump_smooth
#print axioms EBP.ar_bump_positive
#print axioms EBP.ar_bump_zero_outside
#print axioms EBP.ar_bump_compact_support
#print axioms EBP.ar_bump_germ_zero
#print axioms EBP.ar_smooth_history_response
#print axioms EBP.ar_smooth_history_all_momenta
#print axioms EBP.ar_smooth_operator_not_germ_local
#print axioms EBP.as_scalar_coupling
#print axioms EBP.as_scalar_reduced_friedmann
#print axioms EBP.as_scalar_trace_consistency
#print axioms EBP.as_radiation_realization
#print axioms EBP.as_joint_weak_initial_data
#print axioms EBP.ap_real_stationary_exclusion
#print axioms EBP.ap_weak_selfconsistent_witness
#print axioms EBP.aq_metric_actual_jet
#print axioms EBP.aq_connection_actual_jet
#print axioms EBP.aq_hessian_frame
#print axioms EBP.aq_box_homogeneous
#print axioms EBP.aq_frame_scalar
#print axioms EBP.aq_frame_ricci_square
#print axioms EBP.aq_frame_euler
#print axioms EBP.as_both_einstein_components
#print axioms EBP.as_scalar_weak_selfconsistent
