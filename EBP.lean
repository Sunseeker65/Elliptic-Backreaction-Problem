import Mathlib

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

theorem c_conformal_conservation (B H x y a D dx : ℝ) (ha : a ≠ 0)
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
    ring
  -- The derivative of the quotient is normalized independently.
  have hz' : g*(2*x t*dx)-dx + -(C*(4*a t^3*da))/(a t^4)^2=0 := by
    convert hz using 1
    all_goals ring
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
  all_goals ring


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
