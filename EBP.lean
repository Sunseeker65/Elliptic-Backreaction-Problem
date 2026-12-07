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
  simp only [show ∀ F : ℝ → ℂ, agActual F 0 = F from fun _ => rfl]
  ring

theorem at_A_derivative (f ψ : ℝ → ℂ) (t : ℝ)
    (hf : ∀ n : ℕ, DifferentiableAt ℝ (agActual f n) t)
    (hp : ∀ n : ℕ, DifferentiableAt ℝ (agActual ψ n) t) :
    HasDerivAt (atA f ψ)
      (agActual f 1 t*agActual ψ 1 t+f t*agActual ψ 2 t-
       (agActual f 2 t*ψ t+agActual f 1 t*agActual ψ 1 t)/2) t := by
  apply (((at_jet_derivative f 0 t (hf 0)).mul (at_jet_derivative ψ 1 t (hp 1))).sub
    (((at_jet_derivative f 1 t (hf 1)).mul (at_jet_derivative ψ 0 t (hp 0))).div_const 2)).congr_deriv
  simp only [show ∀ F : ℝ → ℂ, agActual F 0 = F from fun _ => rfl]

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
  simp only [show ∀ F : ℝ → ℂ, agActual F 0 = F from fun _ => rfl]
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
  · subst j
    by_cases hi : i=0
    · simp [auFluid,hi,hE]
    · simp [auFluid,hi,hP]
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
  unfold avVacPressure avVacDensity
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
    simp only [Pi.sub_apply, Pi.pow_apply]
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

/-! AT–AX4: bridges to genuine smooth test domains, coordinate geometry,
conformal field equations, dispersion and an integrated coordinate witness.
The external QFT theorems are recorded separately; no new axioms. -/

abbrev atSmooth (f : ℝ → ℂ) : Prop := ContDiff ℝ ((⊤ : ENat) : WithTop ENat) f

theorem at_smooth_deriv (f : ℝ → ℂ) (hf : atSmooth f) : atSmooth (deriv f) := by
  exact (contDiff_infty_iff_deriv.mp hf).2

theorem at_smooth_actual (f : ℝ → ℂ) (hf : atSmooth f) (n : ℕ) : atSmooth (agActual f n) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact at_smooth_deriv _ ih

theorem at_compact_actual (f : ℝ → ℂ) (hf : HasCompactSupport f) (n : ℕ) :
    HasCompactSupport (agActual f n) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact ih.deriv

theorem at_smooth_L (V ψ : ℝ → ℂ) (hV : atSmooth V) (hp : atSmooth ψ) : atSmooth (atL V ψ) := by
  exact (at_smooth_actual ψ hp 2).neg.add (hV.mul hp)

theorem at_smooth_A (f ψ : ℝ → ℂ) (hf : atSmooth f) (hp : atSmooth ψ) : atSmooth (atA f ψ) := by
  exact (hf.mul (at_smooth_actual ψ hp 1)).sub
    (((at_smooth_actual f hf 1).mul hp).div_const 2)

theorem at_compact_L (V ψ : ℝ → ℂ) (hp : HasCompactSupport ψ) :
    HasCompactSupport (atL V ψ) := by
  have h : HasCompactSupport (V * ψ) := hp.mul_left
  exact (at_compact_actual ψ hp 2).neg.add h

theorem at_compact_A (f ψ : ℝ → ℂ) (hp : HasCompactSupport ψ) :
    HasCompactSupport (atA f ψ) := by
  have h₁ : HasCompactSupport (f * agActual ψ 1) := (at_compact_actual ψ hp 1).mul_left
  have h₂ : HasCompactSupport (agActual f 1 * ψ) := hp.mul_left
  have h₃ : HasCompactSupport ((agActual f 1 * ψ) * (fun _ : ℝ => (2 : ℂ)⁻¹)) := h₂.mul_right
  have he : atA f ψ = (f * agActual ψ 1) - ((agActual f 1 * ψ) * (fun _ : ℝ => (2 : ℂ)⁻¹)) := by
    funext r
    simp [atA, div_eq_mul_inv]
  rw [he]
  exact h₁.sub h₃

theorem at_smooth_all_jets (f : ℝ → ℂ) (hf : atSmooth f) (n : ℕ) (t : ℝ) :
    DifferentiableAt ℝ (agActual f n) t :=
  ((contDiff_infty_iff_deriv.mp (at_smooth_actual f hf n)).1 t)

theorem at_smooth_commutator (V f ψ : ℝ → ℂ) (hV : atSmooth V) (hf : atSmooth f)
    (hp : atSmooth ψ) (t : ℝ) :
    atL V (atA f ψ) t-atA f (atL V ψ) t =
      -2*agActual f 1 t*agActual ψ 2 t+(agActual f 3 t/2-f t*agActual V 1 t)*ψ t := by
  exact at_actual_commutator V f ψ Set.univ isOpen_univ t (Set.mem_univ t)
    (at_smooth_all_jets V hV 0 t)
    (fun r _ n => at_smooth_all_jets f hf n r)
    (fun r _ n => at_smooth_all_jets ψ hp n r)

/-- Evaluation of every coefficient's actual derivative, not an assumed jet. -/
theorem at_actual_GD_jet (V : ℝ → ℂ) (U : Set ℝ) (hU : IsOpen U)
    (hV : ∀ t∈U, ∀ i : ℕ, DifferentiableAt ℝ (agActual V i) t)
    (n j : ℕ) (t : ℝ) (ht : t∈U) :
    agActual (aoF V 0 n) j t=aoF V j n t := by
  induction j generalizing t with
  | zero => rfl
  | succ j ih =>
    have he : agActual (aoF V 0 n) j =ᶠ[𝓝 t] aoF V j n := by
      filter_upwards [hU.mem_nhds ht] with r hr
      exact ih r hr
    exact ((ao_f_derivative V j n t (hV t ht)).congr_of_eventuallyEq he).deriv

/-- All-order Lax commutator on actual eigenfunctions on an open domain. -/
theorem at_actual_GD_eigen_sum (V ψ : ℝ → ℂ) (E : ℂ) (U : Set ℝ) (hU : IsOpen U)
    (hV : ∀ t∈U, ∀ i : ℕ, DifferentiableAt ℝ (agActual V i) t)
    (hp : ∀ t∈U, ∀ i : ℕ, DifferentiableAt ℝ (agActual ψ i) t)
    (n : ℕ) (t : ℝ) (ht : t∈U) (he : atL V ψ t=E*ψ t) :
    (∑ j ∈ Finset.range n, (-(4*E))^(n-1-j)*
      (atL V (atA (aoF V 0 j) ψ) t-atA (aoF V 0 j) (atL V ψ) t))=
        aoF V 1 n t/2*ψ t := by
  have hc (j : ℕ) (r : ℝ) (hr : r∈U) (i : ℕ) :
      DifferentiableAt ℝ (agActual (aoF V 0 j) i) r := by
    have hEq : agActual (aoF V 0 j) i =ᶠ[𝓝 r] aoF V i j := by
      filter_upwards [hU.mem_nhds hr] with s hs
      exact at_actual_GD_jet V U hU hV j i s hs
    exact ((ao_f_derivative V i j r (hV r hr)).congr_of_eventuallyEq hEq).differentiableAt
  rw [← ao_actual_lax_telescoping V E t (hV t ht) n,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [at_eigenfunction_commutator V (aoF V 0 j) ψ E U hU t ht (hV t ht 0) (hc j) hp he,
    at_actual_GD_jet V U hU hV j 1 t ht,at_actual_GD_jet V U hU hV j 3 t ht]
  ring

/-! AU: connection directly from u=a² and actual coordinate derivatives. -/
set_option maxRecDepth 16384 in
theorem au_connection_from_u (u z : ℝ) (hu : u≠0) (i j k : Fin 4) :
    aqGamma z i j k=(1/2:ℝ)*∑ m : Fin 4,
      auInvMetric u i m*(2*u*z*(aqDelta j 0*aqEta m k+
        aqDelta k 0*aqEta m j-aqDelta m 0*aqEta j k)) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp (disch := decide) only [aqGamma,auInvMetric,aqEta,aqSign,aqDelta,Fin.sum_univ_four,if_pos,if_neg] <;>
    field_simp [hu] <;> ring

theorem au_actual_metric_derivative (u z : ℝ → ℝ) (t : ℝ)
    (h : HasDerivAt u (2*u t*z t) t) (i j : Fin 4) :
    HasDerivAt (fun r => auMetric (u r) i j) (2*u t*z t*aqEta i j) t := h.mul_const _

set_option maxRecDepth 16384 in
theorem au_coordinate_ricci_bridge (u z dz : ℝ) (hu : u≠0) (i j : Fin 4) :
    aqRicci z dz i j=u*aqFrameRicci (z^2/u) (dz/u) i j := by
  rw [aq_ricci_components,aq_frame_ricci]
  fin_cases i <;> fin_cases j <;> simp (disch := decide) only [if_pos,if_neg] <;>
    field_simp [hu] <;> ring

theorem au_coordinate_Einstein_bridge (u z dz : ℝ) (hu : u≠0) (i j : Fin 4) :
    aqRicci z dz i j-ricci (z^2/u) (dz/u)/2*auMetric u i j=
      u*auEinstein (z^2/u) (dz/u) i j := by
  rw [au_coordinate_ricci_bridge u z dz hu]
  unfold auEinstein auMetric
  ring

/-- The curvature-quadratic tensor of Anderson–Molina-París–Mottola
(2010), Eq. (3.3), in the conformally flat orthonormal chart. -/
noncomputable def avH3 (x y : ℝ) (i j : Fin 4) : ℝ :=
  -(∑ k : Fin 4, aqSign k*aqFrameRicci x y i k*aqFrameRicci x y k j)+
    (2/3:ℝ)*ricci x y*aqFrameRicci x y i j+
    ricciSq x y/2*aqEta i j-(ricci x y)^2/4*aqEta i j

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem av_H3_components (x y : ℝ) (i j : Fin 4) :
    avH3 x y i j=if i=j then (if i=0 then 3*x^2 else x^2-4*x*y) else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp (disch := decide) only [avH3,aq_frame_ricci,aqSign,aqEta,aqDelta,ricci,ricciSq,Fin.sum_univ_four,if_pos,if_neg] <;> ring

theorem av_H3_matches_vacuum (x y : ℝ) (i j : Fin 4) :
    -2*yEulerCoefficient*avH3 x y i j=auFluid (avVacDensity x) (avVacPressure x y) i j := by
  rw [av_H3_components]
  by_cases hij : i=j
  · subst j
    by_cases hi : i=0
    · simp only [if_pos hi,auFluid,avVacDensity,asB, if_true]
      ring
    · simp only [if_neg hi,auFluid,avVacPressure,avVacDensity,asB, if_true]
      ring
  · simp [auFluid,hij]

/-! AV: actual scale factor and conformal Klein–Gordon equation on a
Fourier mode. Real and imaginary parts obey the same real equation. -/
theorem av_actual_scale (u z : ℝ → ℝ) (t : ℝ) (hu : 0<u t)
    (hd : HasDerivAt u (2*u t*z t) t) :
    (Real.sqrt (u t))^2=u t ∧
      HasDerivAt (fun r => Real.sqrt (u r)) (Real.sqrt (u t)*z t) t := by
  have hs := Real.sq_sqrt hu.le
  refine ⟨hs,?_⟩
  apply (hd.sqrt (ne_of_gt hu)).congr_deriv
  calc
    2*u t*z t/(2*Real.sqrt (u t)) =
        2*(Real.sqrt (u t))^2*z t/(2*Real.sqrt (u t)) := by rw [hs]
    _ = Real.sqrt (u t)*z t := by field_simp [ne_of_gt (Real.sqrt_pos.2 hu)]

/-- The conformal mode equation is exactly the flat wave equation after
multiplication by a. Here v=a', w=a'', p=φ', q=φ''. -/
theorem av_conformal_mode_identity (a v w φ p q k : ℝ) (ha : a≠0) :
    (q+2*v/a*p+(k^2+w/a)*φ)*a = a*q+2*v*p+w*φ+k^2*(a*φ) := by
  field_simp [ha]
  ring

theorem av_actual_mode_rescaling (a v φ p : ℝ → ℝ) (U : Set ℝ) (hU : IsOpen U)
    (t : ℝ) (ht : t∈U) (w q k : ℝ)
    (ha : ∀ r∈U, HasDerivAt a (v r) r)
    (hf : ∀ r∈U, HasDerivAt φ (p r) r)
    (hv : HasDerivAt v w t) (hp : HasDerivAt p q t) (hn : a t≠0) :
    deriv (deriv (fun r => a r*φ r)) t+k^2*(a t*φ t)=
      a t*(q+2*v t/a t*p t+(k^2+w/a t)*φ t) := by
  have he : deriv (fun r => a r*φ r) =ᶠ[𝓝 t] (fun r => v r*φ r+a r*p r) := by
    filter_upwards [hU.mem_nhds ht] with r hr
    exact ((ha r hr).mul (hf r hr)).deriv
  have hd := ((hv.mul (hf t ht)).add ((ha t ht).mul hp)).congr_of_eventuallyEq he
  rw [hd.deriv]
  have hi := av_conformal_mode_identity (a t) (v t) w (φ t) (p t) q k hn
  linear_combination -hi

/-! AW: subtracted dispersion relation, with an explicit finite-cutoff
integral (spacelike Euclidean argument). No distributional limit is hidden. -/
theorem aw_subtracted_dispersion (m x R : ℝ) (hm : 0 < m) (hx : 0 < x) (hR : 0 ≤ R) :
    (∫ s in (0 : ℝ)..R, (1 / (s + m) - 1 / (s + x))) =
      Real.log (R+m)-Real.log (R+x)-Real.log m+Real.log x := by
  have hn (s : ℝ) (hs : s∈Set.uIcc 0 R) : s+m≠0 ∧ s+x≠0 := by
    rw [Set.uIcc_of_le hR] at hs
    exact ⟨ne_of_gt (add_pos_of_nonneg_of_pos hs.1 hm),ne_of_gt (add_pos_of_nonneg_of_pos hs.1 hx)⟩
  have hd (s : ℝ) (hs : s∈Set.uIcc 0 R) :
      HasDerivAt (fun t => Real.log (t+m)-Real.log (t+x)) (1/(s+m)-1/(s+x)) s := by
    have h₁ := (Real.hasDerivAt_log (hn s hs).1).comp s ((hasDerivAt_id s).add_const m)
    have h₂ := (Real.hasDerivAt_log (hn s hs).2).comp s ((hasDerivAt_id s).add_const x)
    simpa [one_div, Function.comp_def, Pi.sub_def] using h₁.sub h₂
  have hc : ContinuousOn (fun s : ℝ => 1/(s+m)-1/(s+x)) (Set.uIcc 0 R) :=
    (continuousOn_const.div (continuous_id.add continuous_const).continuousOn (fun s hs => (hn s hs).1)).sub
      (continuousOn_const.div (continuous_id.add continuous_const).continuousOn (fun s hs => (hn s hs).2))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  simp only [zero_add]
  ring

/-- Massless spin-2 limit of the scalar spectral density in
Anderson–Molina-París–Mottola (2003), Eq. (B37a). The factor 1/2
in the response to the metric makes its magnitude b, not 2b. -/
theorem aw_scalar_spectral_normalization (s : ℝ) :
    (s/4)^2/(60*Real.pi^2)=2*ySpin2Coefficient*s^2 := by
  unfold ySpin2Coefficient
  field_simp [ne_of_gt Real.pi_pos]; ring

theorem aw_short_history (k T : ℝ) (hT : 0<T) :
    ∃ (a b : ℝ) (f : ℝ → ℝ), 0<a ∧ a<b ∧ b<T ∧
      ContDiff ℝ ((⊤ : ENat) : WithTop ENat) f ∧ HasCompactSupport f ∧
      f =ᶠ[𝓝 (0:ℝ)] (fun _ => 0) ∧
      (∫ r in a..b, xTensorTail k r*f r)<0 := by
  obtain ⟨ε,hε,he⟩ := ah_tail_negative_near_zero k
  let d := min ε T
  have hd : 0<d := lt_min hε hT
  have hde : d≤ε := min_le_left _ _
  have hdT : d≤T := min_le_right _ _
  have ha : 0<d/3 := by positivity
  have hab : d/3<2*d/3 := by linarith
  have hbT : 2*d/3<T := by linarith
  refine ⟨d/3,2*d/3,arBump _ _,ha,hab,hbT,ar_bump_smooth _ _,ar_bump_compact_support _ _ hab.le,
    ar_bump_germ_zero _ _ ha hab.le,?_⟩
  apply ar_smooth_history_response k _ _ ha hab
  intro r hr
  exact he r ⟨lt_trans ha hr.1,by linarith [hr.2]⟩

/-- Nonlocality survives the actual nonzero conformal prefactor and every
local term for arbitrarily short histories. State variations are held fixed. -/
theorem aw_short_physical_response (k T c : ℝ) (hT : 0<T) (hc : c≠0)
    (J : (ℝ → ℝ) → ℝ) (hJ : ∀ f g : ℝ → ℝ, f =ᶠ[𝓝 (0:ℝ)] g → J f=J g) :
    ∃ (a b : ℝ) (f : ℝ → ℝ), 0<a ∧ a<b ∧ b<T ∧
      ContDiff ℝ ((⊤ : ENat) : WithTop ENat) f ∧ HasCompactSupport f ∧
      f =ᶠ[𝓝 (0:ℝ)] (fun _ => 0) ∧
      c*(∫ r in a..b, xTensorTail k r*f r)+J f≠J (fun _ => 0) := by
  obtain ⟨a,b,f,ha,hab,hb,hf,hc',hg,hn⟩ := aw_short_history k T hT
  refine ⟨a,b,f,ha,hab,hb,hf,hc',hg,?_⟩
  rw [hJ f (fun _ => 0) hg]
  intro h
  have hz : c*(∫ r in a..b, xTensorTail k r*f r)=0 := by linarith
  exact (mul_ne_zero hc (ne_of_lt hn)) hz

/-! AX: actual coordinate Einstein equation on the same weak solution,
with the scale factor and stationary hierarchy exclusion. -/
theorem ax_coordinate_obstruction (κ η : ℝ) (hκ : 0<κ) (hη : 0<η) :
    ∃ (ρ₀ : ℝ) (u z : ℝ → ℝ) (ε : ℝ), 0<ρ₀ ∧ 0<ε ∧
      0<asG κ*(z 0)^2/u 0 ∧ asG κ*(z 0)^2/u 0<η ∧
      (∀ t∈Set.Ioo (-ε) ε, 0<u t ∧ 0<z t ∧
        HasDerivAt (fun r => Real.sqrt (u r)) (Real.sqrt (u t)*z t) t ∧
        DifferentiableAt ℝ z t ∧
        ∀ i j : Fin 4,
          aqRicci (z t) (deriv z t) i j-
            ricci ((z t)^2/u t) (deriv z t/u t)/2*auMetric (u t) i j =
          κ*(u t*auFluid (asDensity ρ₀ (u t) ((z t)^2/u t))
            (asPressure ρ₀ (u t) ((z t)^2/u t) (deriv z t/u t)) i j)) ∧
      ∀ n : ℕ, 0<n → ∀ c : ℕ → ℂ,
        ¬ ∀ t∈Set.Ioo (-ε) ε, ajValue (apPotential z 0) (ajStationary n c) t=0 := by
  obtain ⟨ρ₀,u,z,ε,hρ,hε,hw,hη',hd,hobs⟩ := ax_frame_obstruction κ η hκ hη
  refine ⟨ρ₀,u,z,ε,hρ,hε,hw,hη',?_,hobs⟩
  intro t ht
  obtain ⟨hu,hz,hud,hzd,hE⟩ := hd t ht
  refine ⟨hu,hz,(av_actual_scale u z t hu hud).2,hzd,?_⟩
  intro i j
  rw [au_coordinate_Einstein_bridge (u t) (z t) (deriv z t) (ne_of_gt hu),hE i j]
  ring

/-! AT–AX7. Publication bridges. The classical radiation and conformal
vacuum are separate sectors. These theorems establish their algebraic and
local differential compatibility; the existence of the QFT state,
renormalization prescription and distributional identification of its
linear response remain external mathematical physics inputs. -/

theorem at_local_jet_transfer (V W : ℝ → ℂ) (U : Set ℝ) (hU : IsOpen U)
    (h : ∀ t∈U, V t=W t) (n : ℕ) (t : ℝ) (ht : t∈U) :
    agActual V n t=agActual W n t := by
  induction n generalizing t with
  | zero => exact h t ht
  | succ n ih =>
    have he : agActual V n =ᶠ[𝓝 t] agActual W n := by
      filter_upwards [hU.mem_nhds ht] with r hr
      exact ih r hr
    exact he.deriv_eq

theorem at_local_monomial_transfer (V W : ℝ → ℂ) (U : Set ℝ) (hU : IsOpen U)
    (h : ∀ t∈U, V t=W t) (js : List ℕ) (t : ℝ) (ht : t∈U) :
    agActualMon V js t=agActualMon W js t := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    change agActual V j t*agActualMon V js t=agActual W j t*agActualMon W js t
    rw [at_local_jet_transfer V W U hU h j t ht,ih]

theorem at_local_stationary_transfer (V W : ℝ → ℂ) (U : Set ℝ) (hU : IsOpen U)
    (h : ∀ t∈U, V t=W t) (p : ajPoly) (t : ℝ) (ht : t∈U) :
    ajValue V p t=ajValue W p t := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    rw [aj_value_cons,aj_value_cons,at_local_monomial_transfer V W U hU h x.2 t ht,ih]

/-- No extension agreeing on U can satisfy a stationary equation there.
This is a local restriction theorem, not a claim about Dirichlet gaps. -/
theorem at_no_stationary_extension (V W : ℝ → ℂ) (U : Set ℝ) (hU : IsOpen U)
    (h : ∀ t∈U, V t=W t) (n : ℕ) (c : ℕ → ℂ)
    (hobs : ¬ ∀ t∈U, ajValue V (ajStationary n c) t=0) :
    ¬ ∀ t : ℝ, ajValue W (ajStationary n c) t=0 := by
  intro hw
  apply hobs
  intro t ht
  rw [at_local_stationary_transfer V W U hU h _ t ht]
  exact hw t

noncomputable def avRadDensity (ρ u : ℝ) : ℝ := ρ/u^2

/-- Classical radiation is separately conserved in conformal time. -/
theorem av_radiation_actual_conservation (ρ : ℝ) (u z : ℝ → ℝ) (t : ℝ)
    (hu : u t≠0) (hd : HasDerivAt u (2*u t*z t) t) :
    HasDerivAt (fun r => avRadDensity ρ (u r))
      (-4*z t*avRadDensity ρ (u t)) t := by
  have h := (hasDerivAt_const t ρ).div (hd.pow 2) (pow_ne_zero 2 hu)
  apply h.congr_deriv
  unfold avRadDensity
  simp only [Pi.pow_apply]
  field_simp [hu]
  all_goals ring

theorem av_radiation_scale (ρ u : ℝ) (hu : 0<u) :
    avRadDensity ρ u=ρ/(Real.sqrt u)^4 := by
  have hs : (Real.sqrt u)^4=u^2 := by
    calc
      (Real.sqrt u)^4=((Real.sqrt u)^2)^2 := by ring
      _=u^2 := by rw [Real.sq_sqrt hu.le]
  simp only [avRadDensity,hs]

theorem av_radiation_positive (ρ u : ℝ) (hρ : 0<ρ) (hu : 0<u) :
    0<avRadDensity ρ u := div_pos hρ (pow_pos hu 2)

theorem av_radiation_trace (ρ u : ℝ) :
    -avRadDensity ρ u+3*(avRadDensity ρ u/3)=0 := by ring

theorem av_split_density_pressure (ρ u x y : ℝ) :
    asDensity ρ u x=avRadDensity ρ u+avVacDensity x ∧
    asPressure ρ u x y=avRadDensity ρ u/3+avVacPressure x y := by
  constructor
  · rfl
  · unfold asPressure asDensity avRadDensity avVacPressure avVacDensity
    ring

theorem av_split_tensor (ρ u x y : ℝ) (i j : Fin 4) :
    auFluid (asDensity ρ u x) (asPressure ρ u x y) i j=
      auFluid (avRadDensity ρ u) (avRadDensity ρ u/3) i j-
        2*yEulerCoefficient*avH3 x y i j := by
  rw [show (2*yEulerCoefficient*avH3 x y i j) =
      -(auFluid (avVacDensity x) (avVacPressure x y) i j) by
        have h := av_H3_matches_vacuum x y i j
        linarith only [h]]
  obtain ⟨he,hp⟩ := av_split_density_pressure ρ u x y
  rw [he,hp]
  by_cases hij : i=j
  · subst j
    by_cases hi : i=0 <;> simp [auFluid,hi]
  · simp [auFluid,hij]

/-- Moving a finite curvature counterterm between the two sides of
Einstein's equation is not a change of the total physical coupling. -/
theorem au_counterterm_balance (κ G T H α β δ : ℝ) :
    G+(α+δ)*H=κ*T-(β-δ)*H ↔ G+α*H=κ*T-β*H := by
  constructor <;> intro h <;> linarith only [h]

theorem aw_scalar_absorptive_normalization (s : ℝ) (hs : 0<s) :
    wAbsorptive ySpin2Coefficient s= -Real.pi*((s/4)^2/(60*Real.pi^2))/2 := by
  rw [wAbsorptive,if_pos hs,aw_scalar_spectral_normalization]
  ring

/-- Fixed-state response with the nonzero conformal factor a^(-4)=u^(-2).
The external QFT identification of this separated-history kernel is not
asserted by this theorem. -/
theorem aw_conformal_short_response (k T u : ℝ) (hT : 0<T) (hu : 0<u)
    (J : (ℝ → ℝ) → ℝ) (hJ : ∀ f g : ℝ → ℝ, f =ᶠ[𝓝 (0:ℝ)] g → J f=J g) :
    ∃ (a b : ℝ) (f : ℝ → ℝ), 0<a ∧ a<b ∧ b<T ∧
      ContDiff ℝ ((⊤ : ENat) : WithTop ENat) f ∧ HasCompactSupport f ∧
      f =ᶠ[𝓝 (0:ℝ)] (fun _ => 0) ∧
      (ySpin2Coefficient/u^2)*(∫ r in a..b, xTensorTail k r*f r)+J f≠J (fun _ => 0) := by
  apply aw_short_physical_response k T (ySpin2Coefficient/u^2) hT
  · unfold ySpin2Coefficient
    positivity
  · exact hJ

/-- The same regular trajectory satisfies the coordinate Einstein equation
with a separately conserved classical radiation source and the curvature
vacuum tensor; stationary extensions of the tensor potential are excluded.
The physical identification of the vacuum tensor uses external QFT. -/
theorem ax_split_source_obstruction (κ η : ℝ) (hκ : 0<κ) (hη : 0<η) :
    ∃ (ρ : ℝ) (u z : ℝ → ℝ) (ε : ℝ), 0<ρ ∧ 0<ε ∧
      0<asG κ*(z 0)^2/u 0 ∧ asG κ*(z 0)^2/u 0<η ∧
      (∀ t∈Set.Ioo (-ε) ε, 0<u t ∧ 0<z t ∧
        HasDerivAt (fun r => avRadDensity ρ (u r)) (-4*z t*avRadDensity ρ (u t)) t ∧
        ∀ i j : Fin 4,
          aqRicci (z t) (deriv z t) i j-
            ricci ((z t)^2/u t) (deriv z t/u t)/2*auMetric (u t) i j =
          κ*(u t*(auFluid (avRadDensity ρ (u t)) (avRadDensity ρ (u t)/3) i j-
            2*yEulerCoefficient*avH3 ((z t)^2/u t) (deriv z t/u t) i j))) ∧
      ∀ (W : ℝ → ℂ), (∀ t∈Set.Ioo (-ε) ε, apPotential z 0 t=W t) →
        ∀ n : ℕ, 0<n → ∀ c : ℕ → ℂ, ¬ ∀ t : ℝ, ajValue W (ajStationary n c) t=0 := by
  obtain ⟨ρ,u,z,ε,hρ,hε,hw,hη',hd,hobs⟩ := ax_frame_obstruction κ η hκ hη
  refine ⟨ρ,u,z,ε,hρ,hε,hw,hη',?_,?_⟩
  · intro t ht
    obtain ⟨hu,hz,hud,_,he⟩ := hd t ht
    refine ⟨hu,hz,av_radiation_actual_conservation ρ u z t (ne_of_gt hu) hud,?_⟩
    intro i j
    rw [au_coordinate_Einstein_bridge (u t) (z t) (deriv z t) (ne_of_gt hu),he i j,
      av_split_tensor]
    ring
  · intro W hW n hn c
    exact at_no_stationary_extension (apPotential z 0) W _ isOpen_Ioo hW n c (hobs n hn c)


/-! AT–AX9. Functional-analytic and distributional foundations.

The diagonal operators below are genuine partially defined operators on
Mathlib's Hilbert space of square summable sequences. The maximal domain is
used, not a finite-dimensional truncation. The bounded perturbation theorem
is independent of the cosmological model. The spectral measure constructions
use actual measures and tempered distributions. No identification of a
wavefront set or renormalized stress-tensor two-point distribution is assumed
as a theorem. The growth proof for the uncut physical mass-shell measure and
the microlocal Hadamard and Wick-square constructions are separate obligations.
-/

section FunctionalFoundation

open scoped LinearPMap

abbrev atSeq (ι : Type*) := ↥(lp (fun _ : ι => ℂ) 2)

/-- Maximal square-summable multiplication domain for an arbitrary real
sequence, with no boundedness assumption on the multiplier. -/
noncomputable def atDiagDomain {ι : Type*} (lam : ι → ℝ) : Submodule ℂ (atSeq ι) where
  carrier := {x | Memℓp (fun i => (lam i : ℂ)*x i) 2}
  zero_mem' := by
    change Memℓp (fun i => (lam i : ℂ)*(0:atSeq ι) i) 2
    have he : (fun i : ι => (lam i : ℂ)*(0:atSeq ι) i) =
        ((0:atSeq ι) : ι → ℂ) := by
      funext i
      simp
    rw [he]
    exact lp.memℓp (0 : atSeq ι)
  add_mem' := by
    intro x y hx hy
    change Memℓp (fun i => (lam i : ℂ)*x i) 2 at hx
    change Memℓp (fun i => (lam i : ℂ)*y i) 2 at hy
    change Memℓp (fun i => (lam i : ℂ)*(x+y) i) 2
    have he : (fun i : ι => (lam i : ℂ)*(x+y) i) =
        ((fun i : ι => (lam i : ℂ)*x i) + (fun i : ι => (lam i : ℂ)*y i)) := by
      funext i
      change (lam i : ℂ)*(x i+y i)=(lam i : ℂ)*x i+(lam i : ℂ)*y i
      ring
    rw [he]
    exact hx.add hy
  smul_mem' := by
    intro c x hx
    change Memℓp (fun i => (lam i : ℂ)*x i) 2 at hx
    change Memℓp (fun i => (lam i : ℂ)*(c • x) i) 2
    have h := hx.const_mul c
    have he : (fun i : ι => (lam i : ℂ)*(c • x) i) =
        (fun i : ι => c*((lam i : ℂ)*x i)) := by
      funext i
      change (lam i : ℂ)*(c*x i)=c*((lam i : ℂ)*x i)
      ring
    rw [he]
    exact h

noncomputable def atDiag {ι : Type*} (lam : ι → ℝ) : atSeq ι →ₗ.[ℂ] atSeq ι where
  domain := atDiagDomain lam
  toFun := {
    toFun := fun x => ⟨fun i => (lam i : ℂ)*x.val i, x.property⟩
    map_add' := by
      intro x y
      apply lp.ext
      funext i
      change (lam i : ℂ)*(x.val i+y.val i)=(lam i : ℂ)*x.val i+(lam i : ℂ)*y.val i
      ring
    map_smul' := by
      intro c x
      apply lp.ext
      funext i
      change (lam i : ℂ)*(c*x.val i)=c*((lam i : ℂ)*x.val i)
      ring }

theorem at_diag_domain_iff {ι : Type*} (lam : ι → ℝ) (x : atSeq ι) :
    x∈(atDiag lam).domain ↔ Memℓp (fun i => (lam i : ℂ)*x i) 2 := Iff.rfl

theorem at_diag_apply {ι : Type*} (lam : ι → ℝ) (x : (atDiag lam).domain) (i : ι) :
    (atDiag lam x) i=(lam i : ℂ)*x.val i := rfl

theorem at_diag_single_product {ι : Type*} [DecidableEq ι] (lam : ι → ℝ) (i : ι) (c : ℂ) :
    (fun j => (lam j : ℂ)*(lp.single (E:=fun _ : ι => ℂ) 2 i c) j) =
      (fun j => (lp.single (E:=fun _ : ι => ℂ) 2 i ((lam i : ℂ)*c)) j) := by
  funext j
  by_cases h : j=i
  · subst j
    simp only [lp.single_apply_self]
  · have h₁ : (lp.single (E:=fun _ : ι => ℂ) 2 i c) j = 0 := by
      apply lp.single_apply_ne
      exact h
    have h₂ : (lp.single (E:=fun _ : ι => ℂ) 2 i ((lam i : ℂ)*c)) j = 0 := by
      apply lp.single_apply_ne
      exact h
    rw [h₁,h₂,mul_zero]

theorem at_diag_single_mem {ι : Type*} [DecidableEq ι] (lam : ι → ℝ) (i : ι) (c : ℂ) :
    lp.single (E:=fun _ : ι => ℂ) 2 i c∈(atDiag lam).domain := by
  rw [at_diag_domain_iff,at_diag_single_product]
  exact lp.memℓp (lp.single (E:=fun _ : ι => ℂ) 2 i ((lam i : ℂ)*c))

theorem at_diag_single_action {ι : Type*} [DecidableEq ι] (lam : ι → ℝ) (i : ι) (c : ℂ) :
    atDiag lam ⟨lp.single (E:=fun _ : ι => ℂ) 2 i c,at_diag_single_mem lam i c⟩ =
      lp.single (E:=fun _ : ι => ℂ) 2 i ((lam i : ℂ)*c) := by
  apply lp.ext
  exact at_diag_single_product lam i c

/-- Finite support approximations prove density of the maximal domain. -/
theorem at_diag_dense {ι : Type*} (lam : ι → ℝ) : Dense ((atDiag lam).domain : Set (atSeq ι)) := by
  classical
  intro x
  have h := lp.hasSum_single (p:=(2:ENNReal)) (by norm_num) x
  apply isClosed_closure.mem_of_tendsto h
  apply Filter.Eventually.of_forall
  intro s
  apply subset_closure
  exact Submodule.sum_mem _ (fun i _ => at_diag_single_mem lam i (x i))

/-- Real diagonal multiplication is symmetric on its maximal domain. -/
theorem at_diag_symmetric {ι : Type*} (lam : ι → ℝ) :
    (atDiag lam).IsFormalAdjoint (atDiag lam) := by
  intro x y
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro i
  change inner ℂ ((lam i : ℂ)*x.val i) (y.val i)=inner ℂ (x.val i) ((lam i : ℂ)*y.val i)
  simp only [RCLike.inner_apply,map_mul,Complex.conj_ofReal]
  ring

/-- Testing against single coordinates identifies the actual Hilbert-space
adjoint, including its maximal domain. -/
theorem at_diag_adjoint_coordinate {ι : Type*} (lam : ι → ℝ)
    (y : (atDiag lam).adjoint.domain) (i : ι) :
    ((atDiag lam).adjoint y) i=(lam i : ℂ)*y.val i := by
  classical
  let x : (atDiag lam).domain := ⟨lp.single (E:=fun _ : ι => ℂ) 2 i 1,at_diag_single_mem lam i 1⟩
  have h := LinearPMap.adjoint_isFormalAdjoint (at_diag_dense lam) y x
  change inner ℂ ((atDiag lam).adjoint y) (lp.single (E:=fun _ : ι => ℂ) 2 i 1)=
    inner ℂ y.val (atDiag lam ⟨lp.single (E:=fun _ : ι => ℂ) 2 i 1,at_diag_single_mem lam i 1⟩) at h
  rw [at_diag_single_action,lp.inner_single_right,lp.inner_single_right] at h
  simp only [RCLike.inner_apply,mul_one,one_mul] at h
  have hc := congrArg (starRingEnd ℂ) h
  simpa [map_mul] using hc

/-- Self-adjointness is in Mathlib's sense of equality with the actual
unbounded adjoint, not merely formal symmetry. -/
theorem at_diag_selfadjoint {ι : Type*} (lam : ι → ℝ) : IsSelfAdjoint (atDiag lam) := by
  have hle := (at_diag_symmetric lam).le_adjoint (at_diag_dense lam)
  apply LinearPMap.isSelfAdjoint_def.mpr
  symm
  apply LinearPMap.eq_of_le_of_domain_eq hle
  apply le_antisymm hle.1
  intro y hy
  apply (at_diag_domain_iff lam y).mpr
  have h := lp.memℓp ((atDiag lam).adjoint ⟨y,hy⟩)
  have he : (fun i : ι => (lam i : ℂ)*y i) =
      (((atDiag lam).adjoint ⟨y,hy⟩) : ι → ℂ) := by
    funext i
    exact (at_diag_adjoint_coordinate lam ⟨y,hy⟩ i).symm
  rw [he]
  exact h

theorem at_diag_closed {ι : Type*} (lam : ι → ℝ) : (atDiag lam).IsClosed :=
  (at_diag_selfadjoint lam).isClosed

/-- Uniformly separated complex spectral parameters have a genuine
square-summable resolvent solution in the maximal domain. -/
theorem at_diag_resolvent_surjective {ι : Type*} (lam : ι → ℝ) (ζ : ℂ) (δ : ℝ)
    (hδ : 0<δ) (hsep : ∀ i, δ≤‖(lam i:ℂ)-ζ‖) (y : atSeq ι) :
    ∃ x : (atDiag lam).domain, atDiag lam x-ζ • x.val=y := by
  let f : ι → ℂ := fun i => y i/((lam i:ℂ)-ζ)
  have hden (i : ι) : (lam i:ℂ)-ζ≠0 := by
    intro h
    have h' := hsep i
    rw [h,norm_zero] at h'
    exact (not_le_of_gt hδ) h'
  have hf : Memℓp f 2 := by
    apply ((lp.memℓp y).const_mul ((δ:ℂ)⁻¹)).mono'
    intro i
    change ‖y i/((lam i:ℂ)-ζ)‖≤‖(δ:ℂ)⁻¹*y i‖
    rw [norm_div,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ]
    calc
      ‖y i‖/‖(lam i:ℂ)-ζ‖ ≤ ‖y i‖/δ :=
        div_le_div_of_nonneg_left (norm_nonneg _) hδ (hsep i)
      _=δ⁻¹*‖y i‖ := by ring
  let x₀ : atSeq ι := ⟨f,hf⟩
  have hmul (i : ι) : (lam i:ℂ)*x₀ i=y i+ζ*x₀ i := by
    change (lam i:ℂ)*(y i/((lam i:ℂ)-ζ))=y i+ζ*(y i/((lam i:ℂ)-ζ))
    field_simp [hden i]
    all_goals ring
  have hx : x₀∈(atDiag lam).domain := by
    apply (at_diag_domain_iff lam x₀).mpr
    have h := (lp.memℓp y).add (hf.const_mul ζ)
    have he : (fun i : ι => (lam i:ℂ)*x₀ i) =
        ((y : ι → ℂ) + (fun i : ι => ζ*f i)) := by
      funext i
      exact hmul i
    rw [he]
    exact h
  refine ⟨⟨x₀,hx⟩,?_⟩
  apply lp.ext
  funext i
  change (lam i:ℂ)*x₀ i-ζ*x₀ i=y i
  rw [hmul]
  ring

theorem at_diag_resolvent_injective {ι : Type*} (lam : ι → ℝ) (ζ : ℂ)
    (hsep : ∀ i, (lam i:ℂ)-ζ≠0) :
    Function.Injective (fun x : (atDiag lam).domain => atDiag lam x-ζ • x.val) := by
  intro x y h
  apply Subtype.ext
  apply lp.ext
  funext i
  have hi := congrArg (fun q : atSeq ι => q i) h
  change (lam i:ℂ)*x.val i-ζ*x.val i=(lam i:ℂ)*y.val i-ζ*y.val i at hi
  have hz : ((lam i:ℂ)-ζ)*(x.val i-y.val i)=0 := by linear_combination hi
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (hsep i))

/-- In particular every nonreal spectral parameter is in the resolvent
set in the algebraic sense of a bijective shifted operator. -/
theorem at_diag_nonreal_resolvent {ι : Type*} (lam : ι → ℝ) (ζ : ℂ) (hζ : ζ.im≠0) :
    Function.Bijective (fun x : (atDiag lam).domain => atDiag lam x-ζ • x.val) := by
  have hsep (i : ι) : |ζ.im|≤‖(lam i:ℂ)-ζ‖ := by
    have h := Complex.abs_im_le_norm ((lam i:ℂ)-ζ)
    simpa only [Complex.sub_im,Complex.ofReal_im,zero_sub,abs_neg] using h
  have hδ := abs_pos.mpr hζ
  refine ⟨at_diag_resolvent_injective lam ζ (fun i h => ?_),?_⟩
  · have h' := hsep i
    rw [h,norm_zero] at h'
    exact (not_le_of_gt hδ) h'
  · exact at_diag_resolvent_surjective lam ζ |ζ.im| hδ hsep

/-- A bounded perturbation on the exact domain of an unbounded operator. -/
noncomputable def atAddBounded {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →ₗ.[ℂ] H) (B : H →L[ℂ] H) : H →ₗ.[ℂ] H where
  domain := A.domain
  toFun := A.toFun+B.toLinearMap.comp A.domain.subtype

theorem at_add_bounded_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →ₗ.[ℂ] H) (B : H →L[ℂ] H) (x : (atAddBounded A B).domain) :
    atAddBounded A B x=A x+B x.val := rfl

theorem at_add_bounded_symmetric {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →ₗ.[ℂ] H) (B : H →L[ℂ] H) (hA : A.IsFormalAdjoint A)
    (hB : ∀ x y : H, inner ℂ (B x) y=inner ℂ x (B y)) :
    (atAddBounded A B).IsFormalAdjoint (atAddBounded A B) := by
  intro x y
  rw [at_add_bounded_apply,at_add_bounded_apply,inner_add_left,inner_add_right,hA x y,hB]

/-- The adjoint domain of a bounded symmetric perturbation is contained
in the original adjoint domain. The proof uses the representing vector,
not an assumption of equality of domains. -/
theorem at_add_bounded_adjoint_subset {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : H →ₗ.[ℂ] H) (B : H →L[ℂ] H)
    (hd : Dense (A.domain : Set H))
    (hB : ∀ x y : H, inner ℂ (B x) y=inner ℂ x (B y)) :
    (atAddBounded A B).adjoint.domain≤A.adjoint.domain := by
  intro y hy
  apply LinearPMap.mem_adjoint_domain_of_exists (T:=A) y
  refine ⟨(atAddBounded A B).adjoint ⟨y,hy⟩-B y,?_⟩
  intro x
  have h := LinearPMap.adjoint_isFormalAdjoint (T:=atAddBounded A B) hd
    (⟨y,hy⟩ : (atAddBounded A B).adjoint.domain) (x : (atAddBounded A B).domain)
  rw [at_add_bounded_apply,inner_add_right] at h
  rw [inner_sub_left,hB,h]
  abel

/-- Bounded symmetric perturbations preserve actual self-adjointness.
This applies in any complex Hilbert space and does not require compactness. -/
theorem at_add_bounded_selfadjoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : H →ₗ.[ℂ] H) (B : H →L[ℂ] H)
    (hA : IsSelfAdjoint A) (hB : ∀ x y : H, inner ℂ (B x) y=inner ℂ x (B y)) :
    IsSelfAdjoint (atAddBounded A B) := by
  have hd := hA.dense_domain
  have he := LinearPMap.isSelfAdjoint_def.mp hA
  have hs := LinearPMap.adjoint_isFormalAdjoint hd
  rw [he] at hs
  have hle := (at_add_bounded_symmetric A B hs hB).le_adjoint
    (show Dense ((atAddBounded A B).domain : Set H) from hd)
  apply LinearPMap.isSelfAdjoint_def.mpr
  symm
  apply LinearPMap.eq_of_le_of_domain_eq hle
  apply le_antisymm hle.1
  have hsub := at_add_bounded_adjoint_subset A B hd hB
  rw [he] at hsub
  exact hsub

/-- Actual periodic free kinetic energy in Fourier coordinates, plus any
bounded symmetric perturbation. Identification of B with multiplication by
a specified configuration-space potential is a separate Fourier bridge. -/
noncomputable def atFourierHamiltonian (B : atSeq ℤ →L[ℂ] atSeq ℤ) : atSeq ℤ →ₗ.[ℂ] atSeq ℤ :=
  atAddBounded (atDiag (fun n : ℤ => (2*Real.pi*(n:ℝ))^2)) B

theorem at_fourier_hamiltonian_selfadjoint (B : atSeq ℤ →L[ℂ] atSeq ℤ)
    (hB : ∀ x y : atSeq ℤ, inner ℂ (B x) y=inner ℂ x (B y)) :
    IsSelfAdjoint (atFourierHamiltonian B) :=
  at_add_bounded_selfadjoint _ B (at_diag_selfadjoint _) hB

theorem at_fourier_hamiltonian_closed (B : atSeq ℤ →L[ℂ] atSeq ℤ)
    (hB : ∀ x y : atSeq ℤ, inner ℂ (B x) y=inner ℂ x (B y)) :
    (atFourierHamiltonian B).IsClosed := (at_fourier_hamiltonian_selfadjoint B hB).isClosed

end FunctionalFoundation

/-! AU: conservation of a general redshifting component, independent of
EBOT and of the trace anomaly. -/

theorem au_power_redshift_derivative (C : ℝ) (n : ℕ) (a : ℝ → ℝ) (t v : ℝ)
    (ha : a t≠0) (hd : HasDerivAt a v t) :
    HasDerivAt (fun s => C/(a s)^n)
      (-(n:ℝ)*C*(a t)^(n-1)*v/((a t)^n)^2) t := by
  have h := (hasDerivAt_const t C).div (hd.pow n) (pow_ne_zero n ha)
  apply h.congr_deriv
  simp only [Pi.pow_apply,zero_mul,zero_sub]
  ring

theorem au_general_fluid_conservation (C : ℝ) (a : ℝ → ℝ) (t v : ℝ) (n : ℕ)
    (ha : a t≠0) (hd : HasDerivAt a v t) :
    HasDerivAt (fun s => C/(a s)^n) (-(n:ℝ)*(v/a t)*(C/(a t)^n)) t := by
  cases n with
  | zero => simpa using au_power_redshift_derivative C 0 a t v ha hd
  | succ n =>
    apply (au_power_redshift_derivative C (n+1) a t v ha hd).congr_deriv
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp [ha]

/-! AV: actual mass-shell measures and tempered distributions. The measure
normalization uses cycles-per-length momentum (the Fourier convention with
2*pi in its exponent). The mass parameter here is also in those units.
The uncut massless measure's temperateness is not assumed silently. -/

section DistributionFoundation

open scoped SchwartzMap

abbrev avSpatial := EuclideanSpace ℝ (Fin 3)
abbrev avSpaceTime := WithLp 2 (ℝ × avSpatial)

noncomputable def avEnergy (m : ℝ) (p : avSpatial) : ℝ := Real.sqrt (‖p‖^2+m^2)
noncomputable def avShellPoint (m : ℝ) (p : avSpatial) : avSpaceTime :=
  WithLp.toLp 2 (avEnergy m p,p)
noncomputable def avMassSymbol (m : ℝ) (q : avSpaceTime) : ℝ :=
  q.ofLp.1^2-‖q.ofLp.2‖^2-m^2

noncomputable def avShellWeight (m : ℝ) (p : avSpatial) : ℝ :=
  1/(4*Real.pi*avEnergy m p)
noncomputable def avPhysicalShell (m : ℝ) : Measure avSpaceTime :=
  Measure.map (avShellPoint m) (volume.withDensity (fun p => ENNReal.ofReal (avShellWeight m p)))

/-- The same construction is valid for arbitrary positive spatial measures.
In particular finite cutoffs are already genuine tempered distributions. -/
noncomputable def avShellMeasure (m : ℝ) (ν : Measure avSpatial) : Measure avSpaceTime :=
  Measure.map (avShellPoint m) ν

theorem av_energy_square (m : ℝ) (p : avSpatial) : avEnergy m p^2=‖p‖^2+m^2 :=
  Real.sq_sqrt (by positivity)

theorem av_energy_nonnegative (m : ℝ) (p : avSpatial) : 0≤avEnergy m p := Real.sqrt_nonneg _

theorem av_energy_positive (m : ℝ) (p : avSpatial) (h : m≠0 ∨ p≠0) : 0<avEnergy m p := by
  unfold avEnergy
  apply Real.sqrt_pos.2
  rcases h with hm|hp
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hm)
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr hp)) (sq_nonneg _)

theorem av_massless_energy (p : avSpatial) : avEnergy 0 p=‖p‖ := by
  simp [avEnergy]

theorem av_shell_weight_nonnegative (m : ℝ) (p : avSpatial) : 0≤avShellWeight m p := by
  unfold avShellWeight
  exact div_nonneg zero_le_one (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (av_energy_nonnegative m p))

theorem av_shell_weight_positive (m : ℝ) (p : avSpatial) (h : m≠0 ∨ p≠0) : 0<avShellWeight m p :=
  div_pos one_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) (av_energy_positive m p h))

theorem av_shell_point_mass (m : ℝ) (p : avSpatial) : avMassSymbol m (avShellPoint m p)=0 := by
  change avEnergy m p^2-‖p‖^2-m^2=0
  rw [av_energy_square]
  ring

theorem av_shell_point_future (m : ℝ) (p : avSpatial) : 0≤(avShellPoint m p).ofLp.1 :=
  av_energy_nonnegative m p

theorem av_energy_continuous (m : ℝ) : Continuous (avEnergy m) :=
  Real.continuous_sqrt.comp ((continuous_norm.pow 2).add continuous_const)

theorem av_shell_point_continuous (m : ℝ) : Continuous (avShellPoint m) := by
  change Continuous (fun p : avSpatial => (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ avSpatial).symm (avEnergy m p,p))
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ avSpatial).symm.continuous.comp
    ((av_energy_continuous m).prodMk continuous_id)

theorem av_mass_symbol_continuous (m : ℝ) : Continuous (avMassSymbol m) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ avSpatial
  change Continuous (fun q : avSpaceTime => (e q).1^2-‖(e q).2‖^2-m^2)
  exact (((continuous_fst.comp e.continuous).pow 2).sub
    (((continuous_snd.comp e.continuous).norm).pow 2)).sub continuous_const

theorem av_shell_ae_mass (m : ℝ) (ν : Measure avSpatial) :
    ∀ᵐ q ∂(avShellMeasure m ν), avMassSymbol m q=0 := by
  unfold avShellMeasure
  rw [ae_map_iff (av_shell_point_continuous m).measurable.aemeasurable
    (isClosed_eq (av_mass_symbol_continuous m) continuous_const).measurableSet]
  exact Filter.Eventually.of_forall (av_shell_point_mass m)

theorem av_shell_ae_future (m : ℝ) (ν : Measure avSpatial) :
    ∀ᵐ q ∂(avShellMeasure m ν), 0≤q.ofLp.1 := by
  unfold avShellMeasure
  have hc : Continuous (fun q : avSpaceTime => q.ofLp.1) :=
    continuous_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ avSpatial).continuous
  rw [ae_map_iff (av_shell_point_continuous m).measurable.aemeasurable
    (isClosed_le continuous_const hc).measurableSet]
  exact Filter.Eventually.of_forall (av_shell_point_future m)

/-- The uncut measure obeys the exact spectral mass constraint, independently
of the remaining integrability proof for its ultraviolet/infrared weights. -/
theorem av_physical_shell_mass (m : ℝ) : ∀ᵐ q ∂(avPhysicalShell m), avMassSymbol m q=0 :=
  av_shell_ae_mass m _

theorem av_physical_shell_future (m : ℝ) : ∀ᵐ q ∂(avPhysicalShell m), 0≤q.ofLp.1 :=
  av_shell_ae_future m _

/-- General measure-to-distribution spectral annihilation. This theorem
works for singular measures, not only ordinary function densities. -/
theorem av_measure_multiplier_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure E) [μ.HasTemperateGrowth] (g : E → ℂ)
    (hg : Function.HasTemperateGrowth g) (hz : ∀ᵐ x ∂μ, g x=0) :
    TemperedDistribution.smulLeftCLM ℂ g (μ.toTemperedDistribution)=0 := by
  ext f
  rw [TemperedDistribution.smulLeftCLM_apply_apply]
  have he := Measure.toTemperedDistribution_apply μ (SchwartzMap.smulLeftCLM ℂ g f)
  change μ.toTemperedDistribution (SchwartzMap.smulLeftCLM ℂ g f) = 0
  rw [he]
  have h : (fun x => (SchwartzMap.smulLeftCLM ℂ g f) x) =ᵐ[μ] (fun _ => (0:ℂ)) := by
    filter_upwards [hz] with x hx
    rw [SchwartzMap.smulLeftCLM_apply_apply hg,hx,zero_smul]
  rw [integral_congr_ae h,integral_zero]

/-- An exact distributional positive-frequency construction from any
positive mass-shell measure of temperate growth. -/
noncomputable def avSpectralDistribution (m : ℝ) (ν : Measure avSpatial)
    [(avShellMeasure m ν).HasTemperateGrowth] : TemperedDistribution avSpaceTime ℂ :=
  (avShellMeasure m ν).toTemperedDistribution

noncomputable def avTwoPointDifference (m : ℝ) (ν : Measure avSpatial)
    [(avShellMeasure m ν).HasTemperateGrowth] : TemperedDistribution avSpaceTime ℂ :=
  FourierTransform.fourier (avSpectralDistribution m ν)

theorem av_spectral_distribution_eval (m : ℝ) (ν : Measure avSpatial)
    [(avShellMeasure m ν).HasTemperateGrowth] (f : SchwartzMap avSpaceTime ℂ) :
    avSpectralDistribution m ν f=∫ q, f q ∂(avShellMeasure m ν) := by
  exact Measure.toTemperedDistribution_apply _ f

theorem av_two_point_distribution_eval (m : ℝ) (ν : Measure avSpatial)
    [(avShellMeasure m ν).HasTemperateGrowth] (f : SchwartzMap avSpaceTime ℂ) :
    avTwoPointDifference m ν f=∫ q, FourierTransform.fourier f q ∂(avShellMeasure m ν) := by
  unfold avTwoPointDifference
  rw [TemperedDistribution.fourier_apply,av_spectral_distribution_eval]

/-- Positive spectral quadratic form, defined using the actual Schwartz
space and positive measure. Its relation to the Wightman bilinear form
requires the convolution/correlation Fourier identity. -/
noncomputable def avSpectralQuadratic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (f : SchwartzMap E ℂ) : ℝ :=
  ∫ x, ‖f x‖^2 ∂μ

theorem av_spectral_quadratic_nonnegative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (f : SchwartzMap E ℂ) :
    0≤avSpectralQuadratic μ f := integral_nonneg (fun _ => sq_nonneg _)

/-- A smooth invertible multiplier acts injectively on actual tempered
distributions. Both multiplier growth conditions are explicit. -/
theorem av_distribution_multiplier_inverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g h : E → ℂ) (hg : Function.HasTemperateGrowth g) (hh : Function.HasTemperateGrowth h)
    (hinv : ∀ x, g x*h x=1) (W : TemperedDistribution E ℂ) :
    TemperedDistribution.smulLeftCLM ℂ h (TemperedDistribution.smulLeftCLM ℂ g W)=W := by
  rw [TemperedDistribution.smulLeftCLM_smulLeftCLM_apply hg hh]
  have he : g*h=(fun _ : E => (1:ℂ)) := funext hinv
  rw [he,TemperedDistribution.smulLeftCLM_const,one_smul]

theorem av_distribution_multiplier_injective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g h : E → ℂ) (hg : Function.HasTemperateGrowth g) (hh : Function.HasTemperateGrowth h)
    (hinv : ∀ x, g x*h x=1) :
    Function.Injective (TemperedDistribution.smulLeftCLM ℂ g :
      TemperedDistribution E ℂ →L[ℂ] TemperedDistribution E ℂ) := by
  intro W V he
  have hc := congrArg (TemperedDistribution.smulLeftCLM ℂ h) he
  rw [av_distribution_multiplier_inverse g h hg hh hinv,
    av_distribution_multiplier_inverse g h hg hh hinv] at hc
  exact hc

/-- Finite spatial spectral measures produce finite mass-shell measures. -/
theorem av_finite_shell (m : ℝ) (ν : Measure avSpatial) [IsFiniteMeasure ν] :
    IsFiniteMeasure (avShellMeasure m ν) := by
  constructor
  unfold avShellMeasure
  rw [Measure.map_apply (av_shell_point_continuous m).measurable MeasurableSet.univ]
  simpa only [Set.preimage_univ] using (measure_lt_top ν Set.univ)

/-- In particular, each finite positive spectral regularization defines an
actual tempered distribution without any additional growth hypothesis. -/
noncomputable def avFiniteSpectralDistribution (m : ℝ) (ν : Measure avSpatial)
    [IsFiniteMeasure ν] : TemperedDistribution avSpaceTime ℂ := by
  letI := av_finite_shell m ν
  exact (avShellMeasure m ν).toTemperedDistribution

theorem av_finite_spectral_eval (m : ℝ) (ν : Measure avSpatial) [IsFiniteMeasure ν]
    (f : SchwartzMap avSpaceTime ℂ) :
    avFiniteSpectralDistribution m ν f=∫ q, f q ∂(avShellMeasure m ν) := by
  letI := av_finite_shell m ν
  exact Measure.toTemperedDistribution_apply _ f

end DistributionFoundation

/-! AW: a general separated-history nonlocality criterion and the
infinite-cutoff limit of the previously verified subtracted dispersion
integral. No distributional stress-tensor identification is asserted here. -/

theorem aw_general_negative_history (K : ℝ → ℝ) (a b : ℝ) (_ha : 0<a) (hab : a<b)
    (hc : ContinuousOn K (Set.Icc a b)) (hn : ∀ r∈Set.Ioo a b, K r<0) :
    (∫ r in a..b, K r*arBump a b r)<0 := by
  have hcont : ContinuousOn (fun r => -(K r*arBump a b r)) (Set.Icc a b) :=
    (hc.mul (ar_bump_smooth a b).continuous.continuousOn).neg
  have hpos := intervalIntegral.intervalIntegral_pos_of_pos_on
    (hcont.intervalIntegrable_of_Icc hab.le)
    (fun r hr => neg_pos.mpr (mul_neg_of_neg_of_pos (hn r hr) (ar_bump_positive a b r hr))) hab
  rw [intervalIntegral.integral_neg] at hpos
  linarith only [hpos]

theorem aw_general_positive_history (K : ℝ → ℝ) (a b : ℝ) (_ha : 0<a) (hab : a<b)
    (hc : ContinuousOn K (Set.Icc a b)) (hp : ∀ r∈Set.Ioo a b, 0<K r) :
    0<(∫ r in a..b, K r*arBump a b r) := by
  have hcont : ContinuousOn (fun r => K r*arBump a b r) (Set.Icc a b) :=
    hc.mul (ar_bump_smooth a b).continuous.continuousOn
  exact intervalIntegral.intervalIntegral_pos_of_pos_on
    (hcont.intervalIntegrable_of_Icc hab.le)
    (fun r hr => mul_pos (hp r hr) (ar_bump_positive a b r hr)) hab

/-- One nonzero point of a continuous separated kernel rules out locality
of any response agreeing with its integral plus a germ-local term. -/
theorem aw_general_nonlocality (K : ℝ → ℝ) (T r₀ : ℝ) (hr : 0<r₀) (hrT : r₀<T)
    (hK : Continuous K) (hn : K r₀≠0) (c : ℝ) (hc : c≠0)
    (J : (ℝ → ℝ) → ℝ) (hJ : ∀ f g : ℝ → ℝ, f =ᶠ[𝓝 (0:ℝ)] g → J f=J g) :
    ∃ a b : ℝ, 0<a ∧ a<b ∧ b<T ∧
      ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (arBump a b) ∧ HasCompactSupport (arBump a b) ∧
      arBump a b =ᶠ[𝓝 (0:ℝ)] (fun _ => 0) ∧
      c*(∫ r in a..b, K r*arBump a b r)+J (arBump a b)≠J (fun _ => 0) := by
  have hsign : K r₀<0 ∨ 0<K r₀ := lt_or_gt_of_ne hn
  have hU : IsOpen {r : ℝ | 0<r ∧ r<T ∧ K r*K r₀>0} := by
    have h₁ : IsOpen {r : ℝ | 0<r} := isOpen_lt continuous_const continuous_id
    have h₂ : IsOpen {r : ℝ | r<T} := isOpen_lt continuous_id continuous_const
    have h₃ : IsOpen {r : ℝ | 0<K r*K r₀} := isOpen_lt continuous_const (hK.mul continuous_const)
    exact h₁.inter (h₂.inter h₃)
  have hmem : r₀∈{r : ℝ | 0<r ∧ r<T ∧ K r*K r₀>0} := by
    exact ⟨hr,hrT,mul_self_pos.mpr hn⟩
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp hU r₀ hmem
  let a := r₀-ε/2
  let b := r₀+ε/2
  have haMem : a∈Metric.ball r₀ ε := by
    change dist (r₀-ε/2) r₀<ε
    rw [Real.dist_eq]
    have h : r₀-ε/2-r₀= -(ε/2) := by ring
    rw [h,abs_neg,abs_of_pos (by positivity : 0<ε/2)]
    linarith
  have hbMem : b∈Metric.ball r₀ ε := by
    change dist (r₀+ε/2) r₀<ε
    rw [Real.dist_eq]
    have h : r₀+ε/2-r₀=ε/2 := by ring
    rw [h,abs_of_pos (by positivity : 0<ε/2)]
    linarith
  have ha : 0<a := (he haMem).1
  have hbT : b<T := (he hbMem).2.1
  have hab : a<b := by dsimp [a,b]; linarith
  have hprod (r : ℝ) (h : r∈Set.Ioo a b) : 0<K r*K r₀ := by
    apply (he (show r∈Metric.ball r₀ ε from ?_)).2.2
    change dist r r₀<ε
    rw [Real.dist_eq,abs_lt]
    have h₁ := h.1
    have h₂ := h.2
    dsimp [a,b] at h₁ h₂
    constructor <;> linarith
  have hi : (∫ r in a..b, K r*arBump a b r)≠0 := by
    rcases hsign with hn'|hp'
    · apply ne_of_lt (aw_general_negative_history K a b ha hab hK.continuousOn _)
      intro r h
      by_contra hh
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (le_of_not_gt hh) hn'.le)) (hprod r h)
    · apply ne_of_gt (aw_general_positive_history K a b ha hab hK.continuousOn _)
      intro r h
      by_contra hh
      exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hh) hp'.le)) (hprod r h)
  refine ⟨a,b,ha,hab,hbT,ar_bump_smooth a b,ar_bump_compact_support a b hab.le,
    ar_bump_germ_zero a b ha hab.le,?_⟩
  rw [hJ _ _ (ar_bump_germ_zero a b ha hab.le)]
  intro hh
  exact (mul_ne_zero hc hi) (by linarith only [hh])

/-- Subtracted finite cutoff dispersion has the expected logarithmic limit.
The cancellation is performed before the ultraviolet limit. -/
theorem aw_dispersion_log_limit (m x : ℝ) (hm : 0 < m) (hx : 0 < x) :
    Tendsto (fun R : ℝ => Real.log (R+m)-Real.log (R+x)-Real.log m+Real.log x)
      atTop (𝓝 (Real.log x-Real.log m)) := by
  have hR : Tendsto (fun R : ℝ => R+x) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  have hInv : Tendsto (fun R : ℝ => (R+x)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hR
  have hr : Tendsto (fun R : ℝ => 1+(m-x)*(R+x)⁻¹) atTop (𝓝 1) := by
    simpa only [mul_zero,add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.mul hInv)
  have hl := Real.continuousAt_log (by norm_num : (1:ℝ)≠0) |>.tendsto.comp hr
  have hl' : Tendsto (fun R : ℝ => Real.log (R+m)-Real.log (R+x)) atTop (𝓝 0) := by
    rw [Real.log_one] at hl
    apply hl.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR0
    have hp : 0<R+x := add_pos_of_nonneg_of_pos hR0 hx
    have hq : 0<R+m := add_pos_of_nonneg_of_pos hR0 hm
    have he : 1+(m-x)*(R+x)⁻¹=(R+m)/(R+x) := by
      field_simp [ne_of_gt hp]
      all_goals ring
    change Real.log (1+(m-x)*(R+x)⁻¹) = Real.log (R+m)-Real.log (R+x)
    rw [he,Real.log_div (ne_of_gt hq) (ne_of_gt hp)]
  have hfinal := (hl'.sub_const (Real.log m)).add_const (Real.log x)
  have he : (0:ℝ)-Real.log m+Real.log x = Real.log x-Real.log m := by ring
  rw [he] at hfinal
  exact hfinal

theorem aw_dispersion_integral_limit (m x : ℝ) (hm : 0 < m) (hx : 0 < x) :
    Tendsto (fun R : ℝ => ∫ s in (0:ℝ)..R, (1/(s+m)-1/(s+x)))
      atTop (𝓝 (Real.log x-Real.log m)) := by
  apply (aw_dispersion_log_limit m x hm hx).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
  exact (aw_subtracted_dispersion m x R hm hx hR).symm

/-- Real polynomial local counterterms have zero absorptive part. The
nonzero spectral discontinuity is therefore independent of every such term. -/
theorem aw_polynomial_contact_imaginary (b μ x : ℝ) (p : Polynomial ℝ) :
    (wRetardedSymbol b μ x+((p.eval x : ℝ) : ℂ)).im=wAbsorptive b x := by
  rw [Complex.add_im, Complex.ofReal_im, add_zero]
  exact w_symbol_imaginary_part b μ x

/-- Finite separated histories and the weak self-consistent trajectory
can be chosen simultaneously at every positive background time. This
uses the previously verified model response, not a claim of its Wick
stress-tensor derivation. -/
theorem ax_weak_background_with_short_response (κ η : ℝ) (hκ : 0<κ) (hη : 0<η) :
    ∃ (ρ : ℝ) (u z : ℝ → ℝ) (ε : ℝ), 0<ρ ∧ 0<ε ∧
      0<asG κ*(z 0)^2/u 0 ∧ asG κ*(z 0)^2/u 0<η ∧
      (∀ t∈Set.Ioo (-ε) ε, 0<u t ∧ 0<z t ∧
        HasDerivAt (fun r => avRadDensity ρ (u r)) (-4*z t*avRadDensity ρ (u t)) t ∧
        ∀ i j : Fin 4,
          aqRicci (z t) (deriv z t) i j-
            ricci ((z t)^2/u t) (deriv z t/u t)/2*auMetric (u t) i j =
          κ*(u t*(auFluid (avRadDensity ρ (u t)) (avRadDensity ρ (u t)/3) i j-
            2*yEulerCoefficient*avH3 ((z t)^2/u t) (deriv z t/u t) i j))) ∧
      (∀ W : ℝ → ℂ, (∀ t∈Set.Ioo (-ε) ε, apPotential z 0 t=W t) →
        ∀ n : ℕ, 0<n → ∀ c : ℕ → ℂ, ¬ ∀ t : ℝ, ajValue W (ajStationary n c) t=0) ∧
      ∀ t∈Set.Ioo (-ε) ε, ∀ k T : ℝ, 0<T →
        ∀ (J : (ℝ → ℝ) → ℝ), (∀ f g : ℝ → ℝ, f =ᶠ[𝓝 (0:ℝ)] g → J f=J g) →
        ∃ (a b : ℝ) (f : ℝ → ℝ), 0<a ∧ a<b ∧ b<T ∧
          ContDiff ℝ ((⊤ : ENat) : WithTop ENat) f ∧ HasCompactSupport f ∧
          f =ᶠ[𝓝 (0:ℝ)] (fun _ => 0) ∧
          (ySpin2Coefficient/(u t)^2)*(∫ r in a..b, xTensorTail k r*f r)+J f≠J (fun _ => 0) := by
  obtain ⟨ρ,u,z,ε,hρ,hε,hw,hη',hd,hobs⟩ := ax_split_source_obstruction κ η hκ hη
  refine ⟨ρ,u,z,ε,hρ,hε,hw,hη',hd,hobs,?_⟩
  intro t ht k T hT J hJ
  exact aw_conformal_short_response k T (u t) hT (hd t ht).1 J hJ


/-! AT–AX12. Concrete L² potentials, uncut mass shells, and distributional
response symbols. These are proofs to be checked by CI. No assertion of a
wavefront-set equality, Wick-stress renormalization, or retarded support is
encoded as a hypothesis disguised as a proved result.

The circle realization is auxiliary: a local potential may be extended to
an auxiliary circle, but its boundary conditions do not prove that the
cosmological solution is globally periodic or finite gap.
-/

section ActualMultiplication
open scoped LinearPMap

/-- Actual bounded multiplication on L², via Mathlib's Hölder map. -/
noncomputable def atL2Multiply {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (v : Lp ℂ ⊤ μ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  ContinuousLinearMap.holderL μ ⊤ 2 2 (ContinuousLinearMap.mul ℂ ℂ) v

theorem at_l2_multiply_ae {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (v : Lp ℂ ⊤ μ) (f : Lp ℂ 2 μ) :
    (fun x => atL2Multiply μ v f x) =ᵐ[μ] (fun x => v x*f x) := by
  unfold atL2Multiply
  rw [ContinuousLinearMap.holderL_apply_apply]
  exact ContinuousLinearMap.coeFn_holder (ContinuousLinearMap.mul ℂ ℂ) v f

/-- Every essentially bounded real multiplication operator is symmetric,
on the genuine complex L² Hilbert space. -/
theorem at_l2_multiply_symmetric {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (v : Lp ℂ ⊤ μ) (hv : ∀ᵐ x ∂μ, (starRingEnd ℂ) (v x)=v x) :
    ∀ f g : Lp ℂ 2 μ, inner ℂ (atL2Multiply μ v f) g=inner ℂ f (atL2Multiply μ v g) := by
  intro f g
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [at_l2_multiply_ae μ v f,at_l2_multiply_ae μ v g,hv] with x hf hg hx
  rw [hf,hg]
  simp only [RCLike.inner_apply,map_mul,hx]
  ring

/-- Unitary conjugation of a bounded operator. -/
noncomputable def atConjugateBounded {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (U : H ≃ₗᵢ[ℂ] K) (B : H →L[ℂ] H) : K →L[ℂ] K :=
  U.toLinearIsometry.toContinuousLinearMap.comp
    (B.comp U.symm.toLinearIsometry.toContinuousLinearMap)

theorem at_conjugate_bounded_apply {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (U : H ≃ₗᵢ[ℂ] K) (B : H →L[ℂ] H) (x : K) :
    atConjugateBounded U B x=U (B (U.symm x)) := rfl

theorem at_conjugate_bounded_symmetric {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (U : H ≃ₗᵢ[ℂ] K) (B : H →L[ℂ] H)
    (hB : ∀ x y : H, inner ℂ (B x) y=inner ℂ x (B y)) :
    ∀ x y : K, inner ℂ (atConjugateBounded U B x) y=inner ℂ x (atConjugateBounded U B y) := by
  intro x y
  rw [at_conjugate_bounded_apply,at_conjugate_bounded_apply]
  calc
    inner ℂ (U (B (U.symm x))) y = inner ℂ (B (U.symm x)) (U.symm y) := by
      simpa only [U.apply_symm_apply] using U.inner_map_map (B (U.symm x)) (U.symm y)
    _=inner ℂ (U.symm x) (B (U.symm y)) := hB _ _
    _=inner ℂ x (U (B (U.symm y))) := by
      simpa only [U.apply_symm_apply] using (U.inner_map_map (U.symm x) (B (U.symm y))).symm

/-- Fourier representation on the genuine normalized Haar L² circle. -/
noncomputable abbrev atCircleL2 (T : ℝ) [Fact (0<T)] := Lp ℂ 2 (@AddCircle.haarAddCircle T _)

noncomputable def atCircleFourier (T : ℝ) [Fact (0<T)] : atCircleL2 T ≃ₗᵢ[ℂ] atSeq ℤ :=
  by
    exact (fourierBasis (T:=T)).repr

noncomputable def atCirclePotential (T : ℝ) [Fact (0<T)]
    (v : Lp ℂ ⊤ (@AddCircle.haarAddCircle T _)) : atSeq ℤ →L[ℂ] atSeq ℤ :=
  atConjugateBounded (atCircleFourier T) (atL2Multiply _ v)

theorem at_circle_potential_symmetric (T : ℝ) [Fact (0<T)]
    (v : Lp ℂ ⊤ (@AddCircle.haarAddCircle T _))
    (hv : ∀ᵐ x ∂(@AddCircle.haarAddCircle T _), (starRingEnd ℂ) (v x)=v x) :
    ∀ f g : atSeq ℤ, inner ℂ (atCirclePotential T v f) g=inner ℂ f (atCirclePotential T v g) :=
  at_conjugate_bounded_symmetric _ _ (at_l2_multiply_symmetric _ v hv)

/-- Fourier-coordinate realization of a periodic Schrödinger operator
with an actual L∞ multiplication potential, arbitrary positive period. -/
noncomputable def atCircleSchrodinger (T : ℝ) [Fact (0<T)]
    (v : Lp ℂ ⊤ (@AddCircle.haarAddCircle T _)) : atSeq ℤ →ₗ.[ℂ] atSeq ℤ :=
  atAddBounded (atDiag (fun n : ℤ => (2*Real.pi*(n:ℝ)/T)^2)) (atCirclePotential T v)

theorem at_circle_schrodinger_selfadjoint (T : ℝ) [Fact (0<T)]
    (v : Lp ℂ ⊤ (@AddCircle.haarAddCircle T _))
    (hv : ∀ᵐ x ∂(@AddCircle.haarAddCircle T _), (starRingEnd ℂ) (v x)=v x) :
    IsSelfAdjoint (atCircleSchrodinger T v) :=
  at_add_bounded_selfadjoint _ _ (at_diag_selfadjoint _) (at_circle_potential_symmetric T v hv)

theorem at_circle_schrodinger_closed (T : ℝ) [Fact (0<T)]
    (v : Lp ℂ ⊤ (@AddCircle.haarAddCircle T _))
    (hv : ∀ᵐ x ∂(@AddCircle.haarAddCircle T _), (starRingEnd ℂ) (v x)=v x) :
    (atCircleSchrodinger T v).IsClosed := (at_circle_schrodinger_selfadjoint T v hv).isClosed

theorem at_circle_schrodinger_domain (T : ℝ) [Fact (0<T)]
    (v : Lp ℂ ⊤ (@AddCircle.haarAddCircle T _)) (f : atSeq ℤ) :
    f∈(atCircleSchrodinger T v).domain ↔
      Memℓp (fun n : ℤ => (((2*Real.pi*(n:ℝ)/T)^2 : ℝ):ℂ)*f n) 2 :=
  Iff.rfl

/-- The perturbation is not an unspecified abstract B: after Fourier
inversion it is precisely pointwise multiplication almost everywhere. -/
theorem at_circle_potential_configuration (T : ℝ) [Fact (0<T)]
    (v : Lp ℂ ⊤ (@AddCircle.haarAddCircle T _)) (f : atCircleL2 T) :
    (fun x => (atCircleFourier T).symm (atCirclePotential T v (atCircleFourier T f)) x) =ᵐ[
      @AddCircle.haarAddCircle T _] (fun x => v x*f x) := by
  have he : (atCircleFourier T).symm (atCirclePotential T v (atCircleFourier T f)) =
      atL2Multiply (@AddCircle.haarAddCircle T _) v f := by
    unfold atCirclePotential
    rw [at_conjugate_bounded_apply]
    simp
  rw [he]
  exact at_l2_multiply_ae _ v f

end ActualMultiplication

section UncutShell
open scoped SchwartzMap

/-- Polynomial decay represented with a positive denominator. -/
noncomputable def avDecay {E : Type*} [NormedAddCommGroup E] (n : ℕ) (x : E) : ℝ :=
  ((1+‖x‖)^n)⁻¹

theorem av_decay_eq_rpow {E : Type*} [NormedAddCommGroup E] (n : ℕ) (x : E) :
    avDecay n x=(1+‖x‖)^(-(n:ℝ)) := by
  rw [Real.rpow_neg (by positivity : 0≤1+‖x‖),Real.rpow_natCast]
  all_goals rfl

theorem av_decay_positive {E : Type*} [NormedAddCommGroup E] (n : ℕ) (x : E) :
    0<avDecay n x := by unfold avDecay; positivity

theorem av_decay_le_one {E : Type*} [NormedAddCommGroup E] (n : ℕ) (x : E) :
    avDecay n x≤1 := by
  unfold avDecay
  have h : 1≤(1+‖x‖)^n := one_le_pow₀ (by linarith [norm_nonneg x] : 1≤1+‖x‖)
  exact inv_le_one_of_one_le₀ h

theorem av_decay_continuous {E : Type*} [NormedAddCommGroup E] (n : ℕ) :
    Continuous (avDecay (E:=E) n) := by
  unfold avDecay
  exact ((continuous_const.add continuous_norm).pow n).inv₀ (fun x =>
    ne_of_gt (pow_pos (by linarith [norm_nonneg x] : 0 < 1+‖x‖) n))

theorem av_decay_norm_comparison {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (n : ℕ) (x : E) (y : F) (h : ‖x‖≤‖y‖) : avDecay n y≤avDecay n x := by
  unfold avDecay
  have h' : (1+‖x‖)^n≤(1+‖y‖)^n := pow_le_pow_left₀ (by positivity) (by linarith) _
  exact inv_le_inv₀ (by positivity) (by positivity) |>.2 h'

theorem av_energy_ge_norm (m : ℝ) (p : avSpatial) : ‖p‖≤avEnergy m p := by
  have h := av_energy_square m p
  have h₁ := av_energy_nonnegative m p
  by_contra! hlt
  have hp := mul_pos (sub_pos.mpr hlt) (add_pos_of_pos_of_nonneg (lt_of_le_of_lt h₁ hlt) h₁)
  nlinarith only [h,hp,sq_nonneg m]

theorem av_energy_ge_abs_mass (m : ℝ) (p : avSpatial) : |m|≤avEnergy m p := by
  have h := av_energy_square m p
  have h₁ := av_energy_nonnegative m p
  have h₂ : |m|^2=m^2 := sq_abs m
  by_contra! hlt
  have hp := mul_pos (sub_pos.mpr hlt) (add_pos_of_pos_of_nonneg (lt_of_le_of_lt h₁ hlt) h₁)
  nlinarith only [h,h₂,hp,sq_nonneg ‖p‖]

theorem av_shell_norm_ge_spatial (m : ℝ) (p : avSpatial) : ‖p‖≤‖avShellPoint m p‖ :=
  WithLp.norm_snd_le ℝ (avShellPoint m p)

theorem av_shell_weight_measurable (m : ℝ) : Measurable (avShellWeight m) := by
  unfold avShellWeight
  exact measurable_const.div (measurable_const.mul (av_energy_continuous m).measurable)

theorem av_massless_weight_eq (p : avSpatial) :
    avShellWeight 0 p=(4*Real.pi)⁻¹*‖p‖⁻¹ := by
  rw [avShellWeight,av_massless_energy,one_div,mul_inv_rev]
  all_goals ring

theorem av_massive_weight_bound (m : ℝ) (hm : m≠0) (p : avSpatial) :
    avShellWeight m p≤(4*Real.pi*|m|)⁻¹ := by
  have hp : 0<4*Real.pi*|m| := by positivity
  have hq : 4*Real.pi*|m|≤4*Real.pi*avEnergy m p :=
    mul_le_mul_of_nonneg_left (av_energy_ge_abs_mass m p) (by positivity)
  unfold avShellWeight
  rw [one_div]
  exact (inv_le_inv₀ (by linarith : 0<4*Real.pi*avEnergy m p) hp).2 hq

/-- The infrared singularity is locally integrable in three spatial
 dimensions, including the massless case with no infrared cutoff. -/
theorem av_massless_weight_ball (R : ℝ) :
    IntegrableOn (avShellWeight 0) (Metric.ball (0:avSpatial) R) volume := by
  have hd : 1≤Module.finrank ℝ avSpatial := by simp [avSpatial]
  have hdim : (1:ℝ)<(Module.finrank ℝ avSpatial:ℝ) := by norm_num [avSpatial]
  apply integrableOn_ball_of_norm_le_rpow (μ:=volume) (C:=(4*Real.pi)⁻¹) hd hdim
  · apply Filter.Eventually.of_forall
    intro p
    rw [Real.norm_eq_abs,abs_of_nonneg (av_shell_weight_nonnegative 0 p),av_massless_weight_eq,Real.rpow_neg_one]
  · exact (av_shell_weight_measurable 0).aestronglyMeasurable

/-- Haar measure supplies the ultraviolet decay exponent. -/
theorem av_volume_decay_integrable :
    ∃ n : ℕ, Integrable (avDecay (E:=avSpatial) n) volume := by
  let μ : Measure avSpatial := volume
  refine ⟨μ.integrablePower,?_⟩
  have h := μ.integrable_pow_neg_integrablePower
  have he : avDecay (E:=avSpatial) μ.integrablePower =
      (fun p : avSpatial => (1+‖p‖)^(-(μ.integrablePower:ℝ))) :=
    funext (av_decay_eq_rpow _)
  rw [he]
  exact h

noncomputable def avWeightedShell (n : ℕ) (m : ℝ) (p : avSpatial) : ℝ :=
  avDecay n (avShellPoint m p)*avShellWeight m p

theorem av_weighted_shell_measurable (n : ℕ) (m : ℝ) : Measurable (avWeightedShell n m) :=
  ((av_decay_continuous n).measurable.comp (av_shell_point_continuous m).measurable).mul
    (av_shell_weight_measurable m)

theorem av_weighted_shell_nonnegative (n : ℕ) (m : ℝ) (p : avSpatial) :
    0≤avWeightedShell n m p := mul_nonneg (av_decay_positive n _).le (av_shell_weight_nonnegative m p)

/-- For the massless case use local r^(-1) integrability at the origin and
ordinary Haar decay at infinity. The argument uses the full measure. -/
theorem av_massless_weighted_integrable (n : ℕ)
    (hn : Integrable (avDecay (E:=avSpatial) n) volume) :
    Integrable (avWeightedShell n 0) volume := by
  let s : Set avSpatial := Metric.ball 0 1
  have hs : MeasurableSet s := Metric.isOpen_ball.measurableSet
  have hi : IntegrableOn (avWeightedShell n 0) s volume := by
    apply (av_massless_weight_ball 1).mono'
    · exact (av_weighted_shell_measurable n 0).aestronglyMeasurable
    · apply Filter.Eventually.of_forall
      intro p
      rw [Real.norm_eq_abs,abs_of_nonneg (av_weighted_shell_nonnegative n 0 p)]
      unfold avWeightedShell
      calc
        avDecay n (avShellPoint 0 p)*avShellWeight 0 p≤1*avShellWeight 0 p :=
          mul_le_mul_of_nonneg_right (av_decay_le_one n _) (av_shell_weight_nonnegative 0 p)
        _=avShellWeight 0 p := one_mul _
  have ho : IntegrableOn (avWeightedShell n 0) sᶜ volume := by
    have hbound : IntegrableOn (fun p : avSpatial => (4*Real.pi)⁻¹*avDecay n p) sᶜ volume :=
      (hn.const_mul _).integrableOn
    apply hbound.mono'
    · exact (av_weighted_shell_measurable n 0).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem hs.compl] with p hp
      have hp' : 1≤‖p‖ := by
        change p∉Metric.ball (0:avSpatial) 1 at hp
        simpa only [Metric.mem_ball,dist_zero_right,not_lt] using hp
      have hInv : ‖p‖⁻¹≤1 := inv_le_one_of_one_le₀ hp'
      have hw : avShellWeight 0 p≤(4*Real.pi)⁻¹ := by
        rw [av_massless_weight_eq]
        calc
          _ ≤ (4*Real.pi)⁻¹*1 := mul_le_mul_of_nonneg_left hInv (by positivity)
          _ = _ := mul_one _
      rw [Real.norm_eq_abs,abs_of_nonneg (av_weighted_shell_nonnegative n 0 p)]
      unfold avWeightedShell
      calc
        avDecay n (avShellPoint 0 p)*avShellWeight 0 p≤avDecay n p*((4*Real.pi)⁻¹) :=
          mul_le_mul (av_decay_norm_comparison n p _ (av_shell_norm_ge_spatial 0 p)) hw
            (av_shell_weight_nonnegative 0 p) (av_decay_positive n p).le
        _=(4*Real.pi)⁻¹*avDecay n p := mul_comm _ _
  have h := hi.union ho
  rw [Set.union_compl_self,integrableOn_univ] at h
  exact h

theorem av_massive_weighted_integrable (n : ℕ) (m : ℝ) (hm : m≠0)
    (hn : Integrable (avDecay (E:=avSpatial) n) volume) : Integrable (avWeightedShell n m) volume := by
  apply (hn.const_mul ((4*Real.pi*|m|)⁻¹)).mono'
  · exact (av_weighted_shell_measurable n m).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro p
    rw [Real.norm_eq_abs,abs_of_nonneg (av_weighted_shell_nonnegative n m p)]
    unfold avWeightedShell
    calc
      avDecay n (avShellPoint m p)*avShellWeight m p≤avDecay n p*((4*Real.pi*|m|)⁻¹) :=
        mul_le_mul (av_decay_norm_comparison n p _ (av_shell_norm_ge_spatial m p))
          (av_massive_weight_bound m hm p) (av_shell_weight_nonnegative m p) (av_decay_positive n p).le
      _=(4*Real.pi*|m|)⁻¹*avDecay n p := mul_comm _ _

/-- The uncut physical mass-shell measure has temperate growth for every
real mass parameter. No finite-measure or growth premise remains. -/
theorem av_physical_shell_temperate (m : ℝ) : (avPhysicalShell m).HasTemperateGrowth := by
  obtain ⟨n,hn⟩ := av_volume_decay_integrable
  have hw : Integrable (avWeightedShell n m) volume := by
    by_cases hm : m=0
    · subst m
      exact av_massless_weighted_integrable n hn
    · exact av_massive_weighted_integrable n m hm hn
  constructor
  refine ⟨n,?_⟩
  have hdecay : Integrable (avDecay (E:=avSpaceTime) n) (avPhysicalShell m) := by
    unfold avPhysicalShell
    rw [integrable_map_measure (av_decay_continuous n).aestronglyMeasurable
      (av_shell_point_continuous m).measurable.aemeasurable]
    rw [integrable_withDensity_iff ((av_shell_weight_measurable m).ennreal_ofReal)
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
    convert hw using 1 <;> first | rfl | (funext p; simp [avWeightedShell, ENNReal.toReal_ofReal (av_shell_weight_nonnegative m p), mul_comm])
  have he : avDecay (E:=avSpaceTime) n =
      (fun q : avSpaceTime => (1+‖q‖)^(-(n:ℝ))) := funext (av_decay_eq_rpow n)
  rw [he] at hdecay
  exact hdecay

/-- The actual uncut spectral distribution and its Fourier transform.
Positive energy refers to the temporal component of the spectral measure,
with the cycles-per-length convention of AV9. -/
noncomputable def avPhysicalSpectrum (m : ℝ) : TemperedDistribution avSpaceTime ℂ := by
  letI := av_physical_shell_temperate m
  exact (avPhysicalShell m).toTemperedDistribution

noncomputable def avPhysicalVacuum (m : ℝ) : TemperedDistribution avSpaceTime ℂ :=
  FourierTransform.fourier (avPhysicalSpectrum m)

theorem av_physical_spectrum_eval (m : ℝ) (f : SchwartzMap avSpaceTime ℂ) :
    avPhysicalSpectrum m f=∫ q, f q ∂(avPhysicalShell m) := by
  letI := av_physical_shell_temperate m
  exact Measure.toTemperedDistribution_apply _ f

theorem av_physical_vacuum_eval (m : ℝ) (f : SchwartzMap avSpaceTime ℂ) :
    avPhysicalVacuum m f=∫ q, FourierTransform.fourier f q ∂(avPhysicalShell m) := by
  unfold avPhysicalVacuum
  rw [TemperedDistribution.fourier_apply,av_physical_spectrum_eval]

/-- The mass polynomial is a legitimate smooth temperate multiplier. -/
theorem av_mass_symbol_temperate (m : ℝ) : Function.HasTemperateGrowth (fun q : avSpaceTime => (avMassSymbol m q:ℂ)) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ avSpatial
  let f : avSpaceTime →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ avSpatial).comp e.toContinuousLinearMap
  let g : avSpaceTime →L[ℝ] avSpatial := (ContinuousLinearMap.snd ℝ ℝ avSpatial).comp e.toContinuousLinearMap
  have hf : Function.HasTemperateGrowth (fun q : avSpaceTime => (f q)^2) := f.hasTemperateGrowth.fun_pow 2
  have hg : Function.HasTemperateGrowth (fun q : avSpaceTime => ‖g q‖^2) :=
    (Function.hasTemperateGrowth_norm_sq avSpatial).comp g.hasTemperateGrowth
  have h := (hf.fun_sub hg).fun_sub (Function.HasTemperateGrowth.const (m^2))
  exact Function.Complex.hasTemperateGrowth_ofReal.comp h

/-- Distributional mass-shell equation, not merely almost-everywhere
support of the defining measure. -/
theorem av_physical_spectrum_mass_equation (m : ℝ) :
    TemperedDistribution.smulLeftCLM ℂ (fun q : avSpaceTime => (avMassSymbol m q:ℂ))
      (avPhysicalSpectrum m)=0 := by
  letI := av_physical_shell_temperate m
  apply av_measure_multiplier_zero (avPhysicalShell m) _ (av_mass_symbol_temperate m)
  filter_upwards [av_physical_shell_mass m] with q hq
  simp [hq]

/-- Fourier-conjugated Klein-Gordon operator. The equality to the usual
coordinate differential expression is kept separate from this definition. -/
noncomputable def avKleinGordonFourier (m : ℝ) (W : TemperedDistribution avSpaceTime ℂ) :
    TemperedDistribution avSpaceTime ℂ :=
  FourierTransform.fourier (TemperedDistribution.smulLeftCLM ℂ
    (fun q : avSpaceTime => (avMassSymbol m q:ℂ)) (FourierTransformInv.fourierInv W))

theorem av_physical_vacuum_KG_fourier (m : ℝ) : avKleinGordonFourier m (avPhysicalVacuum m)=0 := by
  unfold avKleinGordonFourier avPhysicalVacuum
  have hi : FourierTransformInv.fourierInv (FourierTransform.fourier (avPhysicalSpectrum m))=avPhysicalSpectrum m := by simp
  rw [hi, av_physical_spectrum_mass_equation]
  simp

/-- Positive uncut vacuum form on Fourier-transformed Schwartz tests.
This is not a wavefront-set theorem or an assertion of the CCR. -/
noncomputable def avPhysicalVacuumQuadratic (m : ℝ) (f : SchwartzMap avSpaceTime ℂ) : ℝ :=
  avSpectralQuadratic (avPhysicalShell m) (FourierTransform.fourier f)

theorem av_physical_vacuum_quadratic_nonnegative (m : ℝ) (f : SchwartzMap avSpaceTime ℂ) :
    0≤avPhysicalVacuumQuadratic m f := av_spectral_quadratic_nonnegative _ _

/-- Conformal pullback on test functions (including two independent
multipliers in the eventual bidistribution). The scale and its inverse
must act on the chosen test space, as expressed by the growth hypotheses. -/
noncomputable def avConformalVacuumQuadratic (m : ℝ) (g : avSpaceTime → ℂ)
    (f : SchwartzMap avSpaceTime ℂ) : ℝ :=
  avPhysicalVacuumQuadratic m (SchwartzMap.smulLeftCLM ℂ g f)

theorem av_conformal_vacuum_quadratic_nonnegative (m : ℝ) (g : avSpaceTime → ℂ)
    (f : SchwartzMap avSpaceTime ℂ) : 0≤avConformalVacuumQuadratic m g f :=
  av_physical_vacuum_quadratic_nonnegative _ _

/-- Coordinate differential realization of each directional derivative of
the uncut vacuum, by the genuine distributional Fourier identity. -/
theorem av_physical_vacuum_directional (m : ℝ) (v : avSpaceTime) :
    LineDeriv.lineDerivOp v (avPhysicalVacuum m)=
      FourierTransform.fourier (-(2*(Real.pi:ℂ)*Complex.I) •
        TemperedDistribution.smulLeftCLM ℂ (fun q : avSpaceTime => (inner ℝ q v:ℂ)) (avPhysicalSpectrum m)) :=
  TemperedDistribution.lineDerivOp_fourier_eq _ _

end UncutShell

section AbelResponse

/-- Exponential regularization of the separated spectral sine kernel. -/
noncomputable def awAbelPrimitive (e r w : ℝ) : ℝ :=
  -Real.exp (-e*w)*(e*Real.sin (r*w)+r*Real.cos (r*w))/(e^2+r^2)

theorem aw_abel_primitive_derivative (e r w : ℝ) (hr : r≠0) :
    HasDerivAt (awAbelPrimitive e r) (Real.exp (-e*w)*Real.sin (r*w)) w := by
  have he : HasDerivAt (fun t : ℝ => -e*t) (-e) w := by
    simpa using (hasDerivAt_id w).const_mul (-e)
  have hr' : HasDerivAt (fun t : ℝ => r*t) r w := by
    simpa using (hasDerivAt_id w).const_mul r
  have hd := ((he.exp.neg.mul ((hr'.sin.const_mul e).add (hr'.cos.const_mul r))).div_const (e^2+r^2))
  have hn : e^2+r^2≠0 := by positivity
  apply hd.congr_deriv
  simp only [Pi.add_apply, Pi.neg_apply]
  field_simp [hn]
  ring

/-- The regulated finite spectral integral is evaluated without an
assumption about a Fourier distribution or its boundary values. -/
theorem aw_abel_finite_integral (e r k R : ℝ) (hr : r≠0) :
    (∫ w in k..R, Real.exp (-e*w)*Real.sin (r*w)) =
      awAbelPrimitive e r R-awAbelPrimitive e r k := by
  have hc : Continuous (fun w : ℝ => Real.exp (-e*w)*Real.sin (r*w)) := by fun_prop
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun w _ => aw_abel_primitive_derivative e r w hr) hc.continuousOn.intervalIntegrable

/-- Boundary expression after removal of the upper cutoff, provided its
primitive tends to zero; the latter estimate is stated separately below. -/
theorem aw_abel_cutoff_limit (e r k : ℝ) (hr : r≠0)
    (h : Tendsto (awAbelPrimitive e r) atTop (𝓝 0)) :
    Tendsto (fun R : ℝ => ∫ w in k..R, Real.exp (-e*w)*Real.sin (r*w))
      atTop (𝓝 (-awAbelPrimitive e r k)) := by
  have ht := h.sub (tendsto_const_nhds (x:=awAbelPrimitive e r k))
  simp only [zero_sub] at ht
  apply ht.congr'
  exact Filter.Eventually.of_forall (fun R => (aw_abel_finite_integral e r k R hr).symm)

/-- A uniform envelope for the cutoff boundary term. -/
theorem aw_abel_primitive_bound (e r w : ℝ) (hr : r≠0) :
    |awAbelPrimitive e r w|≤Real.exp (-e*w)*(|e|+|r|)/(e^2+r^2) := by
  have hp : 0<e^2+r^2 := by positivity
  unfold awAbelPrimitive
  rw [abs_div,abs_mul,abs_neg,abs_of_nonneg (Real.exp_nonneg _),abs_of_pos hp]
  apply div_le_div_of_nonneg_right _ hp.le
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  calc
    |e*Real.sin (r*w)+r*Real.cos (r*w)|≤|e*Real.sin (r*w)|+|r*Real.cos (r*w)| := abs_add_le _ _
    _ = |e| * |Real.sin (r*w)| + |r| * |Real.cos (r*w)| := by rw [abs_mul,abs_mul]
    _ ≤ |e| * 1 + |r| * 1 := add_le_add (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩) (abs_nonneg _))
    _=|e|+|r| := by simp

theorem aw_abel_boundary_zero (r k : ℝ) (hr : r≠0) :
    -awAbelPrimitive 0 r k=Real.cos (r*k)/r := by
  unfold awAbelPrimitive
  simp only [neg_zero,zero_mul,Real.exp_zero,zero_add,zero_pow (by decide : (2:ℕ)≠0)]
  field_simp [hr]

/-- Removal of the exponential regulator in the separated boundary
expression. This is a pointwise Abel limit, not a distributional limit. -/
theorem aw_abel_boundary_limit (r k : ℝ) (hr : r≠0) :
    Tendsto (fun e : ℝ => -awAbelPrimitive e r k) (𝓝 0) (𝓝 (Real.cos (r*k)/r)) := by
  have hc : Continuous (fun e : ℝ => -awAbelPrimitive e r k) := by
    unfold awAbelPrimitive
    apply Continuous.neg
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro e
    positivity
  rw [← aw_abel_boundary_zero r k hr]
  exact hc.continuousAt

end AbelResponse

/-! AT–AX15. Genuine two-event distribution on the product space, its
spectral equations, invertible conformal multiplication, unconditional
Abel cutoff removal, and the rest-frame spin-two angular integral.
The wavefront-set, canonical commutator normalization, curved-space
point splitting, and full stress commutator are not asserted here. -/

section TwoEventDistribution
open scoped SchwartzMap

abbrev avPairSpace := WithLp 2 (avSpaceTime × avSpaceTime)

noncomputable def avPairFirst : avPairSpace →L[ℝ] avSpaceTime :=
  (ContinuousLinearMap.fst ℝ avSpaceTime avSpaceTime).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ avSpaceTime avSpaceTime).toContinuousLinearMap

noncomputable def avPairSecond : avPairSpace →L[ℝ] avSpaceTime :=
  (ContinuousLinearMap.snd ℝ avSpaceTime avSpaceTime).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ avSpaceTime avSpaceTime).toContinuousLinearMap

noncomputable def avPairEmbed (q : avSpaceTime) : avPairSpace := WithLp.toLp 2 (q,-q)

theorem av_pair_first (q : avSpaceTime) : avPairFirst (avPairEmbed q)=q := rfl

theorem av_pair_second (q : avSpaceTime) : avPairSecond (avPairEmbed q)=-q := rfl

theorem av_pair_embed_continuous : Continuous avPairEmbed := by
  change Continuous (fun q : avSpaceTime =>
    (WithLp.prodContinuousLinearEquiv 2 ℝ avSpaceTime avSpaceTime).symm (q,-q))
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ avSpaceTime avSpaceTime).symm.continuous.comp
    (continuous_id.prodMk continuous_id.neg)

theorem av_pair_embed_injective : Function.Injective avPairEmbed := by
  intro q p h
  exact congrArg avPairFirst h

theorem av_pair_norm_ge (q : avSpaceTime) : ‖q‖≤‖avPairEmbed q‖ := by
  exact WithLp.norm_fst_le avSpaceTime (avPairEmbed q)

/-- The spectral measure of the two-event distribution is the pushforward
of the full positive-frequency mass shell, not the product of two
independent one-event measures. -/
noncomputable def avPairShell (m : ℝ) : Measure avPairSpace :=
  Measure.map avPairEmbed (avPhysicalShell m)

theorem av_pair_shell_temperate (m : ℝ) : (avPairShell m).HasTemperateGrowth := by
  let μ := avPhysicalShell m
  letI : μ.HasTemperateGrowth := av_physical_shell_temperate m
  let n := μ.integrablePower
  have hd : Integrable (avDecay (E:=avSpaceTime) n) μ := by
    have he : avDecay (E:=avSpaceTime) n =
        (fun q : avSpaceTime => (1+‖q‖)^(-(n:ℝ))) := funext (av_decay_eq_rpow n)
    rw [he]
    exact μ.integrable_pow_neg_integrablePower
  have hi : Integrable (fun q => avDecay n (avPairEmbed q)) μ := by
    apply hd.mono'
    · exact ((av_decay_continuous n).comp av_pair_embed_continuous).aestronglyMeasurable
    · apply Filter.Eventually.of_forall
      intro q
      rw [Real.norm_eq_abs, abs_of_pos (av_decay_positive n _)]
      exact av_decay_norm_comparison n q (avPairEmbed q) (av_pair_norm_ge q)
  have hj : Integrable (avDecay (E:=avPairSpace) n) (avPairShell m) := by
    unfold avPairShell
    rw [integrable_map_measure (av_decay_continuous n).aestronglyMeasurable
      av_pair_embed_continuous.measurable.aemeasurable]
    exact hi
  constructor
  refine ⟨n, ?_⟩
  have he : avDecay (E:=avPairSpace) n =
      (fun q : avPairSpace => (1+‖q‖)^(-(n:ℝ))) := funext (av_decay_eq_rpow n)
  rw [he] at hj
  exact hj

noncomputable def avPairSpectrum (m : ℝ) : TemperedDistribution avPairSpace ℂ := by
  letI := av_pair_shell_temperate m
  exact (avPairShell m).toTemperedDistribution

/-- Actual eight-dimensional tempered distribution, the Fourier transform
of the diagonal/antidiagonal mass-shell pushforward. -/
noncomputable def avPairVacuum (m : ℝ) : TemperedDistribution avPairSpace ℂ :=
  FourierTransform.fourier (avPairSpectrum m)

theorem av_pair_spectrum_eval (m : ℝ) (f : SchwartzMap avPairSpace ℂ) :
    avPairSpectrum m f=∫ q, f q ∂(avPairShell m) := by
  letI := av_pair_shell_temperate m
  exact Measure.toTemperedDistribution_apply _ f

theorem av_pair_vacuum_eval (m : ℝ) (f : SchwartzMap avPairSpace ℂ) :
    avPairVacuum m f=∫ q, FourierTransform.fourier f q ∂(avPairShell m) := by
  unfold avPairVacuum
  rw [TemperedDistribution.fourier_apply,av_pair_spectrum_eval]

theorem av_pair_spectrum_pushforward_eval (m : ℝ) (f : SchwartzMap avPairSpace ℂ) :
    avPairSpectrum m f=∫ q, f (avPairEmbed q) ∂(avPhysicalShell m) := by
  rw [av_pair_spectrum_eval]
  unfold avPairShell
  exact integral_map av_pair_embed_continuous.measurable.aemeasurable f.continuous.aestronglyMeasurable

theorem av_pair_vacuum_pushforward_eval (m : ℝ) (f : SchwartzMap avPairSpace ℂ) :
    avPairVacuum m f=∫ q, FourierTransform.fourier f (avPairEmbed q) ∂(avPhysicalShell m) := by
  unfold avPairVacuum
  rw [TemperedDistribution.fourier_apply,av_pair_spectrum_pushforward_eval]

theorem av_mass_symbol_even (m : ℝ) (q : avSpaceTime) : avMassSymbol m (-q)=avMassSymbol m q := by
  change (-q.ofLp.1)^2-‖-q.ofLp.2‖^2-m^2=q.ofLp.1^2-‖q.ofLp.2‖^2-m^2
  rw [norm_neg,neg_sq]

theorem av_pair_first_mass (m : ℝ) :
    ∀ᵐ q ∂(avPairShell m), avMassSymbol m (avPairFirst q)=0 := by
  unfold avPairShell
  have hs : MeasurableSet {q : avPairSpace | avMassSymbol m (avPairFirst q)=0} :=
    (isClosed_eq ((av_mass_symbol_continuous m).comp avPairFirst.continuous) continuous_const).measurableSet
  apply (ae_map_iff av_pair_embed_continuous.measurable.aemeasurable hs).2
  filter_upwards [av_physical_shell_mass m] with q hq
  exact hq

theorem av_pair_second_mass (m : ℝ) :
    ∀ᵐ q ∂(avPairShell m), avMassSymbol m (avPairSecond q)=0 := by
  unfold avPairShell
  have hs : MeasurableSet {q : avPairSpace | avMassSymbol m (avPairSecond q)=0} :=
    (isClosed_eq ((av_mass_symbol_continuous m).comp avPairSecond.continuous) continuous_const).measurableSet
  apply (ae_map_iff av_pair_embed_continuous.measurable.aemeasurable hs).2
  filter_upwards [av_physical_shell_mass m] with q hq
  rw [av_pair_second,av_mass_symbol_even]
  exact hq

theorem av_pair_total_momentum (m : ℝ) :
    ∀ᵐ q ∂(avPairShell m), avPairFirst q+avPairSecond q=0 := by
  unfold avPairShell
  have hs : MeasurableSet {q : avPairSpace | avPairFirst q+avPairSecond q=0} :=
    (isClosed_eq (avPairFirst.continuous.add avPairSecond.continuous) continuous_const).measurableSet
  apply (ae_map_iff av_pair_embed_continuous.measurable.aemeasurable hs).2
  exact Filter.Eventually.of_forall (fun q => by rw [av_pair_first,av_pair_second,add_neg_cancel])

theorem av_pair_first_multiplier (m : ℝ) :
    TemperedDistribution.smulLeftCLM ℂ (fun q : avPairSpace => (avMassSymbol m (avPairFirst q):ℂ))
      (avPairSpectrum m)=0 := by
  letI := av_pair_shell_temperate m
  apply av_measure_multiplier_zero (avPairShell m) _
    ((av_mass_symbol_temperate m).comp avPairFirst.hasTemperateGrowth)
  filter_upwards [av_pair_first_mass m] with q hq
  simp [hq]

theorem av_pair_second_multiplier (m : ℝ) :
    TemperedDistribution.smulLeftCLM ℂ (fun q : avPairSpace => (avMassSymbol m (avPairSecond q):ℂ))
      (avPairSpectrum m)=0 := by
  letI := av_pair_shell_temperate m
  apply av_measure_multiplier_zero (avPairShell m) _
    ((av_mass_symbol_temperate m).comp avPairSecond.hasTemperateGrowth)
  filter_upwards [av_pair_second_mass m] with q hq
  simp [hq]

/-- Both Fourier-conjugate field equations hold on the same actual
bidistribution. No claim about wavefront sets is made by these equations. -/
noncomputable def avPairFieldOp (m : ℝ) (P : avPairSpace →L[ℝ] avSpaceTime)
    (W : TemperedDistribution avPairSpace ℂ) : TemperedDistribution avPairSpace ℂ :=
  FourierTransform.fourier (TemperedDistribution.smulLeftCLM ℂ
    (fun q : avPairSpace => (avMassSymbol m (P q):ℂ)) (FourierTransformInv.fourierInv W))

theorem av_pair_first_field_equation (m : ℝ) :
    avPairFieldOp m avPairFirst (avPairVacuum m)=0 := by
  unfold avPairFieldOp avPairVacuum
  rw [show FourierTransformInv.fourierInv (FourierTransform.fourier (avPairSpectrum m))=avPairSpectrum m by simp,
    av_pair_first_multiplier]
  simp

theorem av_pair_second_field_equation (m : ℝ) :
    avPairFieldOp m avPairSecond (avPairVacuum m)=0 := by
  unfold avPairFieldOp avPairVacuum
  rw [show FourierTransformInv.fourierInv (FourierTransform.fourier (avPairSpectrum m))=avPairSpectrum m by simp,
    av_pair_second_multiplier]
  simp

/-- Translation symmetry in momentum space, tested against any real
continuous linear functional of the sum of the two momenta. -/
theorem av_pair_translation_multiplier (m : ℝ) (L : avSpaceTime →L[ℝ] ℝ) :
    TemperedDistribution.smulLeftCLM ℂ (fun q : avPairSpace => (L (avPairFirst q+avPairSecond q):ℂ))
      (avPairSpectrum m)=0 := by
  letI := av_pair_shell_temperate m
  have h : Function.HasTemperateGrowth (fun q : avPairSpace => (L (avPairFirst q+avPairSecond q):ℂ)) :=
    Function.Complex.hasTemperateGrowth_ofReal.comp
      (L.hasTemperateGrowth.comp (avPairFirst.hasTemperateGrowth.fun_add avPairSecond.hasTemperateGrowth))
  apply av_measure_multiplier_zero (avPairShell m) _ h
  filter_upwards [av_pair_total_momentum m] with q hq
  simp [hq]

/-- Genuine conformal multiplication on both variables. The input weight
is assumed a smooth temperate multiplier on the globally chosen chart.
For a local slab one must first justify the choice of extension. -/
noncomputable def avPairWeight (g : avSpaceTime → ℂ) (q : avPairSpace) : ℂ :=
  g (avPairFirst q)*g (avPairSecond q)

theorem av_pair_weight_temperate (g : avSpaceTime → ℂ) (hg : Function.HasTemperateGrowth g) :
    Function.HasTemperateGrowth (avPairWeight g) :=
  (hg.comp avPairFirst.hasTemperateGrowth).fun_mul (hg.comp avPairSecond.hasTemperateGrowth)

theorem av_pair_weight_inverse (g h : avSpaceTime → ℂ) (hi : ∀ q, g q*h q=1)
    (q : avPairSpace) : avPairWeight g q*avPairWeight h q=1 := by
  unfold avPairWeight
  calc
    g (avPairFirst q)*g (avPairSecond q)*(h (avPairFirst q)*h (avPairSecond q)) =
      (g (avPairFirst q)*h (avPairFirst q))*(g (avPairSecond q)*h (avPairSecond q)) := by ring
    _ = 1 := by simp only [hi,one_mul]

noncomputable def avPairConformal (g : avSpaceTime → ℂ) (W : TemperedDistribution avPairSpace ℂ) :
    TemperedDistribution avPairSpace ℂ := TemperedDistribution.smulLeftCLM ℂ (avPairWeight g) W

theorem av_pair_conformal_eval (g : avSpaceTime → ℂ) (W : TemperedDistribution avPairSpace ℂ)
    (f : SchwartzMap avPairSpace ℂ) :
    avPairConformal g W f = W (SchwartzMap.smulLeftCLM ℂ (avPairWeight g) f) := by
  exact TemperedDistribution.smulLeftCLM_apply_apply _ _ _

theorem av_pair_conformal_reversible (g h : avSpaceTime → ℂ)
    (hg : Function.HasTemperateGrowth g) (hh : Function.HasTemperateGrowth h)
    (hi : ∀ q, g q*h q=1) (W : TemperedDistribution avPairSpace ℂ) :
    avPairConformal h (avPairConformal g W)=W :=
  av_distribution_multiplier_inverse _ _ (av_pair_weight_temperate g hg)
    (av_pair_weight_temperate h hh) (av_pair_weight_inverse g h hi) W

theorem av_pair_conformal_injective (g h : avSpaceTime → ℂ)
    (hg : Function.HasTemperateGrowth g) (hh : Function.HasTemperateGrowth h)
    (hi : ∀ q, g q*h q=1) : Function.Injective (avPairConformal g) := by
  intro W V he
  have h' := congrArg (avPairConformal h) he
  rw [av_pair_conformal_reversible g h hg hh hi, av_pair_conformal_reversible g h hg hh hi] at h'
  exact h'

theorem av_pair_conformal_vacuum_eval (m : ℝ) (g : avSpaceTime → ℂ)
    (f : SchwartzMap avPairSpace ℂ) :
    avPairConformal g (avPairVacuum m) f =
      ∫ q, FourierTransform.fourier (SchwartzMap.smulLeftCLM ℂ (avPairWeight g) f)
        (avPairEmbed q) ∂(avPhysicalShell m) := by
  rw [av_pair_conformal_eval,av_pair_vacuum_pushforward_eval]

end TwoEventDistribution

section AbelClosure

/-- Actual removal of the upper cutoff for every positive regulator. -/
theorem aw_abel_primitive_tends_zero (e r : ℝ) (he : 0<e) (hr : r≠0) :
    Tendsto (awAbelPrimitive e r) atTop (𝓝 0) := by
  have ht : Tendsto (fun w : ℝ => e*w) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos he).2 tendsto_id
  have hx : Tendsto (fun w : ℝ => Real.exp (-e*w)) atTop (𝓝 0) := by
    have hh := Real.tendsto_exp_neg_atTop_nhds_zero.comp ht
    simpa only [Function.comp_def,neg_mul] using hh
  have hb : Tendsto (fun w : ℝ => Real.exp (-e*w)*(|e|+|r|)/(e^2+r^2)) atTop (𝓝 0) := by
    simpa only [zero_mul,zero_div] using (hx.mul_const (|e|+|r|)).div_const (e^2+r^2)
  apply squeeze_zero_norm (fun w => ?_) hb
  rw [Real.norm_eq_abs]
  exact aw_abel_primitive_bound e r w hr

theorem aw_abel_full_cutoff_limit (e r k : ℝ) (he : 0<e) (hr : r≠0) :
    Tendsto (fun R : ℝ => ∫ w in k..R, Real.exp (-e*w)*Real.sin (r*w))
      atTop (𝓝 (-awAbelPrimitive e r k)) :=
  aw_abel_cutoff_limit e r k hr (aw_abel_primitive_tends_zero e r he hr)

/-- The separated retarded bare kernel is the regulator limit with the
normalization -2. This theorem does not yet identify a stress commutator. -/
theorem aw_abel_bare_limit (r k : ℝ) (hr : r≠0) :
    Tendsto (fun e : ℝ => 2*awAbelPrimitive e r k) (𝓝 0) (𝓝 (xBareKernel k r)) := by
  have h := (aw_abel_boundary_limit r k hr).const_mul (-2:ℝ)
  have he : (-2:ℝ)*(Real.cos (r*k)/r)=xBareKernel k r := by
    unfold xBareKernel
    rw [mul_comm r k]
    ring
  rw [he] at h
  apply h.congr'
  exact Filter.Eventually.of_forall (fun e => by ring)

end AbelClosure

section SpinTwoAngular

/-- Polar-angle integral for a massless two-particle spin-two projection.
The polynomial is the square of the transverse momentum fraction. -/
theorem aw_spin2_polar_primitive (u : ℝ) :
    HasDerivAt (fun x : ℝ => x-2*x^3/3+x^5/5) ((1-u^2)^2) u := by
  have h := ((hasDerivAt_id u).sub (((hasDerivAt_pow 3 u).const_mul 2).div_const 3)).add
    ((hasDerivAt_pow 5 u).div_const 5)
  apply h.congr_deriv
  norm_num
  all_goals ring

theorem aw_spin2_polar_integral : (∫ u in (-1:ℝ)..1, (1-u^2)^2)=(16:ℝ)/15 := by
  have hc : Continuous (fun u : ℝ => (1-u^2)^2) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => aw_spin2_polar_primitive u) hc.continuousOn.intervalIntegrable]
  norm_num

/-- Azimuthal integral for the real plus polarization. -/
theorem aw_spin2_azimuth_primitive (u : ℝ) :
    HasDerivAt (fun x : ℝ => x/2+Real.sin (4*x)/8) (Real.cos (2*u)^2) u := by
  have h := ((hasDerivAt_id u).div_const 2).add
    (((hasDerivAt_id u).const_mul 4).sin.div_const 8)
  apply h.congr_deriv
  have he := Real.cos_two_mul (2*u)
  rw [show 2*(2*u)=4*u by ring] at he
  norm_num
  all_goals linarith only [he]

theorem aw_spin2_azimuth_integral : (∫ u in (0:ℝ)..(2*Real.pi), Real.cos (2*u)^2)=Real.pi := by
  have hc : Continuous (fun u : ℝ => Real.cos (2*u)^2) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => aw_spin2_azimuth_primitive u) hc.continuousOn.intervalIntegrable]
  have h : 4*(2*Real.pi)=8*Real.pi := by ring
  rw [h]
  have hs : Real.sin (8*Real.pi)=0 := by
    simpa using Real.sin_nat_mul_pi 8
  rw [hs]
  simp

/-- The angular average of (n_x^2-n_y^2)^2 for the real plus mode.
The overall phase-space convention is separate from this angular proof. -/
theorem aw_spin2_angular_average :
    ((∫ u in (-1:ℝ)..1, (1-u^2)^2)*(∫ v in (0:ℝ)..(2*Real.pi), Real.cos (2*v)^2))/(4*Real.pi)=4/15 := by
  rw [aw_spin2_polar_integral,aw_spin2_azimuth_integral]
  field_simp [Real.pi_ne_zero]
  all_goals norm_num

/-- Connect the independently evaluated angular integral to the previous
scalar spectral normalization. The overall factor 1/(16*pi^2) remains
an explicit convention, not a derivation of the QFT phase-space measure. -/
theorem aw_spin2_angular_spectral_match (s : ℝ) :
    ((∫ u in (-1:ℝ)..1, (1-u^2)^2)*(∫ v in (0:ℝ)..(2*Real.pi), Real.cos (2*v)^2))/(4*Real.pi)
      *(s/4)^2/(16*Real.pi^2)=2*ySpin2Coefficient*s^2 := by
  rw [aw_spin2_angular_average,← aw_scalar_spectral_normalization]
  field_simp [Real.pi_ne_zero]
  all_goals ring

end SpinTwoAngular

/-! AT–AX17. Regularity on the actual semiclassical branch, coordinate
realization of the vacuum equations, and an actual signed stress spectral
 distribution. The Hadamard wavefront equality, Wick renormalization and
identification of the stress spectrum with the canonical QFT commutator
are distinct obligations; this block does not assume or assert them. -/

section RegularBranchSmoothness

/-- The differentiated constraint gives the second component of an
 autonomous rational vector field at every nonstationary regular point. -/
theorem ax_regular_velocity_derivative (g L C K : ℝ) (u z : ℝ → ℝ)
    (U : Set ℝ) (hU : IsOpen U) (t : ℝ) (ht : t∈U)
    (hz : z t≠0) (hgap : 2*g*(z t^2+K)-u t≠0)
    (hu : HasDerivAt u (2*u t*z t) t) (hd : DifferentiableAt ℝ z t)
    (hc : ∀ r∈U, conic g L C (u r) (z r^2+K)=0) :
    deriv z t=((z t^2+K-2*L*u t)*u t)/(2*g*(z t^2+K)-u t) := by
  have h := q_conic_derivative_on_open g L C K u z U hU t _ _ ht hu hd.hasDerivAt hc
  apply (eq_div_iff hgap).2
  have he : (2*z t)*(deriv z t*(2*g*(z t^2+K)-u t)-((z t^2+K-2*L*u t)*u t))=0 := by
    linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) hz))

/-- Simultaneous smoothness bootstrap, using the actual differentiated
constraint instead of assuming all derivatives of the potential exist. -/
theorem ax_regular_branch_all_orders (g L C K : ℝ) (u z : ℝ → ℝ)
    (U : Set ℝ) (hU : IsOpen U)
    (hreg : ∀ t∈U, z t≠0 ∧ 2*g*(z t^2+K)-u t≠0)
    (hu : ∀ t∈U, HasDerivAt u (2*u t*z t) t)
    (hz : ∀ t∈U, DifferentiableAt ℝ z t)
    (hc : ∀ t∈U, conic g L C (u t) (z t^2+K)=0) (n : ℕ) :
    ContDiffOn ℝ (n : WithTop ENat) u U ∧ ContDiffOn ℝ (n : WithTop ENat) z U := by
  have hdu : DifferentiableOn ℝ u U := fun t ht => (hu t ht).differentiableAt.differentiableWithinAt
  have hdz : DifferentiableOn ℝ z U := fun t ht => (hz t ht).differentiableWithinAt
  induction n with
  | zero => exact ⟨contDiffOn_zero.mpr hdu.continuousOn,contDiffOn_zero.mpr hdz.continuousOn⟩
  | succ n ih =>
    obtain ⟨h₁,h₂⟩ := ih
    have hF : ContDiffOn ℝ (n : WithTop ENat) (fun t => 2*u t*z t) U :=
      (contDiffOn_const.mul h₁).mul h₂
    have hV : ContDiffOn ℝ (n : WithTop ENat) (fun t => z t^2+K) U :=
      (h₂.pow 2).add contDiffOn_const
    have hG : ContDiffOn ℝ (n : WithTop ENat)
        (fun t => ((z t^2+K-2*L*u t)*u t)/(2*g*(z t^2+K)-u t)) U :=
      ((hV.sub (contDiffOn_const.mul h₁)).mul h₁).div
        ((contDiffOn_const.mul hV).sub h₁) (fun t ht => (hreg t ht).2)
    have hF' : ContDiffOn ℝ (n : WithTop ENat) (deriv u) U :=
      hF.congr (fun t ht => (hu t ht).deriv)
    have hG' : ContDiffOn ℝ (n : WithTop ENat) (deriv z) U :=
      hG.congr (fun t ht => ax_regular_velocity_derivative g L C K u z U hU t ht
        (hreg t ht).1 (hreg t ht).2 (hu t ht) (hz t ht) hc)
    constructor
    · rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen hU]
      exact ⟨hdu,by simp,hF'⟩
    · rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen hU]
      exact ⟨hdz,by simp,hG'⟩

/-- A regular solution remains uniformly weak on a smaller interval.
The strict bound is on the entire interval, not only the initial point. -/
theorem ax_uniform_weak_interval (g η ε : ℝ) (u z : ℝ → ℝ) (hε : 0<ε)
    (hu : ContinuousAt u 0) (hz : ContinuousAt z 0) (hu0 : u 0≠0)
    (h₀ : 0<g*z 0^2/u 0) (hη : g*z 0^2/u 0<η) :
    ∃ δ : ℝ, 0<δ ∧ δ≤ε ∧ ∀ t∈Set.Ioo (-δ) δ,
      0<g*z t^2/u t ∧ g*z t^2/u t<η := by
  have h : ContinuousAt (fun t => g*z t^2/u t) 0 :=
    (continuousAt_const.mul (hz.pow 2)).div hu hu0
  have he : ∀ᶠ t in 𝓝 (0:ℝ), 0<g*z t^2/u t ∧ g*z t^2/u t<η := by
    filter_upwards [continuousAt_const.eventually_lt h h₀,
      h.eventually_lt continuousAt_const hη] with t h₁ h₂
    exact ⟨h₁,h₂⟩
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨min ε r,lt_min hε hr,min_le_left _ _,?_⟩
  intro t ht
  apply hball
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
  exact ⟨by linarith [ht.1,min_le_right ε r],by linarith [ht.2,min_le_right ε r]⟩

/-- Actual smooth regular witnesses with positive radiation, a uniform
 weak-coupling interval, both Einstein equations and no stationary KdV
 extension of any positive order. -/
theorem ax_smooth_uniform_selfconsistent (κ η : ℝ) (hκ : 0<κ) (hη : 0<η) :
    ∃ (ρ : ℝ) (u z : ℝ → ℝ) (δ : ℝ), 0<ρ ∧ 0<δ ∧
      (∀ n : ℕ, ContDiffOn ℝ (n : WithTop ENat) u (Set.Ioo (-δ) δ) ∧
        ContDiffOn ℝ (n : WithTop ENat) z (Set.Ioo (-δ) δ)) ∧
      (∀ t∈Set.Ioo (-δ) δ, 0<u t ∧ 0<z t ∧
        0<asG κ*z t^2/u t ∧ asG κ*z t^2/u t<η ∧
        HasDerivAt u (2*u t*z t) t ∧
        3*(z t^2/u t)=κ*asDensity ρ (u t) (z t^2/u t) ∧
        -(2*(deriv z t/u t)+z t^2/u t)=κ*asPressure ρ (u t) (z t^2/u t) (deriv z t/u t)) ∧
      ∀ W : ℝ → ℂ, (∀ t∈Set.Ioo (-δ) δ, apPotential z 0 t=W t) →
        ∀ n : ℕ, 0<n → ∀ c : ℕ → ℂ, ¬ ∀ t : ℝ, ajValue W (ajStationary n c) t=0 := by
  let g := asG κ
  have hg : 0<g := (as_scalar_coupling κ hκ).1
  obtain ⟨C,u₀,hC,hu₀,hr,hj,hw,hη'⟩ := ap_weak_initial_data g η hg hη
  obtain ⟨u,z,ε,hε,hu,hz,hm,_,hd⟩ := ap_general_regular_witness g 0 C 0 u₀ hg hu₀ hr hj
  have hzero : (0:ℝ)∈Set.Ioo (-ε) ε := ⟨by linarith,hε⟩
  obtain ⟨δ,hδ,hδε,hweak⟩ := ax_uniform_weak_interval g η ε u z hε
    (hd 0 hzero).2.2.2.2.1.continuousAt (hd 0 hzero).2.2.2.2.2.continuousAt
    (ne_of_gt (hd 0 hzero).1) (by rwa [hu,hz]) (by rwa [hu,hz])
  have hsub : Set.Ioo (-δ) δ ⊆ Set.Ioo (-ε) ε := fun _ ht => ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hreg (t : ℝ) (ht : t∈Set.Ioo (-δ) δ) := hd t (hsub ht)
  obtain ⟨ρ,hρ,hC'⟩ := as_radiation_realization κ C hκ hC
  refine ⟨ρ,u,z,δ,hρ,hδ,?_,?_,?_⟩
  · intro n
    apply ax_regular_branch_all_orders g 0 C 0 u z _ isOpen_Ioo
    · intro t ht
      exact ⟨ne_of_gt (hreg t ht).2.1,ne_of_lt (sub_neg.mpr (hreg t ht).2.2.1)⟩
    · exact fun t ht => (hreg t ht).2.2.2.2.1
    · exact fun t ht => (hreg t ht).2.2.2.2.2
    · exact fun t ht => (hreg t ht).2.2.2.1
  · intro t ht
    obtain ⟨hp,hzp,_,hc,hud,hzd⟩ := hreg t ht
    have hF : g*(z t^2/u t)^2-z t^2/u t+C/u t^2=0 := by
      unfold conic at hc
      simp only [add_zero,zero_mul] at hc
      field_simp [ne_of_gt hp]
      all_goals nlinarith only [hc]
    have hT : ricci (z t^2/u t) (deriv z t/u t)-12*g*(z t^2/u t)*(deriv z t/u t)=0 := by
      simpa using ap_trace_from_actual_conic g 0 C 0 u z _ isOpen_Ioo t (deriv z t) ht
        (ne_of_gt hp) (ne_of_gt hzp) hud hzd.hasDerivAt (fun s hs => (hreg s hs).2.2.2.1)
    obtain ⟨hE,hP⟩ := as_both_einstein_components κ C ρ (u t) (z t^2/u t) (deriv z t/u t)
      (ne_of_gt hp) hC' hF hT
    exact ⟨hp,hzp,(hweak t ht).1,(hweak t ht).2,hud,hE,hP⟩
  · intro W hW n hn c
    apply at_no_stationary_extension (apPotential z 0) W _ isOpen_Ioo hW n c
    exact ap_real_stationary_exclusion g 0 C 0 hg hC (by norm_num) u z _ isOpen_Ioo
      (ak_strict_mono_infinite_range u hm _ _ (by linarith))
      (fun t ht => ⟨(hreg t ht).1,(hreg t ht).2.1⟩)
      (fun t ht => (hreg t ht).2.2.2.1) (fun t ht => (hreg t ht).2.2.2.2.1)
      (fun t ht => (hreg t ht).2.2.2.2.2) n hn c

end RegularBranchSmoothness

section CoordinateVacuum
open scoped SchwartzMap

/-- A derivative in actual coordinates acts on a Fourier distribution by
its linear momentum multiplier, including the complete 2*pi factor. -/
noncomputable def avDirectionSymbol {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) (q : E) : ℂ := (inner ℝ q v : ℂ)

theorem av_direction_symbol_temperate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) : Function.HasTemperateGrowth (avDirectionSymbol v) := by
  have he : avDirectionSymbol v = (fun q : E => ((innerSL ℝ v) q : ℂ)) := by
    funext q
    simp only [avDirectionSymbol, innerSL_apply_apply]
    rw [real_inner_comm q v]
  rw [he]
  exact Function.Complex.hasTemperateGrowth_ofReal.comp (innerSL ℝ v).hasTemperateGrowth

noncomputable def avFourierDerivativeFactor : ℂ := -(2*(Real.pi:ℂ)*Complex.I)

theorem av_fourier_derivative_factor_sq : avFourierDerivativeFactor^2=-(4*(Real.pi:ℂ)^2) := by
  unfold avFourierDerivativeFactor
  linear_combination (4*(Real.pi:ℂ)^2)*Complex.I_sq

theorem av_fourier_derivative_factor_ne : avFourierDerivativeFactor≠0 := by
  unfold avFourierDerivativeFactor
  have h : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) h) Complex.I_ne_zero)

theorem av_fourier_directional_twice {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (S : TemperedDistribution E ℂ) (v w : E) :
    LineDeriv.lineDerivOp w (LineDeriv.lineDerivOp v (FourierTransform.fourier S))=
      FourierTransform.fourier (avFourierDerivativeFactor^2 •
        TemperedDistribution.smulLeftCLM ℂ (avDirectionSymbol v*avDirectionSymbol w) S) := by
  rw [TemperedDistribution.lineDerivOp_fourier_eq,TemperedDistribution.lineDerivOp_fourier_eq]
  change FourierTransform.fourier (avFourierDerivativeFactor •
    TemperedDistribution.smulLeftCLM ℂ (avDirectionSymbol w)
      (avFourierDerivativeFactor • TemperedDistribution.smulLeftCLM ℂ (avDirectionSymbol v) S)) = _
  rw [map_smul,smul_smul,← pow_two,TemperedDistribution.smulLeftCLM_smulLeftCLM_apply
    (av_direction_symbol_temperate v) (av_direction_symbol_temperate w)]

/-- Actual derivative of the bidistribution along simultaneous translation
vanishes. This is stronger than an algebraic equality on the mass shell. -/
theorem av_pair_translation_directional (m : ℝ) (v : avSpaceTime) :
    LineDeriv.lineDerivOp (WithLp.toLp 2 (v,v)) (avPairVacuum m)=0 := by
  unfold avPairVacuum
  rw [TemperedDistribution.lineDerivOp_fourier_eq]
  have he : (fun q : avPairSpace => (inner ℝ q (WithLp.toLp 2 (v,v)):ℂ)) =
      (fun q : avPairSpace => ((innerSL ℝ v) (avPairFirst q+avPairSecond q):ℂ)) := by
    funext q
    apply congrArg (fun x : ℝ => (x : ℂ))
    rw [innerSL_apply_apply, inner_add_right]
    change inner ℝ q (WithLp.toLp 2 (v,v)) =
      inner ℝ v (avPairFirst q) + inner ℝ v (avPairSecond q)
    rw [WithLp.prod_inner_apply]
    change inner ℝ (avPairFirst q) v + inner ℝ (avPairSecond q) v = _
    rw [real_inner_comm (avPairFirst q) v, real_inner_comm (avPairSecond q) v]
  rw [he,av_pair_translation_multiplier]
  simp

/-- Spectral cone estimate for any future mass-shell vector. -/
theorem av_future_mass_cone (m : ℝ) (q : avSpaceTime) (hm : avMassSymbol m q=0)
    (hf : 0≤q.ofLp.1) : ‖q.ofLp.2‖≤q.ofLp.1 := by
  unfold avMassSymbol at hm
  by_contra! hn
  have hp := mul_pos (sub_pos.mpr hn) (add_pos_of_pos_of_nonneg (lt_of_le_of_lt hf hn) hf)
  nlinarith only [hm,hp,sq_nonneg m]

theorem av_physical_shell_cone (m : ℝ) : ∀ᵐ q ∂(avPhysicalShell m), ‖q.ofLp.2‖≤q.ofLp.1 := by
  filter_upwards [av_physical_shell_mass m,av_physical_shell_future m] with q h₁ h₂
  exact av_future_mass_cone m q h₁ h₂

/-- Quantitative separation from the negative-energy cone; this is a
 geometric input for localized Fourier estimates, not a wavefront theorem. -/
theorem av_past_cone_separation (q p : avSpaceTime) (d : ℝ)
    (hq : q.ofLp.1≤ -d*‖q‖) (_hp : 0≤p.ofLp.1) :
    d*‖q‖+p.ofLp.1≤‖q-p‖ := by
  have h := WithLp.norm_fst_le ℝ (q-p)
  change ‖q.ofLp.1-p.ofLp.1‖≤‖q-p‖ at h
  rw [Real.norm_eq_abs] at h
  have h' := neg_le_abs (q.ofLp.1-p.ofLp.1)
  linarith

/-- The actual Fourier distribution has the spectral annihilator in both
 variables, and every diagonal translation derivative vanishes. -/
theorem av_pair_joint_coordinate_constraints (m : ℝ) :
    avPairFieldOp m avPairFirst (avPairVacuum m)=0 ∧
    avPairFieldOp m avPairSecond (avPairVacuum m)=0 ∧
    ∀ v : avSpaceTime, LineDeriv.lineDerivOp (WithLp.toLp 2 (v,v)) (avPairVacuum m)=0 :=
  ⟨av_pair_first_field_equation m,av_pair_second_field_equation m,av_pair_translation_directional m⟩

end CoordinateVacuum

section ActualStressSpectrum
open scoped SchwartzMap

/-- Restricting a positive tempered measure preserves temperateness. -/
theorem aw_restrict_temperate {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (μ : Measure E) [μ.HasTemperateGrowth] (s : Set E) : (μ.restrict s).HasTemperateGrowth := by
  constructor
  exact ⟨μ.integrablePower,μ.integrable_pow_neg_integrablePower.mono_measure Measure.restrict_le_self⟩

noncomputable def awPositiveFrequency (k : ℝ) : Measure ℝ := volume.restrict (Set.Ioi |k|)
noncomputable def awNegativeFrequency (k : ℝ) : Measure ℝ := volume.restrict (Set.Iio (-|k|))

theorem aw_positive_frequency_temperate (k : ℝ) : (awPositiveFrequency k).HasTemperateGrowth :=
  aw_restrict_temperate volume _

theorem aw_negative_frequency_temperate (k : ℝ) : (awNegativeFrequency k).HasTemperateGrowth :=
  aw_restrict_temperate volume _

noncomputable def awPositiveDistribution (k : ℝ) : TemperedDistribution ℝ ℂ := by
  letI := aw_positive_frequency_temperate k
  exact (awPositiveFrequency k).toTemperedDistribution

noncomputable def awNegativeDistribution (k : ℝ) : TemperedDistribution ℝ ℂ := by
  letI := aw_negative_frequency_temperate k
  exact (awNegativeFrequency k).toTemperedDistribution

/-- Signed frequency distribution of the bare continuum, before causal
 splitting. No multiplication by a discontinuous time step is used. -/
noncomputable def awOddSpectrum (k : ℝ) : TemperedDistribution ℝ ℂ :=
  awPositiveDistribution k-awNegativeDistribution k

noncomputable def awStressMultiplier (k w : ℝ) : ℂ := (2*ySpin2Coefficient*(w^2-k^2)^2:ℝ)

theorem aw_stress_multiplier_temperate (k : ℝ) : Function.HasTemperateGrowth (awStressMultiplier k) := by
  have h : Function.HasTemperateGrowth (fun w : ℝ => 2*ySpin2Coefficient*(w^2-k^2)^2) :=
    (Function.HasTemperateGrowth.const (2*ySpin2Coefficient)).fun_mul
      (((Function.HasTemperateGrowth.id.fun_pow 2).fun_sub (Function.HasTemperateGrowth.const (k^2))).fun_pow 2)
  exact Function.Complex.hasTemperateGrowth_ofReal.comp h

/-- The polynomial spin-two spectral density acts on the actual signed
 continuum measure. It is a candidate for the flat-space commutator,
 not an asserted derivation from the Wick stress tensor. -/
noncomputable def awStressSpectrum (k : ℝ) : TemperedDistribution ℝ ℂ :=
  TemperedDistribution.smulLeftCLM ℂ (awStressMultiplier k) (awOddSpectrum k)

noncomputable def awStressTimeDistribution (k : ℝ) : TemperedDistribution ℝ ℂ :=
  FourierTransform.fourier (awStressSpectrum k)

theorem aw_positive_distribution_eval (k : ℝ) (f : SchwartzMap ℝ ℂ) :
    awPositiveDistribution k f=∫ w, f w ∂(awPositiveFrequency k) := by
  letI := aw_positive_frequency_temperate k
  exact Measure.toTemperedDistribution_apply _ f

theorem aw_negative_distribution_eval (k : ℝ) (f : SchwartzMap ℝ ℂ) :
    awNegativeDistribution k f=∫ w, f w ∂(awNegativeFrequency k) := by
  letI := aw_negative_frequency_temperate k
  exact Measure.toTemperedDistribution_apply _ f

theorem aw_odd_spectrum_eval (k : ℝ) (f : SchwartzMap ℝ ℂ) :
    awOddSpectrum k f=(∫ w, f w ∂(awPositiveFrequency k))-(∫ w, f w ∂(awNegativeFrequency k)) := by
  change awPositiveDistribution k f-awNegativeDistribution k f=_
  rw [aw_positive_distribution_eval,aw_negative_distribution_eval]

theorem aw_stress_spectrum_eval (k : ℝ) (f : SchwartzMap ℝ ℂ) :
    awStressSpectrum k f=
      (∫ w, awStressMultiplier k w*f w ∂(awPositiveFrequency k))-
      (∫ w, awStressMultiplier k w*f w ∂(awNegativeFrequency k)) := by
  unfold awStressSpectrum
  rw [TemperedDistribution.smulLeftCLM_apply_apply,aw_odd_spectrum_eval]
  simp [aw_stress_multiplier_temperate k,smul_eq_mul]

theorem aw_stress_time_distribution_eval (k : ℝ) (f : SchwartzMap ℝ ℂ) :
    awStressTimeDistribution k f=
      (∫ w, awStressMultiplier k w*FourierTransform.fourier f w ∂(awPositiveFrequency k))-
      (∫ w, awStressMultiplier k w*FourierTransform.fourier f w ∂(awNegativeFrequency k)) := by
  unfold awStressTimeDistribution
  rw [TemperedDistribution.fourier_apply,aw_stress_spectrum_eval]

theorem aw_stress_multiplier_nonnegative (k w : ℝ) : 0≤(awStressMultiplier k w).re := by
  change 0≤2*ySpin2Coefficient*(w^2-k^2)^2
  exact mul_nonneg (mul_nonneg (by norm_num) y_spin2_positive.le) (sq_nonneg _)

theorem aw_stress_multiplier_even (k w : ℝ) : awStressMultiplier k (-w)=awStressMultiplier k w := by
  unfold awStressMultiplier
  rw [neg_sq]

theorem aw_stress_multiplier_threshold (k : ℝ) : awStressMultiplier k k=0 := by
  simp [awStressMultiplier]

theorem aw_stress_multiplier_strict (k w : ℝ) (h : |k| < |w|) : 0<(awStressMultiplier k w).re := by
  change 0<2*ySpin2Coefficient*(w^2-k^2)^2
  have hh : w^2-k^2≠0 := by
    intro he
    have ha : |w|^2=|k|^2 := by rw [sq_abs,sq_abs]; linarith
    nlinarith only [ha,mul_pos (sub_pos.mpr h) (add_pos_of_pos_of_nonneg (lt_of_le_of_lt (abs_nonneg k) h) (abs_nonneg k))]
  exact mul_pos (mul_pos (by norm_num) y_spin2_positive) (sq_pos_of_ne_zero hh)

/-- Test functions supported in the open spacelike frequency region are
 annihilated by the signed spectral distribution, including after the
 spin-two polynomial multiplication. -/
theorem aw_stress_spectrum_spacelike_zero (k : ℝ) (f : SchwartzMap ℝ ℂ)
    (hf : ∀ w, |k|≤|w| → f w=0) : awStressSpectrum k f=0 := by
  rw [aw_stress_spectrum_eval]
  have hp : ∀ᵐ w ∂(awPositiveFrequency k), w∈Set.Ioi |k| := by
    unfold awPositiveFrequency
    exact ae_restrict_mem measurableSet_Ioi
  have hn : ∀ᵐ w ∂(awNegativeFrequency k), w∈Set.Iio (-|k|) := by
    unfold awNegativeFrequency
    exact ae_restrict_mem measurableSet_Iio
  have h₁ : (∫ w, awStressMultiplier k w*f w ∂(awPositiveFrequency k))=0 := by
    rw [← integral_zero ℝ]
    apply integral_congr_ae
    filter_upwards [hp] with w hw
    have he : |k|≤|w| := le_trans hw.le (le_abs_self w)
    simp [hf w he]
  have h₂ : (∫ w, awStressMultiplier k w*f w ∂(awNegativeFrequency k))=0 := by
    rw [← integral_zero ℝ]
    apply integral_congr_ae
    filter_upwards [hn] with w hw
    have hw' : w < -|k| := hw
    have he : |k|≤|w| := le_trans (by linarith [hw']) (neg_le_abs w)
    simp [hf w he]
  rw [h₁,h₂,sub_zero]

/-- Match the actual spectral polynomial on the timelike region to the
 independently integrated spin-two angular coefficient. -/
theorem aw_stress_angular_match (k w : ℝ) :
    (awStressMultiplier k w).re=
      ((∫ u in (-1:ℝ)..1, (1-u^2)^2)*(∫ v in (0:ℝ)..(2*Real.pi), Real.cos (2*v)^2))/(4*Real.pi)
      *((w^2-k^2)/4)^2/(16*Real.pi^2) := by
  change 2*ySpin2Coefficient*(w^2-k^2)^2=_
  exact (aw_spin2_angular_spectral_match (w^2-k^2)).symm

/-- Contact polynomials have an actual Fourier distribution, concentrated
 at coincident time in the standard Fourier-delta characterization. The
 support theorem is separate; here the algebraic normalization is exact. -/
noncomputable def awContactDistribution (p : Polynomial ℝ) : TemperedDistribution ℝ ℂ :=
  TemperedDistribution.smulLeftCLM ℂ (fun w : ℝ => (p.eval w:ℝ))
    (FourierTransform.fourier (TemperedDistribution.delta (0:ℝ)))

end ActualStressSpectrum

section LocalPhysicalClosure
open scoped SchwartzMap

/-- Integrable polynomial decay for the full physical measure. -/
theorem av_shell_integrable_decay (m : ℝ) : ∃ n : ℕ,
    Integrable (avDecay (E:=avSpaceTime) n) (avPhysicalShell m) := by
  let μ := avPhysicalShell m
  letI : μ.HasTemperateGrowth := av_physical_shell_temperate m
  refine ⟨μ.integrablePower, ?_⟩
  have he : avDecay (E:=avSpaceTime) μ.integrablePower =
      (fun q : avSpaceTime => (1+‖q‖)^(-(μ.integrablePower:ℝ))) :=
    funext (av_decay_eq_rpow _)
  rw [he]
  exact μ.integrable_pow_neg_integrablePower

/-- A uniform separation in the past direction also controls the size
of the positive-energy shell momentum. -/
theorem av_past_cone_shell_norm (q p : avSpaceTime) (d : ℝ)
    (_hd : 0≤d) (hq : q.ofLp.1≤ -d*‖q‖)
    (hp : 0≤p.ofLp.1) (hc : ‖p.ofLp.2‖≤p.ofLp.1) :
    d*‖q‖ + ‖p.ofLp.2‖ ≤ ‖q-p‖ := by
  exact le_trans (add_le_add_right hc (d*‖q‖)) (av_past_cone_separation q p d hq hp)

/-- Split a high-order decay estimate into independent external and
integration-variable decay factors. -/
theorem av_decay_split_bound (N M : ℕ) (x y r : ℝ)
    (hx : 0≤x) (hy : 0≤y) (h : x+y≤r) :
    ((1+r)^(N+M))⁻¹ ≤ ((1+x)^N)⁻¹ * ((1+y)^M)⁻¹ := by
  have hr : 0≤r := by linarith
  have h₁ : (1+x)^N ≤ (1+r)^N := pow_le_pow_left₀ (by linarith) (by linarith) _
  have h₂ : (1+y)^M ≤ (1+r)^M := pow_le_pow_left₀ (by linarith) (by linarith) _
  have hh := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  rw [← pow_add] at hh
  rw [← mul_inv]
  exact (inv_le_inv₀ (by positivity) (by positivity)).2 hh

/-- Quantitative bound for translated Schwartz profiles on the mass shell.
The profile bound is explicit; no wavefront-set identity is assumed. -/
theorem av_past_profile_bound (q p : avSpaceTime) (d A : ℝ) (N M : ℕ)
    (hd : 0≤d) (hA : 0≤A) (hq : q.ofLp.1≤ -d*‖q‖)
    (hp : 0≤p.ofLp.1) (hc : ‖p.ofLp.2‖≤p.ofLp.1)
    (f : SchwartzMap avSpaceTime ℂ)
    (hf : ∀ x, ‖f x‖≤A*avDecay (N+M) x) :
    ‖f (q-p)‖ ≤ A*((1+d*‖q‖)^N)⁻¹ * avDecay M p.ofLp.2 := by
  have h := av_decay_split_bound N M (d*‖q‖) ‖p.ofLp.2‖ ‖q-p‖
    (mul_nonneg hd (norm_nonneg _)) (norm_nonneg _)
    (av_past_cone_shell_norm q p d hd hq hp hc)
  calc
    ‖f (q-p)‖ ≤ A*avDecay (N+M) (q-p) := hf _
    _ ≤ A*(((1+d*‖q‖)^N)⁻¹ * avDecay M p.ofLp.2) := mul_le_mul_of_nonneg_left h hA
    _ = _ := by ring

/-- The pointwise estimate is valid almost everywhere for the uncut shell. -/
theorem av_past_profile_ae (m : ℝ) (q : avSpaceTime) (d A : ℝ) (N M : ℕ)
    (hd : 0≤d) (hA : 0≤A) (hq : q.ofLp.1≤ -d*‖q‖)
    (f : SchwartzMap avSpaceTime ℂ)
    (hf : ∀ x, ‖f x‖≤A*avDecay (N+M) x) :
    ∀ᵐ p ∂(avPhysicalShell m),
      ‖f (q-p)‖≤A*((1+d*‖q‖)^N)⁻¹*avDecay M p.ofLp.2 := by
  filter_upwards [av_physical_shell_future m,av_physical_shell_cone m] with p hp hc
  exact av_past_profile_bound q p d A N M hd hA hq hp hc f hf

/-- Local multiplication is independent of the multiplier extension on
all tests vanishing outside the region of agreement. -/
theorem av_pair_conformal_local_agreement (g h : avSpaceTime → ℂ)
    (hg : Function.HasTemperateGrowth g) (hh : Function.HasTemperateGrowth h)
    (U : Set avSpaceTime) (he : ∀ x∈U, g x=h x)
    (W : TemperedDistribution avPairSpace ℂ) (f : SchwartzMap avPairSpace ℂ)
    (hf : ∀ q, f q≠0 → avPairFirst q∈U ∧ avPairSecond q∈U) :
    avPairConformal g W f=avPairConformal h W f := by
  rw [av_pair_conformal_eval,av_pair_conformal_eval]
  congr 1
  ext q
  rw [SchwartzMap.smulLeftCLM_apply_apply (av_pair_weight_temperate g hg),
      SchwartzMap.smulLeftCLM_apply_apply (av_pair_weight_temperate h hh)]
  by_cases hz : f q=0
  · simp [hz]
  · obtain ⟨h₁,h₂⟩ := hf q hz
    simp only [avPairWeight,he _ h₁,he _ h₂]

/-- The actual positive square-root scale has the required second jet. -/
theorem av_actual_scale_second (u z : ℝ → ℝ) (U : Set ℝ) (hU : IsOpen U)
    (t : ℝ) (ht : t∈U) (hu : ∀ r∈U, 0<u r)
    (hd : ∀ r∈U, HasDerivAt u (2*u r*z r) r)
    (hz : DifferentiableAt ℝ z t) :
    deriv (deriv (fun r => Real.sqrt (u r))) t =
      Real.sqrt (u t)*(z t^2+deriv z t) := by
  have he : deriv (fun r => Real.sqrt (u r)) =ᶠ[𝓝 t]
      (fun r => Real.sqrt (u r)*z r) := by
    filter_upwards [hU.mem_nhds ht] with r hr
    exact (av_actual_scale u z r (hu r hr) (hd r hr)).2.deriv
  have h := ((av_actual_scale u z t (hu t ht) (hd t ht)).2.mul hz.hasDerivAt).congr_of_eventuallyEq he
  rw [h.deriv]
  ring

/-- Direct identification of the geometric potential with a''/a. -/
theorem av_actual_tensor_potential (u z : ℝ → ℝ) (U : Set ℝ) (hU : IsOpen U)
    (t : ℝ) (ht : t∈U) (hu : ∀ r∈U, 0<u r)
    (hd : ∀ r∈U, HasDerivAt u (2*u r*z r) r)
    (hz : DifferentiableAt ℝ z t) :
    deriv (deriv (fun r => Real.sqrt (u r))) t / Real.sqrt (u t) =
      z t^2+deriv z t := by
  rw [av_actual_scale_second u z U hU t ht hu hd hz]
  field_simp [ne_of_gt (Real.sqrt_pos.2 (hu t ht))]

/-- Local smoothness of the actual tensor potential, at every finite order. -/
theorem at_actual_potential_smooth (z : ℝ → ℝ) (U : Set ℝ) (hU : IsOpen U)
    (n : ℕ) (hz : ContDiffOn ℝ ((n+1:ℕ) : WithTop ENat) z U) :
    ContDiffOn ℝ (n : WithTop ENat) (fun t => deriv z t+z t^2) U := by
  have h := hz
  rw [Nat.cast_add,Nat.cast_one,contDiffOn_succ_iff_deriv_of_isOpen hU] at h
  exact h.2.2.add ((hz.of_le (by exact_mod_cast Nat.le_succ n)).pow 2)

/-- An exact phase-space radial primitive for the massless two-body
radial integral after cancelling the two energy denominators. -/
theorem aw_massless_radial_primitive (r : ℝ) : HasDerivAt (fun x : ℝ => x/2) (1/2) r := by
  simpa using (hasDerivAt_id r).div_const (2:ℝ)

theorem aw_massless_radial_interval (a b : ℝ) :
    (∫ _r in a..b, (1/2:ℝ))=(b-a)/2 := by
  simp [div_eq_mul_inv, smul_eq_mul]

end LocalPhysicalClosure

section IntegratedPhysicalClosure
open scoped SchwartzMap

/-- Full norm separation in a closed strictly past-directed cone. -/
theorem av_full_past_separation (q p : avSpaceTime) (d : ℝ)
    (hd : 0 < d) (hd1 : d ≤ 1) (hq : q.ofLp.1 ≤ -d*‖q‖)
    (hp : 0 ≤ p.ofLp.1) :
    (d/4)*‖q‖+(d/4)*‖p‖ ≤ ‖q-p‖ := by
  have h := av_past_cone_separation q p d hq hp
  have hq' : d*‖q‖ ≤ ‖q-p‖ := by linarith
  have ht : ‖p‖ ≤ ‖q-p‖+‖q‖ := by
    calc
      ‖p‖ = ‖(p-q)+q‖ := by rw [sub_add_cancel]
      _ ≤ ‖p-q‖+‖q‖ := norm_add_le _ _
      _ = _ := by rw [norm_sub_rev]
  have hmul := mul_le_mul_of_nonneg_left ht hd.le
  have hr := mul_le_mul_of_nonneg_right hd1 (norm_nonneg (q-p))
  nlinarith only [hq',hmul,hr,norm_nonneg (q-p)]

/-- Rescale polynomial decay without changing the decay order. -/
theorem av_scaled_decay (c x : ℝ) (n : ℕ) (hc : 0<c) (hc1 : c≤1) (hx : 0≤x) :
    ((1+c*x)^n)⁻¹ ≤ (c^n)⁻¹*((1+x)^n)⁻¹ := by
  have h : c*(1+x) ≤ 1+c*x := by linarith
  have hp := pow_le_pow_left₀ (mul_nonneg hc.le (by linarith : 0≤1+x)) h n
  rw [mul_pow] at hp
  rw [← mul_inv]
  exact (inv_le_inv₀ (by positivity) (by positivity)).2 hp

/-- Pointwise bound with integrable decay in the entire four-momentum. -/
theorem av_full_past_profile (q p : avSpaceTime) (d A : ℝ) (N M : ℕ)
    (hd : 0<d) (hd1 : d≤1) (hA : 0≤A)
    (hq : q.ofLp.1≤ -d*‖q‖) (hp : 0≤p.ofLp.1)
    (f : SchwartzMap avSpaceTime ℂ) (hf : ∀ x, ‖f x‖≤A*avDecay (N+M) x) :
    ‖f (q-p)‖ ≤ (A*((1+(d/4)*‖q‖)^N)⁻¹*((d/4)^M)⁻¹)*avDecay M p := by
  have hc : 0<d/4 := by linarith
  have hc1 : d/4≤1 := by linarith
  have hs := av_decay_split_bound N M ((d/4)*‖q‖) ((d/4)*‖p‖) ‖q-p‖
    (mul_nonneg hc.le (norm_nonneg _)) (mul_nonneg hc.le (norm_nonneg _))
    (av_full_past_separation q p d hd hd1 hq hp)
  have ht := av_scaled_decay (d/4) ‖p‖ M hc hc1 (norm_nonneg p)
  calc
    ‖f (q-p)‖ ≤ A*avDecay (N+M) (q-p) := hf _
    _ ≤ A*(((1+(d/4)*‖q‖)^N)⁻¹*((1+(d/4)*‖p‖)^M)⁻¹) :=
      mul_le_mul_of_nonneg_left hs hA
    _ ≤ A*(((1+(d/4)*‖q‖)^N)⁻¹*(((d/4)^M)⁻¹*avDecay M p)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (by positivity)) hA
    _ = _ := by ring

/-- Integrability of the localized spectral convolution, without cutoffs. -/
theorem av_past_convolution_integrable (m : ℝ) (q : avSpaceTime) (d A : ℝ) (N M : ℕ)
    (hd : 0<d) (hd1 : d≤1) (hA : 0≤A) (hq : q.ofLp.1≤ -d*‖q‖)
    (f : SchwartzMap avSpaceTime ℂ) (hf : ∀ x, ‖f x‖≤A*avDecay (N+M) x)
    (hM : Integrable (avDecay (E:=avSpaceTime) M) (avPhysicalShell m)) :
    Integrable (fun p => f (q-p)) (avPhysicalShell m) := by
  let B := A*((1+(d/4)*‖q‖)^N)⁻¹*((d/4)^M)⁻¹
  apply (hM.const_mul B).mono'
  · exact (f.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · filter_upwards [av_physical_shell_future m] with p hp
    exact av_full_past_profile q p d A N M hd hd1 hA hq hp f hf

/-- Integrated rapid decay estimate. The Schwartz seminorm bound is explicit. -/
theorem av_past_convolution_bound (m : ℝ) (q : avSpaceTime) (d A : ℝ) (N M : ℕ)
    (hd : 0<d) (hd1 : d≤1) (hA : 0≤A) (hq : q.ofLp.1≤ -d*‖q‖)
    (f : SchwartzMap avSpaceTime ℂ) (hf : ∀ x, ‖f x‖≤A*avDecay (N+M) x)
    (hM : Integrable (avDecay (E:=avSpaceTime) M) (avPhysicalShell m)) :
    ‖∫ p, f (q-p) ∂(avPhysicalShell m)‖ ≤
      (A*((1+(d/4)*‖q‖)^N)⁻¹*((d/4)^M)⁻¹)*(∫ p, avDecay M p ∂(avPhysicalShell m)) := by
  let B := A*((1+(d/4)*‖q‖)^N)⁻¹*((d/4)^M)⁻¹
  have hi := av_past_convolution_integrable m q d A N M hd hd1 hA hq f hf hM
  calc
    _ ≤ ∫ p, ‖f (q-p)‖ ∂(avPhysicalShell m) := norm_integral_le_integral_norm _
    _ ≤ ∫ p, B*avDecay M p ∂(avPhysicalShell m) := by
      apply integral_mono_ae hi.norm (hM.const_mul B)
      filter_upwards [av_physical_shell_future m] with p hp
      exact av_full_past_profile q p d A N M hd hd1 hA hq hp f hf
    _ = _ := integral_const_mul B _

/-- Actual derivative of the background curvature variable X. -/
theorem au_actual_X_derivative (u z : ℝ → ℝ) (t : ℝ) (hu : u t≠0)
    (hd : HasDerivAt u (2*u t*z t) t) (hz : DifferentiableAt ℝ z t) :
    HasDerivAt (fun r => z r^2/u r)
      (2*z t*(deriv z t/u t-z t^2/u t)) t := by
  apply ((hz.hasDerivAt.pow 2).div hd hu).congr_deriv
  field_simp [hu]
  simp only [Pi.pow_apply]
  ring

/-- Conservation of the geometric vacuum contribution on actual solutions. -/
theorem au_actual_vacuum_conservation (u z : ℝ → ℝ) (t : ℝ) (hu : u t≠0)
    (hd : HasDerivAt u (2*u t*z t) t) (hz : DifferentiableAt ℝ z t) :
    deriv (fun r => avVacDensity (z r^2/u r)) t +
      3*z t*(avVacDensity (z t^2/u t)+avVacPressure (z t^2/u t) (deriv z t/u t))=0 := by
  have h := au_actual_X_derivative u z t hu hd hz
  have h' := ((h.pow 2).const_mul (asB/4))
  have he : HasDerivAt (fun r => avVacDensity (z r^2/u r))
      (asB*(z t^2/u t)*(2*z t*(deriv z t/u t-z t^2/u t))/2) t := by
    apply (h'.congr_deriv (by ring)).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun r => by
      unfold avVacDensity
      simp only [Pi.pow_apply]
      ring)
  rw [he.deriv]
  exact av_vacuum_conservation _ _ _ _ rfl

/-- Exact conformal mode equation on the actual dynamical scale factor. -/
theorem av_dynamic_conformal_mode (u z φ p : ℝ → ℝ) (U : Set ℝ) (hU : IsOpen U)
    (t : ℝ) (ht : t∈U) (q k : ℝ)
    (hu : ∀ r∈U, 0<u r) (hd : ∀ r∈U, HasDerivAt u (2*u r*z r) r)
    (hz : DifferentiableAt ℝ z t) (hf : ∀ r∈U, HasDerivAt φ (p r) r)
    (hp : HasDerivAt p q t) :
    deriv (deriv (fun r => Real.sqrt (u r)*φ r)) t+k^2*(Real.sqrt (u t)*φ t)=
      Real.sqrt (u t)*(q+2*z t*p t+(k^2+z t^2+deriv z t)*φ t) := by
  have ha (r : ℝ) (hr : r∈U) := (av_actual_scale u z r (hu r hr) (hd r hr)).2
  have hv := ((ha t ht).mul hz.hasDerivAt)
  have hv' : HasDerivAt (fun r => Real.sqrt (u r)*z r)
      (Real.sqrt (u t)*(z t^2+deriv z t)) t := by
    apply hv.congr_deriv
    ring
  rw [av_actual_mode_rescaling (fun r => Real.sqrt (u r)) (fun r => Real.sqrt (u r)*z r)
    φ p U hU t ht _ q k ha hf hv' hp (ne_of_gt (Real.sqrt_pos.2 (hu t ht)))]
  field_simp [ne_of_gt (Real.sqrt_pos.2 (hu t ht))]
  ring

/-- Mode equivalence in both directions; no division by a vanishing scale. -/
theorem av_dynamic_conformal_mode_iff (u z φ p : ℝ → ℝ) (U : Set ℝ) (hU : IsOpen U)
    (t : ℝ) (ht : t∈U) (q k : ℝ)
    (hu : ∀ r∈U, 0<u r) (hd : ∀ r∈U, HasDerivAt u (2*u r*z r) r)
    (hz : DifferentiableAt ℝ z t) (hf : ∀ r∈U, HasDerivAt φ (p r) r)
    (hp : HasDerivAt p q t) :
    (deriv (deriv (fun r => Real.sqrt (u r)*φ r)) t+k^2*(Real.sqrt (u t)*φ t)=0) ↔
      q+2*z t*p t+(k^2+z t^2+deriv z t)*φ t=0 := by
  rw [av_dynamic_conformal_mode u z φ p U hU t ht q k hu hd hz hf hp]
  exact ⟨fun h => (mul_eq_zero.mp h).resolve_left (ne_of_gt (Real.sqrt_pos.2 (hu t ht))),
    fun h => by rw [h,mul_zero]⟩

/-- Sum of two future causal momenta is future causal. -/
theorem aw_two_particle_future (p q : avSpaceTime)
    (hp : ‖p.ofLp.2‖≤p.ofLp.1) (hq : ‖q.ofLp.2‖≤q.ofLp.1) :
    ‖p.ofLp.2+q.ofLp.2‖≤p.ofLp.1+q.ofLp.1 :=
  le_trans (norm_add_le _ _) (add_le_add hp hq)

/-- Two future causal momenta cannot have a spacelike total momentum. -/
theorem aw_two_particle_timelike_or_null (p q : avSpaceTime)
    (hp : ‖p.ofLp.2‖≤p.ofLp.1) (hq : ‖q.ofLp.2‖≤q.ofLp.1) :
    0≤(p.ofLp.1+q.ofLp.1)^2-‖p.ofLp.2+q.ofLp.2‖^2 := by
  have h := aw_two_particle_future p q hp hq
  have hn := norm_nonneg (p.ofLp.2+q.ofLp.2)
  have hh := mul_nonneg (sub_nonneg.mpr h) (add_nonneg (le_trans hn h) hn)
  nlinarith only [hh]

/-- Rest-frame two-body massless invariant and the physical threshold. -/
theorem aw_two_massless_rest_invariant (p : avSpatial) :
    (avEnergy 0 p+avEnergy 0 (-p))^2-‖p+(-p)‖^2=4*‖p‖^2 := by
  rw [av_massless_energy,av_massless_energy,norm_neg,add_neg_cancel,norm_zero]
  ring

theorem aw_two_massless_rest_radius (p : avSpatial) (w : ℝ)
    (h : avEnergy 0 p+avEnergy 0 (-p)=w) : ‖p‖=w/2 := by
  rw [av_massless_energy,av_massless_energy,norm_neg] at h
  linarith

/-- Cancellation of the energy denominators in the radial measure. -/
theorem aw_two_massless_radial_weight (r : ℝ) (hr : 0<r) :
    r^2/(2*r*r)=1/2 := by
  field_simp [ne_of_gt hr]

/-- Exact radial window normalization, including shrinking windows. -/
theorem aw_two_massless_radial_window (w e : ℝ) (he : 0<e) :
    (∫ _r in (w-e)/2..(w+e)/2, (1/2:ℝ))/ (2*e)=1/4 := by
  rw [aw_massless_radial_interval]
  field_simp [ne_of_gt he]
  ring

/-- The absorptive symbol agrees with the actual spectral multiplier above threshold. -/
theorem aw_stress_absorption_above_threshold (k w : ℝ) (h : |k| < |w|) :
    wAbsorptive ySpin2Coefficient (w^2-k^2)= -Real.pi*(awStressMultiplier k w).re/2 := by
  have hs : 0<w^2-k^2 := by
    have hh := mul_pos (sub_pos.mpr h) (add_pos_of_pos_of_nonneg (lt_of_le_of_lt (abs_nonneg k) h) (abs_nonneg k))
    rw [show (|w|-|k|)*(|w|+|k|)=w^2-k^2 by nlinarith only [sq_abs w,sq_abs k]] at hh
    exact hh
  rw [wAbsorptive,if_pos hs]
  change -ySpin2Coefficient*Real.pi*(w^2-k^2)^2 = _
  change _ = -Real.pi*(2*ySpin2Coefficient*(w^2-k^2)^2)/2
  ring

theorem aw_stress_absorption_below_threshold (k w : ℝ) (h : |w|≤|k|) :
    wAbsorptive ySpin2Coefficient (w^2-k^2)=0 := by
  have hh := mul_nonneg (sub_nonneg.mpr h) (add_nonneg (abs_nonneg k) (abs_nonneg w))
  have hs : ¬ 0<w^2-k^2 := by nlinarith only [hh,sq_abs w,sq_abs k]
  rw [wAbsorptive,if_neg hs]

/-- The two thresholds both have zero spectral weight. -/
theorem aw_stress_negative_threshold (k : ℝ) : awStressMultiplier k (-k)=0 := by
  rw [aw_stress_multiplier_even,aw_stress_multiplier_threshold]

/-- Any smooth extension that agrees on the interval is excluded from the
stationary hierarchy; the actual tensor potential has the same exclusion. -/
theorem ax_actual_scale_stationary_exclusion (κ η : ℝ) (hκ : 0<κ) (hη : 0<η) :
    ∃ (u z : ℝ → ℝ) (δ : ℝ), 0<δ ∧
      (∀ t∈Set.Ioo (-δ) δ, 0<u t ∧ 0<asG κ*z t^2/u t ∧ asG κ*z t^2/u t<η) ∧
      ∀ W : ℝ → ℂ,
        (∀ t∈Set.Ioo (-δ) δ, ((deriv (deriv (fun r => Real.sqrt (u r))) t / Real.sqrt (u t):ℝ):ℂ)=W t) →
        ∀ n : ℕ, 0<n → ∀ c : ℕ → ℂ, ¬ ∀ t : ℝ, ajValue W (ajStationary n c) t=0 := by
  obtain ⟨_ρ,u,z,δ,_hρ,hδ,hsm,hsol,hno⟩ := ax_smooth_uniform_selfconsistent κ η hκ hη
  refine ⟨u,z,δ,hδ,fun t ht => ⟨(hsol t ht).1,(hsol t ht).2.2.1,(hsol t ht).2.2.2.1⟩,?_⟩
  intro W hW
  apply hno W
  intro t ht
  have hz : DifferentiableAt ℝ z t := ((hsm 1).2.differentiableOn (by norm_num) t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)
  have he := av_actual_tensor_potential u z _ isOpen_Ioo t ht
    (fun r hr => (hsol r hr).1) (fun r hr => (hsol r hr).2.2.2.2.1) hz
  rw [← hW t ht,he]
  unfold apPotential
  push_cast
  ring

end IntegratedPhysicalClosure


/-! AT–AX24: publication closure. Actual localized Fourier tests, all-order
spectral decay, causal distributional extension, and the local differential
operator and renormalized-source bridges. The remaining microlocal equality
and the identification with the Wick stress commutator are separate questions. -/
section PublicationMicrolocal
open scoped SchwartzMap

/-- The rapid-decay premise in the preceding estimates is automatic for
an arbitrary Schwartz test, with a bound independent of its argument. -/
theorem av_schwartz_decay_uniform {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : SchwartzMap E ℂ) (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x, ‖f x‖ ≤ A * avDecay n x := by
  let A := (2:ℝ)^n * (Finset.Iic (n,0)).sup (fun m : ℕ × ℕ => SchwartzMap.seminorm ℂ m.1 m.2) f
  refine ⟨A,by positivity,?_⟩
  intro x
  have h : (1+‖x‖)^n * ‖f x‖ ≤ A := by
    simpa [A] using SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ)
      (m := (n,0)) (k := n) (n := 0) le_rfl le_rfl f x
  unfold avDecay
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity : 0<(1+‖x‖)^n)]
  simpa [mul_comm] using h

/-- A translated profile is integrable for every translation, not merely
for momenta in the past cone. The proof uses the full uncut measure. -/
theorem av_translation_decay_bound {E : Type*} [NormedAddCommGroup E] (q p : E) (n : ℕ) :
    avDecay n (p-q) ≤ (1+‖q‖)^n * avDecay n p := by
  have h : ‖p‖ ≤ ‖p-q‖+‖q‖ := by
    calc
      ‖p‖ = ‖(p-q)+q‖ := by rw [sub_add_cancel]
      _ ≤ ‖p-q‖+‖q‖ := norm_add_le _ _
  have hh : 1+‖p‖ ≤ (1+‖q‖)*(1+‖p-q‖) := by
    nlinarith only [h,mul_nonneg (norm_nonneg q) (norm_nonneg (p-q))]
  have hp := pow_le_pow_left₀ (by positivity : 0≤1+‖p‖) hh n
  rw [mul_pow] at hp
  unfold avDecay
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  simpa [one_mul] using hp

theorem av_shell_translation_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.HasTemperateGrowth]
    (f : SchwartzMap E ℂ) (q : E) : Integrable (fun p => f (p-q)) μ := by
  let n := μ.integrablePower
  have hM : Integrable (avDecay (E:=E) n) μ := by
    have he : avDecay (E:=E) n = (fun p : E => (1+‖p‖)^(-(n:ℝ))) := funext (av_decay_eq_rpow n)
    rw [he]
    exact μ.integrable_pow_neg_integrablePower
  obtain ⟨A,hA,hf⟩ := av_schwartz_decay_uniform f n
  apply (hM.const_mul (A*(1+‖q‖)^n)).mono'
  · exact (f.continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro p
    calc
      ‖f (p-q)‖ ≤ A*avDecay n (p-q) := hf _
      _ ≤ A*((1+‖q‖)^n*avDecay n p) := mul_le_mul_of_nonneg_left (av_translation_decay_bound q p n) hA
      _ = _ := by ring

/-- A uniform distance from the spectral support yields rapid decay in
all orders. This estimate works in any normed real space. -/
theorem av_separated_profile_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q p : E) (c A : ℝ) (N M : ℕ) (hc : 0<c) (hc1 : c≤1) (hA : 0≤A)
    (hsep : c*(‖q‖+‖p‖)≤‖p-q‖)
    (f : SchwartzMap E ℂ) (hf : ∀ x, ‖f x‖≤A*avDecay (N+M) x) :
    ‖f (p-q)‖ ≤ (A*(c^N)⁻¹*(c^M)⁻¹)*avDecay N q*avDecay M p := by
  have hs := av_decay_split_bound N M (c*‖q‖) (c*‖p‖) ‖p-q‖
    (mul_nonneg hc.le (norm_nonneg _)) (mul_nonneg hc.le (norm_nonneg _)) (by linarith)
  have hq := av_scaled_decay c ‖q‖ N hc hc1 (norm_nonneg q)
  have hp := av_scaled_decay c ‖p‖ M hc hc1 (norm_nonneg p)
  calc
    ‖f (p-q)‖ ≤ A*avDecay (N+M) (p-q) := hf _
    _ ≤ A*(((1+c*‖q‖)^N)⁻¹*((1+c*‖p‖)^M)⁻¹) := mul_le_mul_of_nonneg_left hs hA
    _ ≤ A*(((c^N)⁻¹*avDecay N q)*((c^M)⁻¹*avDecay M p)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul hq hp (by positivity)
        (mul_nonneg (by positivity) (av_decay_positive N q).le)) hA
    _ = _ := by ring

/-- Quantifier-complete rapid decrease: the constant is uniform on an
arbitrary set of directions satisfying a fixed separation estimate. -/
theorem av_separated_convolution_rapid {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.HasTemperateGrowth]
    (f : SchwartzMap E ℂ) (S : Set E) (c : ℝ) (hc : 0<c) (hc1 : c≤1)
    (hsep : ∀ q∈S, ∀ᵐ p ∂μ, c*(‖q‖+‖p‖)≤‖p-q‖) (N : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ q∈S, ‖∫ p, f (p-q) ∂μ‖≤C*avDecay N q := by
  let M := μ.integrablePower
  have hM : Integrable (avDecay (E:=E) M) μ := by
    have he : avDecay (E:=E) M = (fun p : E => (1+‖p‖)^(-(M:ℝ))) := funext (av_decay_eq_rpow M)
    rw [he]
    exact μ.integrable_pow_neg_integrablePower
  obtain ⟨A,hA,hf⟩ := av_schwartz_decay_uniform f (N+M)
  let B := A*(c^N)⁻¹*(c^M)⁻¹
  have hB : 0≤B := by unfold B; positivity
  let I := ∫ p, avDecay M p ∂μ
  have hI : 0≤I := integral_nonneg (fun p => (av_decay_positive M p).le)
  refine ⟨B*I,mul_nonneg hB hI,?_⟩
  intro q hq
  have hi := av_shell_translation_integrable μ f q
  calc
    _ ≤ ∫ p, ‖f (p-q)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ p, (B*avDecay N q)*avDecay M p ∂μ := by
      apply integral_mono_ae hi.norm (hM.const_mul _)
      filter_upwards [hsep q hq] with p hp
      exact av_separated_profile_bound q p c A N M hc hc1 hA hp f hf
    _ = _ := by rw [integral_const_mul]; change (B*avDecay N q)*I=B*I*avDecay N q; ring

/-- Spatial projection is nonexpansive in the Euclidean product norm. -/
theorem av_spatial_gap_separation (q p : avSpaceTime) (d : ℝ)
    (hq : d*‖q‖≤‖q.ofLp.2‖-q.ofLp.1) (hp : ‖p.ofLp.2‖≤p.ofLp.1) :
    (d/2)*‖q‖≤‖p-q‖ := by
  have h₁ := WithLp.norm_fst_le ℝ (p-q)
  have h₂ := WithLp.norm_snd_le ℝ (p-q)
  change ‖p.ofLp.1-q.ofLp.1‖≤‖p-q‖ at h₁
  change ‖p.ofLp.2-q.ofLp.2‖≤‖p-q‖ at h₂
  rw [Real.norm_eq_abs] at h₁
  have ht := le_abs_self (p.ofLp.1-q.ofLp.1)
  have hs : ‖q.ofLp.2‖≤‖p.ofLp.2-q.ofLp.2‖+‖p.ofLp.2‖ := by
    calc
      ‖q.ofLp.2‖ = ‖(q.ofLp.2-p.ofLp.2)+p.ofLp.2‖ := by rw [sub_add_cancel]
      _ ≤ _ := by rw [norm_sub_rev p.ofLp.2 q.ofLp.2]; exact norm_add_le _ _
  linarith only [hq,hp,h₁,h₂,ht,hs]

/-- Full separation for every closed cone outside the future causal cone. -/
theorem av_outside_future_full_separation (q p : avSpaceTime) (d : ℝ)
    (hd : 0<d) (hd1 : d≤1) (hq : d*‖q‖≤‖q.ofLp.2‖-q.ofLp.1)
    (hp : ‖p.ofLp.2‖≤p.ofLp.1) :
    (d/8)*(‖q‖+‖p‖)≤‖p-q‖ := by
  have h := av_spatial_gap_separation q p d hq hp
  have ht : ‖p‖≤‖p-q‖+‖q‖ := by
    calc
      ‖p‖ = ‖(p-q)+q‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  have hmul := mul_le_mul_of_nonneg_left ht hd.le
  have hr := mul_le_mul_of_nonneg_right hd1 (norm_nonneg (p-q))
  nlinarith only [h,hmul,hr,norm_nonneg (p-q)]

/-- Rapid decay outside the entire future causal cone, not just the
negative-energy time cone. -/
theorem av_outside_future_rapid (m : ℝ) (f : SchwartzMap avSpaceTime ℂ)
    (d : ℝ) (hd : 0<d) (hd1 : d≤1) (N : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ q : avSpaceTime, d*‖q‖≤‖q.ofLp.2‖-q.ofLp.1 →
      ‖∫ p, f (p-q) ∂(avPhysicalShell m)‖≤C*avDecay N q := by
  letI := av_physical_shell_temperate m
  apply av_separated_convolution_rapid (avPhysicalShell m) f
    {q | d*‖q‖≤‖q.ofLp.2‖-q.ofLp.1} (d/8) (by linarith) (by linarith)
  intro q hq
  filter_upwards [av_physical_shell_cone m] with p hp
  exact av_outside_future_full_separation q p d hd hd1 hq hp

/-- Actual unitary phase used for Fourier localization. -/
noncomputable def avLocalPhase {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q x : E) : ℂ := Complex.exp ((↑(2*Real.pi*inner ℝ x q):ℂ)*Complex.I)

theorem av25_cos_growth : Function.HasTemperateGrowth Real.cos := by
  refine ⟨Real.contDiff_cos, fun n => ⟨0, 1, fun x => ?_⟩⟩
  simpa [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using Real.abs_iteratedDeriv_cos_le_one n x

theorem av25_sin_growth : Function.HasTemperateGrowth Real.sin := by
  refine ⟨Real.contDiff_sin, fun n => ⟨0, 1, fun x => ?_⟩⟩
  simpa [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using Real.abs_iteratedDeriv_sin_le_one n x

theorem av_local_phase_temperate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q : E) : Function.HasTemperateGrowth (avLocalPhase q) := by
  have h : Function.HasTemperateGrowth (fun x : E => 2*Real.pi*inner ℝ x q) := by
    have he : (fun x : E => inner ℝ x q) = (fun x => (innerSL ℝ q) x) := by
      funext x
      rw [innerSL_apply_apply,real_inner_comm x q]
    have hinner : Function.HasTemperateGrowth (fun x : E => inner ℝ x q) := by
      rw [he]
      exact (innerSL ℝ q).hasTemperateGrowth
    exact (Function.HasTemperateGrowth.const (2*Real.pi)).fun_mul hinner
  have hc := Function.Complex.hasTemperateGrowth_ofReal.comp (av25_cos_growth.comp h)
  have hs := Function.Complex.hasTemperateGrowth_ofReal.comp (av25_sin_growth.comp h)
  have he : avLocalPhase q = (fun x => (Real.cos (2*Real.pi*inner ℝ x q):ℂ)+
      (Real.sin (2*Real.pi*inner ℝ x q):ℂ)*Complex.I) := by
    funext x
    unfold avLocalPhase
    exact Complex.exp_ofReal_mul_I _
  rw [he]
  exact hc.fun_add (hs.fun_mul (Function.HasTemperateGrowth.const Complex.I))

noncomputable def avLocalizedTest {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q : E) (f : SchwartzMap E ℂ) : SchwartzMap E ℂ :=
  SchwartzMap.smulLeftCLM ℂ (avLocalPhase q) f

theorem av_localized_test_eval {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q x : E) (f : SchwartzMap E ℂ) : avLocalizedTest q f x=avLocalPhase q x*f x := by
  unfold avLocalizedTest
  simp [SchwartzMap.smulLeftCLM_apply_apply (av_local_phase_temperate q),smul_eq_mul]

/-- The translated Fourier profile is not a postulated convolution:
it is exactly the Fourier transform of a modulated Schwartz test. -/
theorem av_localized_fourier_shift {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (q p : E) (f : SchwartzMap E ℂ) :
    FourierTransform.fourier (avLocalizedTest q f) p = FourierTransform.fourier f (p-q) := by
  change (FourierTransform.fourier (avLocalizedTest q f : E → ℂ)) p =
    (FourierTransform.fourier (f : E → ℂ)) (p-q)
  rw [Real.fourier_eq',Real.fourier_eq']
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  dsimp only
  rw [av_localized_test_eval,avLocalPhase,inner_sub_right]
  simp only [smul_eq_mul,← mul_assoc,← Complex.exp_add]
  have he : (↑(-2*Real.pi*inner ℝ x p):ℂ)*Complex.I +
      (↑(2*Real.pi*inner ℝ x q):ℂ)*Complex.I =
      (↑(-2*Real.pi*(inner ℝ x p-inner ℝ x q)):ℂ)*Complex.I := by
    push_cast
    ring
  rw [he]

/-- Actual localized Fourier evaluation of the Minkowski distribution. -/
theorem av_localized_vacuum_eval (m : ℝ) (q : avSpaceTime) (f : SchwartzMap avSpaceTime ℂ) :
    avPhysicalVacuum m (avLocalizedTest q f)=∫ p, FourierTransform.fourier f (p-q) ∂(avPhysicalShell m) := by
  rw [av_physical_vacuum_eval]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun p => av_localized_fourier_shift q p f)

/-- All-order localized Fourier decay for the actual distribution outside
its future cone. The opposite sign convention changes the named cone. -/
theorem av_localized_vacuum_rapid (m : ℝ) (f : SchwartzMap avSpaceTime ℂ)
    (d : ℝ) (hd : 0<d) (hd1 : d≤1) (N : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ q : avSpaceTime, d*‖q‖≤‖q.ofLp.2‖-q.ofLp.1 →
      ‖avPhysicalVacuum m (avLocalizedTest q f)‖≤C*avDecay N q := by
  obtain ⟨C,hC,h⟩ := av_outside_future_rapid m (FourierTransform.fourier f) d hd hd1 N
  exact ⟨C,hC,fun q hq => by rw [av_localized_vacuum_eval]; exact h q hq⟩

/-- Product-space localization and the corresponding exact integral. -/
theorem av_pair_localized_eval (m : ℝ) (q : avPairSpace) (f : SchwartzMap avPairSpace ℂ) :
    avPairVacuum m (avLocalizedTest q f)=∫ p, FourierTransform.fourier f (p-q) ∂(avPairShell m) := by
  rw [av_pair_vacuum_eval]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun p => av_localized_fourier_shift q p f)

/-- The total momentum separation is a quantitative exclusion of all
non-antidiagonal directions for the localized two-event spectrum. -/
theorem av_pair_sum_separation (q p : avPairSpace) (d : ℝ)
    (hq : d*‖q‖≤‖avPairFirst q+avPairSecond q‖)
    (hp : avPairFirst p+avPairSecond p=0) : (d/2)*‖q‖≤‖p-q‖ := by
  have h₁ := WithLp.norm_fst_le avSpaceTime (p-q)
  have h₂ := WithLp.norm_snd_le avSpaceTime (p-q)
  change ‖avPairFirst (p-q)‖≤‖p-q‖ at h₁
  change ‖avPairSecond (p-q)‖≤‖p-q‖ at h₂
  have he : avPairFirst (p-q)+avPairSecond (p-q)=-(avPairFirst q+avPairSecond q) := by
    rw [map_sub,map_sub]
    calc
      avPairFirst p-avPairFirst q+(avPairSecond p-avPairSecond q) =
          (avPairFirst p+avPairSecond p)-(avPairFirst q+avPairSecond q) := by abel
      _ = _ := by rw [hp,zero_sub]
  have h := norm_add_le (avPairFirst (p-q)) (avPairSecond (p-q))
  rw [he,norm_neg] at h
  linarith

theorem av_pair_sum_full_separation (q p : avPairSpace) (d : ℝ)
    (hd : 0<d) (hd1 : d≤1) (hq : d*‖q‖≤‖avPairFirst q+avPairSecond q‖)
    (hp : avPairFirst p+avPairSecond p=0) : (d/8)*(‖q‖+‖p‖)≤‖p-q‖ := by
  have h := av_pair_sum_separation q p d hq hp
  have ht : ‖p‖≤‖p-q‖+‖q‖ := by
    calc
      ‖p‖ = ‖(p-q)+q‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  have hmul := mul_le_mul_of_nonneg_left ht hd.le
  have hr := mul_le_mul_of_nonneg_right hd1 (norm_nonneg (p-q))
  nlinarith only [h,hmul,hr,norm_nonneg (p-q)]

theorem av_pair_localized_rapid (m : ℝ) (f : SchwartzMap avPairSpace ℂ)
    (d : ℝ) (hd : 0<d) (hd1 : d≤1) (N : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ q : avPairSpace, d*‖q‖≤‖avPairFirst q+avPairSecond q‖ →
      ‖avPairVacuum m (avLocalizedTest q f)‖≤C*avDecay N q := by
  letI := av_pair_shell_temperate m
  obtain ⟨C,hC,h⟩ := av_separated_convolution_rapid (avPairShell m) (FourierTransform.fourier f)
    {q | d*‖q‖≤‖avPairFirst q+avPairSecond q‖} (d/8) (by linarith) (by linarith)
    (fun q hq => by
      filter_upwards [av_pair_total_momentum m] with p hp
      exact av_pair_sum_full_separation q p d hd hd1 hq hp) N
  exact ⟨C,hC,fun q hq => by rw [av_pair_localized_eval]; exact h q hq⟩

end PublicationMicrolocal

section CausalResponseDistribution
open scoped SchwartzMap

/-- Locally integrable logarithm split into two positive measures.
The split at one is a convention for writing the signed primitive. -/
noncomputable def awLogPlusMeasure : Measure ℝ :=
  (volume.restrict (Set.Ioi (1:ℝ))).withDensity (fun r => ENNReal.ofReal (Real.log r))
noncomputable def awLogMinusMeasure : Measure ℝ :=
  (volume.restrict (Set.Ioc (0:ℝ) 1)).withDensity (fun r => ENNReal.ofReal (-Real.log r))

theorem aw_log_negative_local_integrable : IntegrableOn (fun r : ℝ => -Real.log r) (Set.Ioc 0 1) volume :=
  (intervalIntegral.intervalIntegrable_log' (a:=0) (b:=1)).1.neg

/-- Ultraviolet decay of the logarithmic primitive. -/
theorem aw_log_decay_bound (r : ℝ) (n : ℕ) (hr : 1<r) :
    Real.log r*avDecay (n+1) r≤avDecay n r := by
  have hlog : Real.log r≤1+‖r‖ := by
    rw [Real.norm_eq_abs,abs_of_pos (by linarith : 0<r)]
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0<r)]
  calc
    _ ≤ (1+‖r‖)*avDecay (n+1) r := mul_le_mul_of_nonneg_right hlog (av_decay_positive _ _).le
    _ = avDecay n r := by
      unfold avDecay
      rw [pow_succ]
      field_simp [ne_of_gt (by positivity : 0<1+‖r‖)]

theorem aw_log_plus_temperate : awLogPlusMeasure.HasTemperateGrowth := by
  let μ : Measure ℝ := volume
  let n := μ.integrablePower
  have hi : Integrable (avDecay (E:=ℝ) n) μ := by
    have he : avDecay (E:=ℝ) n=(fun r : ℝ => (1+‖r‖)^(-(n:ℝ))) := funext (av_decay_eq_rpow n)
    rw [he]
    exact μ.integrable_pow_neg_integrablePower
  constructor
  refine ⟨n+1,?_⟩
  have he : avDecay (E:=ℝ) (n+1)=(fun r : ℝ => (1+‖r‖)^(-((n+1:ℕ):ℝ))) := funext (av_decay_eq_rpow (n+1))
  rw [← he,awLogPlusMeasure,integrable_withDensity_iff Real.measurable_log.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply (hi.integrableOn : IntegrableOn (avDecay n) (Set.Ioi (1:ℝ)) volume).mono'
  · exact ((av_decay_continuous (E:=ℝ) (n+1)).measurable.mul Real.measurable_log.ennreal_ofReal.ennreal_toReal).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hl : 0≤Real.log r := Real.log_nonneg (le_of_lt hr)
    simp only [ENNReal.toReal_ofReal hl,Real.norm_eq_abs]
    rw [abs_of_nonneg (mul_nonneg (av_decay_positive _ _).le hl),mul_comm]
    exact aw_log_decay_bound r n hr

theorem aw_log_minus_temperate : awLogMinusMeasure.HasTemperateGrowth := by
  constructor
  refine ⟨0,?_⟩
  simp only [Nat.cast_zero,neg_zero,Real.rpow_zero]
  rw [awLogMinusMeasure,integrable_withDensity_iff (show Measurable (fun r : ℝ => -Real.log r) from Real.measurable_log.neg).ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply aw_log_negative_local_integrable.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have hl : 0≤ -Real.log r := neg_nonneg.mpr (Real.log_nonpos hr.1.le hr.2)
  simp [ENNReal.toReal_ofReal hl]

/-- The actual tempered distribution defined by theta(t) log(t). -/
noncomputable def awLogPrimitive : TemperedDistribution ℝ ℂ := by
  letI := aw_log_plus_temperate
  letI := aw_log_minus_temperate
  exact awLogPlusMeasure.toTemperedDistribution-awLogMinusMeasure.toTemperedDistribution

theorem aw_log_plus_eval (f : SchwartzMap ℝ ℂ) :
    (∫ r, f r ∂awLogPlusMeasure)=∫ r in Set.Ioi (1:ℝ), (Real.log r:ℂ)*f r := by
  rw [awLogPlusMeasure,integral_withDensity_eq_integral_toReal_smul Real.measurable_log.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [ENNReal.toReal_ofReal (Real.log_nonneg (le_of_lt hr))]
  rfl

theorem aw_log_minus_eval (f : SchwartzMap ℝ ℂ) :
    (∫ r, f r ∂awLogMinusMeasure)=∫ r in Set.Ioc (0:ℝ) 1, ((-Real.log r:ℝ):ℂ)*f r := by
  rw [awLogMinusMeasure,integral_withDensity_eq_integral_toReal_smul (show Measurable (fun r : ℝ => -Real.log r) from Real.measurable_log.neg).ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  rw [ENNReal.toReal_ofReal (neg_nonneg.mpr (Real.log_nonpos hr.1.le hr.2))]
  rfl

theorem aw_log_primitive_eval (f : SchwartzMap ℝ ℂ) :
    awLogPrimitive f=(∫ r in Set.Ioi (1:ℝ), (Real.log r:ℂ)*f r) +
      (∫ r in Set.Ioc (0:ℝ) 1, (Real.log r:ℂ)*f r) := by
  change (∫ r, f r ∂awLogPlusMeasure)-(∫ r, f r ∂awLogMinusMeasure)=_
  rw [aw_log_plus_eval,aw_log_minus_eval]
  simp only [Complex.ofReal_neg,neg_mul,integral_neg,sub_neg_eq_add]

/-- Causality stated on genuine test functions, not on a formal symbol. -/
def awCausal (W : TemperedDistribution ℝ ℂ) : Prop :=
  ∀ f : SchwartzMap ℝ ℂ, (∀ r : ℝ, 0<r → f r=0) → W f=0

theorem aw_log_primitive_causal : awCausal awLogPrimitive := by
  intro f hf
  rw [aw_log_primitive_eval]
  have h₁ : (∫ r in Set.Ioi (1:ℝ), (Real.log r:ℂ)*f r)=0 := by
    rw [← integral_zero ℝ ℂ]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [hf r (lt_trans (by norm_num : (0:ℝ)<1) hr),mul_zero]
  have h₂ : (∫ r in Set.Ioc (0:ℝ) 1, (Real.log r:ℂ)*f r)=0 := by
    rw [← integral_zero ℝ ℂ]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [hf r hr.1,mul_zero]
  rw [h₁,h₂,add_zero]

/-- Distributional derivatives are defined by duality. -/
noncomputable def awD (W : TemperedDistribution ℝ ℂ) : TemperedDistribution ℝ ℂ :=
  LineDeriv.lineDerivOp (1:ℝ) W

theorem aw_D_eval (W : TemperedDistribution ℝ ℂ) (f : SchwartzMap ℝ ℂ) :
    awD W f= -W (SchwartzMap.derivCLM ℂ ℂ f) := by
  unfold awD
  rw [TemperedDistribution.lineDerivOp_apply_apply,map_neg]
  congr 1

theorem aw_derivative_positive_zero (f : SchwartzMap ℝ ℂ) (hf : ∀ r : ℝ, 0<r → f r=0)
    (t : ℝ) (ht : 0<t) : deriv (f : ℝ → ℂ) t=0 := by
  have he : (f : ℝ → ℂ)=ᶠ[𝓝 t] (fun _ : ℝ => (0:ℂ)) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with r hr
    exact hf r hr
  rw [he.deriv_eq]
  simp

theorem aw_causal_derivative (W : TemperedDistribution ℝ ℂ) (hW : awCausal W) : awCausal (awD W) := by
  intro f hf
  rw [aw_D_eval,hW _ (fun r hr => by rw [SchwartzMap.derivCLM_apply]; exact aw_derivative_positive_zero f hf r hr),neg_zero]

theorem aw_causal_add (W V : TemperedDistribution ℝ ℂ) (hW : awCausal W) (hV : awCausal V) : awCausal (W+V) := by
  intro f hf
  change W f+V f=0
  rw [hW f hf,hV f hf,add_zero]

theorem aw_causal_smul (c : ℂ) (W : TemperedDistribution ℝ ℂ) (hW : awCausal W) : awCausal (c • W) := by
  intro f hf
  change c • W f=0
  rw [hW f hf,smul_zero]

theorem aw_causal_multiplier (g : ℝ → ℂ) (hg : Function.HasTemperateGrowth g)
    (W : TemperedDistribution ℝ ℂ) (hW : awCausal W) :
    awCausal (TemperedDistribution.smulLeftCLM ℂ g W) := by
  intro f hf
  rw [TemperedDistribution.smulLeftCLM_apply_apply]
  apply hW
  intro r hr
  rw [SchwartzMap.smulLeftCLM_apply_apply hg,hf r hr,smul_zero]

noncomputable def awCosMultiplier (k r : ℝ) : ℂ := (Real.cos (k*r):ℂ)

theorem aw_cos_multiplier_temperate (k : ℝ) : Function.HasTemperateGrowth (awCosMultiplier k) :=
  Function.Complex.hasTemperateGrowth_ofReal.comp (av25_cos_growth.comp
    ((Function.HasTemperateGrowth.const k).fun_mul Function.HasTemperateGrowth.id))

/-- A genuine causal extension of the singular bare kernel, defined by
multiplying the distributional derivative of theta(t)log(t) by cos(kt).
Its comparison with the retarded logarithmic frequency symbol requires a
Fourier-transform normalization theorem, not merely this definition. -/
noncomputable def awRetardedBare (k : ℝ) : TemperedDistribution ℝ ℂ :=
  (-2:ℂ) • TemperedDistribution.smulLeftCLM ℂ (awCosMultiplier k) (awD awLogPrimitive)

theorem aw_retarded_bare_causal (k : ℝ) : awCausal (awRetardedBare k) :=
  aw_causal_smul _ _ (aw_causal_multiplier _ (aw_cos_multiplier_temperate k) _
    (aw_causal_derivative _ aw_log_primitive_causal))

/-- Actual fourth-order causal tensor-response distribution. -/
noncomputable def awRetardedTensor (k : ℝ) : TemperedDistribution ℝ ℂ :=
  awD (awD (awD (awD (awRetardedBare k))))+
    (2*(k:ℂ)^2) • awD (awD (awRetardedBare k))+(k:ℂ)^4 • awRetardedBare k

theorem aw_retarded_tensor_causal (k : ℝ) : awCausal (awRetardedTensor k) := by
  unfold awRetardedTensor
  have h := aw_retarded_bare_causal k
  have h₂ := aw_causal_derivative _ (aw_causal_derivative _ h)
  exact aw_causal_add _ _ (aw_causal_add _ _ (aw_causal_derivative _ (aw_causal_derivative _ h₂))
    (aw_causal_smul _ _ h₂)) (aw_causal_smul _ _ h)

/-- Exact duality formula for the bare distribution. -/
theorem aw_retarded_bare_eval (k : ℝ) (f : SchwartzMap ℝ ℂ) :
    awRetardedBare k f=2*awLogPrimitive (SchwartzMap.derivCLM ℂ ℂ
      (SchwartzMap.smulLeftCLM ℂ (awCosMultiplier k) f)) := by
  unfold awRetardedBare
  change (-2:ℂ) * (TemperedDistribution.smulLeftCLM ℂ (awCosMultiplier k) (awD awLogPrimitive)) f=_
  rw [TemperedDistribution.smulLeftCLM_apply_apply,aw_D_eval]
  ring

/-- Contact terms are distributions supported at coincidence; every
finite derivative annihilates tests that vanish in a neighbourhood of zero. -/
noncomputable def awContactJet : ℕ → TemperedDistribution ℝ ℂ
  | 0 => TemperedDistribution.delta (0:ℝ)
  | n+1 => awD (awContactJet n)

theorem aw_contact_jet_local (n : ℕ) (f : SchwartzMap ℝ ℂ)
    (hf : (f : ℝ → ℂ)=ᶠ[𝓝 0] (fun _ : ℝ => 0)) : awContactJet n f=0 := by
  induction n generalizing f with
  | zero =>
    change f 0=0
    exact hf.eq_of_nhds
  | succ n ih =>
    change awD (awContactJet n) f=0
    rw [aw_D_eval,ih]
    · exact neg_zero
    · obtain ⟨U,hUeq,hU,h0⟩ := mem_nhds_iff.mp hf
      filter_upwards [hU.mem_nhds h0] with r hr
      have he : (f : ℝ → ℂ)=ᶠ[𝓝 r] (fun _ : ℝ => 0) :=
        Filter.Eventually.mono (hU.mem_nhds hr) hUeq
      rw [SchwartzMap.derivCLM_apply,he.deriv_eq]
      simp

/-- All coincident-time terms constructed from delta and derivatives are causal. -/
theorem aw_contact_jet_causal (n : ℕ) : awCausal (awContactJet n) := by
  induction n with
  | zero =>
    intro f hf
    change f 0=0
    have h₁ : Continuous (f : ℝ → ℂ) := f.continuous
    have h₂ : (0:ℝ)∈closure (Set.Ioi (0:ℝ)) := by
      rw [closure_Ioi]
      change (0:ℝ) ≤ 0
      exact le_rfl
    have hsub : Set.Ioi (0:ℝ) ⊆ {r : ℝ | f r = 0} := fun r hr => hf r hr
    exact (closure_minimal hsub (isClosed_eq h₁ continuous_const)) h₂
  | succ n ih => exact aw_causal_derivative _ ih

end CausalResponseDistribution

section SeparatedResponseIdentification
open scoped SchwartzMap

/-- The two logarithmic measures give integrable products against every
Schwartz test; the Bochner integral is not being used vacuously. -/
theorem aw_log_plus_product_integrable (f : SchwartzMap ℝ ℂ) :
    IntegrableOn (fun r => (Real.log r:ℂ)*f r) (Set.Ioi (1:ℝ)) volume := by
  letI := aw_log_plus_temperate
  have hi : Integrable f awLogPlusMeasure := f.integrable
  change Integrable (f : ℝ → ℂ) ((volume.restrict (Set.Ioi (1:ℝ))).withDensity (fun r : ℝ => ENNReal.ofReal (Real.log r))) at hi
  rw [integrable_withDensity_iff_integrable_smul' Real.measurable_log.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))] at hi
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [ENNReal.toReal_ofReal (Real.log_nonneg (le_of_lt hr))]
  rfl

theorem aw_log_minus_product_integrable (f : SchwartzMap ℝ ℂ) :
    IntegrableOn (fun r => (Real.log r:ℂ)*f r) (Set.Ioc (0:ℝ) 1) volume := by
  letI := aw_log_minus_temperate
  have hi : Integrable f awLogMinusMeasure := f.integrable
  change Integrable (f : ℝ → ℂ) ((volume.restrict (Set.Ioc (0:ℝ) 1)).withDensity (fun r : ℝ => ENNReal.ofReal (-Real.log r))) at hi
  rw [integrable_withDensity_iff_integrable_smul' (show Measurable (fun r : ℝ => -Real.log r) from Real.measurable_log.neg).ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))] at hi
  apply hi.neg.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  change -((ENNReal.ofReal (-Real.log r)).toReal • f r) = (Real.log r : ℂ) * f r
  rw [ENNReal.toReal_ofReal (neg_nonneg.mpr (Real.log_nonpos hr.1.le hr.2))]
  rw [← neg_smul, neg_neg]
  rfl

theorem aw_log_primitive_full_eval (f : SchwartzMap ℝ ℂ) :
    awLogPrimitive f=∫ r in Set.Ioi (0:ℝ), (Real.log r:ℂ)*f r := by
  have he : Set.Ioi (1:ℝ) ∪ Set.Ioc 0 1=Set.Ioi 0 := by
    ext r
    simp only [Set.mem_union,Set.mem_Ioi,Set.mem_Ioc]
    constructor
    · rintro (h|h)
      · linarith
      · exact h.1
    · intro h
      by_cases hr : 1<r
      · exact Or.inl hr
      · exact Or.inr ⟨h,le_of_not_gt hr⟩
  have hd : Disjoint (Set.Ioi (1:ℝ)) (Set.Ioc 0 1) := by
    refine Set.disjoint_left.mpr ?_
    intro r hr hs
    exact (not_lt_of_ge hs.2) hr
  rw [aw_log_primitive_eval,← he,setIntegral_union hd measurableSet_Ioc
    (aw_log_plus_product_integrable f) (aw_log_minus_product_integrable f)]

/-- Support-sensitive equality on an arbitrary positive compact interval.
This is the correct notion of a smooth representative of a distribution
on the separated-time region. -/
def awRepresentsOn (W : TemperedDistribution ℝ ℂ) (g : ℝ → ℂ) (a b : ℝ) : Prop :=
  ∀ f : SchwartzMap ℝ ℂ, tsupport (f : ℝ → ℂ) ⊆ Set.Ioo a b →
    W f=∫ r in a..b, g r*f r

theorem aw_test_zero_off_interval (f : SchwartzMap ℝ ℂ) (a b t : ℝ)
    (hf : tsupport (f : ℝ → ℂ) ⊆ Set.Ioo a b) (ht : t∉Set.Ioo a b) : f t=0 := by
  by_contra hn
  exact ht (hf (subset_closure (show t∈Function.support (f : ℝ → ℂ) from hn)))

theorem aw_log_primitive_represents (a b : ℝ) (ha : 0<a) (hab : a<b) :
    awRepresentsOn awLogPrimitive (fun r => (Real.log r:ℂ)) a b := by
  intro f hf
  rw [aw_log_primitive_full_eval,intervalIntegral.integral_of_le hab.le]
  rw [← integral_indicator measurableSet_Ioi,← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro r
  by_cases hr : r∈Set.Ioc a b
  · have hpos : r∈Set.Ioi (0:ℝ) := lt_trans ha hr.1
    rw [Set.indicator_of_mem hpos,Set.indicator_of_mem hr]
  · have hn : r∉Set.Ioo a b := fun hh => hr ⟨hh.1,hh.2.le⟩
    have hz := aw_test_zero_off_interval f a b r hf hn
    simp only [Set.indicator_apply,hz,mul_zero,ite_self]

/-- Differentiation of a distribution agrees with differentiation of its
smooth representative on separated intervals, by exact integration by parts. -/
theorem aw_represents_derivative (W : TemperedDistribution ℝ ℂ) (g g' : ℝ → ℂ) (a b : ℝ)
    (hab : a<b) (hW : awRepresentsOn W g a b)
    (hg : ∀ r∈Set.Icc a b, HasDerivAt g (g' r) r)
    (hc : ContinuousOn g' (Set.Icc a b)) : awRepresentsOn (awD W) g' a b := by
  intro f hf
  let df := SchwartzMap.derivCLM ℂ ℂ f
  have hdf : tsupport (df : ℝ → ℂ) ⊆ Set.Ioo a b :=
    (SchwartzMap.tsupport_derivCLM_subset ℂ f).trans hf
  have hga : ContinuousOn g (Set.Icc a b) := fun r hr => (hg r hr).continuousAt.continuousWithinAt
  have hda : Continuous (fun r => deriv (f : ℝ → ℂ) r) := df.continuous
  have h₁ : IntervalIntegrable (fun r => g' r*f r) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab.le]
    exact hc.mul f.continuous.continuousOn
  have h₂ : IntervalIntegrable (fun r => g r*deriv (f : ℝ → ℂ) r) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab.le]
    exact hga.mul hda.continuousOn
  have hh (r : ℝ) (hr : r∈Set.uIcc a b) :
      HasDerivAt (fun t => g t*f t) (g' r*f r+g r*deriv (f : ℝ → ℂ) r) r := by
    rw [Set.uIcc_of_le hab.le] at hr
    exact (hg r hr).mul f.differentiableAt.hasDerivAt
  have hfa := aw_test_zero_off_interval f a b a hf (by simp)
  have hfb := aw_test_zero_off_interval f a b b hf (by simp)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hh (h₁.add h₂)
  rw [intervalIntegral.integral_add h₁ h₂,hfa,hfb] at hi
  simp only [mul_zero,sub_zero] at hi
  rw [aw_D_eval,hW df hdf]
  change -(∫ r in a..b, g r*deriv (f : ℝ → ℂ) r)=_
  linear_combination -hi

/-- Multiplication of a distribution by a smooth temperate function
agrees with multiplication of its local representative. -/
theorem aw_represents_multiplier (W : TemperedDistribution ℝ ℂ) (g h : ℝ → ℂ) (a b : ℝ)
    (hh : Function.HasTemperateGrowth h) (hW : awRepresentsOn W g a b) :
    awRepresentsOn (TemperedDistribution.smulLeftCLM ℂ h W) (fun r => h r*g r) a b := by
  intro f hf
  let H := SchwartzMap.smulLeftCLM ℂ h f
  have hH : tsupport (H : ℝ → ℂ) ⊆ Set.Ioo a b := by
    apply (closure_mono (s:=Function.support (H : ℝ → ℂ)) (t:=Function.support (f : ℝ → ℂ)) ?_).trans hf
    intro r hr
    change H r≠0 at hr
    change f r≠0
    intro he
    apply hr
    unfold H
    rw [SchwartzMap.smulLeftCLM_apply_apply hh,he,smul_zero]
  rw [TemperedDistribution.smulLeftCLM_apply_apply,hW H hH]
  apply intervalIntegral.integral_congr
  intro r _
  change g r * H r = (h r * g r) * f r
  unfold H
  rw [SchwartzMap.smulLeftCLM_apply_apply hh]
  simp only [smul_eq_mul]
  ring

theorem aw_represents_smul (W : TemperedDistribution ℝ ℂ) (g : ℝ → ℂ) (c : ℂ) (a b : ℝ)
    (hW : awRepresentsOn W g a b) : awRepresentsOn (c • W) (fun r => c*g r) a b := by
  intro f hf
  change c • W f=_
  rw [hW f hf,← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro r _
  simp only [smul_eq_mul]
  ring

theorem aw_represents_add (W V : TemperedDistribution ℝ ℂ) (g h : ℝ → ℂ) (a b : ℝ)
    (hW : awRepresentsOn W g a b) (hV : awRepresentsOn V h a b)
    (hg : ContinuousOn g (Set.uIcc a b)) (hh : ContinuousOn h (Set.uIcc a b)) :
    awRepresentsOn (W+V) (fun r => g r+h r) a b := by
  intro f hf
  change W f+V f=_
  rw [hW f hf,hV f hf]
  have hg' : IntervalIntegrable (fun r => g r*f r) volume a b := (hg.mul f.continuous.continuousOn).intervalIntegrable
  have hh' : IntervalIntegrable (fun r => h r*f r) volume a b := (hh.mul f.continuous.continuousOn).intervalIntegrable
  rw [← intervalIntegral.integral_add hg' hh']
  apply intervalIntegral.integral_congr
  intro r _
  ring

/-- The causal extension agrees with the bare kernel away from zero. -/
theorem aw_retarded_bare_represents (k a b : ℝ) (ha : 0<a) (hab : a<b) :
    awRepresentsOn (awRetardedBare k) (fun r => (xBareKernel k r:ℂ)) a b := by
  have hlog : awRepresentsOn (awD awLogPrimitive) (fun r => ((r⁻¹:ℝ):ℂ)) a b := by
    apply aw_represents_derivative _ (fun r => (Real.log r:ℂ)) _ a b hab
      (aw_log_primitive_represents a b ha hab)
    · intro r hr
      exact (Real.hasDerivAt_log (ne_of_gt (lt_of_lt_of_le ha hr.1))).ofReal_comp
    · intro r hr
      apply ContinuousAt.continuousWithinAt
      exact Complex.continuous_ofReal.continuousAt.comp (continuousAt_id.inv₀ (ne_of_gt (lt_of_lt_of_le ha hr.1)))
  have h := aw_represents_smul _ _ (-2:ℂ) a b
    (aw_represents_multiplier _ _ _ a b (aw_cos_multiplier_temperate k) hlog)
  intro f hf
  unfold awRetardedBare
  rw [h f hf]
  apply intervalIntegral.integral_congr
  intro r _
  unfold awCosMultiplier xBareKernel
  push_cast
  ring

/-- Four genuine smooth representative derivatives on separated times. -/
theorem aw_retarded_tensor_represents (k a b : ℝ) (ha : 0<a) (hab : a<b) :
    awRepresentsOn (awRetardedTensor k) (fun r => (xTensorTail k r:ℂ)) a b := by
  have hn (r : ℝ) (hr : r∈Set.Icc a b) : r≠0 := ne_of_gt (lt_of_lt_of_le ha hr.1)
  have h₁ (r : ℝ) (hr : r∈Set.Icc a b) := (x_kernel_first_jet k r (hn r hr)).ofReal_comp
  have h₂ (r : ℝ) (hr : r∈Set.Icc a b) := (x_kernel_jet1_derivative k r (hn r hr)).ofReal_comp
  have h₃ (r : ℝ) (hr : r∈Set.Icc a b) := (x_kernel_jet2_derivative k r (hn r hr)).ofReal_comp
  have h₄ (r : ℝ) (hr : r∈Set.Icc a b) := (x_kernel_jet3_derivative k r (hn r hr)).ofReal_comp
  have hc₀ : ContinuousOn (fun r => (xBareKernel k r:ℂ)) (Set.Icc a b) := fun r hr => (h₁ r hr).continuousAt.continuousWithinAt
  have hc₁ : ContinuousOn (fun r => (xKernelJet1 k r:ℂ)) (Set.Icc a b) := fun r hr => (h₂ r hr).continuousAt.continuousWithinAt
  have hc₂ : ContinuousOn (fun r => (xKernelJet2 k r:ℂ)) (Set.Icc a b) := fun r hr => (h₃ r hr).continuousAt.continuousWithinAt
  have hc₃ : ContinuousOn (fun r => (xKernelJet3 k r:ℂ)) (Set.Icc a b) := fun r hr => (h₄ r hr).continuousAt.continuousWithinAt
  have hc₄ : ContinuousOn (fun r => (xKernelJet4 k r:ℂ)) (Set.Icc a b) := by
    intro r hr
    apply ContinuousAt.continuousWithinAt
    unfold xKernelJet4
    have hn' (n : ℕ) : r^n ≠ 0 := pow_ne_zero n (hn r hr)
    fun_prop (disch := aesop)
  have H₀ := aw_retarded_bare_represents k a b ha hab
  have H₁ := aw_represents_derivative _ _ _ a b hab H₀ h₁ hc₁
  have H₂ := aw_represents_derivative _ _ _ a b hab H₁ h₂ hc₂
  have H₃ := aw_represents_derivative _ _ _ a b hab H₂ h₃ hc₃
  have H₄ := aw_represents_derivative _ _ _ a b hab H₃ h₄ hc₄
  have H₂' := aw_represents_smul _ _ (2*(k:ℂ)^2) a b H₂
  have H₀' := aw_represents_smul _ _ ((k:ℂ)^4) a b H₀
  rw [← Set.uIcc_of_le hab.le] at hc₀ hc₂ hc₄
  have hc₂' : ContinuousOn (fun r => (2*(k:ℂ)^2)*(xKernelJet2 k r:ℂ)) (Set.uIcc a b) := continuousOn_const.mul hc₂
  have hc₀' : ContinuousOn (fun r => (k:ℂ)^4*(xBareKernel k r:ℂ)) (Set.uIcc a b) := continuousOn_const.mul hc₀
  have H := aw_represents_add _ _ _ _ a b
    (aw_represents_add _ _ _ _ a b H₄ H₂' hc₄ hc₂') H₀' (hc₄.add hc₂') hc₀'
  intro f hf
  unfold awRetardedTensor
  rw [H f hf]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [Set.uIcc_of_le hab.le] at hr
  have he := congrArg (fun x : ℝ => (x:ℂ)) (x_tensor_tail_actual_jets k r (hn r hr)).2.2.2.2
  push_cast at he
  dsimp only
  rw [he]

/-- A finite sum of contact terms leaves every separated test unchanged. -/
theorem aw_contact_jet_separated (n : ℕ) (f : SchwartzMap ℝ ℂ) (a b : ℝ)
    (ha : 0<a) (hf : tsupport (f : ℝ → ℂ) ⊆ Set.Ioo a b) : awContactJet n f=0 := by
  apply aw_contact_jet_local
  filter_upwards [isOpen_Iio.mem_nhds ha] with r hr
  exact aw_test_zero_off_interval f a b r hf (fun h => (not_lt_of_ge hr.le) h.1)

theorem aw_retarded_contact_independent (k a b : ℝ) (ha : 0<a) (hab : a<b)
    (N : ℕ) (c : ℕ → ℂ) : awRepresentsOn
      (awRetardedTensor k+∑ n ∈ Finset.range N, c n • awContactJet n)
      (fun r => (xTensorTail k r:ℂ)) a b := by
  intro f hf
  have hzero (n : ℕ) : awContactJet n f=0 := aw_contact_jet_separated n f a b ha hf
  change awRetardedTensor k f+(∑ n ∈ Finset.range N, c n • awContactJet n) f=_
  have he : (∑ n ∈ Finset.range N, c n • awContactJet n) f=0 := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      change ((∑ n ∈ Finset.range N, c n • awContactJet n) : TemperedDistribution ℝ ℂ) f + c N • awContactJet N f=0
      rw [ih,hzero,smul_zero,add_zero]
  rw [he,add_zero]
  exact aw_retarded_tensor_represents k a b ha hab f hf

end SeparatedResponseIdentification

section LocalSpectralFactorization
open scoped SchwartzMap

/-- The geometric potential admits an actual first-order factorization.
The first-order logarithmic velocity is real on the physical branch. -/
noncomputable def atFactorQ (z : ℝ → ℝ) (f : ℝ → ℂ) : ℝ → ℂ :=
  fun t => deriv f t-(z t:ℂ)*f t
noncomputable def atFactorAdj (z : ℝ → ℝ) (f : ℝ → ℂ) : ℝ → ℂ :=
  fun t => -deriv f t-(z t:ℂ)*f t

theorem at_factor_Q_derivative (z : ℝ → ℝ) (f : ℝ → ℂ) (t : ℝ)
    (hz : DifferentiableAt ℝ z t) (hf : DifferentiableAt ℝ f t)
    (hf' : DifferentiableAt ℝ (deriv f) t) :
    HasDerivAt (atFactorQ z f)
      (deriv (deriv f) t-((deriv z t:ℝ):ℂ)*f t-(z t:ℂ)*deriv f t) t := by
  apply (hf'.hasDerivAt.sub (hz.hasDerivAt.ofReal_comp.mul hf.hasDerivAt)).congr_deriv
  ring

theorem at_factor_geometric_operator (z : ℝ → ℝ) (f : ℝ → ℂ) (t : ℝ)
    (hz : DifferentiableAt ℝ z t) (hf : DifferentiableAt ℝ f t)
    (hf' : DifferentiableAt ℝ (deriv f) t) :
    atFactorAdj z (atFactorQ z f) t=atL (apPotential z 0) f t := by
  have h := (at_factor_Q_derivative z f t hz hf hf').deriv
  unfold atFactorAdj
  rw [h]
  unfold atFactorQ atL apPotential
  change -(deriv (deriv f) t-((deriv z t:ℝ):ℂ)*f t-(z t:ℂ)*deriv f t)-
    (z t:ℂ)*(deriv f t-(z t:ℂ)*f t) = -deriv (deriv f) t+(((deriv z t:ℝ):ℂ)+(z t:ℂ)^2+0)*f t
  ring

/-- The factorization is the actual scale-factor operator, rather than
an independent potential substituted by hand. -/
theorem at_factor_actual_scale (u z : ℝ → ℝ) (f : ℝ → ℂ) (U : Set ℝ) (hU : IsOpen U)
    (t : ℝ) (ht : t∈U) (hu : ∀ r∈U, 0<u r)
    (hd : ∀ r∈U, HasDerivAt u (2*u r*z r) r) (hz : DifferentiableAt ℝ z t)
    (hf : DifferentiableAt ℝ f t) (hf' : DifferentiableAt ℝ (deriv f) t) :
    atFactorAdj z (atFactorQ z f) t = -deriv (deriv f) t+
      ((deriv (deriv (fun r => Real.sqrt (u r))) t / Real.sqrt (u t):ℝ):ℂ)*f t := by
  rw [at_factor_geometric_operator z f t hz hf hf',av_actual_tensor_potential u z U hU t ht hu hd hz]
  unfold atL apPotential
  change -deriv (deriv f) t+(((deriv z t:ℝ):ℂ)+(z t:ℂ)^2+0)*f t = _
  push_cast
  ring

/-- The scale factor itself belongs to the local null space of the
factorized differential expression. This is not a claim of a global L2 eigenvector. -/
theorem at_factor_scale_zero (u z : ℝ → ℝ) (t : ℝ) (hu : 0<u t)
    (hd : HasDerivAt u (2*u t*z t) t) :
    atFactorQ z (fun r => (Real.sqrt (u r):ℂ)) t=0 := by
  have h := ((av_actual_scale u z t hu hd).2.ofReal_comp).deriv
  unfold atFactorQ
  rw [h]
  push_cast
  ring

theorem at_factor_smooth_Q (z : ℝ → ℝ) (f : ℝ → ℂ)
    (hz : atSmooth (fun r => (z r:ℂ))) (hf : atSmooth f) : atSmooth (atFactorQ z f) :=
  (at_smooth_deriv f hf).sub (hz.mul hf)

theorem at_factor_compact_Q (z : ℝ → ℝ) (f : ℝ → ℂ) (hf : HasCompactSupport f) :
    HasCompactSupport (atFactorQ z f) := by
  have h : HasCompactSupport ((fun r => (z r:ℂ))*f) := hf.mul_left
  exact hf.deriv.sub h

/-- Real first-order factorization on the actual Schwartz domain. -/
noncomputable def atRealQ (z f : SchwartzMap ℝ ℝ) : SchwartzMap ℝ ℝ :=
  SchwartzMap.derivCLM ℝ ℝ f-SchwartzMap.smulLeftCLM ℝ (z : ℝ → ℝ) f
noncomputable def atRealAdj (z f : SchwartzMap ℝ ℝ) : SchwartzMap ℝ ℝ :=
  -SchwartzMap.derivCLM ℝ ℝ f-SchwartzMap.smulLeftCLM ℝ (z : ℝ → ℝ) f

theorem at_real_Q_eval (z f : SchwartzMap ℝ ℝ) (t : ℝ) :
    atRealQ z f t=deriv (f : ℝ → ℝ) t-z t*f t := by
  simp [atRealQ,SchwartzMap.smulLeftCLM_apply_apply z.hasTemperateGrowth,smul_eq_mul]

theorem at_real_adj_eval (z f : SchwartzMap ℝ ℝ) (t : ℝ) :
    atRealAdj z f t= -deriv (f : ℝ → ℝ) t-z t*f t := by
  simp [atRealAdj,SchwartzMap.smulLeftCLM_apply_apply z.hasTemperateGrowth,smul_eq_mul]

/-- Actual quadratic-form positivity follows from Schwartz integration by
parts, with a globally Schwartz logarithmic-velocity extension. -/
theorem at_real_factor_quadratic (z f : SchwartzMap ℝ ℝ) :
    (∫ t, f t*atRealAdj z (atRealQ z f) t) = ∫ t, (atRealQ z f t)^2 := by
  let q := atRealQ z f
  let Zq := SchwartzMap.smulLeftCLM ℝ (z : ℝ → ℝ) q
  let df := SchwartzMap.derivCLM ℝ ℝ f
  let dq := SchwartzMap.derivCLM ℝ ℝ q
  have hi (a b : SchwartzMap ℝ ℝ) : Integrable (fun t => a t*b t) volume := by
    have he := (SchwartzMap.smulLeftCLM ℝ (a : ℝ → ℝ) b).integrable (μ:=volume)
    apply he.congr
    exact Filter.Eventually.of_forall (fun t => by rw [SchwartzMap.smulLeftCLM_apply_apply a.hasTemperateGrowth]; rfl)
  have hibp := SchwartzMap.integral_bilinear_deriv_right_eq_neg_left f q (ContinuousLinearMap.mul ℝ ℝ)
  change (∫ t, f t*dq t)=-(∫ t, df t*q t) at hibp
  have hZ (t : ℝ) : Zq t=z t*q t := by
    simp [Zq,SchwartzMap.smulLeftCLM_apply_apply z.hasTemperateGrowth,smul_eq_mul]
  have he₁ : (fun t => f t*atRealAdj z q t)=(fun t => -(f t*dq t)-f t*Zq t) := by
    funext t
    rw [at_real_adj_eval,hZ]
    change f t*(-dq t-z t*q t)=_
    ring
  rw [he₁]
  have hneg : Integrable (fun t => -(f t*dq t)) volume := (hi f dq).neg
  rw [integral_sub hneg (hi f Zq)]
  have hnegint : (∫ t, -(f t*dq t)) = -(∫ t, f t*dq t) := integral_neg _
  rw [hnegint,hibp,neg_neg]
  rw [← integral_sub (hi df q) (hi f Zq)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  change df t*q t-f t*Zq t=(q t)^2
  rw [hZ]
  have hq : q t=df t-z t*f t := at_real_Q_eval z f t
  rw [pow_two]
  linear_combination -q t*hq

theorem at_real_factor_nonnegative (z f : SchwartzMap ℝ ℝ) :
    0≤∫ t, f t*atRealAdj z (atRealQ z f) t := by
  rw [at_real_factor_quadratic]
  exact integral_nonneg (fun t => sq_nonneg _)

end LocalSpectralFactorization

section SourceClosure

/-- The actual renormalized homogeneous source is unique up to a single
radiation constant once its trace and conservation law are fixed. -/
theorem au_actual_trace_reconstruction (u z r p : ℝ → ℝ) (U : Set ℝ) (hU : IsOpen U)
    (hc : IsPreconnected U) (t₀ : ℝ) (h₀ : t₀∈U)
    (hu : ∀ t∈U, 0<u t) (hd : ∀ t∈U, HasDerivAt u (2*u t*z t) t)
    (hz : ∀ t∈U, DifferentiableAt ℝ z t) (hr : ∀ t∈U, DifferentiableAt ℝ r t)
    (htrace : ∀ t∈U, -r t+3*p t= -asB*(z t^2/u t)*(deriv z t/u t))
    (hcons : ∀ t∈U, deriv r t+3*z t*(r t+p t)=0) :
    ∃ D : ℝ, ∀ t∈U,
      r t=asDensity D (u t) (z t^2/u t) ∧
      p t=asPressure D (u t) (z t^2/u t) (deriv z t/u t) := by
  let a := fun t => Real.sqrt (u t)
  let s := fun t => avVacDensity (z t^2/u t)
  let P := fun t => avVacPressure (z t^2/u t) (deriv z t/u t)
  have ha (t : ℝ) (ht : t∈U) := (av_actual_scale u z t (hu t ht) (hd t ht)).2
  have hs (t : ℝ) (ht : t∈U) : DifferentiableAt ℝ s t := by
    unfold s avVacDensity
    have h := ((au_actual_X_derivative u z t (ne_of_gt (hu t ht)) (hd t ht) (hz t ht)).pow 2).const_mul (asB/4)
    have he : (fun r => asB*(z r^2/u r)^2/4) =
        (fun r => asB/4*((fun r => z r^2/u r)^2) r) := by
      funext r
      simp only [Pi.pow_apply]
      ring
    exact he.symm ▸ h.differentiableAt
  have htrace' (t : ℝ) : -s t+3*P t= -asB*(z t^2/u t)*(deriv z t/u t) := av_vacuum_trace _ _
  have hc' (t : ℝ) (ht : t∈U) : deriv s t+3*z t*(s t+P t)=0 :=
    au_actual_vacuum_conservation u z t (ne_of_gt (hu t ht)) (hd t ht) (hz t ht)
  have hw (t : ℝ) (ht : t∈U) : a t*(deriv r t-deriv s t)+4*(a t*z t)*(r t-s t)=0 := by
    have hh : deriv r t-deriv s t+4*z t*(r t-s t)=0 := by
      have hP : 3*(p t-P t)=r t-s t := by linarith only [htrace t ht,htrace' t]
      linear_combination hcons t ht-hc' t ht-z t*hP
    linear_combination a t*hh
  let D := (a t₀)^4*(r t₀-s t₀)
  refine ⟨D,?_⟩
  intro t ht
  have hh := av_weighted_state_difference a r s U hU hc (fun t => a t*z t) (deriv r) (deriv s)
    ha (fun t ht => (hr t ht).hasDerivAt) (fun t ht => (hs t ht).hasDerivAt) hw t₀ t h₀ ht
  change (a t)^4*(r t-s t)=D at hh
  have haa : (a t)^4=(u t)^2 := by
    unfold a
    rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt (hu t ht).le]
  rw [haa] at hh
  have he : r t=asDensity D (u t) (z t^2/u t) := by
    unfold asDensity
    change r t=D/(u t)^2+s t
    field_simp [ne_of_gt (hu t ht)]
    linear_combination hh
  refine ⟨he,?_⟩
  unfold asPressure
  rw [← he]
  linarith only [htrace t ht]

end SourceClosure


/-! AX29: actual separated distribution witnesses and null-cone localization.
The physical identification with a Wick commutator and the full Hadamard
wavefront equality are not assumed by these results. -/
section AX29Closure
open scoped SchwartzMap

/-- A genuine complex Schwartz test with support strictly inside a larger interval. -/
noncomputable def ax29Bump (a b : ℝ) (hab : a ≤ b) : SchwartzMap ℝ ℂ :=
  (show HasCompactSupport (fun r => (arBump a b r : ℂ)) from by
    apply HasCompactSupport.of_support_subset_isCompact (K := Set.Icc a b) isCompact_Icc
    intro r hr
    by_contra hn
    exact hr (by
      change (arBump a b r : ℂ) = 0
      rw [ar_bump_zero_outside a b r hab (fun h => hn ⟨h.1.le,h.2.le⟩)]
      norm_num)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (ar_bump_smooth a b))

theorem ax29_bump_eval (a b : ℝ) (hab : a ≤ b) (r : ℝ) :
    ax29Bump a b hab r = (arBump a b r : ℂ) := rfl

theorem ax29_bump_support (a b : ℝ) (hab : a ≤ b) :
    tsupport (ax29Bump a b hab : ℝ → ℂ) ⊆ Set.Icc a b := by
  apply closure_minimal _ isClosed_Icc
  intro r hr
  by_contra hn
  exact hr (by rw [ax29_bump_eval,ar_bump_zero_outside a b r hab (fun h => hn ⟨h.1.le,h.2.le⟩)]; norm_num)

theorem ax29_bump_germ (a b : ℝ) (ha : 0<a) (hab : a≤b) :
    (ax29Bump a b hab : ℝ → ℂ) =ᶠ[𝓝 (0:ℝ)] (fun _ => 0) := by
  filter_upwards [ar_bump_germ_zero a b ha hab] with r hr
  rw [ax29_bump_eval,hr,Complex.ofReal_zero]

theorem ax29_bump_nonnegative (a b : ℝ) (hab : a≤b) (r : ℝ) :
    0 ≤ (ax29Bump a b hab r).re := by
  rw [ax29_bump_eval,Complex.ofReal_re]
  by_cases h : r∈Set.Ioo a b
  · exact (ar_bump_positive a b r h).le
  · rw [ar_bump_zero_outside a b r hab h]

theorem ax29_bump_positive (a b : ℝ) (hab : a≤b) (r : ℝ) (hr : r∈Set.Ioo a b) :
    0 < (ax29Bump a b hab r).re := by
  rw [ax29_bump_eval,Complex.ofReal_re]
  exact ar_bump_positive a b r hr

/-- The actual distribution, not merely its kernel, has a separated test
with strictly negative response on every prescribed positive time scale. -/
theorem ax29_retarded_nonzero_short (k T : ℝ) (hT : 0<T) :
    ∃ (a b : ℝ) (f : SchwartzMap ℝ ℂ), 0<a ∧ a<b ∧ b<T ∧
      tsupport (f : ℝ → ℂ) ⊆ Set.Ioo a b ∧
      (f : ℝ → ℂ)=ᶠ[𝓝 (0:ℝ)] (fun _ => 0) ∧
      (awRetardedTensor k f).re<0 := by
  obtain ⟨ε,hε,hs⟩ := ah_tail_negative_near_zero k
  let s := min ε T
  have hs0 : 0<s := lt_min hε hT
  have hse : s≤ε := min_le_left _ _
  have hsT : s≤T := min_le_right _ _
  let a := s/5
  let b := 4*s/5
  let c := 2*s/5
  let d := 3*s/5
  have ha : 0<a := by dsimp [a]; positivity
  have hab : a<b := by dsimp [a,b]; linarith
  have hcd : c<d := by dsimp [c,d]; linarith
  have hac : a<c := by dsimp [a,c]; linarith
  have hdb : d<b := by dsimp [d,b]; linarith
  let f := ax29Bump c d hcd.le
  have hsup : tsupport (f : ℝ → ℂ) ⊆ Set.Ioo a b := by
    intro r hr
    have hh := ax29_bump_support c d hcd.le hr
    exact ⟨lt_of_lt_of_le hac hh.1,lt_of_le_of_lt hh.2 hdb⟩
  refine ⟨a,b,f,ha,hab,by dsimp [b]; linarith,hsup,ax29_bump_germ c d (lt_trans ha hac) hcd.le,?_⟩
  rw [aw_retarded_tensor_represents k a b ha hab f hsup]
  have hcont : ContinuousOn (fun r => -(xTensorTail k r*arBump c d r)) (Set.Icc a b) :=
    ((ab_tail_continuous_separated k a b ha).mul (ar_bump_smooth c d).continuous.continuousOn).neg
  have hnon : ∀ r∈Set.Icc a b, 0≤ -(xTensorTail k r*arBump c d r) := by
    intro r hr
    have ht := hs r ⟨lt_of_lt_of_le ha hr.1,by dsimp [b] at hr; linarith [hr.2]⟩
    have hb : 0≤arBump c d r := by
      by_cases hh : r∈Set.Ioo c d
      · exact (ar_bump_positive c d r hh).le
      · rw [ar_bump_zero_outside c d r hcd.le hh]
    exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg ht.le hb)
  have hpos : 0< -(xTensorTail k ((c+d)/2)*arBump c d ((c+d)/2)) := by
    apply neg_pos.mpr
    apply mul_neg_of_neg_of_pos
    · apply hs
      constructor <;> dsimp [c,d] <;> linarith
    · apply ar_bump_positive
      constructor <;> linarith
  have hm : (c+d)/2 ∈ Set.Ioo a b := ⟨by linarith,by linarith⟩
  have hp : 0 < ∫ r in a..b, -(xTensorTail k r*arBump c d r) := by
    exact intervalIntegral.integral_pos hab hcont (fun r hr => hnon r ⟨hr.1.le,hr.2⟩) ⟨(c+d)/2,⟨hm.1.le,hm.2.le⟩,hpos⟩
  have he : (fun r => (xTensorTail k r:ℂ)*f r) = (fun r => ((xTensorTail k r*arBump c d r:ℝ):ℂ)) := by
    funext r
    change (xTensorTail k r:ℂ)*ax29Bump c d hcd.le r = _
    rw [ax29_bump_eval,Complex.ofReal_mul]
  rw [he,intervalIntegral.integral_ofReal,Complex.ofReal_re]
  rw [intervalIntegral.integral_neg] at hp
  linarith

theorem ax29_retarded_contact_nonlocal (k T : ℝ) (hT : 0<T) (N : ℕ) (c : ℕ → ℂ) :
    ∃ f : SchwartzMap ℝ ℂ, (f : ℝ → ℂ)=ᶠ[𝓝 (0:ℝ)] (fun _ => 0) ∧
      ((awRetardedTensor k+∑ n ∈ Finset.range N, c n • awContactJet n) f).re<0 := by
  obtain ⟨a,b,f,ha,hab,_,hs,hg,hn⟩ := ax29_retarded_nonzero_short k T hT
  refine ⟨f,hg,?_⟩
  rw [aw_retarded_contact_independent k a b ha hab N c f hs,← aw_retarded_tensor_represents k a b ha hab f hs]
  exact hn

theorem ax29_retarded_not_germ_local (k : ℝ) (N : ℕ) (c : ℕ → ℂ) :
    ¬ ∀ f g : SchwartzMap ℝ ℂ, (f : ℝ → ℂ)=ᶠ[𝓝 (0:ℝ)] (g : ℝ → ℂ) →
      (awRetardedTensor k+∑ n ∈ Finset.range N, c n • awContactJet n) f =
      (awRetardedTensor k+∑ n ∈ Finset.range N, c n • awContactJet n) g := by
  intro h
  obtain ⟨f,hf,hn⟩ := ax29_retarded_contact_nonlocal k 1 (by norm_num) N c
  have he := h f 0 (by
    filter_upwards [hf] with x hx
    simpa using hx)
  rw [map_zero] at he
  rw [he,Complex.zero_re] at hn
  exact (lt_irrefl _ hn)

/-- Full null shell, rather than just a future causal cone. -/
theorem ax29_massless_null (p : avSpaceTime) (hp : avMassSymbol 0 p=0) (ht : 0≤p.ofLp.1) :
    p.ofLp.1=‖p.ofLp.2‖ := by
  unfold avMassSymbol at hp
  have hsq : p.ofLp.1^2=‖p.ofLp.2‖^2 := by linarith
  have he : (p.ofLp.1-‖p.ofLp.2‖)*(p.ofLp.1+‖p.ofLp.2‖)=0 := by nlinarith only [hsq]
  rcases mul_eq_zero.mp he with h | h
  · linarith
  · linarith [norm_nonneg p.ofLp.2]

theorem ax29_massless_ae_null : ∀ᵐ p ∂(avPhysicalShell 0), p.ofLp.1=‖p.ofLp.2‖ := by
  filter_upwards [av_physical_shell_mass 0,av_physical_shell_future 0] with p hp ht
  exact ax29_massless_null p hp ht

/-- Reverse triangle inequality for the temporal minus spatial norm. -/
theorem ax29_null_gap (q p : avSpaceTime) (hp : p.ofLp.1=‖p.ofLp.2‖) :
    |q.ofLp.1-‖q.ofLp.2‖|≤2*‖p-q‖ := by
  have ht := WithLp.norm_fst_le ℝ (p-q)
  have hs := WithLp.norm_snd_le ℝ (p-q)
  change ‖p.ofLp.1-q.ofLp.1‖≤‖p-q‖ at ht
  change ‖p.ofLp.2-q.ofLp.2‖≤‖p-q‖ at hs
  rw [Real.norm_eq_abs] at ht
  have hsp : |‖p.ofLp.2‖-‖q.ofLp.2‖|≤‖p.ofLp.2-q.ofLp.2‖ := by
    rw [abs_le]
    constructor
    · have h := norm_sub_norm_le q.ofLp.2 p.ofLp.2
      rw [norm_sub_rev] at h
      linarith
    · exact norm_sub_norm_le _ _
  have he : q.ofLp.1-‖q.ofLp.2‖ = -(p.ofLp.1-q.ofLp.1)+(‖p.ofLp.2‖-‖q.ofLp.2‖) := by rw [← hp]; ring
  rw [he]
  calc
    _ ≤ |-(p.ofLp.1-q.ofLp.1)|+|‖p.ofLp.2‖-‖q.ofLp.2‖| := abs_add_le _ _
    _ ≤ 2*‖p-q‖ := by rw [abs_neg]; linarith

theorem ax29_null_full_separation (q p : avSpaceTime) (d : ℝ) (hd : 0<d) (hd1 : d≤1)
    (hq : d*‖q‖≤|q.ofLp.1-‖q.ofLp.2‖|) (hp : p.ofLp.1=‖p.ofLp.2‖) :
    (d/8)*(‖q‖+‖p‖)≤‖p-q‖ := by
  have h := ax29_null_gap q p hp
  have ht : ‖p‖≤‖p-q‖+‖q‖ := by
    calc
      ‖p‖=‖(p-q)+q‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  have hmul := mul_le_mul_of_nonneg_left ht hd.le
  have hr := mul_le_mul_of_nonneg_right hd1 (norm_nonneg (p-q))
  nlinarith only [h,hq,hmul,hr,norm_nonneg (p-q)]

theorem ax29_null_localized_rapid (f : SchwartzMap avSpaceTime ℂ) (d : ℝ)
    (hd : 0<d) (hd1 : d≤1) (N : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ q : avSpaceTime, d*‖q‖≤|q.ofLp.1-‖q.ofLp.2‖| →
      ‖avPhysicalVacuum 0 (avLocalizedTest q f)‖≤C*avDecay N q := by
  letI := av_physical_shell_temperate 0
  obtain ⟨C,hC,h⟩ := av_separated_convolution_rapid (avPhysicalShell 0) (FourierTransform.fourier f)
    {q | d*‖q‖≤|q.ofLp.1-‖q.ofLp.2‖|} (d/8) (by linarith) (by linarith)
    (fun q hq => by
      filter_upwards [ax29_massless_ae_null] with p hp
      exact ax29_null_full_separation q p d hd hd1 hq hp) N
  exact ⟨C,hC,fun q hq => by rw [av_localized_vacuum_eval]; exact h q hq⟩

theorem ax29_pair_first_null : ∀ᵐ p ∂(avPairShell 0),
    (avPairFirst p).ofLp.1=‖(avPairFirst p).ofLp.2‖ := by
  unfold avPairShell
  have hs : MeasurableSet {p : avPairSpace | (avPairFirst p).ofLp.1=‖(avPairFirst p).ofLp.2‖} := by
    apply IsClosed.measurableSet
    apply isClosed_eq <;> fun_prop
  apply (ae_map_iff av_pair_embed_continuous.measurable.aemeasurable hs).2
  filter_upwards [ax29_massless_ae_null] with p hp
  simpa only [Set.mem_setOf_eq,av_pair_first] using hp

theorem ax29_pair_null_full_separation (q p : avPairSpace) (d : ℝ) (hd : 0<d) (hd1 : d≤1)
    (hq : d*‖q‖≤|(avPairFirst q).ofLp.1-‖(avPairFirst q).ofLp.2‖|)
    (hp : (avPairFirst p).ofLp.1=‖(avPairFirst p).ofLp.2‖) :
    (d/8)*(‖q‖+‖p‖)≤‖p-q‖ := by
  have h := ax29_null_gap (avPairFirst q) (avPairFirst p) hp
  have h₁ := WithLp.norm_fst_le avSpaceTime (p-q)
  change ‖avPairFirst (p-q)‖≤‖p-q‖ at h₁
  rw [map_sub] at h₁
  have ht : ‖p‖≤‖p-q‖+‖q‖ := by
    calc
      ‖p‖=‖(p-q)+q‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  have hmul := mul_le_mul_of_nonneg_left ht hd.le
  have hr := mul_le_mul_of_nonneg_right hd1 (norm_nonneg (p-q))
  nlinarith only [h,hq,h₁,hmul,hr,norm_nonneg (p-q)]

theorem ax29_pair_null_rapid (f : SchwartzMap avPairSpace ℂ) (d : ℝ)
    (hd : 0<d) (hd1 : d≤1) (N : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ q : avPairSpace, d*‖q‖≤|(avPairFirst q).ofLp.1-‖(avPairFirst q).ofLp.2‖| →
      ‖avPairVacuum 0 (avLocalizedTest q f)‖≤C*avDecay N q := by
  letI := av_pair_shell_temperate 0
  obtain ⟨C,hC,h⟩ := av_separated_convolution_rapid (avPairShell 0) (FourierTransform.fourier f)
    {q | d*‖q‖≤|(avPairFirst q).ofLp.1-‖(avPairFirst q).ofLp.2‖|} (d/8) (by linarith) (by linarith)
    (fun q hq => by
      filter_upwards [ax29_pair_first_null] with p hp
      exact ax29_pair_null_full_separation q p d hd hd1 hq hp) N
  exact ⟨C,hC,fun q hq => by rw [av_pair_localized_eval]; exact h q hq⟩

/-- Multiplication of the localized test commutes with a fixed temperate
conformal weight, hence uniform estimates survive conformal transport. -/
theorem ax29_conformal_localized_commute (g : avSpaceTime → ℂ) (hg : Function.HasTemperateGrowth g)
    (q : avPairSpace) (f : SchwartzMap avPairSpace ℂ) :
    SchwartzMap.smulLeftCLM ℂ (avPairWeight g) (avLocalizedTest q f) =
      avLocalizedTest q (SchwartzMap.smulLeftCLM ℂ (avPairWeight g) f) := by
  ext x
  unfold avLocalizedTest
  simp only [SchwartzMap.smulLeftCLM_apply_apply (av_pair_weight_temperate g hg),
    SchwartzMap.smulLeftCLM_apply_apply (av_local_phase_temperate q),smul_eq_mul]
  ring

theorem ax29_conformal_null_rapid (g : avSpaceTime → ℂ) (hg : Function.HasTemperateGrowth g)
    (f : SchwartzMap avPairSpace ℂ) (d : ℝ) (hd : 0<d) (hd1 : d≤1) (N : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ q : avPairSpace, d*‖q‖≤|(avPairFirst q).ofLp.1-‖(avPairFirst q).ofLp.2‖| →
      ‖avPairConformal g (avPairVacuum 0) (avLocalizedTest q f)‖≤C*avDecay N q := by
  obtain ⟨C,hC,h⟩ := ax29_pair_null_rapid (SchwartzMap.smulLeftCLM ℂ (avPairWeight g) f) d hd hd1 N
  exact ⟨C,hC,fun q hq => by rw [av_pair_conformal_eval,ax29_conformal_localized_commute g hg]; exact h q hq⟩

theorem ax29_conformal_antidiagonal_rapid (m : ℝ) (g : avSpaceTime → ℂ) (hg : Function.HasTemperateGrowth g)
    (f : SchwartzMap avPairSpace ℂ) (d : ℝ) (hd : 0<d) (hd1 : d≤1) (N : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ q : avPairSpace, d*‖q‖≤‖avPairFirst q+avPairSecond q‖ →
      ‖avPairConformal g (avPairVacuum m) (avLocalizedTest q f)‖≤C*avDecay N q := by
  obtain ⟨C,hC,h⟩ := av_pair_localized_rapid m (SchwartzMap.smulLeftCLM ℂ (avPairWeight g) f) d hd hd1 N
  exact ⟨C,hC,fun q hq => by rw [av_pair_conformal_eval,ax29_conformal_localized_commute g hg]; exact h q hq⟩

end AX29Closure

section AX29Integrated
open scoped SchwartzMap LinearPMap

/-- A positive rescaling of the actual response preserves the short-time
nonlocal witness; a nonzero complex rescaling cannot remove it. -/
theorem ax29_normalized_response_nonlocal (k T : ℝ) (hT : 0<T) (b : ℂ) (hb : b≠0)
    (N : ℕ) (c : ℕ → ℂ) :
    ∃ f : SchwartzMap ℝ ℂ, (f : ℝ → ℂ)=ᶠ[𝓝 (0:ℝ)] (fun _ => 0) ∧
      (b • awRetardedTensor k+∑ n ∈ Finset.range N, c n • awContactJet n) f≠0 := by
  obtain ⟨a,d,f,ha,had,_,hs,hg,hn⟩ := ax29_retarded_nonzero_short k T hT
  refine ⟨f,hg,?_⟩
  have hzero : (∑ n ∈ Finset.range N, c n • awContactJet n) f=0 := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      change ((∑ n ∈ Finset.range N, c n • awContactJet n) : TemperedDistribution ℝ ℂ) f+c N • awContactJet N f=0
      rw [ih,aw_contact_jet_separated N f a d ha hs,smul_zero,add_zero]
  change b*awRetardedTensor k f+(∑ n ∈ Finset.range N, c n • awContactJet n) f≠0
  rw [hzero,add_zero]
  apply mul_ne_zero hb
  intro he
  rw [he,Complex.zero_re] at hn
  exact lt_irrefl _ hn

theorem ax29_contact_sum_causal (N : ℕ) (c : ℕ → ℂ) :
    awCausal (∑ n ∈ Finset.range N, c n • awContactJet n) := by
  induction N with
  | zero => intro f _; simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    exact aw_causal_add _ _ ih (aw_causal_smul _ _ (aw_contact_jet_causal N))

theorem ax29_normalized_response_causal (k : ℝ) (b : ℂ) (N : ℕ) (c : ℕ → ℂ) :
    awCausal (b • awRetardedTensor k+∑ n ∈ Finset.range N, c n • awContactJet n) :=
  aw_causal_add _ _ (aw_causal_smul _ _ (aw_retarded_tensor_causal k)) (ax29_contact_sum_causal N c)

/-- Actual normalized response is causal and cannot be a germ-local operator. -/
theorem ax29_response_joint (k : ℝ) (b : ℂ) (hb : b≠0) (N : ℕ) (c : ℕ → ℂ) :
    awCausal (b • awRetardedTensor k+∑ n ∈ Finset.range N, c n • awContactJet n) ∧
      ¬ ∀ f g : SchwartzMap ℝ ℂ, (f : ℝ → ℂ)=ᶠ[𝓝 (0:ℝ)] (g : ℝ → ℂ) →
        (b • awRetardedTensor k+∑ n ∈ Finset.range N, c n • awContactJet n) f =
        (b • awRetardedTensor k+∑ n ∈ Finset.range N, c n • awContactJet n) g := by
  refine ⟨ax29_normalized_response_causal k b N c,?_⟩
  intro h
  obtain ⟨f,hf,hn⟩ := ax29_normalized_response_nonlocal k 1 (by norm_num) b hb N c
  apply hn
  have he := h f 0 (by
    filter_upwards [hf] with x hx
    simpa using hx)
  simpa only [map_zero] using he

/-- A uniform spectral gap in the timelike direction also excludes the
massless distribution, not just the spacelike and negative-energy directions. -/
theorem ax29_timelike_rapid (f : SchwartzMap avSpaceTime ℂ) (d : ℝ)
    (hd : 0<d) (hd1 : d≤1) (N : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ q : avSpaceTime, d*‖q‖≤q.ofLp.1-‖q.ofLp.2‖ →
      ‖avPhysicalVacuum 0 (avLocalizedTest q f)‖≤C*avDecay N q := by
  obtain ⟨C,hC,h⟩ := ax29_null_localized_rapid f d hd hd1 N
  exact ⟨C,hC,fun q hq => h q (le_trans hq (le_abs_self _))⟩

/-- A joint all-order exclusion for the two-event conformally weighted
distribution: every direction uniformly away from either constraint decays. -/
theorem ax29_conformal_joint_rapid (g : avSpaceTime → ℂ) (hg : Function.HasTemperateGrowth g)
    (f : SchwartzMap avPairSpace ℂ) (d : ℝ) (hd : 0<d) (hd1 : d≤1) (N : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ q : avPairSpace,
      (d*‖q‖≤|(avPairFirst q).ofLp.1-‖(avPairFirst q).ofLp.2‖| ∨
       d*‖q‖≤‖avPairFirst q+avPairSecond q‖) →
      ‖avPairConformal g (avPairVacuum 0) (avLocalizedTest q f)‖≤C*avDecay N q := by
  obtain ⟨A,hA,ha⟩ := ax29_conformal_null_rapid g hg f d hd hd1 N
  obtain ⟨B,hB,hb⟩ := ax29_conformal_antidiagonal_rapid 0 g hg f d hd hd1 N
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  intro q hq
  rcases hq with hq | hq
  · exact le_trans (ha q hq) (mul_le_mul_of_nonneg_right (by linarith) (av_decay_positive N q).le)
  · exact le_trans (hb q hq) (mul_le_mul_of_nonneg_right (by linarith) (av_decay_positive N q).le)

/-- The true background potential and local spectral obstruction on the
same self-consistent solution, including actual factorization. -/
theorem ax29_background_factor_obstruction (κ η : ℝ) (hκ : 0<κ) (hη : 0<η) :
    ∃ (u z : ℝ → ℝ) (δ : ℝ), 0<δ ∧
      (∀ t∈Set.Ioo (-δ) δ, 0<u t ∧ 0<asG κ*z t^2/u t ∧ asG κ*z t^2/u t<η ∧
        ∀ f : ℝ → ℂ, DifferentiableAt ℝ f t → DifferentiableAt ℝ (deriv f) t →
          atFactorAdj z (atFactorQ z f) t = -deriv (deriv f) t+
            ((deriv (deriv (fun r => Real.sqrt (u r))) t / Real.sqrt (u t):ℝ):ℂ)*f t) ∧
      ∀ W : ℝ → ℂ,
        (∀ t∈Set.Ioo (-δ) δ, ((deriv (deriv (fun r => Real.sqrt (u r))) t / Real.sqrt (u t):ℝ):ℂ)=W t) →
        ∀ n : ℕ, 0<n → ∀ c : ℕ → ℂ, ¬ ∀ t : ℝ, ajValue W (ajStationary n c) t=0 := by
  obtain ⟨_ρ,u,z,δ,_hρ,hδ,hsm,hsol,hno⟩ := ax_smooth_uniform_selfconsistent κ η hκ hη
  have hz (t : ℝ) (ht : t∈Set.Ioo (-δ) δ) : DifferentiableAt ℝ z t :=
    ((hsm 1).2.differentiableOn (by norm_num) t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)
  have hu (t : ℝ) (ht : t∈Set.Ioo (-δ) δ) := (hsol t ht).1
  have hd (t : ℝ) (ht : t∈Set.Ioo (-δ) δ) := (hsol t ht).2.2.2.2.1
  refine ⟨u,z,δ,hδ,?_,?_⟩
  · intro t ht
    exact ⟨hu t ht,(hsol t ht).2.2.1,(hsol t ht).2.2.2.1,
      fun f hf hf' => at_factor_actual_scale u z f _ isOpen_Ioo t ht hu hd (hz t ht) hf hf'⟩
  · intro W hW
    apply hno W
    intro t ht
    have he := av_actual_tensor_potential u z _ isOpen_Ioo t ht hu hd (hz t ht)
    rw [← hW t ht,he]
    unfold apPotential
    push_cast
    ring

end AX29Integrated

/-! AX30: spectral realization, twisted fibers, differential Green identity,
monodromy algebra and Darboux transformation. The inverse spectral theorem
from actual full-line gaps to stationary KdV is not assumed as a Lean axiom. -/
section AX30Spectral
open scoped LinearPMap

noncomputable def ax30Frequency (T θ : ℝ) (n : ℤ) : ℝ := (2*Real.pi*(n:ℝ)+θ)/T
noncomputable def ax30Kinetic (T θ : ℝ) (n : ℤ) : ℝ := (ax30Frequency T θ n)^2
noncomputable def ax30Fiber (T θ : ℝ) [Fact (0<T)]
    (v : Lp ℂ ⊤ (@AddCircle.haarAddCircle T _)) : atSeq ℤ →ₗ.[ℂ] atSeq ℤ :=
  atAddBounded (atDiag (ax30Kinetic T θ)) (atCirclePotential T v)

theorem ax30_fiber_selfadjoint (T θ : ℝ) [Fact (0<T)]
    (v : Lp ℂ ⊤ (@AddCircle.haarAddCircle T _))
    (hv : ∀ᵐ x ∂(@AddCircle.haarAddCircle T _), (starRingEnd ℂ) (v x)=v x) :
    IsSelfAdjoint (ax30Fiber T θ v) :=
  at_add_bounded_selfadjoint _ _ (at_diag_selfadjoint _) (at_circle_potential_symmetric T v hv)

theorem ax30_fiber_closed (T θ : ℝ) [Fact (0<T)]
    (v : Lp ℂ ⊤ (@AddCircle.haarAddCircle T _))
    (hv : ∀ᵐ x ∂(@AddCircle.haarAddCircle T _), (starRingEnd ℂ) (v x)=v x) :
    (ax30Fiber T θ v).IsClosed := (ax30_fiber_selfadjoint T θ v hv).isClosed

theorem ax30_fiber_dense (T θ : ℝ) [Fact (0<T)]
    (v : Lp ℂ ⊤ (@AddCircle.haarAddCircle T _)) :
    Dense ((ax30Fiber T θ v).domain : Set (atSeq ℤ)) := at_diag_dense _

theorem ax30_fiber_domain (T θ : ℝ) [Fact (0<T)]
    (v : Lp ℂ ⊤ (@AddCircle.haarAddCircle T _)) (x : atSeq ℤ) :
    x∈(ax30Fiber T θ v).domain ↔ Memℓp (fun n => (ax30Kinetic T θ n:ℂ)*x n) 2 := Iff.rfl

theorem ax30_fiber_action (T θ : ℝ) [Fact (0<T)]
    (v : Lp ℂ ⊤ (@AddCircle.haarAddCircle T _)) (x : (ax30Fiber T θ v).domain) (n : ℤ) :
    ax30Fiber T θ v x n=(ax30Kinetic T θ n:ℂ)*x.val n+atCirclePotential T v x.val n := rfl

theorem ax30_fiber_single_domain (T θ : ℝ) [Fact (0<T)]
    (v : Lp ℂ ⊤ (@AddCircle.haarAddCircle T _)) (n : ℤ) (c : ℂ) :
    lp.single (E:=fun _ : ℤ => ℂ) 2 n c∈(ax30Fiber T θ v).domain := at_diag_single_mem _ _ _

theorem ax30_periodic_fiber (T : ℝ) [Fact (0<T)]
    (v : Lp ℂ ⊤ (@AddCircle.haarAddCircle T _)) : ax30Fiber T 0 v=atCircleSchrodinger T v := by
  have he : ax30Kinetic T 0=(fun n : ℤ => (2*Real.pi*(n:ℝ)/T)^2) := by
    funext n
    simp [ax30Kinetic,ax30Frequency]
  unfold ax30Fiber atCircleSchrodinger
  rw [he]

theorem ax30_frequency_shift (T θ : ℝ) (n j : ℤ) :
    ax30Frequency T (θ+2*Real.pi*(j:ℝ)) n=ax30Frequency T θ (n+j) := by
  unfold ax30Frequency
  push_cast
  ring

theorem ax30_kinetic_shift (T θ : ℝ) (n j : ℤ) :
    ax30Kinetic T (θ+2*Real.pi*(j:ℝ)) n=ax30Kinetic T θ (n+j) := by
  unfold ax30Kinetic
  rw [ax30_frequency_shift]

theorem ax30_kinetic_reflection (T θ : ℝ) (n : ℤ) :
    ax30Kinetic T (-θ) (-n)=ax30Kinetic T θ n := by
  unfold ax30Kinetic ax30Frequency
  push_cast
  ring

theorem ax30_kinetic_nonnegative (T θ : ℝ) (n : ℤ) : 0≤ax30Kinetic T θ n := sq_nonneg _

theorem ax30_free_nonreal_resolvent (T θ : ℝ) (ζ : ℂ) (hζ : ζ.im≠0) :
    Function.Bijective (fun x : (atDiag (ax30Kinetic T θ)).domain =>
      atDiag (ax30Kinetic T θ) x-ζ • x.val) := at_diag_nonreal_resolvent _ _ hζ

theorem ax30_free_negative_resolvent (T θ E : ℝ) (hE : E<0) :
    Function.Bijective (fun x : (atDiag (ax30Kinetic T θ)).domain =>
      atDiag (ax30Kinetic T θ) x-(E:ℂ) • x.val) := by
  have hsep (i : ℤ) : -E≤‖(ax30Kinetic T θ i:ℂ)-(E:ℂ)‖ := by
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    rw [abs_of_nonneg (by linarith [ax30_kinetic_nonnegative T θ i])]
    linarith [ax30_kinetic_nonnegative T θ i]
  refine ⟨at_diag_resolvent_injective _ _ (fun i hi => ?_),at_diag_resolvent_surjective _ _ (-E) (by linarith) hsep⟩
  have h := hsep i
  rw [hi,norm_zero] at h
  linarith

/-- Equivalent weighted sequence domains for every real twist. -/
theorem ax30_twisted_domain_inclusion (T θ φ : ℝ) (_hT : T≠0) (x : atSeq ℤ)
    (hx : Memℓp (fun n => (ax30Kinetic T θ n:ℂ)*x n) 2) :
    Memℓp (fun n => (ax30Kinetic T φ n:ℂ)*x n) 2 := by
  let C : ℝ := 2*((φ-θ)/T)^2
  have hbound (n : ℤ) : ax30Kinetic T φ n≤2*ax30Kinetic T θ n+C := by
    have he : ax30Frequency T φ n=ax30Frequency T θ n+(φ-θ)/T := by
      unfold ax30Frequency
      ring
    unfold ax30Kinetic
    rw [he]
    dsimp [C]
    nlinarith [sq_nonneg (ax30Frequency T θ n-(φ-θ)/T)]
  have hsum := (hx.const_mul (2:ℂ)).add ((lp.memℓp x).const_mul (C:ℂ))
  apply hsum.mono'
  intro n
  change ‖(ax30Kinetic T φ n:ℂ)*x n‖≤‖(2:ℂ)*((ax30Kinetic T θ n:ℂ)*x n)+(C:ℂ)*x n‖
  rw [show (2:ℂ)*((ax30Kinetic T θ n:ℂ)*x n)+(C:ℂ)*x n =
    ((2*ax30Kinetic T θ n+C:ℝ):ℂ)*x n by push_cast; ring]
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  have hC : 0≤C := by dsimp [C]; positivity
  rw [abs_of_nonneg (ax30_kinetic_nonnegative T φ n),abs_of_nonneg (by linarith [ax30_kinetic_nonnegative T θ n])]
  exact mul_le_mul_of_nonneg_right (hbound n) (norm_nonneg _)

theorem ax30_twisted_domain_eq (T θ φ : ℝ) (hT : T≠0) :
    (atDiag (ax30Kinetic T θ)).domain=(atDiag (ax30Kinetic T φ)).domain := by
  ext x
  exact ⟨ax30_twisted_domain_inclusion T θ φ hT x,ax30_twisted_domain_inclusion T φ θ hT x⟩

/-- Wronskian and exact differential Green identity for actual solutions. -/
noncomputable def ax30Wronskian (f g : ℝ → ℂ) (t : ℝ) : ℂ := f t*deriv g t-deriv f t*g t

theorem ax30_wronskian_derivative (f g : ℝ → ℂ) (t : ℝ)
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t)
    (hf' : DifferentiableAt ℝ (deriv f) t) (hg' : DifferentiableAt ℝ (deriv g) t) :
    HasDerivAt (ax30Wronskian f g) (f t*deriv (deriv g) t-deriv (deriv f) t*g t) t := by
  apply ((hf.hasDerivAt.mul hg'.hasDerivAt).sub (hf'.hasDerivAt.mul hg.hasDerivAt)).congr_deriv
  ring

theorem ax30_green_identity (V f g : ℝ → ℂ) (t : ℝ)
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t)
    (hf' : DifferentiableAt ℝ (deriv f) t) (hg' : DifferentiableAt ℝ (deriv g) t) :
    HasDerivAt (ax30Wronskian f g) (atL V f t*g t-f t*atL V g t) t := by
  apply (ax30_wronskian_derivative f g t hf hg hf' hg').congr_deriv
  unfold atL
  change _ = (-deriv (deriv f) t+V t*f t)*g t-f t*(-deriv (deriv g) t+V t*g t)
  ring

theorem ax30_wronskian_solutions (V f g : ℝ → ℂ) (E F : ℂ) (t : ℝ)
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t)
    (hf' : DifferentiableAt ℝ (deriv f) t) (hg' : DifferentiableAt ℝ (deriv g) t)
    (he : atL V f t=E*f t) (hF : atL V g t=F*g t) :
    HasDerivAt (ax30Wronskian f g) ((E-F)*f t*g t) t := by
  apply (ax30_green_identity V f g t hf hg hf' hg').congr_deriv
  rw [he,hF]
  ring

theorem ax30_wronskian_constant (V f g : ℝ → ℂ) (E : ℂ)
    (hf : atSmooth f) (hg : atSmooth g)
    (he : ∀ t, atL V f t=E*f t) (hF : ∀ t, atL V g t=E*g t) (s t : ℝ) :
    ax30Wronskian f g s=ax30Wronskian f g t := by
  have hd (r : ℝ) : HasDerivAt (ax30Wronskian f g) 0 r := by
    have h := ax30_wronskian_solutions V f g E E r
      (at_smooth_all_jets f hf 0 r) (at_smooth_all_jets g hg 0 r)
      (at_smooth_all_jets f hf 1 r) (at_smooth_all_jets g hg 1 r) (he r) (hF r)
    simpa using h
  exact is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt) (fun r => (hd r).deriv) s t

theorem ax30_wronskian_antisymmetric (f g : ℝ → ℂ) (t : ℝ) :
    ax30Wronskian f g t= -ax30Wronskian g f t := by unfold ax30Wronskian; ring

/-- Actual fundamental solutions yield a unimodular endpoint matrix. -/
theorem ax30_monodromy_unimodular (V f g : ℝ → ℂ) (E : ℂ) (T : ℝ)
    (hf : atSmooth f) (hg : atSmooth g)
    (he : ∀ t, atL V f t=E*f t) (hF : ∀ t, atL V g t=E*g t)
    (h0 : f 0=1) (h1 : deriv f 0=0) (h2 : g 0=0) (h3 : deriv g 0=1) :
    f T*deriv g T-g T*deriv f T=1 := by
  have h := ax30_wronskian_constant V f g E hf hg he hF T 0
  unfold ax30Wronskian at h
  rw [h0,h1,h2,h3] at h
  simpa [mul_comm] using h

/-- Characteristic polynomial of a unimodular two-by-two transfer map. -/
theorem ax30_floquet_characteristic (a b c d lam : ℂ) (h : a*d-b*c=1) :
    (a-lam)*(d-lam)-b*c=lam^2-(a+d)*lam+1 := by linear_combination h

theorem ax30_floquet_multiplier_nonzero (a b c d lam : ℂ) (h : a*d-b*c=1)
    (hlam : (a-lam)*(d-lam)-b*c=0) : lam≠0 := by
  intro hz
  subst lam
  simp at hlam
  have hz : (1:ℂ)=0 := by linear_combination hlam-h
  exact one_ne_zero hz

theorem ax30_floquet_reciprocal (a b c d lam : ℂ) (h : a*d-b*c=1)
    (hlam : (a-lam)*(d-lam)-b*c=0) : (a-lam⁻¹)*(d-lam⁻¹)-b*c=0 := by
  have hn := ax30_floquet_multiplier_nonzero a b c d lam h hlam
  rw [ax30_floquet_characteristic _ _ _ _ _ h] at hlam ⊢
  field_simp [hn]
  linear_combination hlam

theorem ax30_floquet_trace (a b c d lam : ℂ) (h : a*d-b*c=1)
    (hlam : (a-lam)*(d-lam)-b*c=0) : a+d=lam+lam⁻¹ := by
  have hn := ax30_floquet_multiplier_nonzero a b c d lam h hlam
  rw [ax30_floquet_characteristic _ _ _ _ _ h] at hlam
  field_simp [hn]
  linear_combination -hlam

theorem ax30_floquet_eigen_characteristic (a b c d lam x y : ℂ)
    (hxy : x≠0 ∨ y≠0) (hx : a*x+b*y=lam*x) (hy : c*x+d*y=lam*y) :
    (a-lam)*(d-lam)-b*c=0 := by
  rcases hxy with hx0 | hy0
  · have h : ((a-lam)*(d-lam)-b*c)*x=0 := by linear_combination (d-lam)*hx-b*hy
    exact (mul_eq_zero.mp h).resolve_right hx0
  · have h : ((a-lam)*(d-lam)-b*c)*y=0 := by linear_combination (a-lam)*hy-c*hx
    exact (mul_eq_zero.mp h).resolve_right hy0

theorem ax30_floquet_characteristic_eigen (a b c d lam : ℂ)
    (hlam : (a-lam)*(d-lam)-b*c=0) :
    ∃ x y : ℂ, (x≠0 ∨ y≠0) ∧ a*x+b*y=lam*x ∧ c*x+d*y=lam*y := by
  by_cases hb : b=0
  · by_cases ha : a=lam
    · by_cases hc : c=0
      · exact ⟨1,0,Or.inl one_ne_zero,by simp [ha],by simp [hc]⟩
      · refine ⟨d-lam,-c,Or.inr (neg_ne_zero.mpr hc),?_,?_⟩
        · rw [ha,hb]; ring
        · ring
    · have hd : d=lam := by
        rw [hb,zero_mul,sub_zero] at hlam
        exact sub_eq_zero.mp ((mul_eq_zero.mp hlam).resolve_left (sub_ne_zero.mpr ha))
      exact ⟨0,1,Or.inr one_ne_zero,by simp [hb],by simp [hd]⟩
  · refine ⟨b,lam-a,Or.inl hb,?_,?_⟩
    · ring
    · linear_combination -hlam

theorem ax30_floquet_unit_trace_bound (a b c d lam : ℂ) (h : a*d-b*c=1)
    (hlam : (a-lam)*(d-lam)-b*c=0) (hu : ‖lam‖=1) : ‖a+d‖≤2 := by
  rw [ax30_floquet_trace a b c d lam h hlam]
  calc
    ‖lam+lam⁻¹‖≤‖lam‖+‖lam⁻¹‖ := norm_add_le _ _
    _=2 := by rw [norm_inv,hu]; norm_num

theorem ax30_real_band_root (D : ℝ) (hD : |D|≤2) :
    ∃ lam : ℂ, ‖lam‖=1 ∧ lam^2-(D:ℂ)*lam+1=0 := by
  have hb := abs_le.mp hD
  have hs : 0≤1-(D/2)^2 := by nlinarith [mul_nonneg (show 0≤2-D by linarith) (show 0≤2+D by linarith)]
  let y := Real.sqrt (1-(D/2)^2)
  have hy : y^2=1-(D/2)^2 := Real.sq_sqrt hs
  let lam : ℂ := ⟨D/2,y⟩
  refine ⟨lam,?_,?_⟩
  · have h : ‖lam‖^2=1 := by
      rw [← Complex.normSq_eq_norm_sq]
      change (D/2)*(D/2)+y*y=1
      nlinarith
    nlinarith [norm_nonneg lam]
  · apply Complex.ext <;> simp [lam,Complex.mul_re,Complex.mul_im,pow_two] <;> nlinarith

/-- Boundary form vanishes under a common unitary Floquet twist. -/
theorem ax30_twisted_boundary_form (a b c d lam : ℂ) (hu : (starRingEnd ℂ) lam*lam=1) :
    (starRingEnd ℂ) (lam*a)*(lam*d)-(starRingEnd ℂ) (lam*b)*(lam*c)=
      (starRingEnd ℂ) a*d-(starRingEnd ℂ) b*c := by
  simp only [map_mul]
  linear_combination ((starRingEnd ℂ) a*d-(starRingEnd ℂ) b*c)*hu

/-- Polynomial resolvent identity for a product of two actual solutions. -/
theorem ax30_squared_eigenfunction_first_integral (f g df dg V E : ℂ) :
    (df*g+f*dg)^2-2*(f*g)*(2*(V-E)*f*g+2*df*dg)+4*(V-E)*(f*g)^2 =
      (f*dg-df*g)^2 := by ring

theorem ax30_product_first_derivative (f g : ℝ → ℂ) (t : ℝ)
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    HasDerivAt (fun r => f r*g r) (deriv f t*g t+f t*deriv g t) t := by
  apply (hf.hasDerivAt.mul hg.hasDerivAt).congr_deriv
  ring

theorem ax30_product_second_derivative (V f g : ℝ → ℂ) (E : ℂ) (t : ℝ)
    (hf : atSmooth f) (hg : atSmooth g)
    (he : atL V f t=E*f t) (hF : atL V g t=E*g t) :
    HasDerivAt (deriv (fun r => f r*g r))
      (2*(V t-E)*f t*g t+2*deriv f t*deriv g t) t := by
  have hfe : deriv (deriv f) t=(V t-E)*f t := by
    change -deriv (deriv f) t+V t*f t=E*f t at he
    linear_combination -he
  have hge : deriv (deriv g) t=(V t-E)*g t := by
    change -deriv (deriv g) t+V t*g t=E*g t at hF
    linear_combination -hF
  have heq : deriv (fun r => f r*g r)=(fun r => deriv f r*g r+f r*deriv g r) := by
    funext r
    exact (ax30_product_first_derivative f g r (at_smooth_all_jets f hf 0 r) (at_smooth_all_jets g hg 0 r)).deriv
  rw [heq]
  apply (((at_smooth_all_jets f hf 1 t).hasDerivAt.mul (at_smooth_all_jets g hg 0 t).hasDerivAt).add
    ((at_smooth_all_jets f hf 0 t).hasDerivAt.mul (at_smooth_all_jets g hg 1 t).hasDerivAt)).congr_deriv
  simp only [agActual]
  rw [hfe,hge]
  ring

theorem ax30_product_third_derivative (V f g : ℝ → ℂ) (E : ℂ) (t : ℝ)
    (hV : atSmooth V) (hf : atSmooth f) (hg : atSmooth g)
    (he : ∀ r, atL V f r=E*f r) (hF : ∀ r, atL V g r=E*g r) :
    HasDerivAt (deriv (deriv (fun r => f r*g r)))
      (4*(V t-E)*(deriv f t*g t+f t*deriv g t)+2*deriv V t*f t*g t) t := by
  have heq : deriv (deriv (fun r => f r*g r))=(fun r => 2*(V r-E)*f r*g r+2*deriv f r*deriv g r) := by
    funext r
    exact (ax30_product_second_derivative V f g E r hf hg (he r) (hF r)).deriv
  have hfe := he t
  have hge := hF t
  change -deriv (deriv f) t+V t*f t=E*f t at hfe
  change -deriv (deriv g) t+V t*g t=E*g t at hge
  rw [heq]
  have hdV := (at_smooth_all_jets V hV 0 t).hasDerivAt.sub_const E
  have hdf := (at_smooth_all_jets f hf 0 t).hasDerivAt
  have hdg := (at_smooth_all_jets g hg 0 t).hasDerivAt
  have hdf' := (at_smooth_all_jets f hf 1 t).hasDerivAt
  have hdg' := (at_smooth_all_jets g hg 1 t).hasDerivAt
  apply ((((hdV.const_mul 2).mul hdf).mul hdg).add ((hdf'.const_mul 2).mul hdg')).congr_deriv
  simp only [agActual, Pi.mul_apply]
  linear_combination -2*deriv g t*hfe-2*deriv f t*hge

theorem ax30_actual_product_resolvent (V f g : ℝ → ℂ) (E : ℂ) (t : ℝ)
    (hf : atSmooth f) (hg : atSmooth g) (he : atL V f t=E*f t) (hF : atL V g t=E*g t) :
    (deriv (fun r => f r*g r) t)^2-2*(f t*g t)*deriv (deriv (fun r => f r*g r)) t+
      4*(V t-E)*(f t*g t)^2=(ax30Wronskian f g t)^2 := by
  rw [(ax30_product_first_derivative f g t (at_smooth_all_jets f hf 0 t) (at_smooth_all_jets g hg 0 t)).deriv,
      (ax30_product_second_derivative V f g E t hf hg he hF).deriv]
  exact ax30_squared_eigenfunction_first_integral _ _ _ _ _ _

/-- Darboux partner, with signs fixed by the first-order factors. -/
noncomputable def ax30Partner (z : ℝ → ℝ) : ℝ → ℂ := fun t => (z t:ℂ)^2-((deriv z t:ℝ):ℂ)

theorem ax30_reverse_factor (z : ℝ → ℝ) (f : ℝ → ℂ) (t : ℝ)
    (hz : DifferentiableAt ℝ z t) (hf : DifferentiableAt ℝ f t)
    (hf' : DifferentiableAt ℝ (deriv f) t) :
    atFactorQ z (atFactorAdj z f) t=atL (ax30Partner z) f t := by
  have hd := (hf'.hasDerivAt.neg.sub (hz.hasDerivAt.ofReal_comp.mul hf.hasDerivAt)).deriv
  unfold atFactorQ atFactorAdj
  rw [show deriv (fun t => -deriv f t-(z t:ℂ)*f t) t = _ from hd]
  unfold atL ax30Partner
  change _ = -deriv (deriv f) t+((z t:ℂ)^2-((deriv z t:ℝ):ℂ))*f t
  ring

theorem ax30_factor_smooth_adj (z : ℝ → ℝ) (f : ℝ → ℂ)
    (hz : atSmooth (fun r => (z r:ℂ))) (hf : atSmooth f) : atSmooth (atFactorAdj z f) :=
  (at_smooth_deriv f hf).neg.sub (hz.mul hf)

theorem ax30_factor_compact_adj (z : ℝ → ℝ) (f : ℝ → ℂ) (hf : HasCompactSupport f) :
    HasCompactSupport (atFactorAdj z f) := by
  have h : HasCompactSupport ((fun r => (z r:ℂ))*f) := hf.mul_left
  exact hf.deriv.neg.sub h

theorem ax30_darboux_intertwine (z : ℝ → ℝ) (f : ℝ → ℂ)
    (hz : ∀ t, DifferentiableAt ℝ z t) (hzs : atSmooth (fun r => (z r:ℂ))) (hf : atSmooth f) :
    atL (ax30Partner z) (atFactorQ z f)=atFactorQ z (atL (apPotential z 0) f) := by
  have hq := at_factor_smooth_Q z f hzs hf
  have h1 : atFactorAdj z (atFactorQ z f)=atL (apPotential z 0) f := by
    funext t
    exact at_factor_geometric_operator z f t (hz t) (at_smooth_all_jets f hf 0 t) (at_smooth_all_jets f hf 1 t)
  funext t
  rw [← ax30_reverse_factor z (atFactorQ z f) t (hz t) (at_smooth_all_jets _ hq 0 t) (at_smooth_all_jets _ hq 1 t),h1]

end AX30Spectral

section AX30FourierCore
open scoped LinearPMap

noncomputable def ax30Plane (T θ : ℝ) (n : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I*(ax30Frequency T θ n:ℂ)*(t:ℂ))

theorem ax30_plane_derivative (T θ : ℝ) (n : ℤ) (t : ℝ) :
    HasDerivAt (ax30Plane T θ n) (Complex.I*(ax30Frequency T θ n:ℂ)*ax30Plane T θ n t) t := by
  have h := (((hasDerivAt_id t).ofReal_comp).const_mul
    (Complex.I*(ax30Frequency T θ n:ℂ))).cexp
  apply h.congr_deriv
  unfold ax30Plane
  simp only [id_eq, Complex.ofReal_one, mul_one]
  ring

theorem ax30_plane_second (T θ : ℝ) (n : ℤ) (t : ℝ) :
    HasDerivAt (deriv (ax30Plane T θ n)) (-(ax30Kinetic T θ n:ℂ)*ax30Plane T θ n t) t := by
  have he : deriv (ax30Plane T θ n)=(fun r => Complex.I*(ax30Frequency T θ n:ℂ)*ax30Plane T θ n r) :=
    funext (fun r => (ax30_plane_derivative T θ n r).deriv)
  rw [he]
  apply ((ax30_plane_derivative T θ n t).const_mul (Complex.I*(ax30Frequency T θ n:ℂ))).congr_deriv
  unfold ax30Kinetic
  push_cast
  linear_combination ((ax30Frequency T θ n:ℂ)^2*ax30Plane T θ n t)*Complex.I_sq

theorem ax30_plane_free_action (T θ : ℝ) (n : ℤ) (t : ℝ) :
    atL (fun _ => 0) (ax30Plane T θ n) t=(ax30Kinetic T θ n:ℂ)*ax30Plane T θ n t := by
  change -deriv (deriv (ax30Plane T θ n)) t+0*ax30Plane T θ n t=_
  rw [(ax30_plane_second T θ n t).deriv]
  ring

theorem ax30_plane_nonzero (T θ : ℝ) (n : ℤ) (t : ℝ) : ax30Plane T θ n t≠0 :=
  Complex.exp_ne_zero _

theorem ax30_plane_translation (T θ : ℝ) (n : ℤ) (t s : ℝ) :
    ax30Plane T θ n (t+s)=ax30Plane T θ n t*ax30Plane T θ n s := by
  unfold ax30Plane
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem ax30_plane_period_phase (T θ : ℝ) (hT : T≠0) (n : ℤ) :
    ax30Plane T θ n T=Complex.exp (Complex.I*((2*Real.pi*(n:ℝ)+θ:ℝ):ℂ)) := by
  unfold ax30Plane ax30Frequency
  congr 1
  push_cast
  have hc : (T:ℂ)≠0 := by exact_mod_cast hT
  field_simp [hc]

theorem ax30_plane_boundary (T θ : ℝ) (hT : T≠0) (n : ℤ) (t : ℝ) :
    ax30Plane T θ n (t+T)=ax30Plane T θ n t*Complex.exp (Complex.I*((2*Real.pi*(n:ℝ)+θ:ℝ):ℂ)) := by
  rw [ax30_plane_translation,ax30_plane_period_phase T θ hT]

theorem ax30_plane_derivative_boundary (T θ : ℝ) (hT : T≠0) (n : ℤ) (t : ℝ) :
    deriv (ax30Plane T θ n) (t+T)=deriv (ax30Plane T θ n) t*Complex.exp (Complex.I*((2*Real.pi*(n:ℝ)+θ:ℝ):ℂ)) := by
  rw [(ax30_plane_derivative T θ n (t+T)).deriv,(ax30_plane_derivative T θ n t).deriv,
    ax30_plane_boundary T θ hT]
  ring

/-- Gauge transformation of the actual differential expression by a plane wave. -/
theorem ax30_gauge_first (T θ : ℝ) (n : ℤ) (f : ℝ → ℂ) (t : ℝ)
    (hf : DifferentiableAt ℝ f t) :
    HasDerivAt (fun r => ax30Plane T θ n r*f r)
      (ax30Plane T θ n t*(deriv f t+Complex.I*(ax30Frequency T θ n:ℂ)*f t)) t := by
  apply ((ax30_plane_derivative T θ n t).mul hf.hasDerivAt).congr_deriv
  ring

theorem ax30_gauge_second (T θ : ℝ) (n : ℤ) (f : ℝ → ℂ) (t : ℝ)
    (hf : atSmooth f) :
    HasDerivAt (deriv (fun r => ax30Plane T θ n r*f r))
      (ax30Plane T θ n t*(deriv (deriv f) t+2*Complex.I*(ax30Frequency T θ n:ℂ)*deriv f t-
        (ax30Kinetic T θ n:ℂ)*f t)) t := by
  have he : deriv (fun r => ax30Plane T θ n r*f r) =
    (fun r => ax30Plane T θ n r*(deriv f r+Complex.I*(ax30Frequency T θ n:ℂ)*f r)) := by
    funext r
    exact (ax30_gauge_first T θ n f r (at_smooth_all_jets f hf 0 r)).deriv
  rw [he]
  apply ((ax30_plane_derivative T θ n t).mul
    ((at_smooth_all_jets f hf 1 t).hasDerivAt.add
      ((at_smooth_all_jets f hf 0 t).hasDerivAt.const_mul (Complex.I*(ax30Frequency T θ n:ℂ))))).congr_deriv
  unfold ax30Kinetic
  push_cast
  simp only [agActual, Pi.add_apply]
  linear_combination (ax30Plane T θ n t*(ax30Frequency T θ n:ℂ)^2*f t)*Complex.I_sq

theorem ax30_gauge_operator (T θ : ℝ) (n : ℤ) (V f : ℝ → ℂ) (t : ℝ)
    (hf : atSmooth f) :
    atL V (fun r => ax30Plane T θ n r*f r) t = ax30Plane T θ n t*
      (atL V f t-2*Complex.I*(ax30Frequency T θ n:ℂ)*deriv f t+(ax30Kinetic T θ n:ℂ)*f t) := by
  change -deriv (deriv (fun r => ax30Plane T θ n r*f r)) t+V t*(ax30Plane T θ n t*f t)=_
  rw [(ax30_gauge_second T θ n f t hf).deriv]
  change _=ax30Plane T θ n t*((-deriv (deriv f) t+V t*f t)-2*Complex.I*(ax30Frequency T θ n:ℂ)*deriv f t+(ax30Kinetic T θ n:ℂ)*f t)
  ring

/-- All-order normalized KdV coefficient identity in sum form. -/
theorem ax30_stationary_sum (V : ℝ → ℂ) (n : ℕ) (c : ℕ → ℂ) (t : ℝ) :
    ajValue V (ajStationary n c) t = aoF V 1 n t+
      ∑ i ∈ Finset.range (n-1), c (i+1)*aoF V 1 (i+1) t := by
  unfold ajStationary
  rw [aj_value_append,ao_value_flat_range]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact ao_value_scale V (c (i+1)) (ajDiff (ajGD (i+1))) t

/-- If the normalized finite coefficient chain terminates, the existing
EBOT exclusion applies. This statement does not identify actual spectral gaps
with termination; that inverse spectral implication remains external. -/
theorem ax30_no_terminating_extension (κ η : ℝ) (hκ : 0<κ) (hη : 0<η) :
    ∃ (u z : ℝ → ℝ) (δ : ℝ), 0<δ ∧
      (∀ t∈Set.Ioo (-δ) δ, 0<u t ∧ 0<asG κ*z t^2/u t ∧ asG κ*z t^2/u t<η) ∧
      ∀ W : ℝ → ℂ,
        (∀ t∈Set.Ioo (-δ) δ, ((deriv (deriv (fun r => Real.sqrt (u r))) t / Real.sqrt (u t):ℝ):ℂ)=W t) →
        ∀ n : ℕ, 0<n → ∀ c : ℕ → ℂ,
          ¬ ∀ t : ℝ, aoF W 1 n t+∑ i ∈ Finset.range (n-1), c (i+1)*aoF W 1 (i+1) t=0 := by
  obtain ⟨u,z,δ,hδ,hreg,hno⟩ := ax29_background_factor_obstruction κ η hκ hη
  refine ⟨u,z,δ,hδ,fun t ht => ⟨(hreg t ht).1,(hreg t ht).2.1,(hreg t ht).2.2.1⟩,?_⟩
  intro W hW n hn c h
  apply hno W hW n hn c
  intro t
  rw [ax30_stationary_sum]
  exact h t

end AX30FourierCore

section AX30PeriodicDifferential
open scoped LinearPMap

/-- The Fourier isometry reads the actual Fourier coefficients. -/
theorem ax30_fourier_coordinate (T : ℝ) [Fact (0<T)] (f : atCircleL2 T) (n : ℤ) :
    atCircleFourier T f n=fourierCoeff (f : AddCircle T → ℂ) n := by
  unfold atCircleFourier
  exact fourierBasis_repr f n

/-- The differentiated periodic coefficient, with the boundary term
removed by equality of the actual endpoint values. -/
theorem ax30_periodic_derivative_coeff (a b : ℝ) (hab : a<b) (f : ℝ → ℂ) (n : ℤ)
    (hf : atSmooth f) (hper : f b=f a) (hn : n≠0) :
    fourierCoeffOn hab (deriv f) n =
      (2*(Real.pi:ℂ)*Complex.I*(n:ℂ)/((b:ℂ)-(a:ℂ)))*fourierCoeffOn hab f n := by
  have h := fourierCoeffOn_of_hasDerivAt hab hn
    (fun x _ => (at_smooth_all_jets f hf 0 x).hasDerivAt)
    ((at_smooth_deriv f hf).continuous.intervalIntegrable a b)
  simp only [agActual] at h
  rw [hper,sub_self,mul_zero,zero_sub] at h
  have hπ : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
  have hnC : (n:ℂ)≠0 := by exact_mod_cast hn
  have habC : (b:ℂ)-(a:ℂ)≠0 := sub_ne_zero.mpr (by exact_mod_cast (ne_of_gt hab))
  field_simp [hπ,hnC,Complex.I_ne_zero] at h
  field_simp [habC]
  first | linear_combination h | linear_combination -h

theorem ax30_periodic_second_coeff (a b : ℝ) (hab : a<b) (f : ℝ → ℂ) (n : ℤ)
    (hf : atSmooth f) (hper : f b=f a) (hper' : deriv f b=deriv f a) (hn : n≠0) :
    fourierCoeffOn hab (deriv (deriv f)) n =
      -(ax30Kinetic (b-a) 0 n:ℂ)*fourierCoeffOn hab f n := by
  rw [ax30_periodic_derivative_coeff a b hab (deriv f) n (at_smooth_deriv f hf) hper' hn,
    ax30_periodic_derivative_coeff a b hab f n hf hper hn]
  unfold ax30Kinetic ax30Frequency
  push_cast
  have hne : (b:ℂ)-(a:ℂ)≠0 := sub_ne_zero.mpr (by exact_mod_cast (ne_of_gt hab))
  field_simp [hne]
  linear_combination (4*(Real.pi:ℂ)^2*(n:ℂ)^2*fourierCoeffOn hab f n)*Complex.I_sq

/-- For any represented derivative, membership in the maximal Fourier
kinetic domain follows from the actual L² coefficient sequence. -/
theorem ax30_fourier_domain_from_second (T : ℝ) [Fact (0<T)] (f g : atCircleL2 T)
    (h : ∀ n : ℤ, atCircleFourier T g n=(ax30Kinetic T 0 n:ℂ)*atCircleFourier T f n) :
    atCircleFourier T f∈(atDiag (ax30Kinetic T 0)).domain := by
  apply (at_diag_domain_iff _ _).mpr
  have he : (fun n : ℤ => (ax30Kinetic T 0 n:ℂ)*atCircleFourier T f n)=
    (atCircleFourier T g : ℤ → ℂ) := funext (fun n => (h n).symm)
  rw [he]
  exact lp.memℓp _

theorem ax30_fourier_kinetic_from_second (T : ℝ) [Fact (0<T)] (f g : atCircleL2 T)
    (h : ∀ n : ℤ, atCircleFourier T g n=(ax30Kinetic T 0 n:ℂ)*atCircleFourier T f n) :
    atDiag (ax30Kinetic T 0) ⟨atCircleFourier T f,ax30_fourier_domain_from_second T f g h⟩=
      atCircleFourier T g := by
  apply lp.ext
  funext n
  exact (h n).symm

theorem ax30_configuration_action (T : ℝ) [Fact (0<T)]
    (v : Lp ℂ ⊤ (@AddCircle.haarAddCircle T _)) (f g : atCircleL2 T)
    (h : ∀ n : ℤ, atCircleFourier T g n=(ax30Kinetic T 0 n:ℂ)*atCircleFourier T f n) :
    (atCircleFourier T).symm
      (ax30Fiber T 0 v ⟨atCircleFourier T f,ax30_fourier_domain_from_second T f g h⟩)=
        g+atL2Multiply (@AddCircle.haarAddCircle T _) v f := by
  change (atCircleFourier T).symm
    (atDiag (ax30Kinetic T 0) ⟨atCircleFourier T f,ax30_fourier_domain_from_second T f g h⟩+
      atCirclePotential T v (atCircleFourier T f))=_
  rw [ax30_fourier_kinetic_from_second T f g h]
  unfold atCirclePotential
  rw [at_conjugate_bounded_apply]
  simp

end AX30PeriodicDifferential


/-! AX32. Arbitrary normalized Lenard chains and their terminal obstruction.
The implication from finitely many actual spectral gaps to such chains is a
separate inverse spectral problem, not a premise concealed in a definition. -/
section AX32Lenard

noncomputable def ax32Mix (V : ℝ → ℂ) (c : ℕ → ℂ) (j n : ℕ) (t : ℝ) : ℂ :=
  ∑ i ∈ Finset.range (n+1), c (n-i)*aoF V j i t

theorem ax32_mix_derivative (V : ℝ → ℂ) (c : ℕ → ℂ) (j n : ℕ) (t : ℝ)
    (hV : atSmooth V) : HasDerivAt (ax32Mix V c j n) (ax32Mix V c (j+1) n t) t := by
  unfold ax32Mix
  apply HasDerivAt.fun_sum
  intro i _
  exact (ao_f_derivative V j i t (fun k => at_smooth_all_jets V hV k t)).const_mul _

theorem ax32_mix_initial (V : ℝ → ℂ) (c : ℕ → ℂ) (t : ℝ) :
    ax32Mix V c 0 0 t=c 0 := by
  simp [ax32Mix,(ao_f_initial V t).1]

theorem ax32_mix_lenard (V : ℝ → ℂ) (c : ℕ → ℂ) (n : ℕ) (t : ℝ)
    (hV : atSmooth V) :
    ax32Mix V c 1 (n+1) t=ax32Mix V c 3 n t-4*V t*ax32Mix V c 1 n t-
      2*agActual V 1 t*ax32Mix V c 0 n t := by
  unfold ax32Mix
  rw [Finset.sum_range_succ']
  rw [(ao_f_initial V t).2.1,mul_zero,add_zero]
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [show n+1-(i+1)=n-i by omega,
    ao_lenard_all_orders V t (fun k => at_smooth_all_jets V hV k t) i]
  ring

theorem ax32_mix_congr (V : ℝ → ℂ) (c d : ℕ → ℂ) (j n : ℕ) (t : ℝ)
    (h : ∀ k≤n, c k=d k) : ax32Mix V c j n t=ax32Mix V d j n t := by
  unfold ax32Mix
  apply Finset.sum_congr rfl
  intro i _
  rw [h (n-i) (Nat.sub_le _ _)]

theorem ax32_mix_update (V : ℝ → ℂ) (c : ℕ → ℂ) (n : ℕ) (a : ℂ) (t : ℝ) :
    ax32Mix V (Function.update c n (c n+a)) 0 n t=ax32Mix V c 0 n t+a := by
  unfold ax32Mix
  rw [Finset.sum_range_succ',Finset.sum_range_succ']
  simp only [Nat.sub_zero,Function.update_self,(ao_f_initial V t).1,mul_one]
  have he : (∑ i ∈ Finset.range n, Function.update c n (c n+a) (n-(i+1))*aoF V 0 (i+1) t)=
      ∑ i ∈ Finset.range n, c (n-(i+1))*aoF V 0 (i+1) t := by
    apply Finset.sum_congr rfl
    intro i hi
    have hn := Finset.mem_range.mp hi
    rw [Function.update_of_ne (show n-(i+1)≠n by omega)]
  rw [he]
  ring

/-- Finite chains of actual smooth coefficients with the Lenard recurrence. -/
def ax32Chain (V : ℝ → ℂ) (F : ℕ → ℝ → ℂ) (N : ℕ) : Prop :=
  (∀ t, F 0 t=1) ∧ (∀ k≤N, atSmooth (F k)) ∧
    ∀ k<N, ∀ t, agActual (F (k+1)) 1 t=agActual (F k) 3 t-
      4*V t*agActual (F k) 1 t-2*agActual V 1 t*F k t

theorem ax32_mix_jets (V : ℝ → ℂ) (c : ℕ → ℂ) (n j : ℕ) (hV : atSmooth V) :
    agActual (ax32Mix V c 0 n) j=ax32Mix V c j n := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change deriv (agActual (ax32Mix V c 0 n) j)=_
    rw [ih]
    funext t
    exact (ax32_mix_derivative V c j n t hV).deriv

/-- The integration constants are genuine constants, not functions of time. -/
theorem ax32_chain_normalization (V : ℝ → ℂ) (F : ℕ → ℝ → ℂ) (N : ℕ)
    (hV : atSmooth V) (hF : ax32Chain V F N) :
    ∃ c : ℕ → ℂ, c 0=1 ∧ ∀ k≤N, F k=ax32Mix V c 0 k := by
  induction N with
  | zero =>
    refine ⟨fun _ => 1,rfl,?_⟩
    intro k hk
    have he : k=0 := by omega
    subst k
    funext t
    rw [ax32_mix_initial,hF.1]
  | succ N ih =>
    have hp : ax32Chain V F N := ⟨hF.1,fun k hk => hF.2.1 k (by omega),
      fun k hk => hF.2.2 k (by omega)⟩
    obtain ⟨c,hc,hrep⟩ := ih hp
    have hprev := hrep N le_rfl
    have hd (t : ℝ) : HasDerivAt (fun r => F (N+1) r-ax32Mix V c 0 (N+1) r) 0 t := by
      have hrec := hF.2.2 N (by omega) t
      rw [hprev,ax32_mix_jets V c N 3 hV,ax32_mix_jets V c N 1 hV] at hrec
      have he := ax32_mix_lenard V c N t hV
      have hder := at_jet_derivative (F (N+1)) 0 t (at_smooth_all_jets _ (hF.2.1 _ le_rfl) 0 t)
      apply (hder.sub (ax32_mix_derivative V c 0 (N+1) t hV)).congr_deriv
      change agActual (F (N+1)) 1 t-ax32Mix V c 1 (N+1) t=0
      rw [hrec,he]
      ring
    let a := F (N+1) 0-ax32Mix V c 0 (N+1) 0
    have ha (t : ℝ) : F (N+1) t-ax32Mix V c 0 (N+1) t=a :=
      is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt) (fun r => (hd r).deriv) t 0
    let d := Function.update c (N+1) (c (N+1)+a)
    refine ⟨d,?_,?_⟩
    · dsimp [d]
      rw [Function.update_of_ne (by omega : 0≠N+1),hc]
    · intro k hk
      by_cases he : k=N+1
      · subst k
        funext t
        dsimp only [d]
        rw [ax32_mix_update]
        linear_combination ha t
      · have hk' : k≤N := by omega
        rw [hrep k hk']
        funext t
        apply ax32_mix_congr
        intro i hi
        dsimp [d]
        rw [Function.update_of_ne (by omega : i≠N+1)]

theorem ax32_mix_stationary (V : ℝ → ℂ) (c : ℕ → ℂ) (n : ℕ) (hn : 0<n)
    (hc : c 0=1) (t : ℝ) : ax32Mix V c 1 n t=ajValue V (ajStationary n (fun i => c (n-i))) t := by
  rw [ax30_stationary_sum]
  unfold ax32Mix
  rw [Finset.sum_range_succ, Nat.sub_self,hc,one_mul]
  have hnEq : n = (n-1)+1 := by omega
  have hs : (∑ i ∈ Finset.range n, c (n-i)*aoF V 1 i t) =
      (∑ i ∈ Finset.range (n-1), c (n-(i+1))*aoF V 1 (i+1) t) := by
    conv_lhs => rw [show Finset.range n = Finset.range ((n-1)+1) by rw [← hnEq], Finset.sum_range_succ']
    rw [(ao_f_initial V t).2.1,mul_zero,add_zero]
  rw [hs]
  ring

/-- A terminating smooth normalized chain necessarily gives a stationary KdV equation. -/
theorem ax32_chain_terminal_stationary (V : ℝ → ℂ) (F : ℕ → ℝ → ℂ) (n : ℕ)
    (hn : 0<n) (hV : atSmooth V) (hF : ax32Chain V F n)
    (hz : ∀ t, agActual (F n) 1 t=0) :
    ∃ c : ℕ → ℂ, ∀ t, ajValue V (ajStationary n c) t=0 := by
  obtain ⟨c,hc,hr⟩ := ax32_chain_normalization V F n hV hF
  refine ⟨fun i => c (n-i),fun t => ?_⟩
  rw [← ax32_mix_stationary V c n hn hc t,← ax32_mix_jets V c n 1 hV,← hr n le_rfl]
  exact hz t

/-- No global smooth normalized terminating chain extends the actual weak-backreaction potential. -/
theorem ax32_background_no_chain (κ η : ℝ) (hκ : 0<κ) (hη : 0<η) :
    ∃ (u z : ℝ → ℝ) (δ : ℝ), 0<δ ∧
      (∀ t∈Set.Ioo (-δ) δ, 0<u t ∧ 0<asG κ*z t^2/u t ∧ asG κ*z t^2/u t<η) ∧
      ∀ W : ℝ → ℂ, atSmooth W →
        (∀ t∈Set.Ioo (-δ) δ, ((deriv (deriv (fun r => Real.sqrt (u r))) t / Real.sqrt (u t):ℝ):ℂ)=W t) →
        ∀ (n : ℕ) (F : ℕ → ℝ → ℂ), 0<n → ax32Chain W F n →
          ¬ ∀ t, agActual (F n) 1 t=0 := by
  obtain ⟨u,z,δ,hδ,hreg,hno⟩ := ax29_background_factor_obstruction κ η hκ hη
  refine ⟨u,z,δ,hδ,fun t ht => ⟨(hreg t ht).1,(hreg t ht).2.1,(hreg t ht).2.2.1⟩,?_⟩
  intro W hW he n F hn hF hz
  obtain ⟨c,hc⟩ := ax32_chain_terminal_stationary W F n hn hW hF hz
  exact hno W he n hn c hc

end AX32Lenard

/-! AX33. Compact Fourier resolvents, bounded perturbations and polynomial
Green numerators. These results distinguish the actual Hilbert-space inverse
from a formal differential resolvent, and the polynomial Green hypothesis
from the spectral statement about finitely many open gaps. -/
section AX33CompactResolvent
open scoped LinearPMap

noncomputable def ax33Multiplier {ι : Type*} (m : ι → ℂ) (C : ℝ)
    (hC : 0≤C) (hm : ∀ i, ‖m i‖≤C) : atSeq ι →L[ℂ] atSeq ι :=
  ({ toFun := fun x => ⟨fun i => m i*x i, by
       apply ((lp.memℓp x).const_mul (C:ℂ)).mono'
       intro i
       rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hC]
       exact mul_le_mul_of_nonneg_right (hm i) (norm_nonneg _)⟩
     map_add' := by
       intro x y
       apply lp.ext
       funext i
       change m i*(x i+y i)=m i*x i+m i*y i
       ring
     map_smul' := by
       intro c x
       apply lp.ext
       funext i
       change m i*(c*x i)=c*(m i*x i)
       ring } : atSeq ι →ₗ[ℂ] atSeq ι).mkContinuous C (by
    intro x
    have h : ‖(⟨fun i => m i*x i, by
       apply ((lp.memℓp x).const_mul (C:ℂ)).mono'
       intro i
       rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hC]
       exact mul_le_mul_of_nonneg_right (hm i) (norm_nonneg _)⟩ : atSeq ι)‖ ≤ ‖(C:ℂ) • x‖ := by
      apply lp.norm_mono (by norm_num)
      intro i
      change ‖m i*x i‖≤‖(C:ℂ)*x i‖
      rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hC]
      exact mul_le_mul_of_nonneg_right (hm i) (norm_nonneg _)
    change ‖(⟨fun i => m i*x i, _⟩ : atSeq ι)‖ ≤ C * ‖x‖
    simpa only [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hC] using h)

theorem ax33_multiplier_apply {ι : Type*} (m : ι → ℂ) (C : ℝ)
    (hC : 0≤C) (hm : ∀ i, ‖m i‖≤C) (x : atSeq ι) (i : ι) :
    ax33Multiplier m C hC hm x i=m i*x i := rfl

theorem ax33_multiplier_norm {ι : Type*} (m : ι → ℂ) (C : ℝ)
    (hC : 0≤C) (hm : ∀ i, ‖m i‖≤C) : ‖ax33Multiplier m C hC hm‖≤C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro x
  have h : ‖ax33Multiplier m C hC hm x‖≤‖(C:ℂ) • x‖ := by
    apply lp.norm_mono (by norm_num)
    intro i
    change ‖m i*x i‖≤‖(C:ℂ)*x i‖
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hC]
    exact mul_le_mul_of_nonneg_right (hm i) (norm_nonneg _)
  simpa only [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hC] using h

theorem ax33_multiplier_distance {ι : Type*} (m n : ι → ℂ) (C D ε : ℝ)
    (hC : 0≤C) (hD : 0≤D) (he : 0≤ε)
    (hm : ∀ i, ‖m i‖≤C) (hn : ∀ i, ‖n i‖≤D) (hd : ∀ i, ‖m i-n i‖≤ε) :
    ‖ax33Multiplier m C hC hm-ax33Multiplier n D hD hn‖≤ε := by
  have h : ax33Multiplier m C hC hm-ax33Multiplier n D hD hn =
      ax33Multiplier (fun i => m i-n i) ε he hd := by
    apply ContinuousLinearMap.ext
    intro x
    apply lp.ext
    funext i
    change m i*x i-n i*x i=(m i-n i)*x i
    ring
  rw [h]
  exact ax33_multiplier_norm _ _ _ _

noncomputable def ax33Eval {ι : Type*} (i : ι) : atSeq ι →L[ℂ] ℂ :=
  ({ toFun := fun x => x i
     map_add' := by intros; rfl
     map_smul' := by intros; rfl } : atSeq ι →ₗ[ℂ] ℂ).mkContinuous 1 (by
       intro x
       change ‖x i‖ ≤ 1 * ‖x‖
       simpa only [one_mul] using lp.norm_apply_le_norm (by norm_num : (2:ENNReal)≠0) x i)

noncomputable def ax33Mode (m : ℤ → ℂ) (i : ℤ) : atSeq ℤ →L[ℂ] atSeq ℤ :=
  (lp.singleContinuousLinearMap ℂ (fun _ : ℤ => ℂ) 2 i).comp (m i • ax33Eval i)

theorem ax33_mode_apply (m : ℤ → ℂ) (i : ℤ) (x : atSeq ℤ) (j : ℤ) :
    ax33Mode m i x j=if i=j then m i*x i else 0 := by
  unfold ax33Mode ax33Eval
  simp only [ContinuousLinearMap.comp_apply,smul_apply,
    lp.singleContinuousLinearMap_apply]
  by_cases h : i=j
  · subst j
    simp
  · simp [lp.single_apply,h,Ne.symm h]

theorem ax33_mode_compact (m : ℤ → ℂ) (i : ℤ) : IsCompactOperator (ax33Mode m i) := by
  exact (isCompactOperator_of_locallyCompactSpace_rng
    (lp.singleContinuousLinearMap ℂ (fun _ : ℤ => ℂ) 2 i)).comp_clm _

noncomputable def ax33Cut (m : ℤ → ℂ) (s : Finset ℤ) : atSeq ℤ →L[ℂ] atSeq ℤ :=
  ∑ i ∈ s, ax33Mode m i

theorem ax33_cut_apply (m : ℤ → ℂ) (s : Finset ℤ) (x : atSeq ℤ) (j : ℤ) :
    ax33Cut m s x j=if j∈s then m j*x j else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ax33Cut]
  | @insert i s hi ih =>
    unfold ax33Cut at *
    rw [Finset.sum_insert hi]
    change ax33Mode m i x j+(∑ k ∈ s, ax33Mode m k) x j=_
    rw [ax33_mode_apply,ih]
    by_cases h : i=j
    · subst j
      simp [hi]
    · simp [h,Ne.symm h]

theorem ax33_cut_compact (m : ℤ → ℂ) (s : Finset ℤ) : IsCompactOperator (ax33Cut m s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [ax33Cut, Finset.sum_empty]
    change IsCompactOperator (0 : atSeq ℤ → atSeq ℤ)
    exact isCompactOperator_zero
  | @insert i s hi ih =>
    unfold ax33Cut at *
    rw [Finset.sum_insert hi]
    exact (ax33_mode_compact m i).add ih

theorem ax33_cut_error (m : ℤ → ℂ) (C ε : ℝ) (hC : 0≤C) (he : 0≤ε)
    (hm : ∀ i, ‖m i‖≤C) (s : Finset ℤ) (hs : ∀ i∉s, ‖m i‖≤ε) :
    ‖ax33Multiplier m C hC hm-ax33Cut m s‖≤ε := by
  apply ContinuousLinearMap.opNorm_le_bound _ he
  intro x
  have h : ‖(ax33Multiplier m C hC hm-ax33Cut m s) x‖≤‖(ε:ℂ) • x‖ := by
    apply lp.norm_mono (by norm_num)
    intro i
    change ‖m i*x i-ax33Cut m s x i‖≤‖(ε:ℂ)*x i‖
    rw [ax33_cut_apply]
    by_cases hi : i∈s
    · rw [if_pos hi,sub_self,norm_zero]
      positivity
    · rw [if_neg hi,sub_zero,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg he]
      exact mul_le_mul_of_nonneg_right (hs i hi) (norm_nonneg _)
  simpa only [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg he] using h

/-- Compactness from norm approximations by finitely many genuine Fourier modes. -/
theorem ax33_multiplier_compact (m : ℤ → ℂ) (C : ℝ) (hC : 0≤C)
    (hm : ∀ i, ‖m i‖≤C) (ht : ∀ ε>0, ∃ s : Finset ℤ, ∀ i∉s, ‖m i‖≤ε) :
    IsCompactOperator (ax33Multiplier m C hC hm) := by
  let S : Set (atSeq ℤ →L[ℂ] atSeq ℤ) := {R | IsCompactOperator R}
  have hc : IsClosed S := isClosed_setOf_isCompactOperator
  change ax33Multiplier m C hC hm∈S
  rw [← hc.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨s,hs⟩ := ht (ε/2) (by linarith)
  refine ⟨ax33Cut m s,ax33_cut_compact m s,?_⟩
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (ax33_cut_error m C (ε/2) hC (by linarith) hm s hs) (by linarith)

noncomputable def ax33InverseWeight {ι : Type*} (lam : ι → ℝ) (ζ : ℂ) (i : ι) : ℂ :=
  ((lam i:ℂ)-ζ)⁻¹

theorem ax33_inverse_weight_bound {ι : Type*} (lam : ι → ℝ) (ζ : ℂ) (δ : ℝ)
    (hδ : 0<δ) (hs : ∀ i, δ≤‖(lam i:ℂ)-ζ‖) (i : ι) :
    ‖ax33InverseWeight lam ζ i‖≤δ⁻¹ := by
  rw [ax33InverseWeight,norm_inv]
  exact (inv_le_inv₀ (lt_of_lt_of_le hδ (hs i)) hδ).2 (hs i)

noncomputable def ax33FreeResolvent {ι : Type*} (lam : ι → ℝ) (ζ : ℂ) (δ : ℝ)
    (hδ : 0<δ) (hs : ∀ i, δ≤‖(lam i:ℂ)-ζ‖) : atSeq ι →L[ℂ] atSeq ι :=
  ax33Multiplier (ax33InverseWeight lam ζ) δ⁻¹ (by positivity) (ax33_inverse_weight_bound lam ζ δ hδ hs)

theorem ax33_free_resolvent_norm {ι : Type*} (lam : ι → ℝ) (ζ : ℂ) (δ : ℝ)
    (hδ : 0<δ) (hs : ∀ i, δ≤‖(lam i:ℂ)-ζ‖) : ‖ax33FreeResolvent lam ζ δ hδ hs‖≤δ⁻¹ :=
  ax33_multiplier_norm _ _ _ _

theorem ax33_separated_ne {ι : Type*} (lam : ι → ℝ) (ζ : ℂ) (δ : ℝ)
    (hδ : 0<δ) (hs : ∀ i, δ≤‖(lam i:ℂ)-ζ‖) (i : ι) : (lam i:ℂ)-ζ≠0 := by
  intro h
  have hi := hs i
  rw [h,norm_zero] at hi
  linarith

theorem ax33_free_resolvent_coordinate {ι : Type*} (lam : ι → ℝ) (ζ : ℂ) (δ : ℝ)
    (hδ : 0<δ) (hs : ∀ i, δ≤‖(lam i:ℂ)-ζ‖) (y : atSeq ι) (i : ι) :
    ((lam i:ℂ)-ζ)*ax33FreeResolvent lam ζ δ hδ hs y i=y i := by
  change ((lam i:ℂ)-ζ)*(((lam i:ℂ)-ζ)⁻¹*y i)=y i
  rw [← mul_assoc,mul_inv_cancel₀ (ax33_separated_ne lam ζ δ hδ hs i),one_mul]

theorem ax33_free_resolvent_domain {ι : Type*} (lam : ι → ℝ) (ζ : ℂ) (δ : ℝ)
    (hδ : 0<δ) (hs : ∀ i, δ≤‖(lam i:ℂ)-ζ‖) (y : atSeq ι) :
    ax33FreeResolvent lam ζ δ hδ hs y∈(atDiag lam).domain := by
  let R := ax33FreeResolvent lam ζ δ hδ hs
  apply (at_diag_domain_iff _ _).mpr
  have he : (fun i => (lam i:ℂ)*R y i)=((y+ζ • R y : atSeq ι) : ι → ℂ) := by
    funext i
    change (lam i:ℂ)*R y i=y i+ζ*R y i
    linear_combination ax33_free_resolvent_coordinate lam ζ δ hδ hs y i
  change Memℓp (fun i => (lam i:ℂ)*R y i) 2
  rw [he]
  exact lp.memℓp _

theorem ax33_free_resolvent_right {ι : Type*} (lam : ι → ℝ) (ζ : ℂ) (δ : ℝ)
    (hδ : 0<δ) (hs : ∀ i, δ≤‖(lam i:ℂ)-ζ‖) (y : atSeq ι) :
    atDiag lam ⟨ax33FreeResolvent lam ζ δ hδ hs y,ax33_free_resolvent_domain lam ζ δ hδ hs y⟩-
      ζ • ax33FreeResolvent lam ζ δ hδ hs y=y := by
  apply lp.ext
  funext i
  change (lam i:ℂ)*ax33FreeResolvent lam ζ δ hδ hs y i-ζ*ax33FreeResolvent lam ζ δ hδ hs y i=y i
  linear_combination ax33_free_resolvent_coordinate lam ζ δ hδ hs y i

theorem ax33_free_resolvent_left {ι : Type*} (lam : ι → ℝ) (ζ : ℂ) (δ : ℝ)
    (hδ : 0<δ) (hs : ∀ i, δ≤‖(lam i:ℂ)-ζ‖) (x : (atDiag lam).domain) :
    ax33FreeResolvent lam ζ δ hδ hs (atDiag lam x-ζ • x.val)=x.val := by
  apply lp.ext
  funext i
  change ((lam i:ℂ)-ζ)⁻¹*((lam i:ℂ)*x.val i-ζ*x.val i)=x.val i
  rw [← sub_mul,← mul_assoc,inv_mul_cancel₀ (ax33_separated_ne lam ζ δ hδ hs i),one_mul]

theorem ax33_kinetic_gap (T θ : ℝ) (hT : 0<T) (M : ℝ) (hM : 0≤M) :
    ∃ s : Finset ℤ, ∀ i∉s, M≤ax30Kinetic T θ i := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((T*(M+1)+|θ|)/(2*Real.pi))
  refine ⟨Finset.Icc (-(N:ℤ)) (N:ℤ),?_⟩
  intro i hi
  have hn : (N:ℝ)≤ |(i:ℝ)| := by
    rw [Finset.mem_Icc] at hi
    have hh : i < -(N:ℤ) ∨ (N:ℤ) < i := by omega
    rcases hh with hh|hh
    · have h : (i:ℝ) < -(N:ℝ) := by exact_mod_cast hh
      rw [abs_of_nonpos (by linarith [show (0:ℝ)≤(N:ℝ) by positivity])]
      linarith
    · have h : (N:ℝ) < (i:ℝ) := by exact_mod_cast hh
      exact le_trans (le_of_lt h) (le_abs_self (i:ℝ))
  have hp : 0<2*Real.pi := by positivity
  have hnum := (div_lt_iff₀ hp).mp hN
  have hnum2 : T*(M+1)+|θ|≤2*Real.pi * |(i:ℝ)| := by
    calc
      _≤(N:ℝ)*(2*Real.pi) := le_of_lt hnum
      _ ≤ |(i:ℝ)| * (2*Real.pi) := mul_le_mul_of_nonneg_right hn hp.le
      _=_ := mul_comm _ _
  have htri : 2*Real.pi * |(i:ℝ)|≤|2*Real.pi*(i:ℝ)+θ|+|θ| := by
    have h := abs_sub (2*Real.pi*(i:ℝ)+θ) θ
    rw [add_sub_cancel_right,abs_mul,abs_of_pos hp] at h
    exact h
  have hab : M+1≤|ax30Frequency T θ i| := by
    unfold ax30Frequency
    rw [abs_div,abs_of_pos hT]
    apply (le_div_iff₀ hT).mpr
    linarith
  unfold ax30Kinetic
  have hsquare : (M+1)^2≤|ax30Frequency T θ i|^2 := by
    exact pow_le_pow_left₀ (by linarith) hab 2
  rw [sq_abs] at hsquare
  nlinarith [sq_nonneg M]

theorem ax33_negative_separation (T θ c : ℝ) (hc : 0<c) (i : ℤ) :
    c≤‖(ax30Kinetic T θ i:ℂ)-(-(c:ℂ))‖ := by
  rw [← Complex.ofReal_neg,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  rw [abs_of_nonneg (by linarith [ax30_kinetic_nonnegative T θ i])]
  linarith [ax30_kinetic_nonnegative T θ i]

theorem ax33_inverse_weight_tail (T θ c : ℝ) (hT : 0<T) (hc : 0<c) (ε : ℝ) (he : 0<ε) :
    ∃ s : Finset ℤ, ∀ i∉s, ‖ax33InverseWeight (ax30Kinetic T θ) (-(c:ℂ)) i‖≤ε := by
  obtain ⟨s,hs⟩ := ax33_kinetic_gap T θ hT ε⁻¹ (by positivity)
  refine ⟨s,fun i hi => ?_⟩
  rw [ax33InverseWeight,norm_inv,← Complex.ofReal_neg,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  rw [abs_of_nonneg (by linarith [ax30_kinetic_nonnegative T θ i])]
  have h : ε⁻¹≤ax30Kinetic T θ i-(-c) := by linarith [hs i hi]
  have hp : 0 < ax30Kinetic T θ i - (-c) := lt_of_lt_of_le (inv_pos.mpr he) h
  simpa using (inv_le_inv₀ hp (inv_pos.mpr he)).2 h

noncomputable def ax33NegativeResolvent (T θ c : ℝ) (hc : 0<c) : atSeq ℤ →L[ℂ] atSeq ℤ :=
  ax33FreeResolvent (ax30Kinetic T θ) (-(c:ℂ)) c hc (ax33_negative_separation T θ c hc)

theorem ax33_negative_resolvent_compact (T θ c : ℝ) (hT : 0<T) (hc : 0<c) :
    IsCompactOperator (ax33NegativeResolvent T θ c hc) := by
  unfold ax33NegativeResolvent ax33FreeResolvent
  apply ax33_multiplier_compact
  intro ε he
  exact ax33_inverse_weight_tail T θ c hT hc ε he

theorem ax33_negative_resolvent_norm (T θ c : ℝ) (hc : 0<c) :
    ‖ax33NegativeResolvent T θ c hc‖≤c⁻¹ := ax33_free_resolvent_norm _ _ _ _ _

/-- The bounded inverse of a sufficiently shifted perturbed operator is
constructed from the actual compact free inverse and a Banach algebra unit. -/
theorem ax33_perturbed_resolvent (T θ c : ℝ) (hT : 0<T) (hc : 0<c)
    (B : atSeq ℤ →L[ℂ] atSeq ℤ) (hB : ‖B‖<c) :
    ∃ R : atSeq ℤ →L[ℂ] atSeq ℤ, IsCompactOperator R ∧
      ∃ hD : ∀ y, R y∈(atAddBounded (atDiag (ax30Kinetic T θ)) B).domain,
      (∀ y, atAddBounded (atDiag (ax30Kinetic T θ)) B ⟨R y,hD y⟩+(c:ℂ) • R y=y) ∧
      ∀ x : (atAddBounded (atDiag (ax30Kinetic T θ)) B).domain,
        R (atAddBounded (atDiag (ax30Kinetic T θ)) B x+(c:ℂ) • x.val)=x.val := by
  let Q := ax33NegativeResolvent T θ c hc
  have hQ : ‖Q‖≤c⁻¹ := ax33_negative_resolvent_norm T θ c hc
  have hsmall : ‖B*Q‖<1 := by
    calc
      ‖B*Q‖≤‖B‖*‖Q‖ := norm_mul_le _ _
      _≤‖B‖*c⁻¹ := mul_le_mul_of_nonneg_left hQ (norm_nonneg _)
      _<1 := by rw [← div_eq_mul_inv]; exact (div_lt_iff₀ hc).mpr (by simpa using hB)
  have hnorm : ‖(1 : atSeq ℤ →L[ℂ] atSeq ℤ)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro x
    change ‖x‖ ≤ 1 * ‖x‖
    rw [one_mul]
  let U : (atSeq ℤ →L[ℂ] atSeq ℤ)ˣ := (1 : (atSeq ℤ →L[ℂ] atSeq ℤ)ˣ).add (B*Q) (by
    change ‖B*Q‖ < ‖(1 : atSeq ℤ →L[ℂ] atSeq ℤ)‖⁻¹
    have hp : 0 < ‖(1 : atSeq ℤ →L[ℂ] atSeq ℤ)‖ := by
      apply norm_pos_iff.mpr
      intro hz
      have he := congrArg (fun A : atSeq ℤ →L[ℂ] atSeq ℤ => A (lp.single (E:=fun _ : ℤ => ℂ) 2 0 1) 0) hz
      change (lp.single (E:=fun _ : ℤ => ℂ) 2 0 1) 0 = 0 at he
      simp at he
    have hi : 1 ≤ ‖(1 : atSeq ℤ →L[ℂ] atSeq ℤ)‖⁻¹ := by
      simpa using (inv_le_inv₀ (by norm_num : (0:ℝ)<1) hp).2 hnorm
    exact lt_of_lt_of_le hsmall hi)
  have hU : (U : atSeq ℤ →L[ℂ] atSeq ℤ)=1+B*Q := by simp [U]
  let R := Q*(↑U⁻¹ : atSeq ℤ →L[ℂ] atSeq ℤ)
  have hD (y : atSeq ℤ) : R y∈(atAddBounded (atDiag (ax30Kinetic T θ)) B).domain :=
    ax33_free_resolvent_domain (ax30Kinetic T θ) (-(c:ℂ)) c hc
      (ax33_negative_separation T θ c hc) ((↑U⁻¹ : atSeq ℤ →L[ℂ] atSeq ℤ) y)
  have hright (y : atSeq ℤ) : atAddBounded (atDiag (ax30Kinetic T θ)) B ⟨R y,hD y⟩+(c:ℂ) • R y=y := by
    let w := (↑U⁻¹ : atSeq ℤ →L[ℂ] atSeq ℤ) y
    have h := ax33_free_resolvent_right (ax30Kinetic T θ) (-(c:ℂ)) c hc (ax33_negative_separation T θ c hc) w
    change atDiag (ax30Kinetic T θ) ⟨Q w,_⟩- (-(c:ℂ)) • Q w=w at h
    have hu := congrArg (fun A : atSeq ℤ →L[ℂ] atSeq ℤ => A y) (Units.mul_inv U)
    change (U : atSeq ℤ →L[ℂ] atSeq ℤ) w=y at hu
    rw [hU] at hu
    change w+B (Q w)=y at hu
    rw [at_add_bounded_apply]
    change atDiag (ax30Kinetic T θ) ⟨Q w,_⟩+B (Q w)+(c:ℂ) • Q w=y
    rw [neg_smul,sub_neg_eq_add] at h
    rw [add_right_comm,h,hu]
  refine ⟨R,(ax33_negative_resolvent_compact T θ c hT hc).comp_clm _,hD,hright,?_⟩
  intro x
  let y := atAddBounded (atDiag (ax30Kinetic T θ)) B x+(c:ℂ) • x.val
  have hx := ax33_free_resolvent_left (ax30Kinetic T θ) (-(c:ℂ)) c hc (ax33_negative_separation T θ c hc)
    (⟨x.val,x.property⟩ : (atDiag (ax30Kinetic T θ)).domain)
  rw [neg_smul,sub_neg_eq_add] at hx
  let w := atDiag (ax30Kinetic T θ) ⟨x.val,x.property⟩+(c:ℂ) • x.val
  have hw : Q w=x.val := hx
  have hy : (U : atSeq ℤ →L[ℂ] atSeq ℤ) w=y := by
    rw [hU]
    change w+B (Q w)=y
    rw [hw]
    dsimp [w,y]
    rw [at_add_bounded_apply,add_right_comm]; rfl
  change Q ((↑U⁻¹ : atSeq ℤ →L[ℂ] atSeq ℤ) y)=x.val
  rw [← hy]
  have hu := congrArg (fun A : atSeq ℤ →L[ℂ] atSeq ℤ => A w) (Units.inv_mul U)
  change (↑U⁻¹ : atSeq ℤ →L[ℂ] atSeq ℤ) ((U : atSeq ℤ →L[ℂ] atSeq ℤ) w)=w at hu
  rw [hu,hw]

/-- Every Floquet fiber with a real bounded potential has a compact inverse
at a sufficiently negative real spectral parameter. -/
theorem ax33_fiber_compact_resolvent (T θ : ℝ) [Fact (0<T)]
    (v : Lp ℂ ⊤ (@AddCircle.haarAddCircle T _)) :
    ∃ (c : ℝ) (R : atSeq ℤ →L[ℂ] atSeq ℤ), 0<c ∧ IsCompactOperator R ∧
      ∃ hD : ∀ y, R y∈(ax30Fiber T θ v).domain,
      (∀ y, ax30Fiber T θ v ⟨R y,hD y⟩+(c:ℂ) • R y=y) ∧
      ∀ x : (ax30Fiber T θ v).domain, R (ax30Fiber T θ v x+(c:ℂ) • x.val)=x.val := by
  let B := atCirclePotential T v
  let c := ‖B‖+1
  have hc : 0<c := by dsimp [c]; positivity
  have hb : ‖B‖<c := by dsimp [c]; linarith
  obtain ⟨R,hR,hD,hr,hl⟩ := ax33_perturbed_resolvent T θ c (Fact.out : 0<T) hc B hb
  exact ⟨c,R,hc,hR,hD,hr,hl⟩

end AX33CompactResolvent

section AX33PolynomialGreen

noncomputable def ax33PolyJet (F : ℕ → ℝ → ℂ) (N j : ℕ) (t : ℝ) : Polynomial ℂ :=
  ∑ i ∈ Finset.range (N+1), Polynomial.monomial i (agActual (F i) j t)

theorem ax33_poly_coeff (F : ℕ → ℝ → ℂ) (N j k : ℕ) (t : ℝ) :
    (ax33PolyJet F N j t).coeff k=if k≤N then agActual (F k) j t else 0 := by
  classical
  unfold ax33PolyJet
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  by_cases hk : k≤N
  · rw [if_pos hk,Finset.sum_eq_single k]
    · simp
    · intro i _ hi
      simp [hi]
    · intro h
      exact (h (Finset.mem_range.mpr (by omega))).elim
  · rw [if_neg hk]
    apply Finset.sum_eq_zero
    intro i hi
    have h := Finset.mem_range.mp hi
    have hne : i≠k := by omega
    simp [hne]

theorem ax33_poly_eval (F : ℕ → ℝ → ℂ) (N j : ℕ) (t : ℝ) (q : ℂ) :
    (ax33PolyJet F N j t).eval q=∑ i ∈ Finset.range (N+1), agActual (F i) j t*q^i := by
  unfold ax33PolyJet
  rw [Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_monomial]

theorem ax33_poly_eval_derivative (F : ℕ → ℝ → ℂ) (N j : ℕ) (t : ℝ) (q : ℂ)
    (hF : ∀ i≤N, atSmooth (F i)) :
    HasDerivAt (fun r => (ax33PolyJet F N j r).eval q) ((ax33PolyJet F N (j+1) t).eval q) t := by
  simp only [ax33_poly_eval]
  apply HasDerivAt.fun_sum
  intro i hi
  exact (at_jet_derivative (F i) j t (at_smooth_all_jets _ (hF i (by have := Finset.mem_range.mp hi; omega)) j t)).mul_const _

theorem ax33_poly_eval_jets (F : ℕ → ℝ → ℂ) (N j : ℕ) (t : ℝ) (q : ℂ)
    (hF : ∀ i≤N, atSmooth (F i)) :
    agActual (fun r => (ax33PolyJet F N 0 r).eval q) j t=(ax33PolyJet F N j t).eval q := by
  induction j generalizing t with
  | zero => rfl
  | succ j ih =>
    have he : agActual (fun r => (ax33PolyJet F N 0 r).eval q) j=
        fun r => (ax33PolyJet F N j r).eval q := funext ih
    change deriv (agActual (fun r => (ax33PolyJet F N 0 r).eval q) j) t=_
    rw [he]
    exact (ax33_poly_eval_derivative F N j t q hF).deriv

/-- The spectral variable q is minus four times the physical energy.
The polynomial encodes R'''-4(V-E)R'-2V'R=0 without normalization ambiguity. -/
noncomputable def ax33PolyResidual (V : ℝ → ℂ) (F : ℕ → ℝ → ℂ) (N : ℕ) (t : ℝ) : Polynomial ℂ :=
  ax33PolyJet F N 3 t-Polynomial.C (4*V t)*ax33PolyJet F N 1 t-
    Polynomial.C (2*agActual V 1 t)*ax33PolyJet F N 0 t-Polynomial.X*ax33PolyJet F N 1 t

theorem ax33_poly_residual_eval (V : ℝ → ℂ) (F : ℕ → ℝ → ℂ) (N : ℕ) (t : ℝ) (q : ℂ) :
    (ax33PolyResidual V F N t).eval q=
      (ax33PolyJet F N 3 t).eval q-4*V t*(ax33PolyJet F N 1 t).eval q-
      2*agActual V 1 t*(ax33PolyJet F N 0 t).eval q-q*(ax33PolyJet F N 1 t).eval q := by
  simp [ax33PolyResidual]

theorem ax33_poly_residual_zero (V : ℝ → ℂ) (F : ℕ → ℝ → ℂ) (N : ℕ) (t : ℝ)
    (S : Set ℂ) (hS : S.Infinite) (h : ∀ q∈S, (ax33PolyResidual V F N t).eval q=0) :
    ax33PolyResidual V F N t=0 := by
  apply Polynomial.eq_zero_of_infinite_isRoot
  exact hS.mono (fun q hq => h q hq)

theorem ax33_poly_bottom (V : ℝ → ℂ) (F : ℕ → ℝ → ℂ) (N : ℕ) (t : ℝ)
    (h : ax33PolyResidual V F N t=0) :
    agActual (F 0) 3 t-4*V t*agActual (F 0) 1 t-2*agActual V 1 t*F 0 t=0 := by
  have he := congrArg (fun p : Polynomial ℂ => p.coeff 0) h
  simp only [ax33PolyResidual,Polynomial.coeff_sub,Polynomial.coeff_C_mul,Polynomial.coeff_X_mul_zero,
    ax33_poly_coeff, Nat.zero_le,if_true,Polynomial.coeff_zero,sub_zero] at he
  exact he

theorem ax33_poly_step (V : ℝ → ℂ) (F : ℕ → ℝ → ℂ) (N k : ℕ) (t : ℝ)
    (hk : k+1≤N) (h : ax33PolyResidual V F N t=0) :
    agActual (F k) 1 t=agActual (F (k+1)) 3 t-4*V t*agActual (F (k+1)) 1 t-
      2*agActual V 1 t*F (k+1) t := by
  have he := congrArg (fun p : Polynomial ℂ => p.coeff (k+1)) h
  simp only [ax33PolyResidual,Polynomial.coeff_sub,Polynomial.coeff_C_mul,Polynomial.coeff_X_mul,
    ax33_poly_coeff,if_pos hk,if_pos (show k≤N by omega),Polynomial.coeff_zero] at he
  change _ - 4 * V t * _ - 2 * agActual V 1 t * F (k+1) t - _ = 0 at he
  linear_combination -he

noncomputable def ax33Reverse (F : ℕ → ℝ → ℂ) (N : ℕ) (k : ℕ) : ℝ → ℂ :=
  if k≤N then F (N-k) else 0

theorem ax33_reverse_chain (V : ℝ → ℂ) (F : ℕ → ℝ → ℂ) (N : ℕ)
    (hF : ∀ k≤N, atSmooth (F k)) (hm : ∀ t, F N t=1)
    (hr : ∀ t, ax33PolyResidual V F N t=0) : ax32Chain V (ax33Reverse F N) (N+1) := by
  refine ⟨?_,?_,?_⟩
  · intro t
    simpa [ax33Reverse] using hm t
  · intro k hk
    by_cases he : k≤N
    · rw [ax33Reverse,if_pos he]
      exact hF _ (Nat.sub_le _ _)
    · rw [ax33Reverse,if_neg he]
      exact contDiff_const
  · intro k hk t
    by_cases he : k=N
    · subst k
      simp only [ax33Reverse,le_rfl,if_true,Nat.sub_self,if_neg (show ¬ N+1≤N by omega)]
      change deriv (fun _ : ℝ => (0:ℂ)) t=_
      rw [deriv_const]
      exact (ax33_poly_bottom V F N t (hr t)).symm
    · have hkn : k+1≤N := by omega
      simp only [ax33Reverse,if_pos hkn,if_pos (show k≤N by omega)]
      have hi : N-(k+1)+1=N-k := by omega
      have hp := ax33_poly_step V F N (N-(k+1)) t (by omega) (hr t)
      rw [hi] at hp
      exact hp

theorem ax33_reverse_terminal (F : ℕ → ℝ → ℂ) (N : ℕ) (t : ℝ) :
    agActual (ax33Reverse F N (N+1)) 1 t=0 := by
  rw [ax33Reverse,if_neg (show ¬N+1≤N by omega)]
  change deriv (fun _ : ℝ => (0:ℂ)) t=0
  exact deriv_const _ _

/-- A monic polynomial Green numerator on even an infinite subset of
energies implies a stationary KdV equation, with no assumption of a
pre-existing Lenard recurrence. -/
theorem ax33_polynomial_stationary (V : ℝ → ℂ) (F : ℕ → ℝ → ℂ) (N : ℕ)
    (hV : atSmooth V) (hF : ∀ k≤N, atSmooth (F k)) (hm : ∀ t, F N t=1)
    (S : Set ℂ) (hS : S.Infinite)
    (hr : ∀ t, ∀ q∈S, (ax33PolyResidual V F N t).eval q=0) :
    ∃ c : ℕ → ℂ, ∀ t, ajValue V (ajStationary (N+1) c) t=0 := by
  have hzero (t : ℝ) := ax33_poly_residual_zero V F N t S hS (hr t)
  exact ax32_chain_terminal_stationary V (ax33Reverse F N) (N+1) (by omega) hV
    (ax33_reverse_chain V F N hF hm hzero) (ax33_reverse_terminal F N)

/-- Connection to actual products of solutions. A time-independent
normalizing factor may depend on q; no differentiability in q is needed. -/
theorem ax33_product_polynomial_residual (V : ℝ → ℂ) (F : ℕ → ℝ → ℂ) (N : ℕ)
    (hV : atSmooth V) (hF : ∀ k≤N, atSmooth (F k)) (q b : ℂ)
    (f g : ℝ → ℂ) (hf : atSmooth f) (hg : atSmooth g)
    (he : ∀ t, atL V f t=(-q/4)*f t) (hgE : ∀ t, atL V g t=(-q/4)*g t)
    (hp : ∀ t, (ax33PolyJet F N 0 t).eval q=b*(f t*g t)) (t : ℝ) :
    (ax33PolyResidual V F N t).eval q=0 := by
  have h0 : (fun r => (ax33PolyJet F N 0 r).eval q)=(fun r => b*(f r*g r)) := funext hp
  have h1 : deriv (fun r => f r*g r)=fun r => deriv f r*g r+f r*deriv g r := by
    funext r
    exact (ax30_product_first_derivative f g r (at_smooth_all_jets f hf 0 r) (at_smooth_all_jets g hg 0 r)).deriv
  have h2 : ∀ r, HasDerivAt (deriv (fun s => f s*g s))
      (2*(V r-(-q/4))*f r*g r+2*deriv f r*deriv g r) r := fun r =>
    ax30_product_second_derivative V f g (-q/4) r hf hg (he r) (hgE r)
  have h3 := ax30_product_third_derivative V f g (-q/4) t hV hf hg he hgE
  have hb1 : deriv (fun r => b*(f r*g r))=fun r => b*deriv (fun s => f s*g s) r := by
    funext r
    have h := ax30_product_first_derivative f g r (at_smooth_all_jets f hf 0 r) (at_smooth_all_jets g hg 0 r)
    rw [h.deriv]
    exact (h.const_mul b).deriv
  have hb2 : deriv (deriv (fun r => b*(f r*g r)))=fun r => b*deriv (deriv (fun s => f s*g s)) r := by
    rw [hb1]
    funext r
    rw [(h2 r).deriv]
    exact ((h2 r).const_mul b).deriv
  have hb3 : deriv (deriv (deriv (fun r => b*(f r*g r)))) t =
      b*(4*(V t-(-q/4))*(deriv f t*g t+f t*deriv g t)+2*deriv V t*f t*g t) := by
    rw [hb2]
    exact (h3.const_mul b).deriv
  rw [ax33_poly_residual_eval,← ax33_poly_eval_jets F N 3 t q hF,
    ← ax33_poly_eval_jets F N 1 t q hF,← ax33_poly_eval_jets F N 0 t q hF,h0]
  simp only [agActual]
  rw [hb3,hb1,h1]
  ring

theorem ax33_background_no_polynomial_green (κ η : ℝ) (hκ : 0<κ) (hη : 0<η) :
    ∃ (u z : ℝ → ℝ) (δ : ℝ), 0<δ ∧
      (∀ t∈Set.Ioo (-δ) δ, 0<u t ∧ 0<asG κ*z t^2/u t ∧ asG κ*z t^2/u t<η) ∧
      ∀ W : ℝ → ℂ, atSmooth W →
        (∀ t∈Set.Ioo (-δ) δ, ((deriv (deriv (fun r => Real.sqrt (u r))) t / Real.sqrt (u t):ℝ):ℂ)=W t) →
        ∀ (N : ℕ) (F : ℕ → ℝ → ℂ), (∀ k≤N, atSmooth (F k)) → (∀ t, F N t=1) →
          ∀ S : Set ℂ, S.Infinite → ¬ ∀ t, ∀ q∈S, (ax33PolyResidual W F N t).eval q=0 := by
  obtain ⟨u,z,δ,hδ,hreg,hno⟩ := ax32_background_no_chain κ η hκ hη
  refine ⟨u,z,δ,hδ,hreg,?_⟩
  intro W hW he N F hF hm S hS hr
  exact hno W hW he (N+1) (ax33Reverse F N) (by omega)
    (ax33_reverse_chain W F N hF hm (fun t => ax33_poly_residual_zero W F N t S hS (hr t)))
    (ax33_reverse_terminal F N)

end AX33PolynomialGreen

/-! AX38-FG. Finite Dirichlet divisor and the classical spectral interface.

Mathematical external inputs (NOT kernel theorems): for a smooth real
T-periodic V, H = -d²/dt² + V on H²(ℝ) is self-adjoint by bounded
perturbation of the free Laplacian. Its periodic spectral band decomposition,
Dirichlet interlacing and diagonal Green product are classical results; see
G. Teschl and K. Unterkofler, Spectral Theory as Influenced by Fritz Gesztesy,
section 4, equations (4.1), (4.3)-(4.5), pp. 349-350,
https://www.mat.univie.ac.at/~esiprpr/esi2376.pdf .
See also F. Gesztesy and R. Weikard, Elliptic Algebro-Geometric Solutions
of Soliton Hierarchies, Bull. Amer. Math. Soc. 35 (1998), 271-317,
sections 2.6-2.7, especially p. 284, converse to Theorem 2.6.

For E in the upper half plane, the closed gaps contribute factors equal
 to an x-independent sign (equal to 1 with the compatible product branch).
If only N gaps are open, the diagonal resolvent is a nonzero scalar
 depending only on E times the monic product of E minus the N moving
 Dirichlet eigenvalues. Those eigenvalues are smooth in the base point:
 translate to the fixed interval [0,T], where the smooth bounded potential
 family is differentiable to every order in operator norm and Dirichlet
 eigenvalues are simple and isolated. Smooth local spectral projections
 give smooth eigenvalues, which glue by their ordered index.
The Weyl solutions give the same diagonal resolvent as a product of
 two solutions divided by their constant nonzero Wronskian.
Set q = -4 E and r_j(t) = -4 mu_j(t). The resulting monic numerator is
 the product of q-r_j(t); the scalar prefactor is independent of t.
The following lemmas construct that polynomial, extract its smooth
 coefficients and prove its stationary consequence and EBOT exclusion.
The classical Green product and full-line operator identification are
 external dependencies, not asserted to have been proved in Lean here.
-/
section AX38FiniteDivisor

noncomputable def ax38DivisorPoly (r : ℕ → ℝ → ℂ) : ℕ → ℝ → Polynomial ℂ
  | 0, _ => 1
  | n+1, t => Polynomial.X * ax38DivisorPoly r n t -
      Polynomial.C (r n t) * ax38DivisorPoly r n t

noncomputable def ax38DivisorCoeff (r : ℕ → ℝ → ℂ) (n k : ℕ) (t : ℝ) : ℂ :=
  (ax38DivisorPoly r n t).coeff k

theorem ax38_divisor_eval (r : ℕ → ℝ → ℂ) (n : ℕ) (t : ℝ) (q : ℂ) :
    (ax38DivisorPoly r n t).eval q = ∏ i ∈ Finset.range n, (q-r i t) := by
  induction n with
  | zero => simp [ax38DivisorPoly]
  | succ n ih =>
    simp only [ax38DivisorPoly, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_C, ih, Finset.prod_range_succ]
    ring

theorem ax38_divisor_coeff_zero (r : ℕ → ℝ → ℂ) (n : ℕ) (t : ℝ) :
    ax38DivisorCoeff r (n+1) 0 t = 0-r n t*ax38DivisorCoeff r n 0 t := by
  simp only [ax38DivisorCoeff, ax38DivisorPoly, Polynomial.coeff_sub,
    Polynomial.coeff_X_mul_zero, Polynomial.coeff_C_mul]

theorem ax38_divisor_coeff_succ (r : ℕ → ℝ → ℂ) (n k : ℕ) (t : ℝ) :
    ax38DivisorCoeff r (n+1) (k+1) t =
      ax38DivisorCoeff r n k t-r n t*ax38DivisorCoeff r n (k+1) t := by
  simp only [ax38DivisorCoeff, ax38DivisorPoly, Polynomial.coeff_sub,
    Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]

theorem ax38_divisor_coeff_above (r : ℕ → ℝ → ℂ) (n k : ℕ) (t : ℝ) (hk : n<k) :
    ax38DivisorCoeff r n k t=0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k =>
      change (1 : Polynomial ℂ).coeff (k+1)=0
      rw [← Polynomial.C_1, Polynomial.coeff_C]
      simp
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [ax38_divisor_coeff_succ, ih k (by omega), ih (k+1) (by omega)]
      ring

theorem ax38_divisor_monic (r : ℕ → ℝ → ℂ) (n : ℕ) (t : ℝ) :
    ax38DivisorCoeff r n n t=1 := by
  induction n with
  | zero => simp [ax38DivisorCoeff, ax38DivisorPoly]
  | succ n ih =>
    rw [ax38_divisor_coeff_succ, ih, ax38_divisor_coeff_above r n (n+1) t (by omega)]
    ring

theorem ax38_divisor_coeff_smooth (r : ℕ → ℝ → ℂ) (hr : ∀ i, atSmooth (r i))
    (n k : ℕ) : atSmooth (ax38DivisorCoeff r n k) := by
  induction n generalizing k with
  | zero =>
    change atSmooth (fun _ : ℝ => (1 : Polynomial ℂ).coeff k)
    exact contDiff_const
  | succ n ih =>
    cases k with
    | zero =>
      have he : ax38DivisorCoeff r (n+1) 0 =
          (fun t => (0:ℂ)-r n t*ax38DivisorCoeff r n 0 t) :=
        funext (ax38_divisor_coeff_zero r n)
      rw [he]
      exact contDiff_const.sub ((hr n).mul (ih 0))
    | succ k =>
      have he : ax38DivisorCoeff r (n+1) (k+1) =
          (fun t => ax38DivisorCoeff r n k t-r n t*ax38DivisorCoeff r n (k+1) t) :=
        funext (ax38_divisor_coeff_succ r n k)
      rw [he]
      exact (ih k).sub ((hr n).mul (ih (k+1)))

theorem ax38_divisor_polyjet (r : ℕ → ℝ → ℂ) (n : ℕ) (t : ℝ) :
    ax33PolyJet (ax38DivisorCoeff r n) n 0 t = ax38DivisorPoly r n t := by
  apply Polynomial.ext
  intro k
  rw [ax33_poly_coeff]
  change (if k≤n then ax38DivisorCoeff r n k t else 0)=ax38DivisorCoeff r n k t
  by_cases hk : k≤n
  · rw [if_pos hk]
  · rw [if_neg hk, ax38_divisor_coeff_above r n k t (by omega)]

/-- The finite divisor representation obtained from classical spectral
 theory. This premise does not assert an identification with a Lean
 full-line Hilbert operator. The external spectral theorem supplies it. -/
def ax38DivisorRepresentation (V : ℝ → ℂ) (r : ℕ → ℝ → ℂ) (n : ℕ) (S : Set ℂ) : Prop :=
  ∀ q∈S, ∃ (b : ℂ) (f g : ℝ → ℂ), atSmooth f ∧ atSmooth g ∧
    (∀ t, atL V f t=(-q/4)*f t) ∧ (∀ t, atL V g t=(-q/4)*g t) ∧
    ∀ t, (∏ i ∈ Finset.range n, (q-r i t))=b*(f t*g t)

theorem ax38_divisor_residual (V : ℝ → ℂ) (r : ℕ → ℝ → ℂ) (n : ℕ)
    (hV : atSmooth V) (hr : ∀ i, atSmooth (r i)) (S : Set ℂ)
    (hrep : ax38DivisorRepresentation V r n S) (t : ℝ) (q : ℂ) (hq : q∈S) :
    (ax33PolyResidual V (ax38DivisorCoeff r n) n t).eval q=0 := by
  obtain ⟨b,f,g,hf,hg,hfe,hge,hp⟩ := hrep q hq
  have hpoly : ∀ x, (ax33PolyJet (ax38DivisorCoeff r n) n 0 x).eval q=b*(f x*g x) := by
    intro x
    rw [ax38_divisor_polyjet, ax38_divisor_eval]
    exact hp x
  exact ax33_product_polynomial_residual V (ax38DivisorCoeff r n) n hV
    (fun k _ => ax38_divisor_coeff_smooth r hr n k) q b f g hf hg hfe hge hpoly t

theorem ax38_divisor_stationary (V : ℝ → ℂ) (r : ℕ → ℝ → ℂ) (n : ℕ)
    (hV : atSmooth V) (hr : ∀ i, atSmooth (r i)) (S : Set ℂ) (hS : S.Infinite)
    (hrep : ax38DivisorRepresentation V r n S) :
    ∃ c : ℕ → ℂ, ∀ t, ajValue V (ajStationary (n+1) c) t=0 := by
  exact ax33_polynomial_stationary V (ax38DivisorCoeff r n) n hV
    (fun k _ => ax38_divisor_coeff_smooth r hr n k) (ax38_divisor_monic r n) S hS
    (fun t q hq => ax38_divisor_residual V r n hV hr S hrep t q hq)

/-- EBOT excludes the finite divisor representation, including the zero-gap
 case. The classical periodic inverse spectral result supplies the
 representation for any real smooth periodic potential with finitely many
 open spectral gaps. This last implication is external to the kernel. -/
theorem ax38_background_no_finite_divisor (κ η : ℝ) (hκ : 0<κ) (hη : 0<η) :
    ∃ (u z : ℝ → ℝ) (δ : ℝ), 0<δ ∧
      (∀ t∈Set.Ioo (-δ) δ, 0<u t ∧ 0<asG κ*z t^2/u t ∧ asG κ*z t^2/u t<η) ∧
      ∀ W : ℝ → ℂ, atSmooth W →
        (∀ t∈Set.Ioo (-δ) δ, ((deriv (deriv (fun r => Real.sqrt (u r))) t / Real.sqrt (u t):ℝ):ℂ)=W t) →
        ∀ (n : ℕ) (r : ℕ → ℝ → ℂ), (∀ i, atSmooth (r i)) →
          ∀ S : Set ℂ, S.Infinite → ¬ ax38DivisorRepresentation W r n S := by
  obtain ⟨u,z,δ,hδ,hreg,hno⟩ := ax_actual_scale_stationary_exclusion κ η hκ hη
  refine ⟨u,z,δ,hδ,hreg,?_⟩
  intro W hW he n r hr S hS hrep
  obtain ⟨c,hc⟩ := ax38_divisor_stationary W r n hW hr S hS hrep
  exact hno W he (n+1) (by omega) c hc

end AX38FiniteDivisor

section AX39TransferGreen

/-- The upper-right entry of the monodromy based at t, expressed in a
fundamental pair with unit Wronskian. -/
noncomputable def ax39Dirichlet (T : ℝ) (f g : ℝ → ℂ) (t : ℝ) : ℂ :=
  f t*g (t+T)-g t*f (t+T)

theorem ax39_base_wronskian (V f g : ℝ → ℂ) (E : ℂ)
    (hf : atSmooth f) (hg : atSmooth g)
    (he : ∀ t, atL V f t=E*f t) (hF : ∀ t, atL V g t=E*g t)
    (h0 : ax30Wronskian f g 0=1) (t : ℝ) : ax30Wronskian f g t=1 :=
  (ax30_wronskian_constant V f g E hf hg he hF t 0).trans h0

/-- The transfer matrix from a normalized fundamental frame at the base. -/
noncomputable def ax39Transfer (T : ℝ) (f g : ℝ → ℂ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![f (t+T)*deriv g t-g (t+T)*deriv f t, ax39Dirichlet T f g t;
     deriv f (t+T)*deriv g t-deriv g (t+T)*deriv f t,
     f t*deriv g (t+T)-g t*deriv f (t+T)]

theorem ax39_transfer_det (T : ℝ) (f g : ℝ → ℂ) (t : ℝ) :
    (ax39Transfer T f g t).det=ax30Wronskian f g (t+T)*ax30Wronskian f g t := by
  simp [Matrix.det_fin_two, ax39Transfer, ax39Dirichlet, ax30Wronskian]
  ring

theorem ax39_transfer_unimodular (V f g : ℝ → ℂ) (E : ℂ) (T t : ℝ)
    (hf : atSmooth f) (hg : atSmooth g)
    (he : ∀ x, atL V f x=E*f x) (hF : ∀ x, atL V g x=E*g x)
    (h0 : ax30Wronskian f g 0=1) : (ax39Transfer T f g t).det=1 := by
  rw [ax39_transfer_det, ax39_base_wronskian V f g E hf hg he hF h0,
    ax39_base_wronskian V f g E hf hg he hF h0, one_mul]

theorem ax39_transfer_action_first (T : ℝ) (f g : ℝ → ℂ) (t : ℝ)
    (hw : ax30Wronskian f g t=1) :
    ax39Transfer T f g t 0 0*f t+ax39Transfer T f g t 0 1*deriv f t=f (t+T) := by
  change (f (t+T)*deriv g t-g (t+T)*deriv f t)*f t+
    ax39Dirichlet T f g t*deriv f t=f (t+T)
  unfold ax39Dirichlet
  unfold ax30Wronskian at hw
  linear_combination f (t+T)*hw

theorem ax39_transfer_action_second (T : ℝ) (f g : ℝ → ℂ) (t : ℝ)
    (hw : ax30Wronskian f g t=1) :
    ax39Transfer T f g t 0 0*g t+ax39Transfer T f g t 0 1*deriv g t=g (t+T) := by
  change (f (t+T)*deriv g t-g (t+T)*deriv f t)*g t+
    ax39Dirichlet T f g t*deriv g t=g (t+T)
  unfold ax39Dirichlet
  unfold ax30Wronskian at hw
  linear_combination g (t+T)*hw

theorem ax39_transfer_derivative_first (T : ℝ) (f g : ℝ → ℂ) (t : ℝ)
    (hw : ax30Wronskian f g t=1) :
    ax39Transfer T f g t 1 0*f t+ax39Transfer T f g t 1 1*deriv f t=deriv f (t+T) := by
  change (deriv f (t+T)*deriv g t-deriv g (t+T)*deriv f t)*f t+
    (f t*deriv g (t+T)-g t*deriv f (t+T))*deriv f t=deriv f (t+T)
  unfold ax30Wronskian at hw
  linear_combination deriv f (t+T)*hw

theorem ax39_transfer_derivative_second (T : ℝ) (f g : ℝ → ℂ) (t : ℝ)
    (hw : ax30Wronskian f g t=1) :
    ax39Transfer T f g t 1 0*g t+ax39Transfer T f g t 1 1*deriv g t=deriv g (t+T) := by
  change (deriv f (t+T)*deriv g t-deriv g (t+T)*deriv f t)*g t+
    (f t*deriv g (t+T)-g t*deriv f (t+T))*deriv g t=deriv g (t+T)
  unfold ax30Wronskian at hw
  linear_combination deriv g (t+T)*hw

/-- The Dirichlet endpoint vanishes whenever the transfer map is scalar.
This is the algebraic cancellation at a double periodic or antiperiodic point;
its spectral hypotheses still need to be derived from the operator. -/
theorem ax39_scalar_dirichlet_zero (T : ℝ) (f g : ℝ → ℂ) (t : ℝ) (a : ℂ)
    (hf : f (t+T)=a*f t) (hg : g (t+T)=a*g t) : ax39Dirichlet T f g t=0 := by
  unfold ax39Dirichlet
  rw [hf,hg]
  ring

/-- Bloch solutions with distinct multipliers give the Dirichlet numerator
as a constant multiple of their product. -/
theorem ax39_bloch_dirichlet (T : ℝ) (f g : ℝ → ℂ) (t : ℝ) (a b : ℂ)
    (hf : f (t+T)=a*f t) (hg : g (t+T)=b*g t) :
    ax39Dirichlet T f g t=(b-a)*(f t*g t) := by
  unfold ax39Dirichlet
  rw [hf,hg]
  ring

theorem ax39_bloch_product (T : ℝ) (f g : ℝ → ℂ) (t : ℝ) (a b : ℂ)
    (hf : f (t+T)=a*f t) (hg : g (t+T)=b*g t) (hab : a≠b) :
    f t*g t=ax39Dirichlet T f g t/(b-a) := by
  rw [ax39_bloch_dirichlet T f g t a b hf hg]
  field_simp [sub_ne_zero.mpr (Ne.symm hab)]


/-- Trace is the sum of the Bloch multipliers in a normalized eigenframe. -/
theorem ax39_bloch_trace (T : ℝ) (f g : ℝ → ℂ) (t : ℝ) (a b : ℂ)
    (hw : ax30Wronskian f g t=1)
    (hf : f (t+T)=a*f t) (hg : g (t+T)=b*g t)
    (hdf : deriv f (t+T)=a*deriv f t) (hdg : deriv g (t+T)=b*deriv g t) :
    ax39Transfer T f g t 0 0+ax39Transfer T f g t 1 1=a+b := by
  change (f (t+T)*deriv g t-g (t+T)*deriv f t)+
    (f t*deriv g (t+T)-g t*deriv f (t+T))=a+b
  rw [hf,hg,hdf,hdg]
  unfold ax30Wronskian at hw
  linear_combination (a+b)*hw

theorem ax39_bloch_product_multiplier (T : ℝ) (f g : ℝ → ℂ) (t : ℝ) (a b : ℂ)
    (hw : ax30Wronskian f g t=1) (hw' : ax30Wronskian f g (t+T)=1)
    (hf : f (t+T)=a*f t) (hg : g (t+T)=b*g t)
    (hdf : deriv f (t+T)=a*deriv f t) (hdg : deriv g (t+T)=b*deriv g t) : a*b=1 := by
  unfold ax30Wronskian at hw hw'
  rw [hf,hg,hdf,hdg] at hw'
  linear_combination hw'-a*b*hw

theorem ax39_bloch_discriminant (a b : ℂ) (h : a*b=1) :
    (a+b)^2-4=(b-a)^2 := by linear_combination 4*h

/-- Wronskian-normalized Green product. -/
noncomputable def ax39Green (f g : ℝ → ℂ) (t : ℝ) : ℂ :=
  f t*g t/ax30Wronskian f g t

theorem ax39_green_basis_rescale (f g : ℝ → ℂ) (t : ℝ) (a b : ℂ)
    (ha : a≠0) (hb : b≠0) (hw : ax30Wronskian f g t≠0)
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    ax39Green (fun x => a*f x) (fun x => b*g x) t=ax39Green f g t := by
  have hdf := (hf.hasDerivAt.const_mul a).deriv
  have hdg := (hg.hasDerivAt.const_mul b).deriv
  have hW : ax30Wronskian (fun x => a*f x) (fun x => b*g x) t=
      a*b*ax30Wronskian f g t := by
    unfold ax30Wronskian
    rw [hdf,hdg]
    ring
  unfold ax39Green
  rw [hW]
  field_simp [ha,hb,hw]


/-- Exact endpoint/Green identity without square-root choices. -/
theorem ax39_dirichlet_green (T : ℝ) (f g : ℝ → ℂ) (t : ℝ) (a b : ℂ)
    (hf : f (t+T)=a*f t) (hg : g (t+T)=b*g t)
    (hw : ax30Wronskian f g t≠0) :
    ax39Dirichlet T f g t=(b-a)*ax30Wronskian f g t*ax39Green f g t := by
  rw [ax39_bloch_dirichlet T f g t a b hf hg]
  unfold ax39Green
  field_simp [hw]


end AX39TransferGreen


section AX40WholeLine
open scoped LinearPMap
open MeasureTheory

/-- A bounded reciprocal kinetic symbol on the genuine continuous momentum space. -/
noncomputable def ax40K (p : ℝ) : ℝ := (2*Real.pi*p)^2
noncomputable def ax40Weight (p : ℝ) : ℂ := (((1+ax40K p : ℝ):ℂ))⁻¹

theorem ax40_kinetic_nonnegative (p : ℝ) : 0≤ax40K p := sq_nonneg _

theorem ax40_weight_denominator (p : ℝ) : (1+(ax40K p:ℂ))≠0 := by
  have h : 0<1+ax40K p := by linarith [ax40_kinetic_nonnegative p]
  exact_mod_cast (ne_of_gt h)

theorem ax40_weight_nonzero (p : ℝ) : ax40Weight p≠0 := by
  unfold ax40Weight
  apply inv_ne_zero
  exact_mod_cast (show 1+ax40K p≠0 by linarith [ax40_kinetic_nonnegative p])

theorem ax40_weight_inverse (p : ℝ) : (1+(ax40K p:ℂ))*ax40Weight p=1 := by
  have h := ax40_weight_denominator p
  unfold ax40Weight
  push_cast
  exact mul_inv_cancel₀ h

theorem ax40_weight_real (p : ℝ) : (starRingEnd ℂ) (ax40Weight p)=ax40Weight p := by
  unfold ax40Weight
  simp

theorem ax40_weight_norm (p : ℝ) : ‖ax40Weight p‖≤1 := by
  unfold ax40Weight
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [ax40_kinetic_nonnegative p])]
  exact inv_le_one_of_one_le₀ (by linarith [ax40_kinetic_nonnegative p])

theorem ax40_weight_continuous : Continuous ax40Weight := by
  unfold ax40Weight ax40K
  exact (by fun_prop : Continuous (fun p : ℝ => ((1+(2*Real.pi*p)^2:ℝ):ℂ))).inv₀
    (fun p => by exact_mod_cast (show 1+(2*Real.pi*p)^2≠0 by nlinarith [sq_nonneg (2*Real.pi*p)]))

noncomputable abbrev ax40L2 := Lp ℂ 2 (volume : Measure ℝ)

theorem ax40_weight_memLp (f : ax40L2) : MemLp (fun p => ax40Weight p*f p) 2 volume := by
  apply (Lp.memLp f).mono (ax40_weight_continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
  filter_upwards [] with p
  change ‖ax40Weight p * f p‖ ≤ ‖f p‖
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (ax40_weight_norm p)

noncomputable def ax40Q (f : ax40L2) : ax40L2 := (ax40_weight_memLp f).toLp _

theorem ax40_Q_ae (f : ax40L2) : (fun p => ax40Q f p) =ᵐ[volume] (fun p => ax40Weight p*f p) :=
  (ax40_weight_memLp f).coeFn_toLp

theorem ax40_Q_add (f g : ax40L2) : ax40Q (f+g)=ax40Q f+ax40Q g := by
  apply Lp.ext
  filter_upwards [ax40_Q_ae (f+g),ax40_Q_ae f,ax40_Q_ae g,Lp.coeFn_add f g,
    Lp.coeFn_add (ax40Q f) (ax40Q g)] with p hfg hf hg ha hb
  rw [hfg,hb,ha]
  change ax40Weight p*(f p+g p)=ax40Q f p+ax40Q g p
  rw [hf,hg]
  ring

theorem ax40_Q_smul (a : ℂ) (f : ax40L2) : ax40Q (a • f)=a • ax40Q f := by
  apply Lp.ext
  filter_upwards [ax40_Q_ae (a • f),ax40_Q_ae f,Lp.coeFn_smul a f,
    Lp.coeFn_smul a (ax40Q f)] with p h1 h2 h3 h4
  rw [h1,h4,h3]
  change ax40Weight p*(a*f p)=a*ax40Q f p
  rw [h2]
  ring

noncomputable def ax40QLinear : ax40L2 →ₗ[ℂ] ax40L2 where
  toFun := ax40Q
  map_add' := ax40_Q_add
  map_smul' := ax40_Q_smul

theorem ax40_Q_injective : Function.Injective ax40QLinear := by
  intro f g h
  apply Lp.ext
  have he : (fun p => ax40Q f p) =ᵐ[volume] (fun p => ax40Q g p) := by
    change ax40Q f=ax40Q g at h
    rw [h]
  filter_upwards [ax40_Q_ae f,ax40_Q_ae g,he] with p hf hg he
  rw [hf,hg] at he
  exact mul_left_cancel₀ (ax40_weight_nonzero p) he

theorem ax40_Q_symmetric (f g : ax40L2) : inner ℂ (ax40QLinear f) g=inner ℂ f (ax40QLinear g) := by
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ax40_Q_ae f,ax40_Q_ae g] with p hf hg
  change inner ℂ (ax40Q f p) (g p)=inner ℂ (f p) (ax40Q g p)
  rw [hf,hg]
  simp only [RCLike.inner_apply,map_mul,ax40_weight_real]
  ring

/-- Generic inverse of an injective symmetric everywhere-defined linear map.
The operator is defined on the actual range; no domain density is assumed. -/
noncomputable def ax40Inverse {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Q : H →ₗ[ℂ] H) (hq : Function.Injective Q) : H →ₗ.[ℂ] H where
  domain := Q.range
  toFun := (LinearEquiv.ofInjective Q hq).symm.toLinearMap

theorem ax40_inverse_domain {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Q : H →ₗ[ℂ] H) (hq : Function.Injective Q) : (ax40Inverse Q hq).domain=Q.range := rfl

theorem ax40_inverse_right {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Q : H →ₗ[ℂ] H) (hq : Function.Injective Q) (x : H) :
    ax40Inverse Q hq ⟨Q x,⟨x,rfl⟩⟩=x := by
  change (LinearEquiv.ofInjective Q hq).symm ((LinearEquiv.ofInjective Q hq) x)=x
  exact LinearEquiv.symm_apply_apply _ _

theorem ax40_inverse_left {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Q : H →ₗ[ℂ] H) (hq : Function.Injective Q) (x : (ax40Inverse Q hq).domain) :
    Q (ax40Inverse Q hq x)=x.val := by
  exact congrArg Subtype.val ((LinearEquiv.ofInjective Q hq).apply_symm_apply x)

open scoped InnerProductSpace

theorem ax40_range_dense {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Q : H →ₗ[ℂ] H) (hq : Function.Injective Q)
    (hs : ∀ x y, inner ℂ (Q x) y=inner ℂ x (Q y)) : Dense (Q.range : Set H) := by
  have ho : Q.rangeᗮ=⊥ := by
    apply le_antisymm _ bot_le
    intro y hy
    have h := (Submodule.mem_orthogonal Q.range y).mp hy (Q (Q y)) ⟨Q y,rfl⟩
    rw [hs] at h
    have hz : Q y=0 := inner_self_eq_zero.mp h
    have hy0 : y = 0 := hq (by simpa using hz)
    rw [hy0]
    exact Submodule.zero_mem _
  have hc := Submodule.topologicalClosure_eq_top_iff.mpr ho
  intro x
  change x∈Q.range.topologicalClosure
  rw [hc]
  trivial

theorem ax40_inverse_symmetric {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Q : H →ₗ[ℂ] H) (hq : Function.Injective Q)
    (hs : ∀ x y, inner ℂ (Q x) y=inner ℂ x (Q y)) :
    (ax40Inverse Q hq).IsFormalAdjoint (ax40Inverse Q hq) := by
  intro x y
  have hx := ax40_inverse_left Q hq x
  have hy := ax40_inverse_left Q hq y
  calc
    inner ℂ (ax40Inverse Q hq x) y.val = inner ℂ (ax40Inverse Q hq x) (Q (ax40Inverse Q hq y)) := by rw [hy]
    _ = inner ℂ (Q (ax40Inverse Q hq x)) (ax40Inverse Q hq y) := (hs _ _).symm
    _ = inner ℂ x.val (ax40Inverse Q hq y) := by rw [hx]

theorem ax40_inverse_selfadjoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Q : H →ₗ[ℂ] H) (hq : Function.Injective Q)
    (hs : ∀ x y, inner ℂ (Q x) y=inner ℂ x (Q y)) : IsSelfAdjoint (ax40Inverse Q hq) := by
  let A := ax40Inverse Q hq
  have hd : Dense (A.domain : Set H) := ax40_range_dense Q hq hs
  have hle := (ax40_inverse_symmetric Q hq hs).le_adjoint hd
  apply LinearPMap.isSelfAdjoint_def.mpr
  symm
  apply LinearPMap.eq_of_le_of_domain_eq hle
  apply le_antisymm hle.1
  intro y hy
  let v := A.adjoint ⟨y,hy⟩
  have he (x : H) : inner ℂ v (Q x)=inner ℂ y x := by
    have h := LinearPMap.adjoint_isFormalAdjoint hd (⟨y,hy⟩ : A.adjoint.domain)
      (⟨Q x,⟨x,rfl⟩⟩ : A.domain)
    change inner ℂ v (Q x)=inner ℂ y (ax40Inverse Q hq ⟨Q x,⟨x,rfl⟩⟩) at h
    rw [ax40_inverse_right] at h
    exact h
  have hz : Q v=y := by
    have h := he (Q v-y)
    rw [← hs] at h
    have h' : inner ℂ (Q v-y) (Q v-y)=0 := by
      rw [inner_sub_left,h,sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h')
  exact ⟨v,hz⟩

/-- Plancherel is used on the genuine Lebesgue L² space, not on a sequence model. -/
noncomputable def ax40Fourier : ax40L2 ≃ₗᵢ[ℂ] ax40L2 := Lp.fourierTransformₗᵢ ℝ ℂ

noncomputable def ax40PositionQ : ax40L2 →ₗ[ℂ] ax40L2 :=
  ax40Fourier.symm.toLinearEquiv.toLinearMap.comp (ax40QLinear.comp ax40Fourier.toLinearEquiv.toLinearMap)

theorem ax40_position_Q_apply (f : ax40L2) : ax40PositionQ f=ax40Fourier.symm (ax40QLinear (ax40Fourier f)) := rfl

theorem ax40_position_Q_injective : Function.Injective ax40PositionQ := by
  intro f g h
  apply ax40Fourier.injective
  apply ax40_Q_injective
  apply ax40Fourier.symm.injective
  exact h

theorem ax40_position_Q_symmetric (f g : ax40L2) : inner ℂ (ax40PositionQ f) g=inner ℂ f (ax40PositionQ g) := by
  rw [ax40_position_Q_apply,ax40_position_Q_apply]
  calc
    inner ℂ (ax40Fourier.symm (ax40QLinear (ax40Fourier f))) g =
        inner ℂ (ax40QLinear (ax40Fourier f)) (ax40Fourier g) := by
      simpa only [ax40Fourier.symm_apply_apply] using ax40Fourier.symm.inner_map_map (ax40QLinear (ax40Fourier f)) (ax40Fourier g)
    _ = inner ℂ (ax40Fourier f) (ax40QLinear (ax40Fourier g)) := ax40_Q_symmetric _ _
    _ = inner ℂ f (ax40Fourier.symm (ax40QLinear (ax40Fourier g))) := by
      simpa only [ax40Fourier.symm_apply_apply] using (ax40Fourier.symm.inner_map_map (ax40Fourier f) (ax40QLinear (ax40Fourier g))).symm

noncomputable def ax40ShiftedFree : ax40L2 →ₗ.[ℂ] ax40L2 := ax40Inverse ax40PositionQ ax40_position_Q_injective

noncomputable def ax40Free : ax40L2 →ₗ.[ℂ] ax40L2 :=
  atAddBounded ax40ShiftedFree (-(1 : ax40L2 →L[ℂ] ax40L2))

theorem ax40_shifted_selfadjoint : IsSelfAdjoint ax40ShiftedFree :=
  ax40_inverse_selfadjoint _ _ ax40_position_Q_symmetric

theorem ax40_free_selfadjoint : IsSelfAdjoint ax40Free := by
  apply at_add_bounded_selfadjoint _ _ ax40_shifted_selfadjoint
  intro x y
  change inner ℂ (-x) y=inner ℂ x (-y)
  rw [inner_neg_left,inner_neg_right]

theorem ax40_free_closed : ax40Free.IsClosed := ax40_free_selfadjoint.isClosed

theorem ax40_free_dense : Dense (ax40Free.domain : Set ax40L2) := ax40_free_selfadjoint.dense_domain

theorem ax40_free_action (x : ax40Free.domain) : ax40Free x=ax40ShiftedFree x-x.val := by
  change ax40ShiftedFree x+(-x.val)=ax40ShiftedFree x-x.val
  rw [sub_eq_add_neg]

theorem ax40_free_fourier_domain (f : ax40L2) : f∈ax40Free.domain ↔ ax40Fourier f∈ax40QLinear.range := by
  change f∈ax40PositionQ.range ↔ ax40Fourier f∈ax40QLinear.range
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨ax40Fourier g,by simp [ax40_position_Q_apply]⟩
  · rintro ⟨g,hg⟩
    refine ⟨ax40Fourier.symm g,?_⟩
    rw [ax40_position_Q_apply,ax40Fourier.apply_symm_apply,hg,ax40Fourier.symm_apply_apply]

theorem ax40_free_fourier_action (x : ax40Free.domain) :
    (fun p => ax40Fourier (ax40Free x) p) =ᵐ[volume]
      (fun p => (ax40K p:ℂ)*ax40Fourier x.val p) := by
  have h := ax40_inverse_left ax40PositionQ ax40_position_Q_injective x
  change ax40PositionQ (ax40ShiftedFree x)=x.val at h
  have hf : ax40QLinear (ax40Fourier (ax40ShiftedFree x))=ax40Fourier x.val := by
    simpa only [ax40_position_Q_apply,ax40Fourier.apply_symm_apply] using congrArg ax40Fourier h
  rw [ax40_free_action,map_sub]
  filter_upwards [Lp.coeFn_sub (ax40Fourier (ax40ShiftedFree x)) (ax40Fourier x.val),
    ax40_Q_ae (ax40Fourier (ax40ShiftedFree x))] with p hsub hq
  change ax40QLinear (ax40Fourier (ax40ShiftedFree x)) p = _ at hq
  rw [hf] at hq
  change (ax40Fourier (ax40ShiftedFree x)-ax40Fourier x.val) p = _
  rw [hsub]
  have he := ax40_weight_inverse p
  change ax40Fourier (ax40ShiftedFree x) p-ax40Fourier x.val p = _
  linear_combination -(1+(ax40K p:ℂ))*hq - ax40Fourier (ax40ShiftedFree x) p*he

theorem ax40_momentum_range_iff (f : ax40L2) : f∈ax40QLinear.range ↔
    MemLp (fun p => (1+(ax40K p:ℂ))*f p) 2 volume := by
  constructor
  · rintro ⟨g,rfl⟩
    apply (Lp.memLp g).ae_eq
    filter_upwards [ax40_Q_ae g] with p h
    change g p=(1+(ax40K p:ℂ))*ax40Q g p
    rw [h,← mul_assoc,ax40_weight_inverse,one_mul]
  · intro h
    let g := h.toLp _
    refine ⟨g,?_⟩
    apply Lp.ext
    filter_upwards [ax40_Q_ae g,h.coeFn_toLp] with p hp hg
    change ax40Q g p=f p
    rw [hp]
    change g p=(1+(ax40K p:ℂ))*f p at hg
    rw [hg,← mul_assoc,mul_comm (ax40Weight p),ax40_weight_inverse,one_mul]

theorem ax40_free_domain_weighted (f : ax40L2) : f∈ax40Free.domain ↔
    MemLp (fun p => (1+(ax40K p:ℂ))*ax40Fourier f p) 2 volume := by
  rw [ax40_free_fourier_domain,ax40_momentum_range_iff]

noncomputable def ax40Schrodinger (v : Lp ℂ ⊤ (volume : Measure ℝ)) : ax40L2 →ₗ.[ℂ] ax40L2 :=
  atAddBounded ax40Free (atL2Multiply volume v)

theorem ax40_schrodinger_domain (v : Lp ℂ ⊤ (volume : Measure ℝ)) (f : ax40L2) :
    f∈(ax40Schrodinger v).domain ↔ MemLp (fun p => (1+(ax40K p:ℂ))*ax40Fourier f p) 2 volume :=
  ax40_free_domain_weighted f

theorem ax40_schrodinger_selfadjoint (v : Lp ℂ ⊤ (volume : Measure ℝ))
    (hv : ∀ᵐ x ∂(volume : Measure ℝ), (starRingEnd ℂ) (v x)=v x) : IsSelfAdjoint (ax40Schrodinger v) :=
  at_add_bounded_selfadjoint _ _ ax40_free_selfadjoint (at_l2_multiply_symmetric _ v hv)

theorem ax40_schrodinger_closed (v : Lp ℂ ⊤ (volume : Measure ℝ))
    (hv : ∀ᵐ x ∂(volume : Measure ℝ), (starRingEnd ℂ) (v x)=v x) : (ax40Schrodinger v).IsClosed :=
  (ax40_schrodinger_selfadjoint v hv).isClosed

theorem ax40_schrodinger_dense (v : Lp ℂ ⊤ (volume : Measure ℝ)) : Dense ((ax40Schrodinger v).domain : Set ax40L2) := ax40_free_dense

theorem ax40_schrodinger_action (v : Lp ℂ ⊤ (volume : Measure ℝ)) (f : (ax40Schrodinger v).domain) :
    (fun x => ax40Schrodinger v f x) =ᵐ[volume] (fun x => ax40Free f x+v x*f.val x) := by
  rw [show ax40Schrodinger v f=ax40Free f+atL2Multiply volume v f.val from rfl]
  filter_upwards [Lp.coeFn_add (ax40Free f) (atL2Multiply volume v f.val),at_l2_multiply_ae volume v f.val] with x h1 h2

  rw [h1]
  change ax40Free f x+atL2Multiply volume v f.val x=_
  rw [h2]

end AX40WholeLine

section AX40SchwartzConnection
open MeasureTheory
open scoped LinearPMap SchwartzMap

theorem ax40_kinetic_temperate : Function.HasTemperateGrowth (fun p : ℝ => (ax40K p:ℂ)) := by
  apply Function.Complex.hasTemperateGrowth_ofReal.comp
  unfold ax40K
  exact ((Function.HasTemperateGrowth.const (2*Real.pi)).fun_mul Function.HasTemperateGrowth.id).fun_pow 2

noncomputable def ax40SchwartzK (f : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℂ :=
  SchwartzMap.fourierMultiplierCLM ℂ (fun p : ℝ => (ax40K p:ℂ)) f

theorem ax40_schwartz_K_fourier (f : SchwartzMap ℝ ℂ) (p : ℝ) :
    FourierTransform.fourier (ax40SchwartzK f) p=(ax40K p:ℂ)*FourierTransform.fourier f p := by
  unfold ax40SchwartzK
  rw [SchwartzMap.fourierMultiplierCLM_apply]
  simp [SchwartzMap.smulLeftCLM_apply_apply ax40_kinetic_temperate,smul_eq_mul]

theorem ax40_schwartz_K_laplacian (f : SchwartzMap ℝ ℂ) :
    ax40SchwartzK f= -Laplacian.laplacian f := by
  rw [SchwartzMap.laplacian_eq_fourierMultiplierCLM]
  unfold ax40SchwartzK
  have hg : (fun p : ℝ => (ax40K p:ℂ)) =
      (fun p : ℝ => (((2*Real.pi)^2 * ‖p‖^2 : ℝ):ℂ)) := by
    funext p
    apply congrArg (fun x : ℝ => (x:ℂ))
    rw [Real.norm_eq_abs,sq_abs]
    unfold ax40K
    ring
  rw [hg]
  have htemp : Function.HasTemperateGrowth (fun p : ℝ => (2*Real.pi)^2 * ‖p‖^2) :=
    (Function.HasTemperateGrowth.const ((2*Real.pi)^2)).fun_mul (Function.hasTemperateGrowth_norm_sq ℝ)
  have hreal := SchwartzMap.fourierMultiplierCLM_ofReal ℂ (F := ℂ) htemp f
  have he : (fun p : ℝ => (2*Real.pi)^2*‖p‖^2) =
      (2*Real.pi)^2 • (fun p : ℝ => ‖p‖^2) := rfl
  calc
    _ = SchwartzMap.fourierMultiplierCLM ℂ (fun p : ℝ => (2*Real.pi)^2*‖p‖^2) f := by
      exact hreal
    _ = _ := by
      rw [he, SchwartzMap.fourierMultiplierCLM_smul (Function.hasTemperateGrowth_norm_sq ℝ)]
      simp

theorem ax40_schwartz_fourier_L2 (f : SchwartzMap ℝ ℂ) :
    ax40Fourier (f.toLp 2 (volume : Measure ℝ))= (FourierTransform.fourier f).toLp 2 (volume : Measure ℝ) :=
  SchwartzMap.toLp_fourier_eq f

theorem ax41_schwartz_coe (f : SchwartzMap ℝ ℂ) :
    (fun p => f.toLp 2 (volume : Measure ℝ) p) =ᵐ[volume] (fun p => f p) := by
  exact f.coeFn_toLp 2 volume

set_option maxHeartbeats 2000000 in
theorem ax40_schwartz_domain (f : SchwartzMap ℝ ℂ) : f.toLp 2 (volume : Measure ℝ)∈ax40Free.domain := by
  rw [ax40_free_domain_weighted,ax40_schwartz_fourier_L2]
  let g := FourierTransform.fourier f
  let h := FourierTransform.fourier (ax40SchwartzK f)
  have hm := (Lp.memLp (g.toLp 2 (volume : Measure ℝ))).add (Lp.memLp (h.toLp 2 (volume : Measure ℝ)))
  apply hm.ae_eq
  filter_upwards [ax41_schwartz_coe g, ax41_schwartz_coe h] with p hg hh
  change g.toLp 2 (volume : Measure ℝ) p+h.toLp 2 (volume : Measure ℝ) p=(1+(ax40K p:ℂ))*g.toLp 2 (volume : Measure ℝ) p
  rw [hg,hh]
  change g p+FourierTransform.fourier (ax40SchwartzK f) p=(1+(ax40K p:ℂ))*g p
  rw [ax40_schwartz_K_fourier]
  change g p+(ax40K p:ℂ)*g p=(1+(ax40K p:ℂ))*g p
  ring

set_option maxHeartbeats 2000000 in
theorem ax40_schwartz_action (f : SchwartzMap ℝ ℂ) :
    ax40Free ⟨f.toLp 2 (volume : Measure ℝ),ax40_schwartz_domain f⟩=(ax40SchwartzK f).toLp 2 (volume : Measure ℝ) := by
  apply ax40Fourier.injective
  rw [ax40_schwartz_fourier_L2]
  apply Lp.ext
  have ha := ax40_free_fourier_action ⟨f.toLp 2 (volume : Measure ℝ),ax40_schwartz_domain f⟩
  change (fun p => ax40Fourier (ax40Free ⟨f.toLp 2 (volume : Measure ℝ),ax40_schwartz_domain f⟩) p) =ᵐ[volume]
    (fun p => (ax40K p:ℂ)*ax40Fourier (f.toLp 2 (volume : Measure ℝ)) p) at ha
  rw [ax40_schwartz_fourier_L2] at ha
  filter_upwards [ha,ax41_schwartz_coe (FourierTransform.fourier f),
    ax41_schwartz_coe (FourierTransform.fourier (ax40SchwartzK f))] with p h h1 h2
  rw [h,h1,h2,ax40_schwartz_K_fourier]

theorem ax40_schwartz_differential_action (f : SchwartzMap ℝ ℂ) :
    ax40Free ⟨f.toLp 2 (volume : Measure ℝ),ax40_schwartz_domain f⟩=(-Laplacian.laplacian f).toLp 2 (volume : Measure ℝ) := by
  rw [ax40_schwartz_action,ax40_schwartz_K_laplacian]

set_option maxHeartbeats 2000000 in
theorem ax40_schrodinger_schwartz_action (v : Lp ℂ ⊤ (volume : Measure ℝ)) (f : SchwartzMap ℝ ℂ) :
    (fun x => ax40Schrodinger v ⟨f.toLp 2 (volume : Measure ℝ),ax40_schwartz_domain f⟩ x) =ᵐ[volume]
      (fun x => -Laplacian.laplacian f x+v x*f x) := by
  have ha := ax40_schrodinger_action v ⟨f.toLp 2 (volume : Measure ℝ),ax40_schwartz_domain f⟩
  change (fun x => ax40Schrodinger v ⟨f.toLp 2 (volume : Measure ℝ),ax40_schwartz_domain f⟩ x) =ᵐ[volume]
    (fun x => ax40Free ⟨f.toLp 2 (volume : Measure ℝ),ax40_schwartz_domain f⟩ x+v x*f.toLp 2 (volume : Measure ℝ) x) at ha
  rw [ax40_schwartz_differential_action] at ha
  filter_upwards [ha,ax41_schwartz_coe f,
    ax41_schwartz_coe (-Laplacian.laplacian f)] with x h h1 h2
  rw [h,h1,h2]
  rfl

end AX40SchwartzConnection

section AX40AnalyticCancellation

/-- At a scalar unimodular monodromy, differentiating the determinant
forces the first derivative of its trace to vanish. This proves the
local double-zero mechanism; no assertion that every closed gap is
scalar is implicit in this statement. -/
theorem ax40_scalar_det_derivative (a b c d : ℂ → ℂ) (z s : ℂ)
    (ha : DifferentiableAt ℂ a z) (hb : DifferentiableAt ℂ b z)
    (hc : DifferentiableAt ℂ c z) (hd : DifferentiableAt ℂ d z)
    (hdet : ∀ w, a w*d w-b w*c w=1)
    (ha0 : a z=s) (hd0 : d z=s) (hb0 : b z=0) (hc0 : c z=0) (hs : s≠0) :
    deriv a z+deriv d z=0 := by
  have h := (ha.hasDerivAt.mul hd.hasDerivAt).sub (hb.hasDerivAt.mul hc.hasDerivAt)
  have he : a*d-b*c=(fun _ : ℂ => (1:ℂ)) := funext hdet
  rw [he] at h
  have hh := h.deriv
  rw [deriv_const,ha0,hd0,hb0,hc0] at hh
  have hz : s*(deriv a z+deriv d z)=0 := by linear_combination -hh
  exact (mul_eq_zero.mp hz).resolve_left hs

theorem ax40_scalar_trace_derivative (a b c d : ℂ → ℂ) (z s : ℂ)
    (ha : DifferentiableAt ℂ a z) (hb : DifferentiableAt ℂ b z)
    (hc : DifferentiableAt ℂ c z) (hd : DifferentiableAt ℂ d z)
    (hdet : ∀ w, a w*d w-b w*c w=1)
    (ha0 : a z=s) (hd0 : d z=s) (hb0 : b z=0) (hc0 : c z=0) (hs : s≠0) :
    deriv (a+d) z=0 := by
  rw [deriv_add ha hd]
  exact ax40_scalar_det_derivative a b c d z s ha hb hc hd hdet ha0 hd0 hb0 hc0 hs

theorem ax40_scalar_discriminant_zero (a b c d : ℂ → ℂ) (z s : ℂ)
    (hdet : a z*d z-b z*c z=1)
    (ha : a z=s) (hd : d z=s) (hb : b z=0) (hc : c z=0) :
    (a z+d z)^2-4=0 := by
  rw [ha,hd,hb,hc] at hdet
  rw [ha,hd]
  linear_combination 4*hdet

theorem ax40_scalar_discriminant_derivative (a b c d : ℂ → ℂ) (z s : ℂ)
    (ha : DifferentiableAt ℂ a z) (hb : DifferentiableAt ℂ b z)
    (hc : DifferentiableAt ℂ c z) (hd : DifferentiableAt ℂ d z)
    (hdet : ∀ w, a w*d w-b w*c w=1)
    (ha0 : a z=s) (hd0 : d z=s) (hb0 : b z=0) (hc0 : c z=0) (hs : s≠0) :
    deriv (fun w => (a w+d w)^2-4) z=0 := by
  have ht := ax40_scalar_det_derivative a b c d z s ha hb hc hd hdet ha0 hd0 hb0 hc0 hs
  have h := ((ha.hasDerivAt.add hd.hasDerivAt).pow 2).sub_const 4
  change HasDerivAt (fun w => (a w+d w)^2-4) _ z at h
  rw [h.deriv,ht]
  simp

/-- Exact cancellation of a common finite or infinite-product factor,
expressed at the level of its nonzero limit. -/
theorem ax40_cancel_common_factor (P D C A B : ℂ)
    (hA : A=P*C) (hB : B=D*C) : A*D=B*P := by
  rw [hA,hB]
  ring

theorem ax40_cancel_ratio (P D C A B : ℂ) (hC : C≠0) (hD : D≠0)
    (hA : A=P*C) (hB : B=D*C) : A/B=P/D := by
  rw [hA,hB]
  field_simp [hC,hD]

/-- Taking a limit of the common tail before forming the quotient avoids
any division by a vanishing truncated factor. -/
theorem ax40_product_tail_limit (P D : ℂ) (C : ℕ → ℂ) (c : ℂ)
    (h : Filter.Tendsto C Filter.atTop (nhds c)) :
    Filter.Tendsto (fun n => P*C n) Filter.atTop (nhds (P*c)) ∧
    Filter.Tendsto (fun n => D*C n) Filter.atTop (nhds (D*c)) :=
  ⟨tendsto_const_nhds.mul h,tendsto_const_nhds.mul h⟩

theorem ax40_product_tail_ratio (P D : ℂ) (C : ℕ → ℂ) (c : ℂ)
    (h : Filter.Tendsto C Filter.atTop (nhds c)) (hc : c≠0) (hd : D≠0) :
    Filter.Tendsto (fun n => (P*C n)/(D*C n)) Filter.atTop (nhds (P/D)) := by
  obtain ⟨hP,hD⟩ := ax40_product_tail_limit P D C c h
  have ht := hP.div hD (mul_ne_zero hd hc)
  rwa [ax40_cancel_ratio P D c (P*c) (D*c) hc hd rfl rfl] at ht

/-- A bounded entire quotient that has a normalized value is identically
that value. Analytic extension and growth are independent obligations. -/
theorem ax40_entire_unit_constant (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (hb : Bornology.IsBounded (Set.range F)) (z : ℂ) (hz : F z=1) : ∀ w, F w=1 := by
  intro w
  exact (hF.apply_eq_apply_of_bounded hb w z).trans hz

open scoped Asymptotics

theorem ax40_entire_polynomial (F : ℂ → ℂ) (n : ℕ) (hF : Differentiable ℂ F)
    (hg : F =O[Bornology.cobounded ℂ] (fun z : ℂ => z^n)) :
    ∃ P : Polynomial ℂ, P.natDegree≤n ∧ ∀ z, P.eval z=F z := by
  classical
  induction n generalizing F with
  | zero =>
    have hb : F =O[Filter.cocompact ℂ] (fun _ : ℂ => (1:ℝ)) := by
      rw [← Metric.cobounded_eq_cocompact]
      refine hg.trans (Asymptotics.isBigO_of_le _ fun z => ?_)
      simp
    have hr : Bornology.IsBounded (Set.range F) := by
      exact hF.continuous.isBounded_range_iff_isBigO.2 hb
    refine ⟨Polynomial.C (F 0), by simp, fun z => ?_⟩
    simpa using hF.apply_eq_apply_of_bounded hr 0 z
  | succ n ih =>
    have hconst : (fun _ : ℂ => F 0) =O[Bornology.cobounded ℂ] (fun z : ℂ => z^(n+1)) := by
      refine (Asymptotics.isBigO_const_one ℂ (F 0) _).trans ?_
      simpa using (Asymptotics.isBigO_pow_pow_cobounded_of_le (R := ℂ) (Nat.zero_le (n+1)))
    have hsub : (fun z => F z - F 0) =O[Bornology.cobounded ℂ] (fun z => z^(n+1)) := hg.sub hconst
    have hne : ∀ᶠ z : ℂ in Bornology.cobounded ℂ, z ≠ 0 := by
      rw [Metric.cobounded_eq_cocompact]
      change {z : ℂ | z ≠ 0} ∈ Filter.cocompact ℂ
      exact Filter.mem_cocompact.mpr ⟨{0}, isCompact_singleton, by
        intro z hz
        change z ∉ ({0} : Set ℂ) at hz
        change z ≠ 0
        intro he
        apply hz
        simpa only [Set.mem_singleton_iff] using he⟩
    have hs : dslope F 0 =O[Bornology.cobounded ℂ] (fun z : ℂ => z^n) := by
      refine ((Asymptotics.isBigO_refl (fun z : ℂ => z⁻¹) _).mul hsub).congr' ?_ ?_
      · filter_upwards [hne] with z hz
        simp [dslope_of_ne F hz, slope_def_field, div_eq_mul_inv, mul_comm]
      · filter_upwards [hne] with z hz
        simp only [pow_succ]
        field_simp
    have hd : Differentiable ℂ (dslope F 0) := by
      apply differentiableOn_univ.mp
      exact (Complex.differentiableOn_dslope (f := F) (c := (0:ℂ)) (s := Set.univ) (by simp)).2 hF.differentiableOn
    obtain ⟨P,hP,hval⟩ := ih (dslope F 0) hd hs
    refine ⟨Polynomial.X * P + Polynomial.C (F 0), ?_, ?_⟩
    · calc
        (Polynomial.X * P + Polynomial.C (F 0)).natDegree ≤ max (Polynomial.X * P).natDegree (Polynomial.C (F 0)).natDegree :=
          Polynomial.natDegree_add_le _ _
        _ ≤ n+1 := by
          apply max_le
          · calc
              (Polynomial.X * P).natDegree ≤ Polynomial.X.natDegree + P.natDegree := Polynomial.natDegree_mul_le
              _ ≤ n+1 := by simp; omega
          · simp
    · intro z
      rw [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,hval]
      have h := sub_smul_dslope F 0 z
      simp [smul_eq_mul] at h
      linear_combination h

theorem ax40_entire_polynomial_family (F : ℝ → ℂ → ℂ) (n : ℕ)
    (hF : ∀ t, Differentiable ℂ (F t))
    (hg : ∀ t, F t =O[Bornology.cobounded ℂ] (fun z : ℂ => z^n)) :
    ∃ P : ℝ → Polynomial ℂ, (∀ t, (P t).natDegree≤n) ∧ ∀ t z, (P t).eval z=F t z := by
  classical
  have h (t : ℝ) := ax40_entire_polynomial (F t) n (hF t) (hg t)
  choose P hP he using h
  exact ⟨P,hP,he⟩

end AX40AnalyticCancellation

/-! AX46: Hadamard regular-remainder calculus and renormalized coincidence
limits. This constructs the regular subtraction sector on the actual
Schwartz dual. It does NOT establish the position-dependent Hadamard
wavefront equality or derive the curvature anomaly from a parametrix.
The vacuum reference and the trace normalization must not be mistaken
for proofs of those missing statements. -/
section AX46Hadamard
open scoped SchwartzMap InnerProductSpace
open MeasureTheory

noncomputable def ax46Regular (R : SchwartzMap avPairSpace ℂ) :
    TemperedDistribution avPairSpace ℂ :=
  SchwartzMap.toTemperedDistributionCLM avPairSpace ℂ volume R

theorem ax46_regular_eval (R f : SchwartzMap avPairSpace ℂ) :
    ax46Regular R f = ∫ x, f x * R x := by
  simp only [ax46Regular, SchwartzMap.toTemperedDistributionCLM_apply_apply, smul_eq_mul]

theorem ax46_regular_add (R S : SchwartzMap avPairSpace ℂ) :
    ax46Regular (R+S) = ax46Regular R+ax46Regular S := by
  exact map_add (SchwartzMap.toTemperedDistributionCLM avPairSpace ℂ volume) R S

theorem ax46_regular_sub (R S : SchwartzMap avPairSpace ℂ) :
    ax46Regular (R-S) = ax46Regular R-ax46Regular S := by
  exact map_sub (SchwartzMap.toTemperedDistributionCLM avPairSpace ℂ volume) R S

theorem ax46_regular_smul (c : ℂ) (R : SchwartzMap avPairSpace ℂ) :
    ax46Regular (c • R) = c • ax46Regular R := by
  exact map_smul (SchwartzMap.toTemperedDistributionCLM avPairSpace ℂ volume) c R

/-- Actual localized Fourier transform of a smooth temperate density. -/
theorem ax46_temperate_localized_fourier (R : avPairSpace → ℂ)
    (hR : Function.HasTemperateGrowth R) (f : SchwartzMap avPairSpace ℂ)
    (q : avPairSpace) :
    hR.toTemperedDistribution volume (avLocalizedTest q f) =
      FourierTransform.fourier (SchwartzMap.smulLeftCLM ℂ R f) (-q) := by
  have he := Function.HasTemperateGrowth.toTemperedDistribution_apply (volume : Measure avPairSpace) hR (avLocalizedTest q f)
  rw [he]
  change (∫ x, avLocalizedTest q f x • R x) =
    (FourierTransform.fourier (SchwartzMap.smulLeftCLM ℂ R f : avPairSpace → ℂ)) (-q)
  rw [Real.fourier_eq']
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  dsimp only
  rw [av_localized_test_eval, SchwartzMap.smulLeftCLM_apply_apply hR]
  have hphase : -2 * Real.pi * inner ℝ x (-q) =
      2 * Real.pi * inner ℝ x q := by
    rw [inner_neg_right]
    ring
  rw [hphase]
  simp only [avLocalPhase, smul_eq_mul]
  ring

theorem ax46_temperate_localized_rapid (R : avPairSpace → ℂ)
    (hR : Function.HasTemperateGrowth R) (f : SchwartzMap avPairSpace ℂ) (N : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ q : avPairSpace,
      ‖hR.toTemperedDistribution volume (avLocalizedTest q f)‖≤C*avDecay N q := by
  obtain ⟨C,hC,h⟩ := av_schwartz_decay_uniform
    (FourierTransform.fourier (SchwartzMap.smulLeftCLM ℂ R f)) N
  refine ⟨C,hC,fun q => ?_⟩
  rw [ax46_temperate_localized_fourier R hR f q]
  simpa [avDecay] using h (-q)

/-- Uniform conic decay at every order for a fixed localization test. -/
def ax46Rapid (W : TemperedDistribution avPairSpace ℂ)
    (f : SchwartzMap avPairSpace ℂ) (S : Set avPairSpace) : Prop :=
  ∀ N : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ q∈S,
    ‖W (avLocalizedTest q f)‖≤C*avDecay N q

theorem ax46_rapid_mono (W : TemperedDistribution avPairSpace ℂ)
    (f : SchwartzMap avPairSpace ℂ) {S T : Set avPairSpace}
    (h : ax46Rapid W f S) (hST : T⊆S) : ax46Rapid W f T := by
  intro N
  obtain ⟨C,hC,hb⟩ := h N
  exact ⟨C,hC,fun q hq => hb q (hST hq)⟩

theorem ax46_rapid_add (W V : TemperedDistribution avPairSpace ℂ)
    (f : SchwartzMap avPairSpace ℂ) (S : Set avPairSpace)
    (hW : ax46Rapid W f S) (hV : ax46Rapid V f S) : ax46Rapid (W+V) f S := by
  intro N
  obtain ⟨A,hA,ha⟩ := hW N
  obtain ⟨B,hB,hb⟩ := hV N
  refine ⟨A+B,add_nonneg hA hB,fun q hq => ?_⟩
  change ‖W (avLocalizedTest q f)+V (avLocalizedTest q f)‖≤(A+B)*avDecay N q
  calc
    _ ≤ ‖W (avLocalizedTest q f)‖+‖V (avLocalizedTest q f)‖ := norm_add_le _ _
    _ ≤ A*avDecay N q+B*avDecay N q := add_le_add (ha q hq) (hb q hq)
    _ = _ := by ring

theorem ax46_rapid_neg (W : TemperedDistribution avPairSpace ℂ)
    (f : SchwartzMap avPairSpace ℂ) (S : Set avPairSpace)
    (hW : ax46Rapid W f S) : ax46Rapid (-W) f S := by
  intro N
  obtain ⟨C,hC,h⟩ := hW N
  refine ⟨C,hC,fun q hq => ?_⟩
  change ‖-W (avLocalizedTest q f)‖≤C*avDecay N q
  simpa only [norm_neg] using h q hq

theorem ax46_rapid_sub (W V : TemperedDistribution avPairSpace ℂ)
    (f : SchwartzMap avPairSpace ℂ) (S : Set avPairSpace)
    (hW : ax46Rapid W f S) (hV : ax46Rapid V f S) : ax46Rapid (W-V) f S := by
  rw [sub_eq_add_neg]
  exact ax46_rapid_add W (-V) f S hW (ax46_rapid_neg V f S hV)

theorem ax46_rapid_regular (R : avPairSpace → ℂ) (hR : Function.HasTemperateGrowth R)
    (f : SchwartzMap avPairSpace ℂ) (S : Set avPairSpace) :
    ax46Rapid (hR.toTemperedDistribution volume) f S := by
  intro N
  obtain ⟨C,hC,h⟩ := ax46_temperate_localized_rapid R hR f N
  exact ⟨C,hC,fun q _ => h q⟩

/-- Adding a regular density cannot create OR cancel a nonrapid direction.
This is a two-sided localization statement, not the full WF equality. -/
theorem ax46_rapid_regular_iff (W : TemperedDistribution avPairSpace ℂ)
    (R : avPairSpace → ℂ) (hR : Function.HasTemperateGrowth R)
    (f : SchwartzMap avPairSpace ℂ) (S : Set avPairSpace) :
    ax46Rapid (W+hR.toTemperedDistribution volume) f S ↔ ax46Rapid W f S := by
  have h := ax46_rapid_regular R hR f S
  constructor
  · intro hW
    simpa only [add_sub_cancel_right] using
      ax46_rapid_sub (W+hR.toTemperedDistribution volume) (hR.toTemperedDistribution volume) f S hW h
  · intro hW
    exact ax46_rapid_add W _ f S hW h

theorem ax46_vacuum_regular_conic (g : avSpaceTime → ℂ) (hg : Function.HasTemperateGrowth g)
    (R : avPairSpace → ℂ) (hR : Function.HasTemperateGrowth R)
    (f : SchwartzMap avPairSpace ℂ) (d : ℝ) (hd : 0<d) (hd1 : d≤1) :
    ax46Rapid (avPairConformal g (avPairVacuum 0)+hR.toTemperedDistribution volume) f
      {q | d*‖q‖≤|(avPairFirst q).ofLp.1-‖(avPairFirst q).ofLp.2‖| ∨
        d*‖q‖≤‖avPairFirst q+avPairSecond q‖} := by
  apply (ax46_rapid_regular_iff _ R hR f _).2
  intro N
  exact ax29_conformal_joint_rapid g hg f d hd hd1 N

/-- Exact distributional subtraction before restricting to the diagonal. -/
noncomputable def ax46RelativeState (H : TemperedDistribution avPairSpace ℂ)
    (R : SchwartzMap avPairSpace ℂ) : TemperedDistribution avPairSpace ℂ := H+ax46Regular R

theorem ax46_subtraction (H : TemperedDistribution avPairSpace ℂ)
    (R : SchwartzMap avPairSpace ℂ) : ax46RelativeState H R-H=ax46Regular R := by
  unfold ax46RelativeState
  abel

theorem ax46_state_difference (H : TemperedDistribution avPairSpace ℂ)
    (R S : SchwartzMap avPairSpace ℂ) :
    ax46RelativeState H R-ax46RelativeState H S=ax46Regular (R-S) := by
  rw [ax46_regular_sub]
  unfold ax46RelativeState
  abel

theorem ax46_reference_shift (H : TemperedDistribution avPairSpace ℂ)
    (R S : SchwartzMap avPairSpace ℂ) :
    ax46RelativeState (H+ax46Regular S) (R-S)=ax46RelativeState H R := by
  rw [ax46RelativeState,ax46_regular_sub,ax46RelativeState]
  abel

/-- All finite directional derivative words on a smooth remainder. -/
noncomputable def ax46Jet : List avPairSpace → SchwartzMap avPairSpace ℂ → SchwartzMap avPairSpace ℂ
  | [], R => R
  | v::vs, R => LineDeriv.lineDerivOp v (ax46Jet vs R)

noncomputable def ax46DistJet : List avPairSpace → TemperedDistribution avPairSpace ℂ →
    TemperedDistribution avPairSpace ℂ
  | [], W => W
  | v::vs, W => LineDeriv.lineDerivOp v (ax46DistJet vs W)

theorem ax46_jet_distribution (vs : List avPairSpace) (R : SchwartzMap avPairSpace ℂ) :
    ax46DistJet vs (ax46Regular R)=ax46Regular (ax46Jet vs R) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [ax46DistJet, ax46Jet, ih]
    unfold ax46Regular
    exact TemperedDistribution.lineDerivOp_toTemperedDistributionCLM_eq
      (μ := (volume : Measure avPairSpace)) (ax46Jet vs R) v

noncomputable def ax46Diagonal (x : avSpaceTime) : avPairSpace := WithLp.toLp 2 (x,x)

theorem ax46_diagonal_continuous : Continuous ax46Diagonal := by
  change Continuous (fun x : avSpaceTime =>
    (WithLp.prodContinuousLinearEquiv 2 ℝ avSpaceTime avSpaceTime).symm (x,x))
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ avSpaceTime avSpaceTime).symm.continuous.comp
    (continuous_id.prodMk continuous_id)

noncomputable def ax46Coincidence (vs : List avPairSpace) (R : SchwartzMap avPairSpace ℂ)
    (x : avSpaceTime) : ℂ := ax46Jet vs R (ax46Diagonal x)

theorem ax46_coincidence_limit (vs : List avPairSpace) (R : SchwartzMap avPairSpace ℂ)
    (x : avSpaceTime) : Tendsto (fun q : avPairSpace => ax46Jet vs R q)
      (𝓝 (ax46Diagonal x)) (𝓝 (ax46Coincidence vs R x)) := by
  exact (ax46Jet vs R).continuous.continuousAt

theorem ax46_coincidence_path (vs : List avPairSpace) (R : SchwartzMap avPairSpace ℂ)
    (x : avSpaceTime) (p : ℝ → avPairSpace) (t : ℝ)
    (hp : Tendsto p (𝓝 t) (𝓝 (ax46Diagonal x))) :
    Tendsto (fun s => ax46Jet vs R (p s)) (𝓝 t) (𝓝 (ax46Coincidence vs R x)) :=
  (ax46_coincidence_limit vs R x).comp hp

theorem ax46_coincidence_continuous (vs : List avPairSpace) (R : SchwartzMap avPairSpace ℂ) :
    Continuous (ax46Coincidence vs R) :=
  (ax46Jet vs R).continuous.comp ax46_diagonal_continuous

/-- Mixed derivative point splitting of a regular two-event remainder. -/
noncomputable def ax46Mixed (v w : avSpaceTime) (R : SchwartzMap avPairSpace ℂ)
    (x : avSpaceTime) : ℂ :=
  ax46Coincidence [WithLp.toLp 2 (v,(0 : avSpaceTime)),WithLp.toLp 2 ((0 : avSpaceTime),w)] R x

theorem ax46_mixed_limit (v w : avSpaceTime) (R : SchwartzMap avPairSpace ℂ) (x : avSpaceTime) :
    Tendsto (fun q : avPairSpace => LineDeriv.lineDerivOp (WithLp.toLp 2 (v,(0 : avSpaceTime)))
      (LineDeriv.lineDerivOp (WithLp.toLp 2 ((0 : avSpaceTime),w)) R) q)
      (𝓝 (ax46Diagonal x)) (𝓝 (ax46Mixed v w R x)) :=
  ax46_coincidence_limit _ R x

/-- Finite point-split differential prescription, with actual derivatives. -/
noncomputable def ax46Split (N : ℕ) (c : ℕ → avSpaceTime → ℂ)
    (vs : ℕ → List avPairSpace) (R : SchwartzMap avPairSpace ℂ) (x : avSpaceTime) : ℂ :=
  ∑ i ∈ Finset.range N, c i x * ax46Coincidence (vs i) R x

theorem ax46_split_limit (N : ℕ) (c : ℕ → avSpaceTime → ℂ)
    (vs : ℕ → List avPairSpace) (R : SchwartzMap avPairSpace ℂ) (x : avSpaceTime) :
    Tendsto (fun q : avPairSpace => ∑ i ∈ Finset.range N, c i x * ax46Jet (vs i) R q)
      (𝓝 (ax46Diagonal x)) (𝓝 (ax46Split N c vs R x)) := by
  have hc : Continuous (fun q : avPairSpace => ∑ i ∈ Finset.range N, c i x * ax46Jet (vs i) R q) := by
    exact continuous_finsetSum _ (fun i _ => continuous_const.mul (ax46Jet (vs i) R).continuous)
  exact hc.continuousAt

theorem ax46_split_continuous (N : ℕ) (c : ℕ → avSpaceTime → ℂ)
    (vs : ℕ → List avPairSpace) (R : SchwartzMap avPairSpace ℂ)
    (hc : ∀ i, Continuous (c i)) : Continuous (ax46Split N c vs R) := by
  exact continuous_finsetSum _ (fun i _ => (hc i).mul (ax46_coincidence_continuous (vs i) R))

/-- Independent uniqueness of the homogeneous finite renormalization
constant, using the actual density/pressure reconstruction. -/
theorem ax46_density_difference (D E u x : ℝ) :
    asDensity D u x-asDensity E u x=(D-E)/u^2 := by
  unfold asDensity
  ring

theorem ax46_pressure_difference (D E u x y : ℝ) :
    asPressure D u x y-asPressure E u x y=(D-E)/(3*u^2) := by
  by_cases hu : u=0
  · subst u
    simp [asPressure,asDensity]
  · unfold asPressure asDensity
    field_simp [hu]
    all_goals ring

theorem ax46_density_parameter_injective (u x : ℝ) (hu : u≠0) :
    Function.Injective (fun D => asDensity D u x) := by
  intro D E h
  change asDensity D u x = asDensity E u x at h
  have he := ax46_density_difference D E u x
  rw [h,sub_self] at he
  have hh : (D-E)/u^2=0 := he.symm
  have hn : u^2≠0 := pow_ne_zero 2 hu
  apply sub_eq_zero.mp
  simpa only [zero_mul] using (div_eq_iff hn).mp hh

theorem ax46_trace_independent (D E u x y : ℝ) :
    -asDensity D u x+3*asPressure D u x y = -asDensity E u x+3*asPressure E u x y := by
  unfold asPressure
  ring

theorem ax46_reconstruction_unique (u z r p : ℝ → ℝ) (U : Set ℝ)
    (t₀ : ℝ) (h₀ : t₀∈U) (hu : u t₀≠0) (D E : ℝ)
    (hD : ∀ t∈U, r t=asDensity D (u t) (z t^2/u t) ∧
      p t=asPressure D (u t) (z t^2/u t) (deriv z t/u t))
    (hE : ∀ t∈U, r t=asDensity E (u t) (z t^2/u t) ∧
      p t=asPressure E (u t) (z t^2/u t) (deriv z t/u t)) : D=E :=
  ax46_density_parameter_injective _ _ hu ((hD t₀ h₀).1.symm.trans (hE t₀ h₀).1)

theorem ax46_actual_source_unique (u z r p : ℝ → ℝ) (U : Set ℝ) (hU : IsOpen U)
    (hc : IsPreconnected U) (t₀ : ℝ) (h₀ : t₀∈U)
    (hu : ∀ t∈U, 0<u t) (hd : ∀ t∈U, HasDerivAt u (2*u t*z t) t)
    (hz : ∀ t∈U, DifferentiableAt ℝ z t) (hr : ∀ t∈U, DifferentiableAt ℝ r t)
    (htrace : ∀ t∈U, -r t+3*p t= -asB*(z t^2/u t)*(deriv z t/u t))
    (hcons : ∀ t∈U, deriv r t+3*z t*(r t+p t)=0) :
    ∃! D : ℝ, ∀ t∈U, r t=asDensity D (u t) (z t^2/u t) ∧
      p t=asPressure D (u t) (z t^2/u t) (deriv z t/u t) := by
  obtain ⟨D,hD⟩ := au_actual_trace_reconstruction u z r p U hU hc t₀ h₀ hu hd hz hr htrace hcons
  exact ⟨D,hD,fun E hE => ax46_reconstruction_unique u z r p U t₀ h₀ (ne_of_gt (hu t₀ h₀)) E D hE hD⟩

end AX46Hadamard


/-! AX47: point-dependent localized wavefront predicate on the actual
Schwartz dual, in the positive modulation convention of avLocalizedTest.
The cutoff is compactly supported and nonzero at the base point; the
frequency neighborhood is open, dilation invariant and excludes zero.
Regular perturbation invariance is exact. The reverse geometric inclusion
and the transport derivation of the Hadamard coefficient are not assumed. -/
section AX47LocalHadamard
open scoped SchwartzMap InnerProductSpace
open MeasureTheory

noncomputable def ax47RegularDirection (W : TemperedDistribution avPairSpace ℂ)
    (x k : avPairSpace) : Prop :=
  ∃ f : SchwartzMap avPairSpace ℂ, HasCompactSupport (f : avPairSpace → ℂ) ∧
    f x ≠ 0 ∧ ∃ S : Set avPairSpace, IsOpen S ∧ k ∈ S ∧
      (0 : avPairSpace) ∉ S ∧
      (∀ q ∈ S, ∀ t : ℝ, 0 < t → t • q ∈ S) ∧ ax46Rapid W f S

def ax47Wavefront (W : TemperedDistribution avPairSpace ℂ) : Set (avPairSpace × avPairSpace) :=
  {p | p.2 ≠ 0 ∧ ¬ ax47RegularDirection W p.1 p.2}

theorem ax47_regular_direction_iff (W : TemperedDistribution avPairSpace ℂ)
    (R : avPairSpace → ℂ) (hR : Function.HasTemperateGrowth R) (x k : avPairSpace) :
    ax47RegularDirection (W+hR.toTemperedDistribution volume) x k ↔
      ax47RegularDirection W x k := by
  constructor
  · rintro ⟨f,hf,hx,S,ho,hk,hz,hs,hr⟩
    exact ⟨f,hf,hx,S,ho,hk,hz,hs,(ax46_rapid_regular_iff W R hR f S).1 hr⟩
  · rintro ⟨f,hf,hx,S,ho,hk,hz,hs,hr⟩
    exact ⟨f,hf,hx,S,ho,hk,hz,hs,(ax46_rapid_regular_iff W R hR f S).2 hr⟩

theorem ax47_wavefront_regular_invariance (W : TemperedDistribution avPairSpace ℂ)
    (R : avPairSpace → ℂ) (hR : Function.HasTemperateGrowth R) :
    ax47Wavefront (W+hR.toTemperedDistribution volume) = ax47Wavefront W := by
  ext p
  change (p.2 ≠ 0 ∧ ¬ ax47RegularDirection (W+hR.toTemperedDistribution volume) p.1 p.2) ↔
    (p.2 ≠ 0 ∧ ¬ ax47RegularDirection W p.1 p.2)
  rw [ax47_regular_direction_iff W R hR]

theorem ax47_regular_direction_scale (W : TemperedDistribution avPairSpace ℂ)
    (x k : avPairSpace) (t : ℝ) (ht : 0<t) :
    ax47RegularDirection W x (t • k) ↔ ax47RegularDirection W x k := by
  constructor
  · rintro ⟨f,hf,hx,S,ho,hk,hz,hs,hr⟩
    have h := hs (t • k) hk t⁻¹ (inv_pos.mpr ht)
    rw [smul_smul, inv_mul_cancel₀ (ne_of_gt ht), one_smul] at h
    exact ⟨f,hf,hx,S,ho,h,hz,hs,hr⟩
  · rintro ⟨f,hf,hx,S,ho,hk,hz,hs,hr⟩
    exact ⟨f,hf,hx,S,ho,hs k hk t ht,hz,hs,hr⟩

theorem ax47_regular_direction_open (W : TemperedDistribution avPairSpace ℂ) :
    IsOpen {p : avPairSpace × avPairSpace | ax47RegularDirection W p.1 p.2} := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  change ax47RegularDirection W p.1 p.2 at hp
  obtain ⟨f,hf,hx,S,ho,hk,hz,hs,hr⟩ := hp
  have hU : IsOpen {x : avPairSpace | f x ≠ 0} :=
    isOpen_ne_fun f.continuous continuous_const
  apply Filter.mem_of_superset ((hU.prod ho).mem_nhds ⟨hx,hk⟩)
  intro q hq
  exact ⟨f,hf,hq.1,S,ho,hq.2,hz,hs,hr⟩

/-- Curvature polynomial of the conformally coupled scalar coefficient.
This is the algebraic part of the coincidence calculation, not a proof
of the transport recursion or of the coefficient's identification with v1. -/
noncomputable def ax47CurvatureCoefficient (x y b : ℝ) : ℝ :=
  (riemannSq x y - ricciSq x y + b)/720

theorem ax47_curvature_coefficient_flrw (x y b : ℝ) :
    ax47CurvatureCoefficient x y b = (-12*x*y+b)/720 := by
  unfold ax47CurvatureCoefficient riemannSq ricciSq
  ring

theorem ax47_curvature_coefficient_euler (x y b : ℝ) :
    ax47CurvatureCoefficient x y b = -euler x y/1440+b/720 := by
  unfold ax47CurvatureCoefficient riemannSq ricciSq euler
  ring

theorem ax47_normalized_curvature_trace (x y b : ℝ) :
    ax47CurvatureCoefficient x y b/(4*Real.pi^2) =
      yEulerCoefficient*euler x y+b/(2880*Real.pi^2) := by
  have hp : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  rw [ax47_curvature_coefficient_euler]
  unfold yEulerCoefficient
  field_simp [hp]; ring

theorem ax47_curvature_trace_scheme_difference (x y b c : ℝ) :
    ax47CurvatureCoefficient x y b-ax47CurvatureCoefficient x y c=(b-c)/720 := by
  unfold ax47CurvatureCoefficient
  ring

theorem ax47_curvature_coefficient_flat (b : ℝ) :
    ax47CurvatureCoefficient 0 0 b=b/720 := by
  simp [ax47CurvatureCoefficient,riemannSq,ricciSq]

end AX47LocalHadamard

/-! AX49. Analytic bridges, not assertions of the missing spectral or
microlocal theorems. The preceding AX48 declarations are unchanged. -/
section AX49Microlocal
open scoped SchwartzMap InnerProductSpace
open MeasureTheory

/-- A nonzero compactly supported test exists at every base point, at any
prescribed positive localization radius. -/
theorem ax49_cutoff_exists (x : avPairSpace) (r : ℝ) (hr : 0<r) :
    ∃ f : SchwartzMap avPairSpace ℂ, HasCompactSupport (f : avPairSpace → ℂ) ∧
      f x=1 ∧ Function.support (f : avPairSpace → ℂ) ⊆ Metric.ball x r := by
  let b : ContDiffBump x := ⟨r/2,r,by linarith,by linarith⟩
  have hc : HasCompactSupport (fun y => (b y : ℂ)) := by
    apply HasCompactSupport.of_support_subset_isCompact (K := Metric.closedBall x r) (isCompact_closedBall x r)
    intro y hy
    have hb : y ∈ Function.support (b : avPairSpace → ℝ) := by
      intro hz
      exact hy (by change (b y : ℂ)=0; rw [hz]; norm_num)
    rw [b.support_eq] at hb
    exact Metric.ball_subset_closedBall hb
  let f := hc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff)
  refine ⟨f,hc,?_,?_⟩
  · change (b x : ℂ)=1
    rw [b.one_of_mem_closedBall (by change dist x x≤r/2; rw [dist_self]; linarith)]
    norm_num
  · intro y hy
    have hb : y ∈ Function.support (b : avPairSpace → ℝ) := by
      intro hz
      exact hy (by change (b y : ℂ)=0; rw [hz]; norm_num)
    rw [b.support_eq] at hb
    exact hb

/-- Reversible conformal multiplication preserves the actual point-dependent
localized wavefront set. Compact support and nonvanishing are checked. -/
theorem ax49_conformal_regular_forward (g : avSpaceTime → ℂ)
    (hg : Function.HasTemperateGrowth g) (W : TemperedDistribution avPairSpace ℂ)
    (x k : avPairSpace) (hx : avPairWeight g x≠0)
    (h : ax47RegularDirection (avPairConformal g W) x k) :
    ax47RegularDirection W x k := by
  obtain ⟨f,hf,hfx,S,ho,hk,hz,hs,hr⟩ := h
  let F := SchwartzMap.smulLeftCLM ℂ (avPairWeight g) f
  have he : (F : avPairSpace → ℂ) = avPairWeight g * (f : avPairSpace → ℂ) := by
    funext y
    exact SchwartzMap.smulLeftCLM_apply_apply (av_pair_weight_temperate g hg) f y
  have hF : HasCompactSupport (F : avPairSpace → ℂ) := by
    rw [he]
    exact hf.mul_left
  refine ⟨F,hF,?_,S,ho,hk,hz,hs,?_⟩
  · rw [he]
    exact mul_ne_zero hx hfx
  · intro N
    obtain ⟨C,hC,hb⟩ := hr N
    refine ⟨C,hC,fun q hq => ?_⟩
    have heq := hb q hq
    rw [av_pair_conformal_eval,ax29_conformal_localized_commute g hg] at heq
    exact heq

theorem ax49_conformal_regular_iff (g h : avSpaceTime → ℂ)
    (hg : Function.HasTemperateGrowth g) (hh : Function.HasTemperateGrowth h)
    (hi : ∀ q, g q*h q=1) (W : TemperedDistribution avPairSpace ℂ)
    (x k : avPairSpace) :
    ax47RegularDirection (avPairConformal g W) x k ↔ ax47RegularDirection W x k := by
  have hw := av_pair_weight_inverse g h hi x
  have hgx : avPairWeight g x≠0 := by
    intro hz
    rw [hz,zero_mul] at hw
    exact zero_ne_one hw
  have hhx : avPairWeight h x≠0 := by
    intro hz
    rw [hz,mul_zero] at hw
    exact zero_ne_one hw
  constructor
  · exact ax49_conformal_regular_forward g hg W x k hgx
  · intro hr
    apply ax49_conformal_regular_forward h hh (avPairConformal g W) x k hhx
    rw [av_pair_conformal_reversible g h hg hh hi]
    exact hr

theorem ax49_conformal_wavefront (g h : avSpaceTime → ℂ)
    (hg : Function.HasTemperateGrowth g) (hh : Function.HasTemperateGrowth h)
    (hi : ∀ q, g q*h q=1) (W : TemperedDistribution avPairSpace ℂ) :
    ax47Wavefront (avPairConformal g W) = ax47Wavefront W := by
  ext p
  change (p.2≠0 ∧ ¬ ax47RegularDirection (avPairConformal g W) p.1 p.2) ↔
    (p.2≠0 ∧ ¬ ax47RegularDirection W p.1 p.2)
  rw [ax49_conformal_regular_iff g h hg hh hi W]

/-- Converts quantitative separation estimates into an actual open conic
regularity statement. No spectral or geometric equality is assumed. -/
theorem ax49_conic_exclusion (W : TemperedDistribution avPairSpace ℂ)
    (G : avPairSpace → ℝ) (hG : Continuous G) (h0 : G 0=0)
    (hhom : ∀ q (t : ℝ), 0<t → G (t • q)=t*G q)
    (hdec : ∀ (f : SchwartzMap avPairSpace ℂ) (d : ℝ), 0<d → d≤1 → ∀ N : ℕ,
      ∃ C : ℝ, 0≤C ∧ ∀ q : avPairSpace, d*‖q‖≤G q →
      ‖W (avLocalizedTest q f)‖≤C*avDecay N q)
    (x k : avPairSpace) (hk : k≠0) (hgap : 0<G k) : ax47RegularDirection W x k := by
  obtain ⟨f,hf,hfx,_⟩ := ax49_cutoff_exists x 1 (by norm_num)
  let d : ℝ := min 1 (G k/(2*‖k‖))
  have hkn : 0<‖k‖ := norm_pos_iff.mpr hk
  have hd : 0<d := lt_min (by norm_num) (div_pos hgap (by positivity))
  have hd1 : d≤1 := min_le_left _ _
  have hdk : d*‖k‖<G k := by
    have hh := mul_le_mul_of_nonneg_right (min_le_right 1 (G k/(2*‖k‖))) hkn.le
    have he : G k/(2*‖k‖)*‖k‖=G k/2 := by field_simp [ne_of_gt hkn]
    change d*‖k‖≤G k/(2*‖k‖)*‖k‖ at hh
    rw [he] at hh
    linarith
  let S : Set avPairSpace := {q | d*‖q‖<G q}
  have ho : IsOpen S := isOpen_lt (continuous_const.mul continuous_norm) hG
  have hz : (0 : avPairSpace)∉S := by
    change ¬ d*‖(0 : avPairSpace)‖<G 0
    simp [h0]
  have hs : ∀ q∈S, ∀ t : ℝ, 0<t → t • q∈S := by
    intro q hq t ht
    change d*‖q‖<G q at hq
    change d*‖t • q‖<G (t • q)
    rw [hhom q t ht,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    calc
      d*(t*‖q‖)=t*(d*‖q‖) := by ring
      _ < t*G q := mul_lt_mul_of_pos_left hq ht
  refine ⟨f,hf,by rw [hfx]; exact one_ne_zero,S,ho,hdk,hz,hs,?_⟩
  intro N
  obtain ⟨C,hC,hb⟩ := hdec f d hd hd1 N
  exact ⟨C,hC,fun q hq => hb q (show d*‖q‖≤G q from le_of_lt hq)⟩

noncomputable def ax49AntiGap (q : avPairSpace) : ℝ := ‖avPairFirst q+avPairSecond q‖

theorem ax49_antidiagonal_exclusion (m : ℝ) (g : avSpaceTime → ℂ)
    (hg : Function.HasTemperateGrowth g) (x k : avPairSpace) (hk : k≠0)
    (hgap : avPairFirst k+avPairSecond k≠0) :
    ax47RegularDirection (avPairConformal g (avPairVacuum m)) x k := by
  apply ax49_conic_exclusion _ ax49AntiGap
  · exact (avPairFirst.continuous.add avPairSecond.continuous).norm
  · simp [ax49AntiGap]
  · intro q t ht
    unfold ax49AntiGap
    rw [map_smul,map_smul,← smul_add,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
  · exact ax29_conformal_antidiagonal_rapid m g hg
  · exact hk
  · exact norm_pos_iff.mpr hgap

theorem ax49_wavefront_antidiagonal (m : ℝ) (g : avSpaceTime → ℂ)
    (hg : Function.HasTemperateGrowth g) (p : avPairSpace × avPairSpace)
    (hp : p∈ax47Wavefront (avPairConformal g (avPairVacuum m))) :
    avPairFirst p.2+avPairSecond p.2=0 := by
  change p.2≠0 ∧ ¬ ax47RegularDirection (avPairConformal g (avPairVacuum m)) p.1 p.2 at hp
  by_contra hn
  exact hp.2 (ax49_antidiagonal_exclusion m g hg p.1 p.2 hp.1 hn)

end AX49Microlocal

/-! Radial transport in the convention sigma = half squared geodesic
interval and [Box sigma]=4. These identities prove uniqueness of the
regular normalized transport solution; the geometric evaluation of P v0
is deliberately not an axiom or a theorem of this block. -/
section AX49Transport

/-- Actual differentiation of the integrating factor for radial transport. -/
theorem ax49_radial_integrating_factor (n : ℕ) (w : ℝ → ℝ) (r : ℝ)
    (hw : DifferentiableAt ℝ w r) :
    HasDerivAt (fun s => s^(n+1)*w s)
      (r^n*(r*deriv w r+(n+1:ℕ)*w r)) r := by
  have hp : HasDerivAt (fun s : ℝ => s^(n+1)) ((n+1:ℕ)*r^n) r := by
    simpa using (hasDerivAt_pow (n+1) r)
  apply (hp.mul hw.hasDerivAt).congr_deriv
  rw [pow_succ]
  ring

theorem ax49_radial_transport_unique (n : ℕ) (F u v : ℝ → ℝ)
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v)
    (he : ∀ r, r*deriv u r+(n+1:ℕ)*u r=F r)
    (hf : ∀ r, r*deriv v r+(n+1:ℕ)*v r=F r) : u=v := by
  have hd (r : ℝ) : HasDerivAt (fun s => s^(n+1)*u s-s^(n+1)*v s) 0 r := by
    have h := (ax49_radial_integrating_factor n u r (hu r)).sub
      (ax49_radial_integrating_factor n v r (hv r))
    rw [he r,hf r,sub_self] at h
    exact h
  funext r
  have h := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) r 0
  have hzero : (0:ℝ)^(n+1)=0 := by simp
  rw [hzero,zero_mul,zero_mul,sub_self] at h
  by_cases hr : r=0
  · subst r
    have h1 := he 0
    have h2 := hf 0
    have hn : (0:ℝ)<(n+1:ℕ) := by positivity
    simp only [zero_mul,zero_add] at h1 h2
    exact mul_left_cancel₀ (ne_of_gt hn) (h1.trans h2.symm)
  · have hh : r^(n+1)*(u r-v r)=0 := by
      rw [mul_sub]
      exact h
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ hr))

/-- Normalization by the pole coefficient U removes the geometric
expansion term from the radial Hadamard transport equation. -/
theorem ax49_hadamard_transport_normalize (n : ℕ) (r U Up w wp B S : ℝ)
    (hU : 2*r*Up+(B-4)*U=0)
    (hV : 2*r*(Up*w+U*wp)+(B+2*(n:ℝ)-2)*(U*w)=S) :
    2*U*(r*wp+(n+1:ℕ)*w)=S := by
  push_cast
  calc
    _ = (2*r*(Up*w+U*wp)+(B+2*(n:ℝ)-2)*(U*w)) - w*(2*r*Up+(B-4)*U) := by ring
    _ = S := by rw [hU,hV,mul_zero,sub_zero]

theorem ax49_hadamard_transport_coincidence (n : ℕ) (V Vp S : ℝ)
    (h : 2*0*Vp+(4+2*(n:ℝ)-2)*V=S) :
    V=S/(2*((n:ℝ)+1)) := by
  have hn : (2*((n:ℝ)+1))≠0 := by positivity
  apply (eq_div_iff hn).2
  nlinarith

/-- First logarithmic transport coefficient at coincidence; the differential
input P U must itself be calculated from the geometric pole coefficient. -/
theorem ax49_v0_from_transport (V Vp PU : ℝ)
    (h : 2*0*Vp+(4+2*(0:ℝ)-2)*V= -PU) : V= -PU/2 := by
  linarith

/-- Second logarithmic coefficient; this exposes rather than assumes the
missing covariant derivative P v0. -/
theorem ax49_v1_from_transport (V Vp PV0 : ℝ)
    (h : 2*0*Vp+(4+2*(1:ℝ)-2)*V= -PV0) : V= -PV0/4 := by
  linarith

end AX49Transport

/-! The spectral bridge uses actual polynomial interpolation to obtain
smooth coefficients of a uniformly polynomial entire family. It does not
assume differentiable Dirichlet roots, which may collide. Analytic product
factorization and whole-line Floquet spectral identification remain open. -/
section AX49Spectral
open scoped Asymptotics

/-- Recover a polynomial coefficient as a fixed finite linear combination
of its evaluations, with no regularity hypothesis on its roots. -/
theorem ax49_interpolation_coefficient (P : ℝ → Polynomial ℂ) (N : ℕ)
    (v : ℕ → ℂ) (hv : Set.InjOn v (↑(Finset.range (N+1)) : Set ℕ))
    (hP : ∀ t, (P t).natDegree≤N) (j : ℕ) (t : ℝ) :
    (P t).coeff j = ∑ i ∈ Finset.range (N+1),
      (P t).eval (v i)*(Lagrange.basis (Finset.range (N+1)) v i).coeff j := by
  classical
  have hd : (P t).degree < (↑((Finset.range (N+1)).card) : WithBot ℕ) := by
    rw [Finset.card_range]
    have hcast : (↑(P t).natDegree : WithBot ℕ) < ↑(N+1) := by
      exact_mod_cast (Nat.lt_succ_of_le (hP t))
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree hcast
  have he : P t = Lagrange.interpolate (Finset.range (N+1)) v (fun i => (P t).eval (v i)) :=
    Lagrange.eq_interpolate_of_eval_eq _ hv hd (fun _ _ => rfl)
  have hh := congrArg (fun p : Polynomial ℂ => p.coeff j) he
  rw [Lagrange.interpolate_apply,Polynomial.finsetSum_coeff] at hh
  simpa only [Polynomial.coeff_C_mul] using hh

theorem ax49_interpolation_smooth_coefficients (P : ℝ → Polynomial ℂ) (N : ℕ)
    (v : ℕ → ℂ) (hv : Set.InjOn v (↑(Finset.range (N+1)) : Set ℕ))
    (hP : ∀ t, (P t).natDegree≤N)
    (hs : ∀ i∈Finset.range (N+1), atSmooth (fun t => (P t).eval (v i))) (j : ℕ) :
    atSmooth (fun t => (P t).coeff j) := by
  have he : (fun t => (P t).coeff j) = fun t => ∑ i ∈ Finset.range (N+1),
      (P t).eval (v i)*(Lagrange.basis (Finset.range (N+1)) v i).coeff j :=
    funext (ax49_interpolation_coefficient P N v hv hP j)
  rw [he]
  exact ContDiff.sum (fun i hi => (hs i hi).mul contDiff_const)

/-- The previously verified entire-polynomial theorem now yields a family
whose coefficients are smooth in the position variable, not just pointwise
polynomials in energy. -/
theorem ax49_entire_smooth_polynomial_family (F : ℝ → ℂ → ℂ) (N : ℕ)
    (hF : ∀ t, Differentiable ℂ (F t))
    (hg : ∀ t, F t =O[Bornology.cobounded ℂ] (fun z : ℂ => z^N))
    (v : ℕ → ℂ) (hv : Set.InjOn v (↑(Finset.range (N+1)) : Set ℕ))
    (hs : ∀ i∈Finset.range (N+1), atSmooth (fun t => F t (v i))) :
    ∃ P : ℝ → Polynomial ℂ, (∀ t, (P t).natDegree≤N) ∧
      (∀ t q, (P t).eval q=F t q) ∧ ∀ j, atSmooth (fun t => (P t).coeff j) := by
  obtain ⟨P,hP,he⟩ := ax40_entire_polynomial_family F N hF hg
  refine ⟨P,hP,he,fun j => ax49_interpolation_smooth_coefficients P N v hv hP ?_ j⟩
  intro i hi
  have hh : (fun t => (P t).eval (v i)) = fun t => F t (v i) := funext (fun t => he t (v i))
  rw [hh]
  exact hs i hi

theorem ax49_polynomial_jet_recovery (P : ℝ → Polynomial ℂ) (N : ℕ)
    (hP : ∀ t, (P t).natDegree≤N) (t : ℝ) :
    ax33PolyJet (fun j s => (P s).coeff j) N 0 t=P t := by
  apply Polynomial.ext
  intro j
  rw [ax33_poly_coeff]
  change (if j≤N then (P t).coeff j else 0)=(P t).coeff j
  by_cases hj : j≤N
  · rw [if_pos hj]
  · rw [if_neg hj,Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hP t) (lt_of_not_ge hj))]

/-- The polynomial product criterion no longer requires a separately given
smooth divisor parameterization. Only the entire growth, smooth samples,
monic normalization and actual product-of-solutions representation enter.
The missing classical spectral implication is not included in these hypotheses
as an axiom; it is a separate, explicitly outstanding mathematical task. -/
theorem ax49_entire_product_stationary (V : ℝ → ℂ) (F : ℝ → ℂ → ℂ) (N : ℕ)
    (hV : atSmooth V) (hF : ∀ t, Differentiable ℂ (F t))
    (hg : ∀ t, F t =O[Bornology.cobounded ℂ] (fun z : ℂ => z^N))
    (v : ℕ → ℂ) (hv : Set.InjOn v (↑(Finset.range (N+1)) : Set ℕ))
    (hs : ∀ i∈Finset.range (N+1), atSmooth (fun t => F t (v i)))
    (hm : ∀ P : Polynomial ℂ, ∀ t : ℝ, P.natDegree≤N →
      (∀ q, P.eval q=F t q) → P.coeff N=1)
    (S : Set ℂ) (hS : S.Infinite)
    (hrep : ∀ q∈S, ∃ (b : ℂ) (f g : ℝ → ℂ), atSmooth f ∧ atSmooth g ∧
      (∀ t, atL V f t=(-q/4)*f t) ∧ (∀ t, atL V g t=(-q/4)*g t) ∧
      ∀ t, F t q=b*(f t*g t)) :
    ∃ c : ℕ → ℂ, ∀ t, ajValue V (ajStationary (N+1) c) t=0 := by
  obtain ⟨P,hP,he,hsm⟩ := ax49_entire_smooth_polynomial_family F N hF hg v hv hs
  let A : ℕ → ℝ → ℂ := fun j t => (P t).coeff j
  have hA : ∀ j≤N, atSmooth (A j) := fun j _ => hsm j
  have hmon : ∀ t, A N t=1 := fun t => hm (P t) t (hP t) (he t)
  apply ax33_polynomial_stationary V A N hV hA hmon S hS
  intro t q hq
  obtain ⟨b,f,g,hf,hg',hfe,hge,hfg⟩ := hrep q hq
  apply ax33_product_polynomial_residual V A N hV hA q b f g hf hg' hfe hge
  intro s
  change (ax33PolyJet (fun j t => (P t).coeff j) N 0 s).eval q=b*(f s*g s)
  rw [ax49_polynomial_jet_recovery P N hP s,he s q,hfg s]

end AX49Spectral

section AX49Null
open scoped SchwartzMap InnerProductSpace
noncomputable def ax49NullGap (q : avPairSpace) : ℝ :=
  |(avPairFirst q).ofLp.1-‖(avPairFirst q).ofLp.2‖|

theorem ax49_null_exclusion (g : avSpaceTime → ℂ)
    (hg : Function.HasTemperateGrowth g) (x k : avPairSpace) (hk : k≠0)
    (hgap : (avPairFirst k).ofLp.1≠‖(avPairFirst k).ofLp.2‖) :
    ax47RegularDirection (avPairConformal g (avPairVacuum 0)) x k := by
  apply ax49_conic_exclusion _ ax49NullGap
  · unfold ax49NullGap
    fun_prop
  · simp [ax49NullGap]
  · intro q t ht
    unfold ax49NullGap
    rw [map_smul]
    change |t*(avPairFirst q).ofLp.1-‖t • (avPairFirst q).ofLp.2‖| =
      t*|(avPairFirst q).ofLp.1-‖(avPairFirst q).ofLp.2‖|
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht,← mul_sub,abs_mul,abs_of_pos ht]
  · exact ax29_conformal_null_rapid g hg
  · exact hk
  · exact abs_pos.mpr (sub_ne_zero.mpr hgap)

theorem ax49_wavefront_future_null (g : avSpaceTime → ℂ)
    (hg : Function.HasTemperateGrowth g) (p : avPairSpace × avPairSpace)
    (hp : p∈ax47Wavefront (avPairConformal g (avPairVacuum 0))) :
    avPairFirst p.2+avPairSecond p.2=0 ∧
      (avPairFirst p.2).ofLp.1=‖(avPairFirst p.2).ofLp.2‖ := by
  refine ⟨ax49_wavefront_antidiagonal 0 g hg p hp,?_⟩
  change p.2≠0 ∧ ¬ ax47RegularDirection (avPairConformal g (avPairVacuum 0)) p.1 p.2 at hp
  by_contra hn
  exact hp.2 (ax49_null_exclusion g hg p.1 p.2 hp.1 hn)
end AX49Null

section AX49CanonicalProducts
noncomputable def ax49CanonicalProduct (a : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∏' i, (1-z/a i)

theorem ax49_canonical_norm_summable (a : ℕ → ℂ)
    (h : Summable (fun i => ‖(a i)⁻¹‖)) (z : ℂ) :
    Summable (fun i => ‖z/a i‖) := by
  have he : (fun i => ‖z/a i‖) = fun i => ‖z‖*‖(a i)⁻¹‖ := by
    funext i
    rw [div_eq_mul_inv,norm_mul]
  rw [he]
  exact h.mul_left _

theorem ax49_canonical_multipliable (a : ℕ → ℂ)
    (h : Summable (fun i => ‖(a i)⁻¹‖)) (z : ℂ) :
    Multipliable (fun i => 1-z/a i) := by
  have hs : Summable (fun i => ‖-(z/a i)‖) := by
    simpa only [norm_neg] using ax49_canonical_norm_summable a h z
  simpa only [← sub_eq_add_neg] using (multipliable_one_add_of_summable hs)

theorem ax49_canonical_hasProd (a : ℕ → ℂ)
    (h : Summable (fun i => ‖(a i)⁻¹‖)) (z : ℂ) :
    HasProd (fun i => 1-z/a i) (ax49CanonicalProduct a z) :=
  (ax49_canonical_multipliable a h z).hasProd

theorem ax49_canonical_zeros (a : ℕ → ℂ) (ha : ∀ i, a i≠0)
    (h : Summable (fun i => ‖(a i)⁻¹‖)) (z : ℂ) :
    ax49CanonicalProduct a z=0 ↔ ∃ i, z=a i := by
  constructor
  · intro hz
    by_contra hn
    have hn' : ∀ i, 1+(-(z/a i))≠0 := by
      intro i hi
      apply hn
      refine ⟨i,?_⟩
      have he : z/a i=1 := by linear_combination -hi
      simpa using (div_eq_iff (ha i)).mp he
    have hs : Summable (fun i => ‖-(z/a i)‖) := by
      simpa only [norm_neg] using ax49_canonical_norm_summable a h z
    have hprod := tprod_one_add_ne_zero_of_summable hn' hs
    apply hprod
    change (∏' i, (1-z/a i))=0 at hz
    simpa only [← sub_eq_add_neg] using hz
  · rintro ⟨i,rfl⟩
    unfold ax49CanonicalProduct
    exact tprod_of_exists_eq_zero ⟨i,by rw [div_self (ha i),sub_self]⟩
end AX49CanonicalProducts

theorem ax49_anomaly_transport_reduction (x y b V Vp PV0 : ℝ)
    (h : 2*0*Vp+(4+2*(1:ℝ)-2)*V= -PV0) :
    V=ax47CurvatureCoefficient x y b ↔ PV0= -(riemannSq x y-ricciSq x y+b)/180 := by
  rw [ax49_v1_from_transport V Vp PV0 h]
  unfold ax47CurvatureCoefficient
  constructor
  · intro he
    linarith
  · intro he
    linarith

/-! AX51. Direct monodromy dynamics and whole-line resolvent.
The Dirichlet function satisfies the squared-eigenfunction ODE without
choosing Bloch eigenvectors, even at a scalar or Jordan monodromy.
The last spectral implication is kept explicit: the factorization of the
actual spectral functions and identification of the bands on the line
are not consequences of merely constructing a canonical product.
-/
section AX51Monodromy

noncomputable def ax51A (T : ℝ) (f g : ℝ → ℂ) (t : ℝ) : ℂ :=
  f (t+T)*deriv g t-g (t+T)*deriv f t
noncomputable def ax51C (T : ℝ) (f g : ℝ → ℂ) (t : ℝ) : ℂ :=
  deriv f (t+T)*deriv g t-deriv g (t+T)*deriv f t
noncomputable def ax51D (T : ℝ) (f g : ℝ → ℂ) (t : ℝ) : ℂ :=
  f t*deriv g (t+T)-g t*deriv f (t+T)
noncomputable def ax51Trace (T : ℝ) (f g : ℝ → ℂ) (t : ℝ) : ℂ :=
  ax51A T f g t+ax51D T f g t

theorem ax51_shift_smooth (f : ℝ → ℂ) (hf : atSmooth f) (T : ℝ) :
    atSmooth (fun t => f (t+T)) := by
  exact hf.comp (contDiff_id.add contDiff_const)

theorem ax51_shift_hasDerivAt (f : ℝ → ℂ) {t T : ℝ} (hf : DifferentiableAt ℝ f (t+T)) :
    HasDerivAt (fun r => f (r+T)) (deriv f (t+T)) t := by
  have hshift : HasDerivAt (fun r : ℝ => r+T) 1 t := (hasDerivAt_id t).add_const T
  simpa only [Function.comp_def, one_smul] using hf.hasDerivAt.scomp t hshift

theorem ax51_ode_second (V f : ℝ → ℂ) (E : ℂ) (t : ℝ)
    (he : atL V f t=E*f t) : deriv (deriv f) t=(V t-E)*f t := by
  change -deriv (deriv f) t+V t*f t=E*f t at he
  linear_combination -he

theorem ax51_dirichlet_smooth (T : ℝ) (f g : ℝ → ℂ) (hf : atSmooth f) (hg : atSmooth g) :
    atSmooth (ax39Dirichlet T f g) :=
  (hf.mul (ax51_shift_smooth g hg T)).sub (hg.mul (ax51_shift_smooth f hf T))

theorem ax51_dirichlet_derivative (T : ℝ) (f g : ℝ → ℂ) (hf : atSmooth f) (hg : atSmooth g) (t : ℝ) :
    HasDerivAt (ax39Dirichlet T f g) (ax51D T f g t-ax51A T f g t) t := by
  have hf0 : HasDerivAt f (deriv f t) t := (at_smooth_all_jets f hf 0 t).hasDerivAt
  have hg0 : HasDerivAt g (deriv g t) t := (at_smooth_all_jets g hg 0 t).hasDerivAt
  have hft := ax51_shift_hasDerivAt f (at_smooth_all_jets f hf 0 (t+T))
  have hgt := ax51_shift_hasDerivAt g (at_smooth_all_jets g hg 0 (t+T))
  apply ((hf0.mul hgt).sub (hg0.mul hft)).congr_deriv
  unfold ax51D ax51A
  ring

theorem ax51_A_derivative (T : ℝ) (V f g : ℝ → ℂ) (E : ℂ)
    (hf : atSmooth f) (hg : atSmooth g)
    (hfe : ∀ t, atL V f t=E*f t) (hge : ∀ t, atL V g t=E*g t) (t : ℝ) :
    HasDerivAt (ax51A T f g) (ax51C T f g t-(V t-E)*ax39Dirichlet T f g t) t := by
  have hf1 : HasDerivAt (deriv f) ((V t-E)*f t) t := by
    rw [← ax51_ode_second V f E t (hfe t)]
    exact (at_smooth_all_jets f hf 1 t).hasDerivAt
  have hg1 : HasDerivAt (deriv g) ((V t-E)*g t) t := by
    rw [← ax51_ode_second V g E t (hge t)]
    exact (at_smooth_all_jets g hg 1 t).hasDerivAt
  have hft := ax51_shift_hasDerivAt f (at_smooth_all_jets f hf 0 (t+T))
  have hgt := ax51_shift_hasDerivAt g (at_smooth_all_jets g hg 0 (t+T))
  apply ((hft.mul hg1).sub (hgt.mul hf1)).congr_deriv
  unfold ax51C ax39Dirichlet
  ring

theorem ax51_D_derivative (T : ℝ) (V f g : ℝ → ℂ) (E : ℂ)
    (hp : Function.Periodic V T) (hf : atSmooth f) (hg : atSmooth g)
    (hfe : ∀ t, atL V f t=E*f t) (hge : ∀ t, atL V g t=E*g t) (t : ℝ) :
    HasDerivAt (ax51D T f g) ((V t-E)*ax39Dirichlet T f g t-ax51C T f g t) t := by
  have hf0 : HasDerivAt f (deriv f t) t := (at_smooth_all_jets f hf 0 t).hasDerivAt
  have hg0 : HasDerivAt g (deriv g t) t := (at_smooth_all_jets g hg 0 t).hasDerivAt
  have hft := ax51_shift_hasDerivAt (deriv f) (at_smooth_all_jets f hf 1 (t+T))
  have hgt := ax51_shift_hasDerivAt (deriv g) (at_smooth_all_jets g hg 1 (t+T))
  rw [ax51_ode_second V f E (t+T) (hfe (t+T)),hp t] at hft
  rw [ax51_ode_second V g E (t+T) (hge (t+T)),hp t] at hgt
  apply ((hf0.mul hgt).sub (hg0.mul hft)).congr_deriv
  unfold ax51C ax39Dirichlet
  ring

theorem ax51_C_derivative (T : ℝ) (V f g : ℝ → ℂ) (E : ℂ)
    (hp : Function.Periodic V T) (hf : atSmooth f) (hg : atSmooth g)
    (hfe : ∀ t, atL V f t=E*f t) (hge : ∀ t, atL V g t=E*g t) (t : ℝ) :
    HasDerivAt (ax51C T f g) ((V t-E)*(ax51A T f g t-ax51D T f g t)) t := by
  have hf1 : HasDerivAt (deriv f) ((V t-E)*f t) t := by
    rw [← ax51_ode_second V f E t (hfe t)]
    exact (at_smooth_all_jets f hf 1 t).hasDerivAt
  have hg1 : HasDerivAt (deriv g) ((V t-E)*g t) t := by
    rw [← ax51_ode_second V g E t (hge t)]
    exact (at_smooth_all_jets g hg 1 t).hasDerivAt
  have hft := ax51_shift_hasDerivAt (deriv f) (at_smooth_all_jets f hf 1 (t+T))
  have hgt := ax51_shift_hasDerivAt (deriv g) (at_smooth_all_jets g hg 1 (t+T))
  rw [ax51_ode_second V f E (t+T) (hfe (t+T)),hp t] at hft
  rw [ax51_ode_second V g E (t+T) (hge (t+T)),hp t] at hgt
  apply ((hft.mul hg1).sub (hgt.mul hf1)).congr_deriv
  unfold ax51A ax51D
  ring

/-- Trace independence of base point, without diagonalizability. -/
theorem ax51_trace_constant (T : ℝ) (V f g : ℝ → ℂ) (E : ℂ)
    (hp : Function.Periodic V T) (hf : atSmooth f) (hg : atSmooth g)
    (hfe : ∀ t, atL V f t=E*f t) (hge : ∀ t, atL V g t=E*g t) (s t : ℝ) :
    ax51Trace T f g s=ax51Trace T f g t := by
  have hd (r : ℝ) : HasDerivAt (ax51Trace T f g) 0 r := by
    apply ((ax51_A_derivative T V f g E hf hg hfe hge r).add
      (ax51_D_derivative T V f g E hp hf hg hfe hge r)).congr_deriv
    ring
  exact is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt) (fun r => (hd r).deriv) s t

theorem ax51_dirichlet_second (T : ℝ) (V f g : ℝ → ℂ) (E : ℂ)
    (hp : Function.Periodic V T) (hf : atSmooth f) (hg : atSmooth g)
    (hfe : ∀ t, atL V f t=E*f t) (hge : ∀ t, atL V g t=E*g t) (t : ℝ) :
    HasDerivAt (deriv (ax39Dirichlet T f g))
      (2*((V t-E)*ax39Dirichlet T f g t-ax51C T f g t)) t := by
  have he : deriv (ax39Dirichlet T f g) = fun r => ax51D T f g r-ax51A T f g r :=
    funext (fun r => (ax51_dirichlet_derivative T f g hf hg r).deriv)
  rw [he]
  apply ((ax51_D_derivative T V f g E hp hf hg hfe hge t).sub
    (ax51_A_derivative T V f g E hf hg hfe hge t)).congr_deriv
  ring

/-- Direct third-order equation for the actual Dirichlet endpoint. -/
theorem ax51_dirichlet_third (T : ℝ) (V f g : ℝ → ℂ) (E : ℂ)
    (hp : Function.Periodic V T) (hV : atSmooth V) (hf : atSmooth f) (hg : atSmooth g)
    (hfe : ∀ t, atL V f t=E*f t) (hge : ∀ t, atL V g t=E*g t) (t : ℝ) :
    HasDerivAt (deriv (deriv (ax39Dirichlet T f g)))
      (4*(V t-E)*deriv (ax39Dirichlet T f g) t+2*deriv V t*ax39Dirichlet T f g t) t := by
  have he : deriv (deriv (ax39Dirichlet T f g)) =
      fun r => 2*((V r-E)*ax39Dirichlet T f g r-ax51C T f g r) :=
    funext (fun r => (ax51_dirichlet_second T V f g E hp hf hg hfe hge r).deriv)
  rw [he]
  have hV' : HasDerivAt V (deriv V t) t := (at_smooth_all_jets V hV 0 t).hasDerivAt
  have hb := ax51_dirichlet_derivative T f g hf hg t
  have hc := ax51_C_derivative T V f g E hp hf hg hfe hge t
  apply ((((hV'.sub_const E).mul hb).sub hc).const_mul 2).congr_deriv
  rw [hb.deriv]
  ring

theorem ax51_transfer_det_entries (T : ℝ) (f g : ℝ → ℂ) (t : ℝ) :
    ax51A T f g t*ax51D T f g t-ax39Dirichlet T f g t*ax51C T f g t=
      ax30Wronskian f g (t+T)*ax30Wronskian f g t := by
  unfold ax51A ax51C ax51D ax39Dirichlet ax30Wronskian
  ring

/-- The first integral is exactly the Floquet discriminant, including
at the band edges. No division by a Bloch multiplier is used. -/
theorem ax51_dirichlet_discriminant (T : ℝ) (V f g : ℝ → ℂ) (E : ℂ)
    (hp : Function.Periodic V T) (hf : atSmooth f) (hg : atSmooth g)
    (hfe : ∀ t, atL V f t=E*f t) (hge : ∀ t, atL V g t=E*g t)
    (hw : ax30Wronskian f g 0=1) (t : ℝ) :
    (deriv (ax39Dirichlet T f g) t)^2-
      2*ax39Dirichlet T f g t*deriv (deriv (ax39Dirichlet T f g)) t+
      4*(V t-E)*(ax39Dirichlet T f g t)^2=(ax51Trace T f g 0)^2-4 := by
  rw [(ax51_dirichlet_derivative T f g hf hg t).deriv,
    (ax51_dirichlet_second T V f g E hp hf hg hfe hge t).deriv,
    ← ax51_trace_constant T V f g E hp hf hg hfe hge t 0]
  have hd := ax51_transfer_det_entries T f g t
  rw [ax39_base_wronskian V f g E hf hg hfe hge hw,
    ax39_base_wronskian V f g E hf hg hfe hge hw,one_mul] at hd
  unfold ax51Trace
  linear_combination -4*hd

/-- If both endpoint eigenvalues are equal but the matrix has two
independent eigenvectors, the matrix is scalar. -/
theorem ax51_repeated_eigen_scalar (a b c d l x y u v : ℂ)
    (hdet : x*v-y*u≠0)
    (hx : a*x+b*y=l*x) (hy : c*x+d*y=l*y)
    (hu : a*u+b*v=l*u) (hv : c*u+d*v=l*v) :
    a=l ∧ b=0 ∧ c=0 ∧ d=l := by
  have ha : (a-l)*(x*v-y*u)=0 := by linear_combination v*hx-y*hu
  have hb : b*(x*v-y*u)=0 := by linear_combination x*hu-u*hx
  have hc : c*(x*v-y*u)=0 := by linear_combination v*hy-y*hv
  have hd : (d-l)*(x*v-y*u)=0 := by linear_combination x*hv-u*hy
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_right hdet),
    (mul_eq_zero.mp hb).resolve_right hdet,(mul_eq_zero.mp hc).resolve_right hdet,
    sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right hdet)⟩

/-- A scalar band-edge monodromy gives a vanishing Dirichlet value and
first base derivative. This is a statement about actual endpoint data. -/
theorem ax51_scalar_dirichlet_jets (T : ℝ) (f g : ℝ → ℂ) (hf : atSmooth f) (hg : atSmooth g)
    (t : ℝ) (l : ℂ) (ha : ax51A T f g t=l) (hb : ax39Dirichlet T f g t=0)
    (hd : ax51D T f g t=l) :
    ax39Dirichlet T f g t=0 ∧ deriv (ax39Dirichlet T f g) t=0 := by
  refine ⟨hb,?_⟩
  rw [(ax51_dirichlet_derivative T f g hf hg t).deriv,ha,hd,sub_self]

end AX51Monodromy

section AX51FiniteGapBridge
open scoped Asymptotics

/-- All iterated derivatives commute with an energy-only scalar factor. -/
theorem ax51_jet_const_mul (f : ℝ → ℂ) (hf : atSmooth f) (c : ℂ) (n : ℕ) :
    agActual (fun t => c*f t) n = fun t => c*agActual f n t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change deriv (agActual (fun t => c*f t) n) = fun t => c*deriv (agActual f n) t
    rw [ih]
    funext t
    exact ((at_smooth_all_jets f hf n t).hasDerivAt.const_mul c).deriv

/-- Cancellation of a common energy-only factor transfers the actual
Dirichlet differential equation, without a nondegenerate Bloch basis. -/
theorem ax51_dirichlet_scaled_residual (T : ℝ) (V f g : ℝ → ℂ) (q c : ℂ)
    (hp : Function.Periodic V T) (hV : atSmooth V) (hf : atSmooth f) (hg : atSmooth g)
    (hfe : ∀ t, atL V f t=(-q/4)*f t) (hge : ∀ t, atL V g t=(-q/4)*g t) (t : ℝ) :
    agActual (fun r => c*ax39Dirichlet T f g r) 3 t-
      4*V t*agActual (fun r => c*ax39Dirichlet T f g r) 1 t-
      2*agActual V 1 t*(c*ax39Dirichlet T f g t)-
      q*agActual (fun r => c*ax39Dirichlet T f g r) 1 t=0 := by
  have hs := ax51_dirichlet_smooth T f g hf hg
  rw [ax51_jet_const_mul _ hs c 3,ax51_jet_const_mul _ hs c 1]
  have h3 := (ax51_dirichlet_third T V f g (-q/4) hp hV hf hg hfe hge t).deriv
  change c*deriv (deriv (deriv (ax39Dirichlet T f g))) t-
    4*V t*(c*deriv (ax39Dirichlet T f g) t)-2*deriv V t*(c*ax39Dirichlet T f g t)-
    q*(c*deriv (ax39Dirichlet T f g) t)=0
  rw [h3]
  ring

/-- A uniformly polynomial entire normalized Dirichlet quotient implies a
stationary KdV equation. The actual spectral-product factorization is a
separate hypothesis here; this theorem does not prove it from finite gaps. -/
theorem ax51_entire_dirichlet_stationary (T : ℝ) (V : ℝ → ℂ) (F : ℝ → ℂ → ℂ) (N : ℕ)
    (hp : Function.Periodic V T) (hV : atSmooth V) (hF : ∀ t, Differentiable ℂ (F t))
    (hg : ∀ t, F t =O[Bornology.cobounded ℂ] (fun z : ℂ => z^N))
    (v : ℕ → ℂ) (hv : Set.InjOn v (↑(Finset.range (N+1)) : Set ℕ))
    (hs : ∀ i∈Finset.range (N+1), atSmooth (fun t => F t (v i)))
    (hm : ∀ P : Polynomial ℂ, ∀ t : ℝ, P.natDegree≤N → (∀ q, P.eval q=F t q) → P.coeff N=1)
    (S : Set ℂ) (hS : S.Infinite)
    (hrep : ∀ q∈S, ∃ (b : ℂ) (f g : ℝ → ℂ), atSmooth f ∧ atSmooth g ∧
      (∀ t, atL V f t=(-q/4)*f t) ∧ (∀ t, atL V g t=(-q/4)*g t) ∧
      ∀ t, F t q=b*ax39Dirichlet T f g t) :
    ∃ c : ℕ → ℂ, ∀ t, ajValue V (ajStationary (N+1) c) t=0 := by
  obtain ⟨P,hP,he,hsm⟩ := ax49_entire_smooth_polynomial_family F N hF hg v hv hs
  let A : ℕ → ℝ → ℂ := fun j t => (P t).coeff j
  have hA : ∀ j≤N, atSmooth (A j) := fun j _ => hsm j
  have hmon : ∀ t, A N t=1 := fun t => hm (P t) t (hP t) (he t)
  apply ax33_polynomial_stationary V A N hV hA hmon S hS
  intro t q hq
  obtain ⟨b,f,g,hf,hg',hfe,hge,hfg⟩ := hrep q hq
  have heq : (fun r => (ax33PolyJet A N 0 r).eval q) = fun r => b*ax39Dirichlet T f g r := by
    funext r
    change (ax33PolyJet (fun j s => (P s).coeff j) N 0 r).eval q = _
    rw [ax49_polynomial_jet_recovery P N hP r,he r q,hfg r]
  rw [ax33_poly_residual_eval,← ax33_poly_eval_jets A N 3 t q hA,
    ← ax33_poly_eval_jets A N 1 t q hA,← ax33_poly_eval_jets A N 0 t q hA,heq]
  exact ax51_dirichlet_scaled_residual T V f g q b hp hV hf hg' hfe hge t

/-- Direct EBOT obstruction for the normalized entire Dirichlet quotient. -/
theorem ax51_background_no_dirichlet_quotient (κ η : ℝ) (hκ : 0<κ) (hη : 0<η) :
    ∃ (u z : ℝ → ℝ) (δ : ℝ), 0<δ ∧
      (∀ t∈Set.Ioo (-δ) δ, 0<u t ∧ 0<asG κ*z t^2/u t ∧ asG κ*z t^2/u t<η) ∧
      ∀ (T : ℝ) (V : ℝ → ℂ), atSmooth V → Function.Periodic V T →
        (∀ t∈Set.Ioo (-δ) δ, ((deriv (deriv (fun r => Real.sqrt (u r))) t / Real.sqrt (u t):ℝ):ℂ)=V t) →
        ∀ (F : ℝ → ℂ → ℂ) (N : ℕ),
          (∀ t, Differentiable ℂ (F t)) →
          (∀ t, F t =O[Bornology.cobounded ℂ] (fun q : ℂ => q^N)) →
          ∀ v : ℕ → ℂ, Set.InjOn v (↑(Finset.range (N+1)) : Set ℕ) →
          (∀ i∈Finset.range (N+1), atSmooth (fun t => F t (v i))) →
          (∀ P : Polynomial ℂ, ∀ t : ℝ, P.natDegree≤N → (∀ q, P.eval q=F t q) → P.coeff N=1) →
          ∀ S : Set ℂ, S.Infinite →
          ¬ ∀ q∈S, ∃ (b : ℂ) (f g : ℝ → ℂ), atSmooth f ∧ atSmooth g ∧
            (∀ t, atL V f t=(-q/4)*f t) ∧ (∀ t, atL V g t=(-q/4)*g t) ∧
            ∀ t, F t q=b*ax39Dirichlet T f g t := by
  obtain ⟨u,z,δ,hδ,hreg,hno⟩ := ax_actual_scale_stationary_exclusion κ η hκ hη
  refine ⟨u,z,δ,hδ,hreg,?_⟩
  intro T V hV hp he F N hF hg v hv hs hm S hS hrep
  obtain ⟨c,hc⟩ := ax51_entire_dirichlet_stationary T V F N hp hV hF hg v hv hs hm S hS hrep
  exact hno V he (N+1) (by omega) c hc

end AX51FiniteGapBridge

section AX51BlochSolutions

/-- Additivity of all genuine derivatives on smooth functions. -/
theorem ax51_jet_add (f g : ℝ → ℂ) (hf : atSmooth f) (hg : atSmooth g) (n : ℕ) :
    agActual (fun t => f t+g t) n = fun t => agActual f n t+agActual g n t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change deriv (agActual (fun t => f t+g t) n)=fun t => deriv (agActual f n) t+deriv (agActual g n) t
    rw [ih]
    funext t
    exact ((at_smooth_all_jets f hf n t).hasDerivAt.add
      (at_smooth_all_jets g hg n t).hasDerivAt).deriv

theorem ax51_solution_linear (V f g : ℝ → ℂ) (E a b : ℂ)
    (hf : atSmooth f) (hg : atSmooth g)
    (hfe : ∀ t, atL V f t=E*f t) (hge : ∀ t, atL V g t=E*g t) :
    atSmooth (fun t => a*f t+b*g t) ∧ ∀ t, atL V (fun r => a*f r+b*g r) t=E*(a*f t+b*g t) := by
  have hfa : atSmooth (fun t => a*f t) := contDiff_const.mul hf
  have hgb : atSmooth (fun t => b*g t) := contDiff_const.mul hg
  refine ⟨hfa.add hgb,fun t => ?_⟩
  unfold atL
  rw [ax51_jet_add _ _ hfa hgb 2,ax51_jet_const_mul f hf a 2,ax51_jet_const_mul g hg b 2]
  have h1 := hfe t
  have h2 := hge t
  unfold atL at h1 h2
  linear_combination a*h1+b*h2

/-- A normalized fundamental pair spans every smooth solution of the
actual second order ODE. Wronskian conservation supplies the coefficients,
so no separate uniqueness axiom for the ODE is needed. -/
theorem ax51_solution_span (V f g h : ℝ → ℂ) (E : ℂ)
    (hf : atSmooth f) (hg : atSmooth g) (hh : atSmooth h)
    (hfe : ∀ t, atL V f t=E*f t) (hge : ∀ t, atL V g t=E*g t)
    (hhe : ∀ t, atL V h t=E*h t) (hw : ax30Wronskian f g 0=1) (s t : ℝ) :
    h t=ax30Wronskian h g s*f t+ax30Wronskian f h s*g t := by
  rw [← ax30_wronskian_constant V h g E hh hg hhe hge t s,
    ← ax30_wronskian_constant V f h E hf hh hfe hhe t s]
  have hW := ax39_base_wronskian V f g E hf hg hfe hge hw t
  unfold ax30Wronskian at hW ⊢
  linear_combination -h t*hW

theorem ax51_solution_initial (V f g h : ℝ → ℂ) (E : ℂ)
    (hf : atSmooth f) (hg : atSmooth g) (hh : atSmooth h)
    (hfe : ∀ t, atL V f t=E*f t) (hge : ∀ t, atL V g t=E*g t)
    (hhe : ∀ t, atL V h t=E*h t)
    (hf0 : f 0=1) (hf1 : deriv f 0=0) (hg0 : g 0=0) (hg1 : deriv g 0=1) (t : ℝ) :
    h t=h 0*f t+deriv h 0*g t := by
  have hw : ax30Wronskian f g 0=1 := by simp [ax30Wronskian,hf0,hf1,hg0,hg1]
  rw [ax51_solution_span V f g h E hf hg hh hfe hge hhe hw 0 t]
  simp [ax30Wronskian,hf0,hf1,hg0,hg1]

theorem ax51_solution_shift (V f : ℝ → ℂ) (T : ℝ) (E : ℂ)
    (hp : Function.Periodic V T) (hf : atSmooth f) (hfe : ∀ t, atL V f t=E*f t) :
    atSmooth (fun t => f (t+T)) ∧ ∀ t, atL V (fun r => f (r+T)) t=E*f (t+T) := by
  refine ⟨ax51_shift_smooth f hf T,fun t => ?_⟩
  have h1 : deriv (fun r => f (r+T))=fun r => deriv f (r+T) :=
    funext (fun r => (ax51_shift_hasDerivAt f (at_smooth_all_jets f hf 0 (r+T))).deriv)
  have h2 := (ax51_shift_hasDerivAt (deriv f) (at_smooth_all_jets f hf 1 (t+T))).deriv
  change -deriv (deriv (fun r => f (r+T))) t+V t*f (t+T)=E*f (t+T)
  rw [h1,h2,← hp t]
  exact hfe (t+T)

/-- Transfer eigenvectors lift to nonzero, genuine global Bloch solutions
whenever a normalized fundamental pair for the ODE is available. -/
theorem ax51_bloch_from_endpoint_eigenvector (V f g : ℝ → ℂ) (T : ℝ) (E l x y : ℂ)
    (hp : Function.Periodic V T) (hf : atSmooth f) (hg : atSmooth g)
    (hfe : ∀ t, atL V f t=E*f t) (hge : ∀ t, atL V g t=E*g t)
    (hf0 : f 0=1) (hf1 : deriv f 0=0) (hg0 : g 0=0) (hg1 : deriv g 0=1)
    (hxy : x≠0 ∨ y≠0) (hx : f T*x+g T*y=l*x) (hy : deriv f T*x+deriv g T*y=l*y) :
    ∃ u : ℝ → ℂ, atSmooth u ∧ u≠0 ∧ (∀ t, atL V u t=E*u t) ∧
      u 0=x ∧ deriv u 0=y ∧ ∀ t, u (t+T)=l*u t := by
  let u : ℝ → ℂ := fun t => x*f t+y*g t
  obtain ⟨hu,hue⟩ := ax51_solution_linear V f g E x y hf hg hfe hge
  have hd (t : ℝ) : deriv u t=x*deriv f t+y*deriv g t := by
    exact (((at_smooth_all_jets f hf 0 t).hasDerivAt.const_mul x).add
      ((at_smooth_all_jets g hg 0 t).hasDerivAt.const_mul y)).deriv
  have h0 : u 0=x := by simp [u,hf0,hg0]
  have h1 : deriv u 0=y := by rw [hd,hf1,hg1]; ring
  have hne : u≠0 := by
    intro hz
    rcases hxy with hx0 | hy0
    · apply hx0
      exact h0.symm.trans (congrFun hz 0)
    · apply hy0
      simpa [hz] using h1.symm
  refine ⟨u,hu,hne,hue,h0,h1,fun t => ?_⟩
  obtain ⟨hs,hse⟩ := ax51_solution_shift V u T E hp hu hue
  have hA := ax51_solution_initial V f g (fun r => u (r+T)) E hf hg hs hfe hge hse hf0 hf1 hg0 hg1 t
  have hshift := (ax51_shift_hasDerivAt u (at_smooth_all_jets u hu 0 (0+T))).deriv
  simp only [zero_add] at hA hshift
  change u (t+T)=u T*f t+deriv (fun r => u (r+T)) 0*g t at hA
  rw [hshift,hd] at hA
  have hval : u T=l*x := by dsimp [u]; linear_combination hx
  have hder : x*deriv f T+y*deriv g T=l*y := by linear_combination hy
  rw [hval,hder] at hA
  change u (t+T)=_ at hA
  change u (t+T)=l*(x*f t+y*g t)
  rw [hA]
  ring

end AX51BlochSolutions

section AX51WholeLineResolvent
open MeasureTheory
open scoped LinearPMap

/-- Bounded continuous multipliers on the genuine Lebesgue L² space. -/
theorem ax51_multiplier_memLp (m : ℝ → ℂ) (C : ℝ) (hC : 0≤C)
    (hm : Continuous m) (hb : ∀ p, ‖m p‖≤C) (f : ax40L2) :
    MemLp (fun p => m p*f p) 2 volume := by
  apply (Lp.memLp ((C:ℂ) • f)).mono (hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
  filter_upwards [Lp.coeFn_smul (C:ℂ) f] with p hp
  change ‖m p*f p‖≤‖((C:ℂ) • f) p‖
  rw [hp]
  change ‖m p*f p‖≤‖(C:ℂ)*f p‖
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hC]
  exact mul_le_mul_of_nonneg_right (hb p) (norm_nonneg _)

noncomputable def ax51Mul (m : ℝ → ℂ) (C : ℝ) (hC : 0≤C)
    (hm : Continuous m) (hb : ∀ p, ‖m p‖≤C) (f : ax40L2) : ax40L2 :=
  (ax51_multiplier_memLp m C hC hm hb f).toLp _

theorem ax51_mul_ae (m : ℝ → ℂ) (C : ℝ) (hC : 0≤C)
    (hm : Continuous m) (hb : ∀ p, ‖m p‖≤C) (f : ax40L2) :
    (fun p => ax51Mul m C hC hm hb f p) =ᵐ[volume] (fun p => m p*f p) :=
  (ax51_multiplier_memLp m C hC hm hb f).coeFn_toLp

theorem ax51_mul_add (m : ℝ → ℂ) (C : ℝ) (hC : 0≤C)
    (hm : Continuous m) (hb : ∀ p, ‖m p‖≤C) (f g : ax40L2) :
    ax51Mul m C hC hm hb (f+g)=ax51Mul m C hC hm hb f+ax51Mul m C hC hm hb g := by
  apply Lp.ext
  filter_upwards [ax51_mul_ae m C hC hm hb (f+g),ax51_mul_ae m C hC hm hb f,
    ax51_mul_ae m C hC hm hb g,Lp.coeFn_add f g,
    Lp.coeFn_add (ax51Mul m C hC hm hb f) (ax51Mul m C hC hm hb g)] with p hfg hf hg ha hs
  rw [hfg,hs,ha]
  change m p*(f p+g p)=ax51Mul m C hC hm hb f p+ax51Mul m C hC hm hb g p
  rw [hf,hg]
  ring

theorem ax51_mul_smul (m : ℝ → ℂ) (C : ℝ) (hC : 0≤C)
    (hm : Continuous m) (hb : ∀ p, ‖m p‖≤C) (a : ℂ) (f : ax40L2) :
    ax51Mul m C hC hm hb (a • f)=a • ax51Mul m C hC hm hb f := by
  apply Lp.ext
  filter_upwards [ax51_mul_ae m C hC hm hb (a • f),ax51_mul_ae m C hC hm hb f,
    Lp.coeFn_smul a f,Lp.coeFn_smul a (ax51Mul m C hC hm hb f)] with p h1 h2 h3 h4
  rw [h1,h4,h3]
  change m p*(a*f p)=a*ax51Mul m C hC hm hb f p
  rw [h2]
  ring

theorem ax51_mul_norm (m : ℝ → ℂ) (C : ℝ) (hC : 0≤C)
    (hm : Continuous m) (hb : ∀ p, ‖m p‖≤C) (f : ax40L2) :
    ‖ax51Mul m C hC hm hb f‖≤C*‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [ax51_mul_ae m C hC hm hb f] with p hp
  change ‖ax51Mul m C hC hm hb f p‖≤C*‖f p‖
  rw [hp,norm_mul]
  exact mul_le_mul_of_nonneg_right (hb p) (norm_nonneg _)

noncomputable def ax51Multiplier (m : ℝ → ℂ) (C : ℝ) (hC : 0≤C)
    (hm : Continuous m) (hb : ∀ p, ‖m p‖≤C) : ax40L2 →L[ℂ] ax40L2 :=
  ({ toFun := ax51Mul m C hC hm hb
     map_add' := ax51_mul_add m C hC hm hb
     map_smul' := ax51_mul_smul m C hC hm hb } : ax40L2 →ₗ[ℂ] ax40L2).mkContinuous C
    (ax51_mul_norm m C hC hm hb)

theorem ax51_multiplier_ae (m : ℝ → ℂ) (C : ℝ) (hC : 0≤C)
    (hm : Continuous m) (hb : ∀ p, ‖m p‖≤C) (f : ax40L2) :
    (fun p => ax51Multiplier m C hC hm hb f p) =ᵐ[volume] (fun p => m p*f p) :=
  ax51_mul_ae m C hC hm hb f

theorem ax51_multiplier_norm (m : ℝ → ℂ) (C : ℝ) (hC : 0≤C)
    (hm : Continuous m) (hb : ∀ p, ‖m p‖≤C) : ‖ax51Multiplier m C hC hm hb‖≤C := by
  exact ContinuousLinearMap.opNorm_le_bound _ hC (ax51_mul_norm m C hC hm hb)

/-- Actual continuous-momentum resolvent, not a discrete Fourier fiber. -/
noncomputable def ax51Weight (ζ : ℂ) (p : ℝ) : ℂ := ((ax40K p:ℂ)-ζ)⁻¹

theorem ax51_weight_continuous (ζ : ℂ) (δ : ℝ) (hδ : 0<δ)
    (hs : ∀ p, δ≤‖(ax40K p:ℂ)-ζ‖) : Continuous (ax51Weight ζ) := by
  unfold ax51Weight ax40K
  apply (by fun_prop : Continuous (fun p : ℝ => (((2*Real.pi*p)^2:ℝ):ℂ)-ζ)).inv₀
  exact ax33_separated_ne ax40K ζ δ hδ hs

theorem ax51_weight_bound (ζ : ℂ) (δ : ℝ) (hδ : 0<δ)
    (hs : ∀ p, δ≤‖(ax40K p:ℂ)-ζ‖) (p : ℝ) : ‖ax51Weight ζ p‖≤δ⁻¹ :=
  ax33_inverse_weight_bound ax40K ζ δ hδ hs p

noncomputable def ax51MomentumResolvent (ζ : ℂ) (δ : ℝ) (hδ : 0<δ)
    (hs : ∀ p, δ≤‖(ax40K p:ℂ)-ζ‖) : ax40L2 →L[ℂ] ax40L2 :=
  ax51Multiplier (ax51Weight ζ) δ⁻¹ (by positivity)
    (ax51_weight_continuous ζ δ hδ hs) (ax51_weight_bound ζ δ hδ hs)

noncomputable def ax51FreeResolvent (ζ : ℂ) (δ : ℝ) (hδ : 0<δ)
    (hs : ∀ p, δ≤‖(ax40K p:ℂ)-ζ‖) : ax40L2 →L[ℂ] ax40L2 :=
  atConjugateBounded ax40Fourier.symm (ax51MomentumResolvent ζ δ hδ hs)

theorem ax51_free_resolvent_fourier (ζ : ℂ) (δ : ℝ) (hδ : 0<δ)
    (hs : ∀ p, δ≤‖(ax40K p:ℂ)-ζ‖) (y : ax40L2) :
    (fun p => ax40Fourier (ax51FreeResolvent ζ δ hδ hs y) p) =ᵐ[volume]
      (fun p => ax51Weight ζ p*ax40Fourier y p) := by
  have he : ax40Fourier (ax51FreeResolvent ζ δ hδ hs y)=
      ax51MomentumResolvent ζ δ hδ hs (ax40Fourier y) := by
    unfold ax51FreeResolvent
    rw [at_conjugate_bounded_apply]
    simp
  rw [he]
  exact ax51_multiplier_ae _ _ _ _ _ _

theorem ax51_free_resolvent_norm (ζ : ℂ) (δ : ℝ) (hδ : 0<δ)
    (hs : ∀ p, δ≤‖(ax40K p:ℂ)-ζ‖) : ‖ax51FreeResolvent ζ δ hδ hs‖≤δ⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro y
  have hh := ax51_mul_norm (ax51Weight ζ) δ⁻¹ (by positivity)
    (ax51_weight_continuous ζ δ hδ hs) (ax51_weight_bound ζ δ hδ hs) (ax40Fourier y)
  unfold ax51FreeResolvent
  rw [at_conjugate_bounded_apply]
  change ‖ax40Fourier.symm (ax51MomentumResolvent ζ δ hδ hs (ax40Fourier y))‖≤δ⁻¹*‖y‖
  rw [LinearIsometryEquiv.norm_map]
  change ‖ax51Mul (ax51Weight ζ) δ⁻¹ (by positivity)
    (ax51_weight_continuous ζ δ hδ hs) (ax51_weight_bound ζ δ hδ hs) (ax40Fourier y)‖≤δ⁻¹*‖y‖
  simpa only [LinearIsometryEquiv.norm_map] using hh

theorem ax51_free_resolvent_coordinate (ζ : ℂ) (δ : ℝ) (hδ : 0<δ)
    (hs : ∀ p, δ≤‖(ax40K p:ℂ)-ζ‖) (y : ax40L2) :
    (fun p => ((ax40K p:ℂ)-ζ)*ax40Fourier (ax51FreeResolvent ζ δ hδ hs y) p) =ᵐ[volume]
      (fun p => ax40Fourier y p) := by
  filter_upwards [ax51_free_resolvent_fourier ζ δ hδ hs y] with p hp
  rw [hp,ax51Weight,← mul_assoc,mul_inv_cancel₀ (ax33_separated_ne ax40K ζ δ hδ hs p),one_mul]

theorem ax51_free_resolvent_domain (ζ : ℂ) (δ : ℝ) (hδ : 0<δ)
    (hs : ∀ p, δ≤‖(ax40K p:ℂ)-ζ‖) (y : ax40L2) :
    ax51FreeResolvent ζ δ hδ hs y∈ax40Free.domain := by
  let R := ax51FreeResolvent ζ δ hδ hs
  apply (ax40_free_domain_weighted _).mpr
  apply (Lp.memLp (ax40Fourier y+(1+ζ) • ax40Fourier (R y))).ae_eq
  filter_upwards [Lp.coeFn_add (ax40Fourier y) ((1+ζ) • ax40Fourier (R y)),
    Lp.coeFn_smul (1+ζ) (ax40Fourier (R y)),ax51_free_resolvent_coordinate ζ δ hδ hs y] with p h1 h2 h3
  rw [h1]
  change ax40Fourier y p + ((1+ζ) • ax40Fourier (R y)) p = _
  rw [h2]
  change ax40Fourier y p+(1+ζ)*ax40Fourier (R y) p=(1+(ax40K p:ℂ))*ax40Fourier (R y) p
  change ((ax40K p:ℂ)-ζ)*ax40Fourier (R y) p=ax40Fourier y p at h3
  linear_combination -h3

/-- Right inverse on the exact maximal free-operator domain. -/
theorem ax51_free_resolvent_right (ζ : ℂ) (δ : ℝ) (hδ : 0<δ)
    (hs : ∀ p, δ≤‖(ax40K p:ℂ)-ζ‖) (y : ax40L2) :
    ax40Free ⟨ax51FreeResolvent ζ δ hδ hs y,ax51_free_resolvent_domain ζ δ hδ hs y⟩-
      ζ • ax51FreeResolvent ζ δ hδ hs y=y := by
  let x : ax40Free.domain := ⟨ax51FreeResolvent ζ δ hδ hs y,ax51_free_resolvent_domain ζ δ hδ hs y⟩
  change ax40Free x-ζ • x.val=y
  apply ax40Fourier.injective
  rw [map_sub,map_smul]
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (ax40Fourier (ax40Free x)) (ζ • ax40Fourier x.val),
    Lp.coeFn_smul ζ (ax40Fourier x.val),ax40_free_fourier_action x,
    ax51_free_resolvent_coordinate ζ δ hδ hs y] with p hsub hsm ha hc
  rw [hsub]
  change ax40Fourier (ax40Free x) p - (ζ • ax40Fourier x.val) p = _
  rw [hsm,ha]
  change (ax40K p:ℂ)*ax40Fourier x.val p-ζ*ax40Fourier x.val p=ax40Fourier y p
  change ((ax40K p:ℂ)-ζ)*ax40Fourier x.val p=ax40Fourier y p at hc
  linear_combination hc

/-- Left inverse on the actual unbounded domain. -/
theorem ax51_free_resolvent_left (ζ : ℂ) (δ : ℝ) (hδ : 0<δ)
    (hs : ∀ p, δ≤‖(ax40K p:ℂ)-ζ‖) (x : ax40Free.domain) :
    ax51FreeResolvent ζ δ hδ hs (ax40Free x-ζ • x.val)=x.val := by
  apply ax40Fourier.injective
  apply Lp.ext
  have hh := ax51_free_resolvent_fourier ζ δ hδ hs (ax40Free x-ζ • x.val)
  filter_upwards [hh,Lp.coeFn_sub (ax40Fourier (ax40Free x)) (ζ • ax40Fourier x.val),
    Lp.coeFn_smul ζ (ax40Fourier x.val),ax40_free_fourier_action x] with p h1 h2 h3 h4
  rw [h1, map_sub, map_smul, h2]
  change ax51Weight ζ p * (ax40Fourier (ax40Free x) p - (ζ • ax40Fourier x.val) p) = _
  rw [h3,h4]
  change ((ax40K p:ℂ)-ζ)⁻¹*((ax40K p:ℂ)*ax40Fourier x.val p-ζ*ax40Fourier x.val p)=ax40Fourier x.val p
  rw [← sub_mul,← mul_assoc,inv_mul_cancel₀ (ax33_separated_ne ax40K ζ δ hδ hs p),one_mul]

/-- Genuine negative-axis separation of the continuous kinetic symbol. -/
theorem ax51_negative_separation (c : ℝ) (hc : 0<c) (p : ℝ) : c≤‖(ax40K p:ℂ)-(-(c:ℂ))‖ := by
  rw [← Complex.ofReal_neg,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by linarith [ax40_kinetic_nonnegative p])]
  linarith [ax40_kinetic_nonnegative p]

/-- Nonreal-axis separation for every continuous momentum. -/
theorem ax51_nonreal_separation (ζ : ℂ) (p : ℝ) : |ζ.im|≤‖(ax40K p:ℂ)-ζ‖ := by
  have h := Complex.abs_im_le_norm ((ax40K p:ℂ)-ζ)
  simpa only [Complex.sub_im,Complex.ofReal_im,zero_sub,abs_neg] using h

/-- Resolvent of the actual Schrödinger operator under the explicit
Neumann separation condition. The result is two-sided on its exact domain. -/
theorem ax51_schrodinger_resolvent (v : Lp ℂ ⊤ (volume : Measure ℝ))
    (ζ : ℂ) (δ : ℝ) (hδ : 0<δ) (hs : ∀ p, δ≤‖(ax40K p:ℂ)-ζ‖)
    (hB : ‖atL2Multiply volume v‖<δ) :
    ∃ R : ax40L2 →L[ℂ] ax40L2,
      ∃ hD : ∀ y, R y∈(ax40Schrodinger v).domain,
      (∀ y, ax40Schrodinger v ⟨R y,hD y⟩-ζ • R y=y) ∧
      ∀ x : (ax40Schrodinger v).domain, R (ax40Schrodinger v x-ζ • x.val)=x.val := by
  let Q := ax51FreeResolvent ζ δ hδ hs
  let B := atL2Multiply volume v
  have hQ : ‖Q‖≤δ⁻¹ := ax51_free_resolvent_norm ζ δ hδ hs
  have hsmall : ‖B*Q‖<1 := by
    calc
      ‖B*Q‖≤‖B‖*‖Q‖ := norm_mul_le _ _
      _≤‖B‖*δ⁻¹ := mul_le_mul_of_nonneg_left hQ (norm_nonneg _)
      _<1 := by rw [← div_eq_mul_inv]; exact (div_lt_iff₀ hδ).mpr (by simpa only [one_mul] using hB)
  have hu : IsUnit (1+B*Q) := by
    simpa only [sub_neg_eq_add] using
      (isUnit_one_sub_of_norm_lt_one (x:= -(B*Q)) (by simpa only [norm_neg] using hsmall))
  obtain ⟨U,hU⟩ := hu
  let R := Q*(↑U⁻¹ : ax40L2 →L[ℂ] ax40L2)
  have hD (y : ax40L2) : R y∈(ax40Schrodinger v).domain :=
    ax51_free_resolvent_domain ζ δ hδ hs ((↑U⁻¹ : ax40L2 →L[ℂ] ax40L2) y)
  have hright (y : ax40L2) : ax40Schrodinger v ⟨R y,hD y⟩-ζ • R y=y := by
    let w := (↑U⁻¹ : ax40L2 →L[ℂ] ax40L2) y
    have h := ax51_free_resolvent_right ζ δ hδ hs w
    change ax40Free ⟨Q w,_⟩-ζ • Q w=w at h
    have he := congrArg (fun A : ax40L2 →L[ℂ] ax40L2 => A y) (Units.mul_inv U)
    change (U : ax40L2 →L[ℂ] ax40L2) w=y at he
    rw [hU] at he
    change w+B (Q w)=y at he
    change ax40Free ⟨Q w,_⟩+B (Q w)-ζ • Q w=y
    rw [add_sub_right_comm,h,he]
  refine ⟨R,hD,hright,?_⟩
  intro x
  let y := ax40Schrodinger v x-ζ • x.val
  let w := ax40Free ⟨x.val,x.property⟩-ζ • x.val
  have hw : Q w=x.val := ax51_free_resolvent_left ζ δ hδ hs ⟨x.val,x.property⟩
  have hy : (U : ax40L2 →L[ℂ] ax40L2) w=y := by
    rw [hU]
    change w+B (Q w)=y
    rw [hw]
    change (ax40Free ⟨x.val,x.property⟩-ζ • x.val)+B x.val=
      ax40Free ⟨x.val,x.property⟩+B x.val-ζ • x.val
    abel
  change Q ((↑U⁻¹ : ax40L2 →L[ℂ] ax40L2) y)=x.val
  rw [← hy]
  have he := congrArg (fun A : ax40L2 →L[ℂ] ax40L2 => A w) (Units.inv_mul U)
  change (↑U⁻¹ : ax40L2 →L[ℂ] ax40L2) ((U : ax40L2 →L[ℂ] ax40L2) w)=w at he
  rw [he,hw]

theorem ax51_negative_schrodinger_resolvent (v : Lp ℂ ⊤ (volume : Measure ℝ)) (c : ℝ)
    (hc : 0<c) (hB : ‖atL2Multiply volume v‖<c) :
    ∃ R : ax40L2 →L[ℂ] ax40L2,
      ∃ hD : ∀ y, R y∈(ax40Schrodinger v).domain,
      (∀ y, ax40Schrodinger v ⟨R y,hD y⟩+(c:ℂ) • R y=y) ∧
      ∀ x : (ax40Schrodinger v).domain, R (ax40Schrodinger v x+(c:ℂ) • x.val)=x.val := by
  simpa only [neg_smul,sub_neg_eq_add] using
    ax51_schrodinger_resolvent v (-(c:ℂ)) c hc (ax51_negative_separation c hc) hB

end AX51WholeLineResolvent

section AX51CanonicalEntire
open Filter

/-- Uniform convergence on bounded open disks, not merely at individual energies. -/
theorem ax51_canonical_local_uniform (a : ℕ → ℂ)
    (h : Summable (fun i => ‖(a i)⁻¹‖)) (R : ℝ) :
    HasProdLocallyUniformlyOn (fun (i : ℕ) (z : ℂ) => 1-z/a i) (ax49CanonicalProduct a)
      (Metric.ball (0 : ℂ) R) := by
  have hu : Summable (fun i => R*‖(a i)⁻¹‖) := h.mul_left R
  have hb : ∀ᶠ i : ℕ in atTop, ∀ z ∈ Metric.ball (0 : ℂ) R,
      ‖-(z/a i)‖≤R*‖(a i)⁻¹‖ := by
    apply Eventually.of_forall
    intro i z hz
    rw [Metric.mem_ball,dist_zero_right] at hz
    rw [norm_neg,div_eq_mul_inv,norm_mul]
    exact mul_le_mul_of_nonneg_right (le_of_lt hz) (norm_nonneg _)
  have hc : ∀ i : ℕ, ContinuousOn (fun z : ℂ => -(z/a i)) (Metric.ball (0 : ℂ) R) := by
    intro i
    fun_prop
  have hp := hu.hasProdLocallyUniformlyOn_nat_one_add Metric.isOpen_ball hb hc
  exact hp

/-- Holomorphy of the actual infinite canonical product. -/
theorem ax51_canonical_entire (a : ℕ → ℂ)
    (h : Summable (fun i => ‖(a i)⁻¹‖)) : Differentiable ℂ (ax49CanonicalProduct a) := by
  intro z
  let R := ‖z‖+1
  have hp := ax51_canonical_local_uniform a h R
  change TendstoLocallyUniformlyOn (fun s : Finset ℕ => fun w : ℂ => ∏ i ∈ s, (1-w/a i))
    (ax49CanonicalProduct a) atTop (Metric.ball (0 : ℂ) R) at hp
  have hd : ∀ᶠ s : Finset ℕ in atTop,
      DifferentiableOn ℂ (fun w : ℂ => ∏ i ∈ s, (1-w/a i)) (Metric.ball (0 : ℂ) R) := by
    apply Eventually.of_forall
    intro s
    fun_prop
  have hh := hp.differentiableOn hd Metric.isOpen_ball
  have hz : z ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball,dist_zero_right]
    dsimp [R]
    linarith
  exact (hh z hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)

end AX51CanonicalEntire

/-! AX54: the whole-line spectrum, not just the monodromy spectrum.
The resolvent is defined by the two-sided bounded inverse on the existing
unbounded operator domain. The Weyl construction below uses actual compactly
supported smooth vectors, not a postulated Weyl sequence. The gap analysis
constructs the stable/unstable Bloch pair and its Green kernel. The remaining
analytic step is explicitly recorded at the end; no axiom supplies it.
-/
section AX54WholeLineFloquet
open MeasureTheory
open scoped LinearPMap SchwartzMap InnerProductSpace

/-- Genuine resolvent of the unbounded whole-line operator. -/
def ax54Resolvent (v : Lp ℂ ⊤ (volume : Measure ℝ)) (E : ℂ) : Prop :=
  ∃ R : ax40L2 →L[ℂ] ax40L2,
    ∃ hD : ∀ y, R y ∈ (ax40Schrodinger v).domain,
    (∀ y, ax40Schrodinger v ⟨R y,hD y⟩ - E • R y = y) ∧
    ∀ x : (ax40Schrodinger v).domain, R (ax40Schrodinger v x - E • x.val) = x.val

def ax54Spectrum (v : Lp ℂ ⊤ (volume : Measure ℝ)) : Set ℂ :=
  {E | ¬ ax54Resolvent v E}

/-- A resolvent implies the estimate on every vector in the exact domain. -/
theorem ax54_resolvent_lower_estimate (v : Lp ℂ ⊤ (volume : Measure ℝ)) (E : ℂ)
    (h : ax54Resolvent v E) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ x : (ax40Schrodinger v).domain,
      ‖x.val‖ ≤ C * ‖ax40Schrodinger v x - E • x.val‖ := by
  obtain ⟨R,_,_,hl⟩ := h
  refine ⟨‖R‖,norm_nonneg _,fun x => ?_⟩
  calc
    ‖x.val‖ = ‖R (ax40Schrodinger v x - E • x.val)‖ := by rw [hl x]
    _ ≤ ‖R‖ * ‖ax40Schrodinger v x - E • x.val‖ := R.le_opNorm _

/-- No self-adjointness or spectral theorem is needed in this direction:
a bounded inverse is contradicted by genuine approximate eigenvectors. -/
theorem ax54_weyl_spectrum (v : Lp ℂ ⊤ (volume : Measure ℝ)) (E : ℂ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ x : (ax40Schrodinger v).domain,
      0 < ‖x.val‖ ∧ ‖ax40Schrodinger v x - E • x.val‖ < ε * ‖x.val‖) :
    E ∈ ax54Spectrum v := by
  intro hr
  obtain ⟨C,hC,hb⟩ := ax54_resolvent_lower_estimate v E hr
  have hp : 0 < C+1 := by linarith
  obtain ⟨x,hx,he⟩ := h (C+1)⁻¹ (inv_pos.mpr hp)
  have hmul : C*(C+1)⁻¹ < 1 := by
    rw [← div_eq_mul_inv]
    exact (div_lt_iff₀ hp).2 (by linarith)
  have hle := mul_le_mul_of_nonneg_left he.le hC
  have hlt := mul_lt_mul_of_pos_right hmul hx
  rw [one_mul] at hlt
  rw [← mul_assoc] at hle
  exact (not_lt_of_ge (hb x)) (lt_of_le_of_lt hle hlt)

/-- Every genuine Schrödinger solution with unit multiplier has bounded
value and first derivative, via compactness of their periodic norm ranges. -/
theorem ax54_bloch_derivative (u : ℝ → ℂ) (T : ℝ) (l : ℂ) (hu : atSmooth u)
    (hp : ∀ t, u (t+T)=l*u t) (t : ℝ) : deriv u (t+T)=l*deriv u t := by
  have he : (fun r => u (r+T))=(fun r => l*u r) := funext hp
  have h := congrArg (fun f : ℝ → ℂ => deriv f t) he
  have hdu : DifferentiableAt ℝ u t := at_smooth_all_jets u hu 0 t
  rw [(ax51_shift_hasDerivAt u (at_smooth_all_jets u hu 0 (t+T))).deriv,
    (hdu.hasDerivAt.const_mul l).deriv] at h
  exact h

theorem ax54_periodic_real_bound (f : ℝ → ℝ) (T : ℝ) (hT : T≠0)
    (hf : Continuous f) (hp : Function.Periodic f T) : ∃ C : ℝ, 0≤C ∧ ∀ x, f x≤C := by
  have hc := hp.compact_of_continuous hT hf
  obtain ⟨m,_,hmx⟩ := hc.exists_isMaxOn (Set.range_nonempty f) continuous_id.continuousOn
  refine ⟨max m 0,le_max_right _ _,fun x => ?_⟩
  exact le_trans (hmx (Set.mem_range_self x)) (le_max_left _ _)

theorem ax54_unit_bloch_bounds (u : ℝ → ℂ) (T : ℝ) (l : ℂ) (hT : T≠0)
    (hu : atSmooth u) (hl : ‖l‖=1) (hp : ∀ t, u (t+T)=l*u t) :
    ∃ A B : ℝ, 0≤A ∧ 0≤B ∧ (∀ t, ‖u t‖≤A) ∧ ∀ t, ‖deriv u t‖≤B := by
  have h₁ : Function.Periodic (fun t => ‖u t‖) T := by
    intro t
    change ‖u (t+T)‖=‖u t‖
    rw [hp,norm_mul,hl,one_mul]
  have h₂ : Function.Periodic (fun t => ‖deriv u t‖) T := by
    intro t
    change ‖deriv u (t+T)‖=‖deriv u t‖
    rw [ax54_bloch_derivative u T l hu hp,norm_mul,hl,one_mul]
  obtain ⟨A,hA,hAb⟩ := ax54_periodic_real_bound _ T hT hu.continuous.norm h₁
  obtain ⟨B,hB,hBb⟩ := ax54_periodic_real_bound _ T hT (at_smooth_deriv u hu).continuous.norm h₂
  exact ⟨A,B,hA,hB,hAb,hBb⟩

/-- A fixed smooth real-valued cutoff is used at arbitrary scales. -/
noncomputable def ax54Bump : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
noncomputable def ax54Chi : ℝ → ℂ := fun x => (ax54Bump x:ℂ)

theorem ax54_chi_smooth : atSmooth ax54Chi :=
  Complex.ofRealCLM.contDiff.comp ax54Bump.contDiff

theorem ax54_chi_support : tsupport ax54Chi ⊆ Metric.closedBall (0:ℝ) 2 := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  have h : x ∈ Function.support (ax54Bump : ℝ → ℝ) := by
    intro hz
    exact hx (by change (ax54Bump x:ℂ)=0; rw [hz]; norm_num)
  rw [ax54Bump.support_eq] at h
  exact Metric.ball_subset_closedBall h

theorem ax54_chi_one (x : ℝ) (hx : |x|≤1) : ax54Chi x=1 := by
  unfold ax54Chi
  rw [ax54Bump.one_of_mem_closedBall (by
    change dist x 0≤1
    simpa [Real.dist_eq] using hx)]
  norm_num

theorem ax54_chi_derivative_bounds : ∃ A B : ℝ, 0≤A ∧ 0≤B ∧
    (∀ x, ‖deriv ax54Chi x‖≤A) ∧ ∀ x, ‖deriv (deriv ax54Chi) x‖≤B := by
  have hc : HasCompactSupport ax54Chi :=
    HasCompactSupport.of_support_subset_isCompact (K := Metric.closedBall (0:ℝ) 2)
      (isCompact_closedBall _ _) (subset_trans subset_closure ax54_chi_support)
  let f := hc.deriv.toSchwartzMap (at_smooth_deriv _ ax54_chi_smooth)
  let g := hc.deriv.deriv.toSchwartzMap (at_smooth_deriv _ (at_smooth_deriv _ ax54_chi_smooth))
  obtain ⟨A,hA,hAb⟩ := av_schwartz_decay_uniform f 0
  obtain ⟨B,hB,hBb⟩ := av_schwartz_decay_uniform g 0
  refine ⟨A,B,hA,hB,fun x => ?_,fun x => ?_⟩
  · simpa [f,avDecay] using hAb x
  · simpa [g,avDecay] using hBb x

noncomputable def ax54ScaledChi (c r : ℝ) : ℝ → ℂ := fun t => ax54Chi ((t-c)/r)

theorem ax54_scaled_smooth (c r : ℝ) : atSmooth (ax54ScaledChi c r) :=
  ax54_chi_smooth.comp ((contDiff_id.sub contDiff_const).div_const r)

theorem ax54_scaled_deriv (f : ℝ → ℂ) (hf : atSmooth f) (c r t : ℝ) :
    deriv (fun x => f ((x-c)/r)) t=(r⁻¹:ℝ) • deriv f ((t-c)/r) := by
  have h := ((hasDerivAt_id t).sub_const c).div_const r
  have hf' : DifferentiableAt ℝ f ((t-c)/r) := at_smooth_all_jets f hf 0 _
  have hh := hf'.hasDerivAt.scomp t h
  simpa only [Function.comp_def,id_eq,one_div] using hh.deriv

theorem ax54_scaled_second (c r t : ℝ) : deriv (deriv (ax54ScaledChi c r)) t=
    (r⁻¹*r⁻¹:ℝ) • deriv (deriv ax54Chi) ((t-c)/r) := by
  have h₁ : deriv (ax54ScaledChi c r)=(fun x => (r⁻¹:ℝ) • deriv ax54Chi ((x-c)/r)) :=
    funext (ax54_scaled_deriv _ ax54_chi_smooth c r)
  rw [h₁]
  have hd := ax54_scaled_deriv (deriv ax54Chi) (at_smooth_deriv _ ax54_chi_smooth) c r t
  have hf : DifferentiableAt ℝ (fun x => deriv ax54Chi ((x-c)/r)) t :=
    ((at_smooth_deriv _ ax54_chi_smooth).comp ((contDiff_id.sub contDiff_const).div_const r)).differentiable (by simp) t
  have hh := hf.hasDerivAt.const_smul (r⁻¹:ℝ)
  rw [hd] at hh
  have he : (r⁻¹ : ℝ) • (fun x => deriv ax54Chi ((x-c)/r)) =
      (fun x => (r⁻¹ : ℝ) • deriv ax54Chi ((x-c)/r)) := rfl
  rw [← he]
  simpa only [smul_smul] using hh.deriv

theorem ax54_scaled_support (c r : ℝ) (hr : 0 < r) :
    tsupport (ax54ScaledChi c r) ⊆ Set.Icc (c-2*r) (c+2*r) := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  have hs : (t-c)/r ∈ Function.support ax54Chi := ht
  have h := ax54_chi_support (subset_closure hs)
  change dist ((t-c)/r) 0 ≤ 2 at h
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hr,div_le_iff₀ hr] at h
  have h' := abs_le.mp h
  exact ⟨by linarith [h'.1],by linarith [h'.2]⟩

/-- Actual compactly supported trial function in the exact operator domain. -/
noncomputable def ax54Trial (u : ℝ → ℂ) (hu : atSmooth u) (c r : ℝ) (hr : 0 < r) : SchwartzMap ℝ ℂ :=
  (show HasCompactSupport (fun t => ax54ScaledChi c r t*u t) from by
    have hc : HasCompactSupport (ax54ScaledChi c r) :=
      HasCompactSupport.of_support_subset_isCompact (K := Set.Icc (c-2*r) (c+2*r))
        isCompact_Icc (subset_trans subset_closure (ax54_scaled_support c r hr))
    exact hc.mul_right).toSchwartzMap ((ax54_scaled_smooth c r).mul hu)

/-- The commutator with the cutoff is exact, with no spectral premise. -/
theorem ax54_cutoff_residual (V u χ : ℝ → ℂ) (E : ℂ) (hu : atSmooth u) (hc : atSmooth χ)
    (he : ∀ t, atL V u t=E*u t) (t : ℝ) :
    atL V (fun r => χ r*u r) t-E*(χ t*u t)=
      -(deriv (deriv χ) t*u t+2*deriv χ t*deriv u t) := by
  have hd : deriv (fun r => χ r*u r)=(fun r => deriv χ r*u r+χ r*deriv u r) := by
    funext r
    exact (ax30_product_first_derivative χ u r (at_smooth_all_jets χ hc 0 r) (at_smooth_all_jets u hu 0 r)).deriv
  have h₂ : deriv (deriv (fun r => χ r*u r)) t=
      deriv (deriv χ) t*u t+2*deriv χ t*deriv u t+χ t*deriv (deriv u) t := by
    rw [hd]
    apply ((((at_smooth_all_jets χ hc 1 t).hasDerivAt.mul (at_smooth_all_jets u hu 0 t).hasDerivAt).add
      ((at_smooth_all_jets χ hc 0 t).hasDerivAt.mul (at_smooth_all_jets u hu 1 t).hasDerivAt))).deriv.trans
    simp only [agActual]
    ring
  have h := he t
  change -deriv (deriv u) t+V t*u t=E*u t at h
  change -deriv (deriv (fun r => χ r*u r)) t+V t*(χ t*u t)-E*(χ t*u t)=_
  rw [h₂]
  linear_combination χ t*h

/-- Compatibility of the existing Fourier-domain operator with the ordinary
second derivative on a genuine test function. -/
theorem ax54_schwartz_residual (v : Lp ℂ ⊤ (volume : Measure ℝ)) (V : ℝ → ℂ)
    (hv : (fun t => v t) =ᵐ[volume] V) (E : ℂ) (f : SchwartzMap ℝ ℂ) :
    (fun t => (ax40Schrodinger v ⟨f.toLp 2 (volume : Measure ℝ),ax40_schwartz_domain f⟩-
      E • f.toLp 2 (volume : Measure ℝ)) t) =ᵐ[volume]
    (fun t => atL V f t-E*f t) := by
  let x : (ax40Schrodinger v).domain := ⟨f.toLp 2 (volume : Measure ℝ),ax40_schwartz_domain f⟩
  filter_upwards [ax40_schrodinger_schwartz_action v f,ax41_schwartz_coe f,hv,
    Lp.coeFn_sub (ax40Schrodinger v x) (E • f.toLp 2 (volume : Measure ℝ)),
    Lp.coeFn_smul E (f.toLp 2 (volume : Measure ℝ))] with t ha hf hV hsub hsmul
  change (ax40Schrodinger v x-E • f.toLp 2 (volume : Measure ℝ)) t=_
  calc
    _ = ax40Schrodinger v x t-(E • f.toLp 2 (volume : Measure ℝ)) t := by
      exact hsub
    _ = atL V f t-E*f t := by
      change ax40Schrodinger v x t= _ at ha
      change (E • f.toLp 2 (volume : Measure ℝ)) t = E * (f.toLp 2 (volume : Measure ℝ)) t at hsmul
      rw [ha,hsmul,hf,hV,SchwartzMap.laplacian_apply,InnerProductSpace.laplacian_eq_iteratedDeriv_real]
      simp only [atL,agActual,iteratedDeriv_succ,iteratedDeriv_zero]

/-- The elementary real-line L² indicator norm, used both for the lower
mass and for the support-dependent upper residual bound. -/
theorem ax54_interval_indicator_norm (a b : ℝ) (hab : a ≤ b) (z : ℂ) :
    ‖(indicatorConstLp (μ := (volume : Measure ℝ)) 2 measurableSet_Icc
      (show volume (Set.Icc a b)≠⊤ by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) z : ax40L2)‖
      = ‖z‖*Real.sqrt (b-a) := by
  rw [norm_indicatorConstLp (by norm_num) (by norm_num),Real.volume_real_Icc_of_le hab,Real.sqrt_eq_rpow]
  norm_num

/-- No assumption of a growing cell mass is needed: a fixed nonzero
local mass suffices because the unnormalised residual itself goes to zero. -/
theorem ax54_local_mass (u : ℝ → ℂ) (hu : atSmooth u) (c : ℝ) (hc : u c≠0) :
    ∃ d k : ℝ, 0 < d ∧ d ≤ 1 ∧ 0 < k ∧ ∀ t∈Set.Icc (c-d) (c+d), k≤‖u t‖ := by
  let k := ‖u c‖/2
  have hk : 0 < k := by dsimp [k]; exact half_pos (norm_pos_iff.mpr hc)
  have hs : IsOpen {t : ℝ | k<‖u t‖} := isOpen_lt continuous_const hu.continuous.norm
  have hm : c∈{t : ℝ | k<‖u t‖} := by change k<‖u c‖; dsimp [k]; linarith [norm_pos_iff.mpr hc]
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hs c hm
  let d := min (δ/2) 1
  have hd : 0 < d := lt_min (half_pos hδ) (by norm_num)
  refine ⟨d,k,hd,min_le_right _ _,hk,fun t ht => ?_⟩
  have hdist : dist t c < δ := by
    rw [Real.dist_eq,abs_lt]
    have h₁ := ht.1
    have h₂ := ht.2
    have h₃ : d ≤ δ/2 := min_le_left _ _
    constructor <;> linarith
  exact (hball hdist).le

set_option maxHeartbeats 2000000 in
/-- The two L² estimates for the actual test vector. No estimates are
supplied as hypotheses: they follow from the smooth fixed cutoff. -/
theorem ax54_bloch_trial_estimates (v : Lp ℂ ⊤ (volume : Measure ℝ)) (V u : ℝ → ℂ)
    (hv : (fun t => v t) =ᵐ[volume] V) (E : ℂ) (hu : atSmooth u)
    (he : ∀ t, atL V u t=E*u t) (c : ℝ) (hc : u c≠0)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hAb : ∀ t, ‖u t‖≤A)
    (hBb : ∀ t, ‖deriv u t‖≤B) :
    ∃ m C : ℝ, 0 < m ∧ 0 ≤ C ∧ ∀ s : ℝ, 1 ≤ s →
    ∃ x : (ax40Schrodinger v).domain, m≤‖x.val‖ ∧
      ‖ax40Schrodinger v x-E • x.val‖≤C/s := by
  obtain ⟨d,k,hd,hd1,hk,hloc⟩ := ax54_local_mass u hu c hc
  obtain ⟨P,Q,hP,hQ,hPb,hQb⟩ := ax54_chi_derivative_bounds
  let K := Q*A+2*P*B
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let m := k*Real.sqrt (2*d)
  have hm : 0 < m := mul_pos hk (Real.sqrt_pos.2 (by linarith))
  refine ⟨m,2*K,hm,by positivity,fun s hs => ?_⟩
  let r := s^2
  have hs0 : 0 < s := by linarith
  have hr1 : 1 ≤ r := by dsimp [r]; nlinarith
  have hr : 0 < r := by linarith
  let f := ax54Trial u hu c r hr
  let x : (ax40Schrodinger v).domain := ⟨f.toLp 2 (volume : Measure ℝ),ax40_schwartz_domain f⟩
  refine ⟨x,?_,?_⟩
  · let a := c-d
    let b := c+d
    have hab : a ≤ b := by dsimp [a,b]; linarith
    have hfinit : volume (Set.Icc a b)≠⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
    let j : ax40L2 := indicatorConstLp (μ := (volume : Measure ℝ)) 2 measurableSet_Icc hfinit (k:ℂ)
    have hnorm : ‖j‖=m := by
      rw [show ‖j‖=‖(k:ℂ)‖*Real.sqrt (b-a) from ax54_interval_indicator_norm a b hab (k:ℂ),
        Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk]
      change k*Real.sqrt (b-a)=k*Real.sqrt (2*d)
      rw [show b-a=2*d by dsimp [a,b]; ring]
    rw [← hnorm]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := (volume : Measure ℝ))
      (hs := measurableSet_Icc) (hμs := hfinit) (c := (k:ℂ)),ax41_schwartz_coe f] with t hj hf
    change ‖j t‖≤‖f.toLp 2 (volume : Measure ℝ) t‖
    rw [hj,hf]
    by_cases ht : t∈Set.Icc a b
    · rw [Set.indicator_of_mem ht]
      change ‖(k:ℂ)‖≤‖ax54ScaledChi c r t*u t‖
      have hdist : |(t-c)/r|≤1 := by
        rw [abs_div,abs_of_pos hr,div_le_iff₀ hr,one_mul,abs_le]
        have h₁ := ht.1
        have h₂ := ht.2
        dsimp [a,b] at h₁ h₂
        constructor <;> linarith
      rw [show ax54ScaledChi c r t=1 from ax54_chi_one _ hdist,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk]
      exact hloc t ht
    · rw [Set.indicator_of_notMem ht,norm_zero]
      exact norm_nonneg _
  · let a := c-2*r
    let b := c+2*r
    have hab : a ≤ b := by dsimp [a,b]; linarith
    have hfinit : volume (Set.Icc a b)≠⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
    let j : ax40L2 := indicatorConstLp (μ := (volume : Measure ℝ)) 2 measurableSet_Icc hfinit ((K/r:ℝ):ℂ)
    have hnorm : ‖j‖=2*K/s := by
      rw [show ‖j‖=‖((K/r:ℝ):ℂ)‖*Real.sqrt (b-a) from ax54_interval_indicator_norm a b hab ((K/r:ℝ):ℂ),
        Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hK hr.le)]
      have hlen : b-a=(2*s)^2 := by dsimp [a,b,r]; ring
      rw [hlen,Real.sqrt_sq (by linarith : 0 ≤ 2*s)]
      dsimp [r]
      field_simp [ne_of_gt hs0]
    rw [← hnorm]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [ax54_schwartz_residual v V hv E f,
      indicatorConstLp_coeFn (p := 2) (μ := (volume : Measure ℝ))
        (hs := measurableSet_Icc) (hμs := hfinit) (c := ((K/r:ℝ):ℂ))] with t hf hj
    change ‖(ax40Schrodinger v x-E • x.val) t‖≤‖j t‖
    rw [hj]
    have heq : (ax40Schrodinger v x-E • x.val) t =
        -(deriv (deriv (ax54ScaledChi c r)) t*u t+2*deriv (ax54ScaledChi c r) t*deriv u t) := by
      calc
        _ = atL V f t-E*f t := hf
        _ = _ := by
          change atL V (fun z => ax54ScaledChi c r z*u z) t-E*(ax54ScaledChi c r t*u t)=_
          exact ax54_cutoff_residual V u (ax54ScaledChi c r) E hu (ax54_scaled_smooth c r) he t
    rw [heq]
    by_cases ht : t∈Set.Icc a b
    · rw [Set.indicator_of_mem ht,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hK hr.le),norm_neg]
      have hfirst : ‖deriv (ax54ScaledChi c r) t‖≤P/r := by
        rw [show deriv (ax54ScaledChi c r) t=(r⁻¹:ℝ) • deriv ax54Chi ((t-c)/r) from
          ax54_scaled_deriv _ ax54_chi_smooth c r t,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
        calc
          _ ≤ r⁻¹ * P := mul_le_mul_of_nonneg_left (hPb _) (inv_nonneg.mpr hr.le)
          _ = P/r := by ring
      have hsecond : ‖deriv (deriv (ax54ScaledChi c r)) t‖≤Q/r := by
        rw [ax54_scaled_second,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ r⁻¹*r⁻¹)]
        have hinv : r⁻¹ ≤ 1 := by
          rw [← one_div]
          exact (div_le_iff₀ hr).2 (by simpa using hr1)
        calc
          r⁻¹*r⁻¹*‖deriv (deriv ax54Chi) ((t-c)/r)‖ ≤ r⁻¹*r⁻¹*Q := by exact mul_le_mul_of_nonneg_left (hQb _) (by positivity)
          _ ≤ Q/r := by rw [div_eq_mul_inv]; nlinarith [mul_nonneg (show 0 ≤ r⁻¹ by positivity) (mul_nonneg hQ (sub_nonneg.mpr hinv))]
      calc
        _ ≤ ‖deriv (deriv (ax54ScaledChi c r)) t*u t‖+
            ‖2*deriv (ax54ScaledChi c r) t*deriv u t‖ := norm_add_le _ _
        _ ≤ (Q/r)*A+2*(P/r)*B := by
          have htwo : ‖(2:ℂ)‖=2 := by norm_num
          simp only [norm_mul,htwo]
          gcongr <;> first | exact hsecond | exact hfirst | exact hAb _ | exact hBb _
        _ = K/r := by dsimp [K]; ring
    · have ht₁ : t∉tsupport (ax54ScaledChi c r) := fun h => ht (ax54_scaled_support c r hr h)
      have ht₂ : t∉tsupport (deriv (ax54ScaledChi c r)) := fun h => ht₁ (tsupport_deriv_subset h)
      rw [Set.indicator_of_notMem ht,deriv_of_notMem_tsupport ht₁,deriv_of_notMem_tsupport ht₂]
      simp

/-- Actual Weyl approximate vectors for any nonzero unit Bloch solution. -/
theorem ax54_unit_bloch_spectrum (v : Lp ℂ ⊤ (volume : Measure ℝ)) (V u : ℝ → ℂ)
    (hv : (fun t => v t) =ᵐ[volume] V) (T : ℝ) (hT : T≠0) (E l : ℂ)
    (hu : atSmooth u) (hne : u≠0) (he : ∀ t, atL V u t=E*u t)
    (hl : ‖l‖=1) (hp : ∀ t, u (t+T)=l*u t) : E ∈ ax54Spectrum v := by
  obtain ⟨A,B,hA,hB,hAb,hBb⟩ := ax54_unit_bloch_bounds u T l hT hu hl hp
  have hex : ∃ c, u c≠0 := by
    by_contra hn
    apply hne
    funext t
    by_contra ht
    exact hn ⟨t,ht⟩
  obtain ⟨c,hc⟩ := hex
  obtain ⟨m,C,hm,hC,htest⟩ := ax54_bloch_trial_estimates v V u hv E hu he c hc A B hA hB hAb hBb
  apply ax54_weyl_spectrum
  intro ε hε
  let s := C/(ε*m)+1
  have hεm : 0 < ε*m := mul_pos hε hm
  have hs : 1 ≤ s := by dsimp [s]; linarith [div_nonneg hC hεm.le]
  obtain ⟨x,hx,hres⟩ := htest s hs
  have hsmall : C/s < ε*m := by
    apply (div_lt_iff₀ (show 0 < s by linarith)).2
    dsimp [s]
    have hh : (ε*m)*(C/(ε*m))=C := by field_simp [ne_of_gt hεm]
    rw [mul_add,hh,mul_one]
    linarith
  exact ⟨x,lt_of_lt_of_le hm hx,lt_of_le_of_lt hres (lt_of_lt_of_le hsmall (mul_le_mul_of_nonneg_left hx hε.le))⟩

/-- Actual band inclusion for any normalized global fundamental pair. -/
theorem ax54_band_subset_spectrum (v : Lp ℂ ⊤ (volume : Measure ℝ)) (V f g : ℝ → ℂ)
    (hv : (fun t => v t) =ᵐ[volume] V) (T : ℝ) (hT : T≠0) (E D : ℝ)
    (hp : Function.Periodic V T) (hf : atSmooth f) (hg : atSmooth g)
    (hfe : ∀ t, atL V f t=(E:ℂ)*f t) (hge : ∀ t, atL V g t=(E:ℂ)*g t)
    (hf0 : f 0=1) (hf1 : deriv f 0=0) (hg0 : g 0=0) (hg1 : deriv g 0=1)
    (hD : f T+deriv g T=(D:ℂ)) (hb : |D|≤2) : (E:ℂ) ∈ ax54Spectrum v := by
  have hd := ax30_monodromy_unimodular V f g (E:ℂ) T hf hg hfe hge hf0 hf1 hg0 hg1
  obtain ⟨l,hl,hr⟩ := ax30_real_band_root D hb
  have hchar : (f T-l)*(deriv g T-l)-g T*deriv f T=0 := by
    rw [ax30_floquet_characteristic _ _ _ _ _ hd,hD]
    exact hr
  obtain ⟨x,y,hxy,hx,hy⟩ := ax30_floquet_characteristic_eigen _ _ _ _ _ hchar
  obtain ⟨u,hu,hne,he,_,_,hper⟩ := ax51_bloch_from_endpoint_eigenvector V f g T (E:ℂ) l x y hp hf hg hfe hge hf0 hf1 hg0 hg1 hxy hx hy
  exact ax54_unit_bloch_spectrum v V u hv T hT (E:ℂ) l hu hne he hl hper

end AX54WholeLineFloquet

section AX54GapGreen
open MeasureTheory
open scoped LinearPMap SchwartzMap InnerProductSpace

/-- The real gap discriminant has a strictly contracting, nonzero root. -/
theorem ax54_gap_root (D : ℝ) (hD : 2 < |D|) :
    ∃ l : ℂ, 0 < ‖l‖ ∧ ‖l‖ < 1 ∧ l^2-(D:ℂ)*l+1=0 := by
  have hpos (d : ℝ) (hd : 2 < d) : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ r^2-d*r+1=0 := by
    have hs : 0 ≤ d^2-4 := by nlinarith
    let s := Real.sqrt (d^2-4)
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hs2 : s^2=d^2-4 := Real.sq_sqrt hs
    let r := 2/(d+s)
    have hden : 0 < d+s := by linarith
    refine ⟨r,div_pos (by norm_num) hden,?_,?_⟩
    · exact (div_lt_iff₀ hden).2 (by linarith)
    · dsimp [r]
      field_simp [ne_of_gt hden]
      nlinarith
  rcases lt_or_ge D 0 with hn | hp
  · obtain ⟨r,hr,hr1,he⟩ := hpos (-D) (by simpa [abs_of_neg hn] using hD)
    refine ⟨((-r:ℝ):ℂ),?_,?_,?_⟩
    · rw [Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_of_pos hr]
      exact hr
    · rw [Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_of_pos hr]
      exact hr1
    · exact_mod_cast (show (-r)^2-D*(-r)+1=0 by nlinarith)
  · obtain ⟨r,hr,hr1,he⟩ := hpos D (by simpa [abs_of_nonneg hp] using hD)
    refine ⟨(r:ℂ),?_,?_,?_⟩
    · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
      exact hr
    · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
      exact hr1
    · exact_mod_cast he

/-- Eigenvectors belonging to different multipliers are linearly independent. -/
theorem ax54_eigenvectors_det_ne (a b c d l m x y u v : ℂ)
    (hlm : l≠m) (hx : x≠0 ∨ y≠0) (hu : u≠0 ∨ v≠0)
    (h1 : a*x+b*y=l*x) (h2 : c*x+d*y=l*y)
    (h3 : a*u+b*v=m*u) (h4 : c*u+d*v=m*v) : x*v-y*u≠0 := by
  intro hd
  have he : x*v=y*u := sub_eq_zero.mp hd
  by_cases hx0 : x=0
  · have hy0 := hx.resolve_left (fun h => h hx0)
    have hu0 : u=0 := by
      have hh : y*u=0 := by simpa [hx0] using he.symm
      exact (mul_eq_zero.mp hh).resolve_left hy0
    have hv0 := hu.resolve_left (fun h => h hu0)
    have hh : (l-m)*(y*v)=0 := by linear_combination -v*h2+y*h4+c*hd
    exact hlm (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (mul_ne_zero hy0 hv0)))
  · have hu0 : u≠0 := by
      intro hz
      have hv0 := hu.resolve_left (fun h => h hz)
      have hh : x*v=0 := by simpa [hz] using he
      exact (mul_ne_zero hx0 hv0) hh
    have hh : (l-m)*(x*u)=0 := by linear_combination -u*h1+x*h3-b*hd
    exact hlm (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (mul_ne_zero hx0 hu0)))

/-- A contracting multiplier and its reciprocal produce independent global
solutions. This includes negative multipliers in odd-numbered gaps. -/
theorem ax54_gap_bloch_pair (V f g : ℝ → ℂ) (T E D : ℝ)
    (hp : Function.Periodic V T) (hf : atSmooth f) (hg : atSmooth g)
    (hfe : ∀ t, atL V f t=(E:ℂ)*f t) (hge : ∀ t, atL V g t=(E:ℂ)*g t)
    (hf0 : f 0=1) (hf1 : deriv f 0=0) (hg0 : g 0=0) (hg1 : deriv g 0=1)
    (hD : f T+deriv g T=(D:ℂ)) (hgap : 2 < |D|) :
    ∃ l : ℂ, ∃ p q : ℝ → ℂ, 0<‖l‖ ∧ ‖l‖<1 ∧ atSmooth p ∧ atSmooth q ∧
      (∀ t, atL V p t=(E:ℂ)*p t) ∧ (∀ t, atL V q t=(E:ℂ)*q t) ∧
      (∀ t, p (t+T)=l⁻¹*p t) ∧ (∀ t, q (t+T)=l*q t) ∧ ax30Wronskian p q 0≠0 := by
  have hd := ax30_monodromy_unimodular V f g (E:ℂ) T hf hg hfe hge hf0 hf1 hg0 hg1
  obtain ⟨l,hl0,hl1,hl⟩ := ax54_gap_root D hgap
  have hc : (f T-l)*(deriv g T-l)-g T*deriv f T=0 := by
    rw [ax30_floquet_characteristic _ _ _ _ _ hd,hD]
    exact hl
  have hi := ax30_floquet_reciprocal _ _ _ _ _ hd hc
  have hne : l⁻¹≠l := by
    intro h
    have hh := congrArg norm h
    rw [norm_inv] at hh
    have hh' : 1=‖l‖*‖l‖ := by
      calc
        1=‖l‖⁻¹*‖l‖ := by field_simp [ne_of_gt hl0]
        _=‖l‖*‖l‖ := by rw [hh]
    nlinarith [mul_pos hl0 (sub_pos.mpr hl1)]
  obtain ⟨x,y,hxy,hx,hy⟩ := ax30_floquet_characteristic_eigen _ _ _ _ _ hi
  obtain ⟨u,w,huw,hu,hw⟩ := ax30_floquet_characteristic_eigen _ _ _ _ _ hc
  obtain ⟨p,hpS,_,hpE,hp0,hp1,hpT⟩ := ax51_bloch_from_endpoint_eigenvector V f g T (E:ℂ) l⁻¹ x y hp hf hg hfe hge hf0 hf1 hg0 hg1 hxy hx hy
  obtain ⟨q,hqS,_,hqE,hq0,hq1,hqT⟩ := ax51_bloch_from_endpoint_eigenvector V f g T (E:ℂ) l u w hp hf hg hfe hge hf0 hf1 hg0 hg1 huw hu hw
  refine ⟨l,p,q,hl0,hl1,hpS,hqS,hpE,hqE,hpT,hqT,?_⟩
  unfold ax30Wronskian
  rw [hp0,hp1,hq0,hq1]
  exact ax54_eigenvectors_det_ne _ _ _ _ _ _ _ _ _ _ hne hxy huw hx hy hu hw

/-- Exponential estimates follow from periodicity of the compensated norm. -/
theorem ax54_bloch_exp_bound (u : ℝ → ℂ) (T β : ℝ) (l : ℂ)
    (hT : T≠0) (hu : Continuous u) (hp : ∀ t, u (t+T)=l*u t)
    (he : Real.exp (β*T)*‖l‖=1) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t, ‖u t‖≤A*Real.exp (-β*t) := by
  have hc : Continuous (fun t : ℝ => Real.exp (β*t)*‖u t‖) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hu.norm
  have hper : Function.Periodic (fun t : ℝ => Real.exp (β*t)*‖u t‖) T := by
    intro t
    change Real.exp (β*(t+T))*‖u (t+T)‖=Real.exp (β*t)*‖u t‖
    rw [hp,norm_mul,mul_add,Real.exp_add]
    calc
      _=Real.exp (β*t)*(Real.exp (β*T)*‖l‖)*‖u t‖ := by ring
      _=_ := by rw [he,mul_one]
  obtain ⟨A,hA,hb⟩ := ax54_periodic_real_bound _ T hT hc hper
  refine ⟨A,hA,fun t => ?_⟩
  have h := mul_le_mul_of_nonneg_right (hb t) (Real.exp_pos (-β*t)).le
  calc
    ‖u t‖ = (Real.exp (β*t)*‖u t‖)*Real.exp (-β*t) := by
      rw [show -β*t= -(β*t) by ring,Real.exp_neg]
      field_simp [ne_of_gt (Real.exp_pos (β*t))]
    _ ≤ _ := h

/-- A positive decay rate exists for every contracting multiplier. -/
theorem ax54_gap_decay_rate (T : ℝ) (hT : 0 < T) (l : ℂ)
    (hl0 : 0<‖l‖) (hl1 : ‖l‖<1) :
    ∃ α : ℝ, 0 < α ∧ Real.exp (α*T)*‖l‖=1 ∧ Real.exp (-α*T)*‖l⁻¹‖=1 := by
  let α := -Real.log ‖l‖/T
  have hα : 0 < α := div_pos (neg_pos.mpr (Real.log_neg hl0 hl1)) hT
  have hαT : α*T= -Real.log ‖l‖ := by dsimp [α]; field_simp [ne_of_gt hT]
  refine ⟨α,hα,?_,?_⟩
  · rw [hαT,Real.exp_neg,Real.exp_log hl0]
    field_simp [ne_of_gt hl0]
  · rw [show -α*T=Real.log ‖l‖ by linarith [hαT],Real.exp_log hl0,norm_inv]
    field_simp [ne_of_gt hl0]

/-- Whole-line gap Green kernel, with W = p q' - q p'. -/
noncomputable def ax54Green (p q : ℝ → ℂ) (W : ℂ) (x y : ℝ) : ℂ :=
  -(p (min x y)*q (max x y))/W

theorem ax54_green_exp_bound (p q : ℝ → ℂ) (W : ℂ) (α A B : ℝ)
    (hA : 0 ≤ A) (_hB : 0 ≤ B)
    (hp : ∀ t, ‖p t‖≤A*Real.exp (α*t))
    (hq : ∀ t, ‖q t‖≤B*Real.exp (-α*t)) (x y : ℝ) :
    ‖ax54Green p q W x y‖≤(A*B/‖W‖)*Real.exp (-α*|x-y|) := by
  rw [ax54Green,norm_div,norm_neg,norm_mul]
  apply le_trans (div_le_div_of_nonneg_right (mul_le_mul (hp _) (hq _) (norm_nonneg _) (mul_nonneg hA (Real.exp_pos _).le)) (norm_nonneg W))
  apply le_of_eq
  have hmin : min x y-max x y= -|x-y| := by
    rcases le_total x y with h | h
    · rw [min_eq_left h,max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h,max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]; ring
  rw [show (A*Real.exp (α*min x y))*(B*Real.exp (-α*max x y)) = A*B*(Real.exp (α*min x y)*Real.exp (-α*max x y)) by ring,
    ← Real.exp_add,show α*min x y + -α*max x y = -α*|x-y| by linear_combination α*hmin]
  ring

/-- The jump of the first derivative of the Green kernel is minus one,
with the sign appropriate for the operator -d²/dx² + V. -/
theorem ax54_green_jump (p q : ℝ → ℂ) (t : ℝ) (h : ax30Wronskian p q t≠0) :
    -(p t*deriv q t)/ax30Wronskian p q t - (-(deriv p t*q t)/ax30Wronskian p q t) = -1 := by
  field_simp [h]
  unfold ax30Wronskian
  ring

end AX54GapGreen

section AX54GreenEquation
open MeasureTheory

/-- Green variation of constants for a source supported in [a,b].
The oriented integrals allow differentiation at every real t. -/
noncomputable def ax54GreenTrial (p q F : ℝ → ℂ) (W : ℂ) (a b t : ℝ) : ℂ :=
  -(q t*(∫ y in a..t, p y*F y)+p t*(∫ y in t..b, q y*F y))/W

theorem ax54_green_trial_equation (V p q F : ℝ → ℂ) (E W : ℂ) (a b : ℝ)
    (hp : atSmooth p) (hq : atSmooth q) (hF : Continuous F)
    (hpE : ∀ t, atL V p t=E*p t) (hqE : ∀ t, atL V q t=E*q t)
    (hW : ∀ t, ax30Wronskian p q t=W) (hn : W≠0) (t : ℝ) :
    atL V (ax54GreenTrial p q F W a b) t-E*ax54GreenTrial p q F W a b t=F t := by
  let I : ℝ → ℂ := fun x => ∫ y in a..x, p y*F y
  let J : ℝ → ℂ := fun x => ∫ y in x..b, q y*F y
  have hP := hp.continuous.mul hF
  have hQ := hq.continuous.mul hF
  have hi (x : ℝ) : HasDerivAt I (p x*F x) x :=
    (intervalIntegral.integral_hasStrictDerivAt_right (hP.intervalIntegrable (μ := volume) a x)
      (hP.stronglyMeasurableAtFilter _ _) hP.continuousAt).hasDerivAt
  have hj (x : ℝ) : HasDerivAt J (-(q x*F x)) x := by
    have h := (intervalIntegral.integral_hasStrictDerivAt_right (hQ.intervalIntegrable (μ := volume) b x)
      (hQ.stronglyMeasurableAtFilter _ _) hQ.continuousAt).hasDerivAt.neg
    have he : J = -(fun z : ℝ => ∫ y in b..z, q y*F y) := by
      funext z
      change (∫ y in z..b, q y*F y) = -(∫ y in b..z, q y*F y)
      exact intervalIntegral.integral_symm (f := fun y : ℝ => q y * F y) b z
    rw [he]
    exact h
  have hd (x : ℝ) : deriv (ax54GreenTrial p q F W a b) x =
      -(deriv q x*I x+deriv p x*J x)/W := by
    have h := ((((at_smooth_all_jets q hq 0 x).hasDerivAt.mul (hi x)).add
      ((at_smooth_all_jets p hp 0 x).hasDerivAt.mul (hj x))).neg.div_const W).deriv
    simp only [agActual] at h
    change deriv (ax54GreenTrial p q F W a b) x=_ at h
    rw [h]
    ring
  have hdd : deriv (deriv (ax54GreenTrial p q F W a b)) t =
      -(deriv (deriv q) t*I t+deriv q t*(p t*F t)+
        (deriv (deriv p) t*J t+deriv p t*(-(q t*F t))))/W := by
    rw [show deriv (ax54GreenTrial p q F W a b) =
      (fun x => -(deriv q x*I x+deriv p x*J x)/W) from funext hd]
    have hh := ((((at_smooth_all_jets (deriv q) (at_smooth_deriv q hq) 0 t).hasDerivAt.mul (hi t)).add
      ((at_smooth_all_jets (deriv p) (at_smooth_deriv p hp) 0 t).hasDerivAt.mul (hj t))).neg.div_const W).deriv
    simp only [agActual] at hh
    change deriv (fun x => -(deriv q x*I x+deriv p x*J x)/W) t = _ at hh
    exact hh
  change -deriv (deriv (ax54GreenTrial p q F W a b)) t+
    V t*ax54GreenTrial p q F W a b t-E*ax54GreenTrial p q F W a b t=F t
  rw [hdd,ax51_ode_second V q E t (hqE t),ax51_ode_second V p E t (hpE t)]
  change _+V t*(-(q t*I t+p t*J t)/W)-E*(-(q t*I t+p t*J t)/W)=F t
  have hw := hW t
  unfold ax30Wronskian at hw
  field_simp [hn]
  linear_combination F t*hw

end AX54GreenEquation

/-! AX59. Global continuation of the linear Schrödinger initial-value
problem and the L² estimate for the whole-line Green kernel. -/
section AX59GlobalFundamental
open Set Filter
open scoped Topology NNReal

/-- A uniformly Lipschitz field vanishing at zero has a local solution on a
fixed time interval, independently of the magnitude of its initial value. -/
theorem ax59_uniform_local {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (F : ℝ → X → X) (K : ℝ≥0)
    (hK : ∀ t, LipschitzWith K (F t)) (h0 : ∀ t, F t 0 = 0)
    (hc : ∀ z, Continuous (fun t => F t z)) (c : ℝ) (z : X) :
    ∃ u : ℝ → X, u c = z ∧
      ∀ t ∈ Ioo (c-(2*(K:ℝ)+1)⁻¹) (c+(2*(K:ℝ)+1)⁻¹),
        HasDerivAt u (F t (u t)) t := by
  let d : ℝ := (2*(K:ℝ)+1)⁻¹
  have hd : 0 < d := inv_pos.mpr (by positivity)
  let a : ℝ≥0 := ⟨‖z‖+1, by positivity⟩
  let L : ℝ≥0 := 2*K*a
  let c₀ : Icc (c-d) (c+d) := ⟨c, by constructor <;> linarith⟩
  have hPL : IsPicardLindelof F c₀ z a 0 L K := by
    constructor
    · intro t _
      exact (hK t).lipschitzOnWith
    · intro x _
      exact (hc x).continuousOn
    · intro t _ x hx
      have hb : ‖x-z‖ ≤ (a:ℝ) := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
      have hx' : ‖x‖ ≤ 2*(a:ℝ) := by
        calc
          ‖x‖ = ‖x-z+z‖ := by congr 1; abel
          _ ≤ ‖x-z‖+‖z‖ := norm_add_le _ _
          _ ≤ _ := by
            change ‖x-z‖ ≤ ‖z‖+1 at hb
            change ‖x-z‖+‖z‖ ≤ 2*(‖z‖+1)
            linarith
      have ht := (hK t).dist_le_mul x 0
      rw [h0 t,dist_zero_right,dist_zero_right] at ht
      calc
        ‖F t x‖ ≤ (K:ℝ)*‖x‖ := ht
        _ ≤ (K:ℝ)*(2*(a:ℝ)) := mul_le_mul_of_nonneg_left hx' K.coe_nonneg
        _ = (L:ℝ) := by simp [L]; ring
    · change (L:ℝ)*max (c+d-c) (c-(c-d)) ≤ (a:ℝ)-0
      rw [show c+d-c=d by ring,show c-(c-d)=d by ring,max_self,sub_zero]
      change 2*(K:ℝ)*(a:ℝ)*d ≤ (a:ℝ)
      dsimp [d]
      rw [← div_eq_mul_inv]
      apply (div_le_iff₀ (by positivity : 0 < 2*(K:ℝ)+1)).2
      nlinarith [a.coe_nonneg]
  obtain ⟨u,hu,hdu⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨u,hu,fun t ht => ?_⟩
  exact (hdu t ⟨ht.1.le,ht.2.le⟩).hasDerivAt
    (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) (fun _ hs => ⟨hs.1.le,hs.2.le⟩))

/-- Glue two solutions at an interior common initial time. Local uniqueness
makes the pasted function differentiable also at the joining point. -/
theorem ax59_paste {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : ℝ → X → X) (K : ℝ≥0) (hK : ∀ t, LipschitzWith K (F t))
    (u w : ℝ → X) (a b c d e : ℝ) (hac : a<c) (hcb : c<b)
    (hdc : d<c) (hce : c<e)
    (hu : ∀ t ∈ Ioo a b, HasDerivAt u (F t (u t)) t)
    (hw : ∀ t ∈ Ioo d e, HasDerivAt w (F t (w t)) t) (he : u c=w c) :
    ∀ t ∈ Ioo a e, HasDerivAt (fun s => if s≤c then u s else w s)
      (F t (if t≤c then u t else w t)) t := by
  have heq : u =ᶠ[𝓝 c] w := by
    apply ODE_solution_unique_of_eventually (v := F) (s := fun _ => (univ : Set X)) (K := K)
    · exact Filter.Eventually.of_forall (fun t => (hK t).lipschitzOnWith)
    · filter_upwards [isOpen_Ioo.mem_nhds (show c ∈ Ioo a b from ⟨hac,hcb⟩)] with t ht
      exact ⟨hu t ht,mem_univ _⟩
    · filter_upwards [isOpen_Ioo.mem_nhds (show c ∈ Ioo d e from ⟨hdc,hce⟩)] with t ht
      exact ⟨hw t ht,mem_univ _⟩
    · exact he
  intro t ht
  rcases lt_trichotomy t c with h | h | h
  · rw [if_pos h.le]
    apply (hu t ⟨ht.1,h.trans hcb⟩).congr_of_eventuallyEq
    filter_upwards [isOpen_Iio.mem_nhds h] with s hs
    exact if_pos (le_of_lt hs)
  · subst t
    rw [if_pos le_rfl]
    apply (hu c ⟨hac,hcb⟩).congr_of_eventuallyEq
    filter_upwards [heq] with s hs
    by_cases h : s≤c
    · simp [h]
    · simp [h,hs]
  · rw [if_neg (not_le.mpr h)]
    apply (hw t ⟨hdc.trans h,ht.2⟩).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioi.mem_nhds h] with s hs
    exact if_neg (not_le.mpr hs)

/-- Uniform local existence is iterated in both time directions. This
constructs solutions on arbitrarily large intervals with the same initial data. -/
theorem ax59_large_intervals {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : ℝ → X → X) (K : ℝ≥0) (hK : ∀ t, LipschitzWith K (F t))
    (r : ℝ) (hr : 0<r)
    (hloc : ∀ c z, ∃ u : ℝ → X, u c=z ∧
      ∀ t ∈ Ioo (c-4*r) (c+4*r), HasDerivAt u (F t (u t)) t)
    (z : X) (n : ℕ) : ∃ u : ℝ → X, u 0=z ∧
      ∀ t ∈ Ioo (-((n:ℝ)+1)*r) (((n:ℝ)+1)*r), HasDerivAt u (F t (u t)) t := by
  induction n with
  | zero =>
      obtain ⟨u,hu,hdu⟩ := hloc 0 z
      refine ⟨u,hu,fun t ht => hdu t ⟨?_,?_⟩⟩
      · have h := ht.1; norm_num at h; linarith
      · have h := ht.2; norm_num at h; linarith
  | succ n ih =>
      obtain ⟨u,hu,hdu⟩ := ih
      let R : ℝ := ((n:ℝ)+1)*r
      have hR : r≤R := by dsimp [R]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hdu' : ∀ t ∈ Ioo (-R) R, HasDerivAt u (F t (u t)) t := by
        intro t ht
        apply hdu t
        exact ⟨by
          have hh := ht.1
          change -(((n:ℝ)+1)*r) < t at hh
          linarith, ht.2⟩
      let c := R-r/2
      obtain ⟨w,hw,hdw⟩ := hloc c (u c)
      let v : ℝ → X := fun t => if t≤c then u t else w t
      have hvc : ∀ t ∈ Ioo (-R) (c+4*r), HasDerivAt v (F t (v t)) t :=
        ax59_paste F K hK u w (-R) R c (c-4*r) (c+4*r)
          (by dsimp [c]; linarith) (by dsimp [c]; linarith) (by linarith) (by linarith) hdu' hdw hw.symm
      let d := -R+r/2
      obtain ⟨w',hw',hdw'⟩ := hloc d (v d)
      let v' : ℝ → X := fun t => if t≤d then w' t else v t
      have hv' : ∀ t ∈ Ioo (d-4*r) (c+4*r), HasDerivAt v' (F t (v' t)) t :=
        ax59_paste F K hK w' v (d-4*r) (d+4*r) d (-R) (c+4*r)
          (by linarith) (by linarith) (by dsimp [d]; linarith)
          (by dsimp [c,d]; linarith) hdw' hvc hw'
      refine ⟨v', ?_,fun t ht => hv' t ⟨?_,?_⟩⟩
      · have hc0 : 0≤c := by dsimp [c]; linarith
        have hd0 : ¬ 0≤d := by dsimp [d]; linarith
        simp [v',v,hc0,hd0,hu]
      · have h := ht.1
        push_cast at h
        dsimp [d,R]
        linarith
      · have h := ht.2
        push_cast at h
        dsimp [c,R]
        linarith

/-- Solutions on a common open interval agree if they have the same value
at zero. The forward and backward uniqueness lemmas cover both time directions. -/
theorem ax59_interval_unique {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : ℝ → X → X) (K : ℝ≥0) (hK : ∀ t, LipschitzWith K (F t))
    (u w : ℝ → X) (a b t : ℝ) (h0 : (0:ℝ) ∈ Ioo a b) (ht : t∈Ioo a b)
    (hu : ∀ s∈Ioo a b, HasDerivAt u (F s (u s)) s)
    (hw : ∀ s∈Ioo a b, HasDerivAt w (F s (w s)) s) (he : u 0=w 0) : u t=w t := by
  rcases le_total 0 t with h | h
  · have hsub : Icc (0:ℝ) t ⊆ Ioo a b := fun s hs => ⟨h0.1.trans_le hs.1,hs.2.trans_lt ht.2⟩
    exact ODE_solution_unique hK
      (fun s hs => (hu s (hsub hs)).continuousAt.continuousWithinAt)
      (fun s hs => (hu s (hsub ⟨hs.1,hs.2.le⟩)).hasDerivWithinAt)
      (fun s hs => (hw s (hsub hs)).continuousAt.continuousWithinAt)
      (fun s hs => (hw s (hsub ⟨hs.1,hs.2.le⟩)).hasDerivWithinAt) he ⟨h,le_rfl⟩
  · have hsub : Icc t (0:ℝ) ⊆ Ioo a b := fun s hs => ⟨ht.1.trans_le hs.1,hs.2.trans_lt h0.2⟩
    have hh := ODE_solution_unique_of_mem_Icc_left (v := F) (s := fun _ => (univ : Set X)) (K := K)
      (fun s _ => (hK s).lipschitzOnWith)
      (fun s hs => (hu s (hsub hs)).continuousAt.continuousWithinAt)
      (fun s hs => (hu s (hsub ⟨hs.1.le,hs.2⟩)).hasDerivWithinAt)
      (fun _ _ => mem_univ _)
      (fun s hs => (hw s (hsub hs)).continuousAt.continuousWithinAt)
      (fun s hs => (hw s (hsub ⟨hs.1.le,hs.2⟩)).hasDerivWithinAt)
      (fun _ _ => mem_univ _) he
    exact hh ⟨le_rfl,h⟩

/-- Global existence, obtained by compatible continuation, not assumed. -/
theorem ax59_global_linear_ode {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (F : ℝ → X → X) (K : ℝ≥0)
    (hK : ∀ t, LipschitzWith K (F t)) (h0 : ∀ t, F t 0=0)
    (hc : ∀ z, Continuous (fun t => F t z)) (z : X) :
    ∃ u : ℝ → X, u 0=z ∧ ∀ t, HasDerivAt u (F t (u t)) t := by
  classical
  let r : ℝ := (2*(K:ℝ)+1)⁻¹/4
  have hr : 0<r := by dsimp [r]; positivity
  have hloc : ∀ c z, ∃ u : ℝ → X, u c=z ∧
      ∀ t ∈ Ioo (c-4*r) (c+4*r), HasDerivAt u (F t (u t)) t := by
    intro c z
    have he : 4*r=(2*(K:ℝ)+1)⁻¹ := by dsimp [r]; ring
    rw [he]
    exact ax59_uniform_local F K hK h0 hc c z
  let R : ℕ → ℝ := fun n => ((n:ℝ)+1)*r
  have hR (n : ℕ) : 0<R n := by dsimp [R]; positivity
  have hex (n : ℕ) : ∃ u : ℝ → X, u 0=z ∧
      ∀ t ∈ Ioo (-(R n)) (R n), HasDerivAt u (F t (u t)) t := by
    obtain ⟨u,hu,hd⟩ := ax59_large_intervals F K hK r hr hloc z n
    refine ⟨u,hu,fun t ht => hd t ⟨?_,ht.2⟩⟩
    have hh := ht.1
    change -(((n:ℝ)+1)*r) < t at hh
    linarith
  choose U hU0 hU using hex
  have hcover (t : ℝ) : ∃ n : ℕ, t∈Ioo (-(R n)) (R n) := by
    obtain ⟨n,hn⟩ := exists_nat_gt (|t|/r)
    have h := (div_lt_iff₀ hr).1 hn
    have h' : |t|<R n := by dsimp [R]; nlinarith
    exact ⟨n, (abs_lt.mp h')⟩
  let N : ℝ → ℕ := fun t => Classical.choose (hcover t)
  let u : ℝ → X := fun t => U (N t) t
  have heq (n : ℕ) (t : ℝ) (ht : t∈Ioo (-(R n)) (R n)) : u t=U n t := by
    have hNt : t∈Ioo (-(R (N t))) (R (N t)) := Classical.choose_spec (hcover t)
    let a := max (-(R n)) (-(R (N t)))
    let b := min (R n) (R (N t))
    have hz : (0:ℝ)∈Ioo a b := by
      dsimp [a,b]; exact ⟨max_lt (by linarith [hR n]) (by linarith [hR (N t)]),lt_min (hR n) (hR (N t))⟩
    have hmem : t∈Ioo a b := ⟨max_lt ht.1 hNt.1,lt_min ht.2 hNt.2⟩
    exact ax59_interval_unique F K hK (U (N t)) (U n) a b t hz hmem
      (fun s hs => hU (N t) s ⟨(le_max_right _ _).trans_lt hs.1,hs.2.trans_le (min_le_right _ _)⟩)
      (fun s hs => hU n s ⟨(le_max_left _ _).trans_lt hs.1,hs.2.trans_le (min_le_left _ _)⟩)
      ((hU0 _).trans (hU0 _).symm)
  refine ⟨u,hU0 _,fun t => ?_⟩
  obtain ⟨n,hn⟩ := hcover t
  rw [heq n t hn]
  apply (hU n t hn).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hn] with s hs
  exact heq n s hs

noncomputable def ax59Field (V : ℝ → ℂ) (E : ℂ) (t : ℝ) (z : ℂ × ℂ) : ℂ × ℂ :=
  (z.2,(V t-E)*z.1)

/-- Uniform Lipschitz bound for the actual Schrödinger system. -/
theorem ax59_field_lipschitz (V : ℝ → ℂ) (E : ℂ) (M : ℝ≥0)
    (hM : ∀ t, ‖V t-E‖≤(M:ℝ)) (t : ℝ) :
    LipschitzWith (1+M) (ax59Field V E t) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,dist_eq_norm]
  change max ‖x.2-y.2‖ ‖(V t-E)*x.1-(V t-E)*y.1‖ ≤
    ((1+M:ℝ≥0):ℝ)*max ‖x.1-y.1‖ ‖x.2-y.2‖
  rw [← mul_sub,norm_mul]
  push_cast
  apply max_le
  · calc
      _ ≤ max ‖x.1-y.1‖ ‖x.2-y.2‖ := le_max_right _ _
      _ ≤ _ := by nlinarith [M.coe_nonneg, norm_nonneg (x.1-y.1), le_max_left ‖x.1-y.1‖ ‖x.2-y.2‖]
  · calc
      _ ≤ (M:ℝ)*max ‖x.1-y.1‖ ‖x.2-y.2‖ :=
        mul_le_mul (hM t) (le_max_left _ _) (norm_nonneg _) M.coe_nonneg
      _ ≤ _ := by nlinarith [norm_nonneg (x.1-y.1), le_max_left ‖x.1-y.1‖ ‖x.2-y.2‖]

/-- Bootstrap the two first-order equations to smoothness at all orders. -/
theorem ax59_smooth_system (V u w : ℝ → ℂ) (E : ℂ) (hV : atSmooth V)
    (hu : ∀ t, HasDerivAt u (w t) t)
    (hw : ∀ t, HasDerivAt w ((V t-E)*u t) t) : atSmooth u ∧ atSmooth w := by
  have hd1 : deriv u=w := funext (fun t => (hu t).deriv)
  have hd2 : deriv w=fun t => (V t-E)*u t := funext (fun t => (hw t).deriv)
  have hn (n : ℕ) : ContDiff ℝ n u ∧ ContDiff ℝ n w := by
    induction n with
    | zero => exact ⟨contDiff_zero.mpr (continuous_iff_continuousAt.mpr (fun t => (hu t).continuousAt)),
        contDiff_zero.mpr (continuous_iff_continuousAt.mpr (fun t => (hw t).continuousAt))⟩
    | succ n ih =>
        have hVn : ContDiff ℝ n V := contDiff_infty.mp hV n
        push_cast
        constructor
        · apply contDiff_succ_iff_deriv.mpr
          refine ⟨fun t => (hu t).differentiableAt,by simp,?_⟩
          rw [hd1]; exact ih.2
        · apply contDiff_succ_iff_deriv.mpr
          refine ⟨fun t => (hw t).differentiableAt,by simp,?_⟩
          rw [hd2]; exact (hVn.sub contDiff_const).mul ih.1
  exact ⟨contDiff_infty.mpr (fun n => (hn n).1),contDiff_infty.mpr (fun n => (hn n).2)⟩

set_option backward.isDefEq.respectTransparency false in
/-- Arbitrary initial data have a genuine smooth whole-line solution. -/
theorem ax59_schrodinger_ivp (V : ℝ → ℂ) (E a b : ℂ) (hV : atSmooth V)
    (M : ℝ≥0) (hM : ∀ t, ‖V t-E‖≤(M:ℝ)) :
    ∃ u : ℝ → ℂ, atSmooth u ∧ u 0=a ∧ deriv u 0=b ∧
      ∀ t, atL V u t=E*u t := by
  obtain ⟨z,hz,hdz⟩ := ax59_global_linear_ode (ax59Field V E) (1+M)
    (ax59_field_lipschitz V E M hM) (fun t => by simp [ax59Field])
    (fun x => by unfold ax59Field; exact continuous_const.prodMk ((hV.continuous.sub continuous_const).mul continuous_const)) (a,b)
  let u : ℝ → ℂ := fun t => (z t).1
  let w : ℝ → ℂ := fun t => (z t).2
  have hu (t : ℝ) : HasDerivAt u (w t) t := by
    exact (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t (hdz t)
  have hw (t : ℝ) : HasDerivAt w ((V t-E)*u t) t := by
    exact (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t (hdz t)
  obtain ⟨huS,_⟩ := ax59_smooth_system V u w E hV hu hw
  have hdu : deriv u=w := funext (fun t => (hu t).deriv)
  refine ⟨u,huS,congrArg Prod.fst hz,?_,fun t => ?_⟩
  · rw [hdu]; exact congrArg Prod.snd hz
  · change -deriv (deriv u) t+V t*u t=E*u t
    rw [hdu,(hw t).deriv]; ring

/-- A normalized fundamental system exists for every smooth periodic
potential. No hypothesis asserting fundamental-system existence remains. -/
theorem ax59_fundamental_exists (V : ℝ → ℂ) (E : ℂ) (T : ℝ) (hT : T≠0)
    (hV : atSmooth V) (hp : Function.Periodic V T) :
    ∃ f g : ℝ → ℂ, atSmooth f ∧ atSmooth g ∧
      f 0=1 ∧ deriv f 0=0 ∧ g 0=0 ∧ deriv g 0=1 ∧
      (∀ t, atL V f t=E*f t) ∧ (∀ t, atL V g t=E*g t) := by
  have hper : Function.Periodic (fun t => ‖V t-E‖) T := by intro t; change ‖V (t+T)-E‖ = ‖V t-E‖; rw [hp t]
  obtain ⟨M,hM,hb⟩ := ax54_periodic_real_bound _ T hT (hV.continuous.sub continuous_const).norm hper
  let M' : ℝ≥0 := ⟨M,hM⟩
  obtain ⟨f,hf,hf0,hf1,hfe⟩ := ax59_schrodinger_ivp V E 1 0 hV M' hb
  obtain ⟨g,hg,hg0,hg1,hge⟩ := ax59_schrodinger_ivp V E 0 1 hV M' hb
  exact ⟨f,g,hf,hg,hf0,hf1,hg0,hg1,hfe,hge⟩

end AX59GlobalFundamental

section AX59Schur
open MeasureTheory
open scoped ENNReal LinearPMap InnerProductSpace

/-- Weighted Cauchy-Schwarz, in the extended nonnegative reals. -/
theorem ax59_weighted_cauchy (k f : ℝ → ℝ≥0∞) (hk : Measurable k) (hf : Measurable f) :
    (∫⁻ y, k y*f y)^2 ≤ (∫⁻ y, k y)*(∫⁻ y, k y*(f y)^2) := by
  have hh := ENNReal.lintegral_mul_norm_pow_le (μ := volume) hk.aemeasurable
    (hk.mul (hf.pow_const 2)).aemeasurable
    (p := (1/2:ℝ)) (q := (1/2:ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have hs (a b : ℝ≥0∞) : a^(1/2:ℝ)*(a*b^2)^(1/2:ℝ)=a*b := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (1/2:ℝ))]
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
    rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg (1/2:ℝ) (1/2:ℝ) (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num : 0 ≤ (1/2:ℝ))]
    norm_num
  have he : (fun y => k y^(1/2:ℝ)*(k y*(f y)^2)^(1/2:ℝ)) = fun y => k y*f y := funext (fun y => hs (k y) (f y))
  change (∫⁻ y, k y^(1/2:ℝ)*(k y*(f y)^2)^(1/2:ℝ)) ≤ (∫⁻ y, k y)^(1/2:ℝ)*(∫⁻ y, k y*(f y)^2)^(1/2:ℝ) at hh
  rw [he] at hh
  have h := ENNReal.rpow_le_rpow hh (by norm_num : 0 ≤ (2:ℝ))
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (2:ℝ)), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at h
  norm_num [ENNReal.rpow_two] at h ⊢
  exact h

/-- Integrated Schur estimate. Row and column bounds are the ordinary
Schur hypotheses, not a hypothesis asserting the desired L² estimate. -/
theorem ax59_schur_integrated (k : ℝ → ℝ → ℝ≥0∞) (f : ℝ → ℝ≥0∞)
    (hk : Measurable (Function.uncurry k)) (hf : Measurable f) (A B : ℝ≥0∞)
    (hr : ∀ x, (∫⁻ y, k x y) ≤ A) (hc : ∀ y, (∫⁻ x, k x y) ≤ B) :
    (∫⁻ x, (∫⁻ y, k x y*f y)^2) ≤ A*B*(∫⁻ y, (f y)^2) := by
  have hrow (x : ℝ) : Measurable (k x) := hk.comp (measurable_const.prodMk measurable_id)
  have hj : Measurable (fun z : ℝ × ℝ => k z.1 z.2*(f z.2)^2) :=
    hk.mul ((hf.comp measurable_snd).pow_const 2)
  have hinner : Measurable (fun x : ℝ => ∫⁻ y, k x y*(f y)^2) :=
    hj.lintegral_prod_right
  calc
    _ ≤ ∫⁻ x, A*(∫⁻ y, k x y*(f y)^2) := lintegral_mono (fun x =>
      (ax59_weighted_cauchy (k x) f (hrow x) hf).trans (mul_le_mul_left (hr x) _))
    _ = A*(∫⁻ x, ∫⁻ y, k x y*(f y)^2) := lintegral_const_mul A hinner
    _ = A*(∫⁻ y, ∫⁻ x, k x y*(f y)^2) := by
      rw [lintegral_lintegral_swap (f := fun x y : ℝ => k x y*(f y)^2) hj.aemeasurable]
    _ ≤ A*(∫⁻ y, B*(f y)^2) := by
      apply mul_le_mul_right
      apply lintegral_mono
      intro y
      have hm : Measurable (fun x => k x y) := hk.comp (measurable_id.prodMk measurable_const)
      change (∫⁻ x, k x y * (f y)^2) ≤ B * (f y)^2
      rw [lintegral_mul_const _ hm]
      exact mul_le_mul_left (hc y) _
    _ = _ := by rw [lintegral_const_mul B (hf.pow_const 2),mul_assoc]

/-- A genuine right inverse on the full domain of a symmetric operator at a
real energy is automatically a left inverse. This does not assert existence
of that right inverse. -/
theorem ax59_right_inverse_implies_left (v : Lp ℂ ⊤ (volume : Measure ℝ)) (E : ℝ)
    (hs : (ax40Schrodinger v).IsFormalAdjoint (ax40Schrodinger v))
    (R : ax40L2 →L[ℂ] ax40L2) (hD : ∀ y, R y ∈ (ax40Schrodinger v).domain)
    (hr : ∀ y, ax40Schrodinger v ⟨R y,hD y⟩ - (E:ℂ) • R y = y) :
    ax54Resolvent v (E:ℂ) := by
  refine ⟨R,hD,hr,fun x => ?_⟩
  let y := ax40Schrodinger v x - (E:ℂ) • x.val
  let z : (ax40Schrodinger v).domain := ⟨R y,hD y⟩ - x
  have hz : ax40Schrodinger v z - (E:ℂ) • z.val = 0 := by
    change ax40Schrodinger v (⟨R y,hD y⟩-x) - (E:ℂ) • (R y-x.val)=0
    have hm := (ax40Schrodinger v).toFun.map_sub (⟨R y,hD y⟩ : (ax40Schrodinger v).domain) x
    change ax40Schrodinger v (⟨R y,hD y⟩-x) = ax40Schrodinger v ⟨R y,hD y⟩ - ax40Schrodinger v x at hm
    rw [hm,smul_sub]
    calc
      _ = (ax40Schrodinger v ⟨R y,hD y⟩-(E:ℂ) • R y) - (ax40Schrodinger v x-(E:ℂ) • x.val) := by abel
      _ = y - y := congrArg (fun q : ax40L2 => q-y) (hr y)
      _ = 0 := sub_self _
  let w : (ax40Schrodinger v).domain := ⟨R z.val,hD z.val⟩
  have hw : ax40Schrodinger v w - (E:ℂ) • w.val = z.val := hr z.val
  have hsym := hs z w
  have hzero : inner ℂ z.val z.val = 0 := by
    calc
      _ = inner ℂ z.val (ax40Schrodinger v w - (E:ℂ) • w.val) := congrArg (inner ℂ z.val) hw.symm
      _ = inner ℂ (ax40Schrodinger v z) w.val - inner ℂ z.val ((E:ℂ) • w.val) := by rw [inner_sub_right, ← hsym]
      _ = 0 := by
        rw [sub_eq_zero.mp hz, inner_smul_left, inner_smul_right]
        simp
  have hval : z.val=0 := inner_self_eq_zero.mp hzero
  exact sub_eq_zero.mp hval

end AX59Schur

section AX64GreenCompletion
open MeasureTheory
open scoped LinearPMap InnerProductSpace ENNReal

/-- Eliminate the fundamental-solution existence hypothesis in the band inclusion. -/
theorem ax64_band_from_periodic_potential (v : Lp ℂ ⊤ (volume : Measure ℝ))
    (V : ℝ → ℂ) (hv : (fun t => v t) =ᵐ[volume] V) (T : ℝ) (hT : T ≠ 0)
    (E : ℝ) (hV : atSmooth V) (hp : Function.Periodic V T) :
    ∃ f g : ℝ → ℂ, atSmooth f ∧ atSmooth g ∧ f 0=1 ∧ deriv f 0=0 ∧
      g 0=0 ∧ deriv g 0=1 ∧ (∀ t, atL V f t=(E:ℂ)*f t) ∧
      (∀ t, atL V g t=(E:ℂ)*g t) ∧
      (∀ D : ℝ, f T+deriv g T=(D:ℂ) → |D| ≤ 2 → (E:ℂ) ∈ ax54Spectrum v) := by
  obtain ⟨f,g,hf,hg,hf0,hf1,hg0,hg1,hfe,hge⟩ := ax59_fundamental_exists V (E:ℂ) T hT hV hp
  exact ⟨f,g,hf,hg,hf0,hf1,hg0,hg1,hfe,hge,fun D hD hb =>
    ax54_band_subset_spectrum v V f g hv T hT E D hp hf hg hfe hge hf0 hf1 hg0 hg1 hD hb⟩

/-- Construct the actual exponentially bounded Green kernel and its classical
right-inverse equation from the monodromy gap, without assuming decay. -/
theorem ax64_gap_green_construction (V f g : ℝ → ℂ) (T E D : ℝ) (hT : 0 < T)
    (hp : Function.Periodic V T) (hf : atSmooth f) (hg : atSmooth g)
    (hfe : ∀ t, atL V f t=(E:ℂ)*f t) (hge : ∀ t, atL V g t=(E:ℂ)*g t)
    (hf0 : f 0=1) (hf1 : deriv f 0=0) (hg0 : g 0=0) (hg1 : deriv g 0=1)
    (hD : f T+deriv g T=(D:ℂ)) (hgap : 2 < |D|) :
    ∃ p q : ℝ → ℂ, ∃ W : ℂ, ∃ α C : ℝ, 0 < α ∧ 0 ≤ C ∧ W ≠ 0 ∧
      atSmooth p ∧ atSmooth q ∧
      (∀ x y, ‖ax54Green p q W x y‖ ≤ C*Real.exp (-α*|x-y|)) ∧
      (∀ (F : ℝ → ℂ), Continuous F → ∀ a b t,
        atL V (ax54GreenTrial p q F W a b) t-(E:ℂ)*ax54GreenTrial p q F W a b t=F t) := by
  obtain ⟨l,p,q,hl0,hl1,hpS,hqS,hpE,hqE,hpT,hqT,hW⟩ :=
    ax54_gap_bloch_pair V f g T E D hp hf hg hfe hge hf0 hf1 hg0 hg1 hD hgap
  obtain ⟨α,hα,heq,hep⟩ := ax54_gap_decay_rate T hT l hl0 hl1
  obtain ⟨A,hA,hAb⟩ := ax54_bloch_exp_bound p T (-α) l⁻¹ hT.ne' hpS.continuous hpT hep
  obtain ⟨B,hB,hBb⟩ := ax54_bloch_exp_bound q T α l hT.ne' hqS.continuous hqT heq
  let W := ax30Wronskian p q 0
  have hWc (t : ℝ) : ax30Wronskian p q t=W :=
    ax30_wronskian_constant V p q (E:ℂ) hpS hqS hpE hqE t 0
  refine ⟨p,q,W,α,A*B/‖W‖,hα,div_nonneg (mul_nonneg hA hB) (norm_nonneg _),hW,hpS,hqS,?_,?_⟩
  · exact ax54_green_exp_bound p q W α A B hA hB (fun t => by simpa only [neg_neg] using hAb t) hBb
  · intro F hF a b t
    exact ax54_green_trial_equation V p q F (E:ℂ) W a b hpS hqS hF hpE hqE hWc hW t

/-- Schur estimate applied to a complex integral kernel, rather than merely
an abstract nonnegative kernel. Row/column integrals and integrability are
explicit hypotheses; their verification for the gap Green kernel is separate. -/
theorem ax64_complex_kernel_schur (K : ℝ → ℝ → ℂ) (F : ℝ → ℂ)
    (hK : Measurable (Function.uncurry K)) (hF : Measurable F) (A B : ℝ≥0∞)
    (hr : ∀ x, (∫⁻ y, ‖K x y‖ₑ) ≤ A) (hc : ∀ y, (∫⁻ x, ‖K x y‖ₑ) ≤ B)
    :
    (∫⁻ x, ‖∫ y, K x y*F y‖ₑ^2) ≤ A*B*(∫⁻ y, ‖F y‖ₑ^2) := by
  have hk : Measurable (Function.uncurry (fun x y => ‖K x y‖ₑ)) := hK.enorm
  have hf : Measurable (fun y => ‖F y‖ₑ) := hF.enorm
  apply le_trans _ (ax59_schur_integrated (fun x y => ‖K x y‖ₑ) (fun y => ‖F y‖ₑ) hk hf A B hr hc)
  apply lintegral_mono
  intro x
  apply pow_le_pow_left'
  calc
    ‖∫ y, K x y*F y‖ₑ ≤ ∫⁻ y, ‖K x y*F y‖ₑ := enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ y, ‖K x y‖ₑ*‖F y‖ₑ := by simp only [enorm_mul]

/-- Close the right inverse constructed on a dense source submodule.
The concrete Green construction must supply the bounded linear core map and
its domain identity; no full-space inverse is assumed. -/
theorem ax64_extend_core_right_inverse (v : Lp ℂ ⊤ (volume : Measure ℝ)) (E : ℝ)
    (hv : ∀ᵐ x ∂(volume : Measure ℝ), (starRingEnd ℂ) (v x)=v x)
    (hs : (ax40Schrodinger v).IsFormalAdjoint (ax40Schrodinger v))
    (D : Submodule ℂ ax40L2) (hd : Dense (D : Set ax40L2))
    (R0 : D →L[ℂ] ax40L2)
    (hD : ∀ y, R0 y ∈ (ax40Schrodinger v).domain)
    (hr : ∀ y : D, ax40Schrodinger v ⟨R0 y,hD y⟩-(E:ℂ) • R0 y=y.val) :
    ax54Resolvent v (E:ℂ) := by
  let e : D →L[ℂ] ax40L2 := D.subtypeL
  have hde : DenseRange e := by
    intro x
    have hsub : (D : Set ax40L2) ⊆ Set.range e := by
      intro y hy
      exact ⟨(⟨y,hy⟩ : D), rfl⟩
    exact (hd.mono hsub) x
  have hie : IsUniformInducing e := by
    apply Isometry.isUniformInducing
    intro x y
    rfl
  let R : ax40L2 →L[ℂ] ax40L2 := R0.extend e
  have hR (y : D) : R y.val=R0 y := R0.extend_eq hde hie y
  let A := ax40Schrodinger v
  have hclosed : IsClosed (A.graph : Set (ax40L2 × ax40L2)) := ax40_schrodinger_closed v hv
  let J : ax40L2 → ax40L2 × ax40L2 := fun y => (R y,y+(E:ℂ) • R y)
  have hsm : Continuous (fun y : ax40L2 => (E:ℂ) • R y) :=
    R.continuous.const_smul (E:ℂ)
  have hJ : Continuous J := R.continuous.prodMk (continuous_id.add hsm)
  have hmem (y : ax40L2) : J y ∈ A.graph := by
    apply closure_minimal (s := (D : Set ax40L2)) (t := J ⁻¹' (A.graph : Set (ax40L2 × ax40L2))) _ (hclosed.preimage hJ) (hd y)
    intro z hz
    let w : D := ⟨z,hz⟩
    have h := hr w
    change (R z,z+(E:ℂ) • R z) ∈ A.graph
    rw [show R z=R0 w from hR w]
    apply (A.image_iff (hD w)).mp
    exact (eq_sub_iff_add_eq.mp h.symm)
  have hdom (y : ax40L2) : R y ∈ A.domain := LinearPMap.mem_domain_of_mem_graph (hmem y)
  have hright (y : ax40L2) : A ⟨R y,hdom y⟩-(E:ℂ) • R y=y := by
    have he : y+(E:ℂ) • R y=A ⟨R y,hdom y⟩ := (A.image_iff (hdom y)).mpr (hmem y)
    rw [← he,add_sub_cancel_right]
  exact ax59_right_inverse_implies_left v E hs R hdom hright

/-- Inhomogeneous smooth bootstrap, adapted from SAP's Green regularity proof. -/
theorem ax64_forced_smooth_system (V F u w : ℝ → ℂ) (E : ℂ)
    (hV : atSmooth V) (hF : atSmooth F)
    (hu : ∀ t, HasDerivAt u (w t) t)
    (hw : ∀ t, HasDerivAt w ((V t-E)*u t-F t) t) : atSmooth u ∧ atSmooth w := by
  have hd1 : deriv u=w := funext (fun t => (hu t).deriv)
  have hd2 : deriv w=fun t => (V t-E)*u t-F t := funext (fun t => (hw t).deriv)
  have hn (n : ℕ) : ContDiff ℝ n u ∧ ContDiff ℝ n w := by
    induction n with
    | zero => exact ⟨contDiff_zero.mpr (continuous_iff_continuousAt.mpr (fun t => (hu t).continuousAt)),
        contDiff_zero.mpr (continuous_iff_continuousAt.mpr (fun t => (hw t).continuousAt))⟩
    | succ n ih =>
        have hVn : ContDiff ℝ n V := contDiff_infty.mp hV n
        have hFn : ContDiff ℝ n F := contDiff_infty.mp hF n
        push_cast
        constructor
        · apply contDiff_succ_iff_deriv.mpr
          refine ⟨fun t => (hu t).differentiableAt,by simp,?_⟩
          rw [hd1]; exact ih.2
        · apply contDiff_succ_iff_deriv.mpr
          refine ⟨fun t => (hw t).differentiableAt,by simp,?_⟩
          rw [hd2]; exact ((hVn.sub contDiff_const).mul ih.1).sub hFn
  exact ⟨contDiff_infty.mpr (fun n => (hn n).1),contDiff_infty.mpr (fun n => (hn n).2)⟩

/-- Exact Hilbert-space right-inverse identity for a Schwartz Green solution. -/
theorem ax64_schwartz_forced_identity (v : Lp ℂ ⊤ (volume : Measure ℝ))
    (V : ℝ → ℂ) (hv : (fun t => v t) =ᵐ[volume] V) (E : ℂ)
    (u F : SchwartzMap ℝ ℂ) (he : ∀ t, atL V u t-E*u t=F t) :
    ax40Schrodinger v ⟨u.toLp 2 (volume : Measure ℝ),ax40_schwartz_domain u⟩ -
      E • u.toLp 2 (volume : Measure ℝ) = F.toLp 2 (volume : Measure ℝ) := by
  apply Lp.ext
  filter_upwards [ax54_schwartz_residual v V hv E u,ax41_schwartz_coe F] with t ht hF
  exact ht.trans ((he t).trans hF.symm)

end AX64GreenCompletion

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

#print axioms EBP.at_smooth_deriv
#print axioms EBP.at_smooth_actual
#print axioms EBP.at_compact_actual
#print axioms EBP.at_smooth_L
#print axioms EBP.at_smooth_A
#print axioms EBP.at_compact_L
#print axioms EBP.at_compact_A
#print axioms EBP.at_smooth_all_jets
#print axioms EBP.at_smooth_commutator
#print axioms EBP.at_actual_GD_jet
#print axioms EBP.at_actual_GD_eigen_sum
#print axioms EBP.au_connection_from_u
#print axioms EBP.au_actual_metric_derivative
#print axioms EBP.au_coordinate_ricci_bridge
#print axioms EBP.au_coordinate_Einstein_bridge
#print axioms EBP.av_H3_components
#print axioms EBP.av_H3_matches_vacuum
#print axioms EBP.av_actual_scale
#print axioms EBP.av_conformal_mode_identity
#print axioms EBP.av_actual_mode_rescaling
#print axioms EBP.aw_subtracted_dispersion
#print axioms EBP.aw_scalar_spectral_normalization
#print axioms EBP.aw_short_history
#print axioms EBP.aw_short_physical_response
#print axioms EBP.ax_coordinate_obstruction

#print axioms EBP.at_local_jet_transfer
#print axioms EBP.at_local_monomial_transfer
#print axioms EBP.at_local_stationary_transfer
#print axioms EBP.at_no_stationary_extension
#print axioms EBP.av_radiation_actual_conservation
#print axioms EBP.av_radiation_scale
#print axioms EBP.av_radiation_positive
#print axioms EBP.av_radiation_trace
#print axioms EBP.av_split_density_pressure
#print axioms EBP.av_split_tensor
#print axioms EBP.au_counterterm_balance
#print axioms EBP.aw_scalar_absorptive_normalization
#print axioms EBP.aw_conformal_short_response
#print axioms EBP.ax_split_source_obstruction

#print axioms EBP.at_diag_domain_iff
#print axioms EBP.at_diag_apply
#print axioms EBP.at_diag_single_product
#print axioms EBP.at_diag_single_mem
#print axioms EBP.at_diag_single_action
#print axioms EBP.at_diag_dense
#print axioms EBP.at_diag_symmetric
#print axioms EBP.at_diag_adjoint_coordinate
#print axioms EBP.at_diag_selfadjoint
#print axioms EBP.at_diag_closed
#print axioms EBP.at_diag_resolvent_surjective
#print axioms EBP.at_diag_resolvent_injective
#print axioms EBP.at_diag_nonreal_resolvent
#print axioms EBP.at_add_bounded_apply
#print axioms EBP.at_add_bounded_symmetric
#print axioms EBP.at_add_bounded_adjoint_subset
#print axioms EBP.at_add_bounded_selfadjoint
#print axioms EBP.at_fourier_hamiltonian_selfadjoint
#print axioms EBP.at_fourier_hamiltonian_closed
#print axioms EBP.au_power_redshift_derivative
#print axioms EBP.au_general_fluid_conservation
#print axioms EBP.av_energy_square
#print axioms EBP.av_energy_nonnegative
#print axioms EBP.av_energy_positive
#print axioms EBP.av_massless_energy
#print axioms EBP.av_shell_weight_nonnegative
#print axioms EBP.av_shell_weight_positive
#print axioms EBP.av_shell_point_mass
#print axioms EBP.av_shell_point_future
#print axioms EBP.av_energy_continuous
#print axioms EBP.av_shell_point_continuous
#print axioms EBP.av_mass_symbol_continuous
#print axioms EBP.av_shell_ae_mass
#print axioms EBP.av_shell_ae_future
#print axioms EBP.av_physical_shell_mass
#print axioms EBP.av_physical_shell_future
#print axioms EBP.av_measure_multiplier_zero
#print axioms EBP.av_spectral_distribution_eval
#print axioms EBP.av_two_point_distribution_eval
#print axioms EBP.av_spectral_quadratic_nonnegative
#print axioms EBP.av_distribution_multiplier_inverse
#print axioms EBP.av_distribution_multiplier_injective
#print axioms EBP.av_finite_shell
#print axioms EBP.av_finite_spectral_eval
#print axioms EBP.aw_general_negative_history
#print axioms EBP.aw_general_positive_history
#print axioms EBP.aw_general_nonlocality
#print axioms EBP.aw_dispersion_log_limit
#print axioms EBP.aw_dispersion_integral_limit
#print axioms EBP.aw_polynomial_contact_imaginary
#print axioms EBP.ax_weak_background_with_short_response

#print axioms EBP.at_l2_multiply_ae
#print axioms EBP.at_l2_multiply_symmetric
#print axioms EBP.at_conjugate_bounded_apply
#print axioms EBP.at_conjugate_bounded_symmetric
#print axioms EBP.at_circle_potential_symmetric
#print axioms EBP.at_circle_schrodinger_selfadjoint
#print axioms EBP.at_circle_schrodinger_closed
#print axioms EBP.at_circle_schrodinger_domain
#print axioms EBP.at_circle_potential_configuration
#print axioms EBP.av_decay_eq_rpow
#print axioms EBP.av_decay_positive
#print axioms EBP.av_decay_le_one
#print axioms EBP.av_decay_continuous
#print axioms EBP.av_decay_norm_comparison
#print axioms EBP.av_energy_ge_norm
#print axioms EBP.av_energy_ge_abs_mass
#print axioms EBP.av_shell_norm_ge_spatial
#print axioms EBP.av_shell_weight_measurable
#print axioms EBP.av_massless_weight_eq
#print axioms EBP.av_massive_weight_bound
#print axioms EBP.av_massless_weight_ball
#print axioms EBP.av_volume_decay_integrable
#print axioms EBP.av_weighted_shell_measurable
#print axioms EBP.av_weighted_shell_nonnegative
#print axioms EBP.av_massless_weighted_integrable
#print axioms EBP.av_massive_weighted_integrable
#print axioms EBP.av_physical_shell_temperate
#print axioms EBP.av_physical_spectrum_eval
#print axioms EBP.av_physical_vacuum_eval
#print axioms EBP.av_mass_symbol_temperate
#print axioms EBP.av_physical_spectrum_mass_equation
#print axioms EBP.av_physical_vacuum_KG_fourier
#print axioms EBP.av_physical_vacuum_quadratic_nonnegative
#print axioms EBP.av_conformal_vacuum_quadratic_nonnegative
#print axioms EBP.av_physical_vacuum_directional
#print axioms EBP.aw_abel_primitive_derivative
#print axioms EBP.aw_abel_finite_integral
#print axioms EBP.aw_abel_cutoff_limit
#print axioms EBP.aw_abel_primitive_bound
#print axioms EBP.aw_abel_boundary_zero
#print axioms EBP.aw_abel_boundary_limit

#print axioms EBP.av_pair_first
#print axioms EBP.av_pair_second
#print axioms EBP.av_pair_embed_continuous
#print axioms EBP.av_pair_embed_injective
#print axioms EBP.av_pair_norm_ge
#print axioms EBP.av_pair_shell_temperate
#print axioms EBP.av_pair_spectrum_eval
#print axioms EBP.av_pair_vacuum_eval
#print axioms EBP.av_pair_spectrum_pushforward_eval
#print axioms EBP.av_pair_vacuum_pushforward_eval
#print axioms EBP.av_mass_symbol_even
#print axioms EBP.av_pair_first_mass
#print axioms EBP.av_pair_second_mass
#print axioms EBP.av_pair_total_momentum
#print axioms EBP.av_pair_first_multiplier
#print axioms EBP.av_pair_second_multiplier
#print axioms EBP.av_pair_first_field_equation
#print axioms EBP.av_pair_second_field_equation
#print axioms EBP.av_pair_translation_multiplier
#print axioms EBP.av_pair_weight_temperate
#print axioms EBP.av_pair_weight_inverse
#print axioms EBP.av_pair_conformal_eval
#print axioms EBP.av_pair_conformal_reversible
#print axioms EBP.av_pair_conformal_injective
#print axioms EBP.av_pair_conformal_vacuum_eval
#print axioms EBP.aw_abel_primitive_tends_zero
#print axioms EBP.aw_abel_full_cutoff_limit
#print axioms EBP.aw_abel_bare_limit
#print axioms EBP.aw_spin2_polar_primitive
#print axioms EBP.aw_spin2_polar_integral
#print axioms EBP.aw_spin2_azimuth_primitive
#print axioms EBP.aw_spin2_azimuth_integral
#print axioms EBP.aw_spin2_angular_average
#print axioms EBP.aw_spin2_angular_spectral_match

#print axioms EBP.ax_regular_velocity_derivative
#print axioms EBP.ax_regular_branch_all_orders
#print axioms EBP.ax_uniform_weak_interval
#print axioms EBP.ax_smooth_uniform_selfconsistent
#print axioms EBP.av_direction_symbol_temperate
#print axioms EBP.av_fourier_derivative_factor_sq
#print axioms EBP.av_fourier_derivative_factor_ne
#print axioms EBP.av_fourier_directional_twice
#print axioms EBP.av_pair_translation_directional
#print axioms EBP.av_future_mass_cone
#print axioms EBP.av_physical_shell_cone
#print axioms EBP.av_past_cone_separation
#print axioms EBP.av_pair_joint_coordinate_constraints
#print axioms EBP.aw_restrict_temperate
#print axioms EBP.aw_positive_frequency_temperate
#print axioms EBP.aw_negative_frequency_temperate
#print axioms EBP.aw_stress_multiplier_temperate
#print axioms EBP.aw_positive_distribution_eval
#print axioms EBP.aw_negative_distribution_eval
#print axioms EBP.aw_odd_spectrum_eval
#print axioms EBP.aw_stress_spectrum_eval
#print axioms EBP.aw_stress_time_distribution_eval
#print axioms EBP.aw_stress_multiplier_nonnegative
#print axioms EBP.aw_stress_multiplier_even
#print axioms EBP.aw_stress_multiplier_threshold
#print axioms EBP.aw_stress_multiplier_strict
#print axioms EBP.aw_stress_spectrum_spacelike_zero
#print axioms EBP.aw_stress_angular_match

#print axioms EBP.av_shell_integrable_decay
#print axioms EBP.av_past_cone_shell_norm
#print axioms EBP.av_decay_split_bound
#print axioms EBP.av_past_profile_bound
#print axioms EBP.av_past_profile_ae
#print axioms EBP.av_pair_conformal_local_agreement
#print axioms EBP.av_actual_scale_second
#print axioms EBP.av_actual_tensor_potential
#print axioms EBP.at_actual_potential_smooth
#print axioms EBP.aw_massless_radial_primitive
#print axioms EBP.aw_massless_radial_interval

#print axioms EBP.av_full_past_separation
#print axioms EBP.av_scaled_decay
#print axioms EBP.av_full_past_profile
#print axioms EBP.av_past_convolution_integrable
#print axioms EBP.av_past_convolution_bound
#print axioms EBP.au_actual_X_derivative
#print axioms EBP.au_actual_vacuum_conservation
#print axioms EBP.av_dynamic_conformal_mode
#print axioms EBP.av_dynamic_conformal_mode_iff
#print axioms EBP.aw_two_particle_future
#print axioms EBP.aw_two_particle_timelike_or_null
#print axioms EBP.aw_two_massless_rest_invariant
#print axioms EBP.aw_two_massless_rest_radius
#print axioms EBP.aw_two_massless_radial_weight
#print axioms EBP.aw_two_massless_radial_window
#print axioms EBP.aw_stress_absorption_above_threshold
#print axioms EBP.aw_stress_absorption_below_threshold
#print axioms EBP.aw_stress_negative_threshold
#print axioms EBP.ax_actual_scale_stationary_exclusion

#print axioms EBP.av_schwartz_decay_uniform
#print axioms EBP.av_translation_decay_bound
#print axioms EBP.av_shell_translation_integrable
#print axioms EBP.av_separated_profile_bound
#print axioms EBP.av_separated_convolution_rapid
#print axioms EBP.av_spatial_gap_separation
#print axioms EBP.av_outside_future_full_separation
#print axioms EBP.av_outside_future_rapid
#print axioms EBP.av_local_phase_temperate
#print axioms EBP.av_localized_test_eval
#print axioms EBP.av_localized_fourier_shift
#print axioms EBP.av_localized_vacuum_eval
#print axioms EBP.av_localized_vacuum_rapid
#print axioms EBP.av_pair_localized_eval
#print axioms EBP.av_pair_sum_separation
#print axioms EBP.av_pair_sum_full_separation
#print axioms EBP.av_pair_localized_rapid
#print axioms EBP.aw_log_negative_local_integrable
#print axioms EBP.aw_log_decay_bound
#print axioms EBP.aw_log_plus_temperate
#print axioms EBP.aw_log_minus_temperate
#print axioms EBP.aw_log_plus_eval
#print axioms EBP.aw_log_minus_eval
#print axioms EBP.aw_log_primitive_eval
#print axioms EBP.aw_log_primitive_causal
#print axioms EBP.aw_D_eval
#print axioms EBP.aw_derivative_positive_zero
#print axioms EBP.aw_causal_derivative
#print axioms EBP.aw_causal_add
#print axioms EBP.aw_causal_smul
#print axioms EBP.aw_causal_multiplier
#print axioms EBP.aw_cos_multiplier_temperate
#print axioms EBP.aw_retarded_bare_causal
#print axioms EBP.aw_retarded_tensor_causal
#print axioms EBP.aw_retarded_bare_eval
#print axioms EBP.aw_contact_jet_local
#print axioms EBP.aw_contact_jet_causal
#print axioms EBP.aw_log_plus_product_integrable
#print axioms EBP.aw_log_minus_product_integrable
#print axioms EBP.aw_log_primitive_full_eval
#print axioms EBP.aw_test_zero_off_interval
#print axioms EBP.aw_log_primitive_represents
#print axioms EBP.aw_represents_derivative
#print axioms EBP.aw_represents_multiplier
#print axioms EBP.aw_represents_smul
#print axioms EBP.aw_represents_add
#print axioms EBP.aw_retarded_bare_represents
#print axioms EBP.aw_retarded_tensor_represents
#print axioms EBP.aw_contact_jet_separated
#print axioms EBP.aw_retarded_contact_independent
#print axioms EBP.at_factor_Q_derivative
#print axioms EBP.at_factor_geometric_operator
#print axioms EBP.at_factor_actual_scale
#print axioms EBP.at_factor_scale_zero
#print axioms EBP.at_factor_smooth_Q
#print axioms EBP.at_factor_compact_Q
#print axioms EBP.at_real_Q_eval
#print axioms EBP.at_real_adj_eval
#print axioms EBP.at_real_factor_quadratic
#print axioms EBP.at_real_factor_nonnegative
#print axioms EBP.au_actual_trace_reconstruction

#print axioms EBP.av25_cos_growth
#print axioms EBP.av25_sin_growth

#print axioms EBP.ax29_bump_eval
#print axioms EBP.ax29_bump_support
#print axioms EBP.ax29_bump_germ
#print axioms EBP.ax29_bump_nonnegative
#print axioms EBP.ax29_bump_positive
#print axioms EBP.ax29_retarded_nonzero_short
#print axioms EBP.ax29_retarded_contact_nonlocal
#print axioms EBP.ax29_retarded_not_germ_local
#print axioms EBP.ax29_massless_null
#print axioms EBP.ax29_massless_ae_null
#print axioms EBP.ax29_null_gap
#print axioms EBP.ax29_null_full_separation
#print axioms EBP.ax29_null_localized_rapid
#print axioms EBP.ax29_pair_first_null
#print axioms EBP.ax29_pair_null_full_separation
#print axioms EBP.ax29_pair_null_rapid
#print axioms EBP.ax29_conformal_localized_commute
#print axioms EBP.ax29_conformal_null_rapid
#print axioms EBP.ax29_conformal_antidiagonal_rapid
#print axioms EBP.ax29_normalized_response_nonlocal
#print axioms EBP.ax29_contact_sum_causal
#print axioms EBP.ax29_normalized_response_causal
#print axioms EBP.ax29_response_joint
#print axioms EBP.ax29_timelike_rapid
#print axioms EBP.ax29_conformal_joint_rapid
#print axioms EBP.ax29_background_factor_obstruction

#print axioms EBP.ax30_fiber_selfadjoint
#print axioms EBP.ax30_fiber_closed
#print axioms EBP.ax30_fiber_dense
#print axioms EBP.ax30_fiber_domain
#print axioms EBP.ax30_fiber_action
#print axioms EBP.ax30_fiber_single_domain
#print axioms EBP.ax30_periodic_fiber
#print axioms EBP.ax30_frequency_shift
#print axioms EBP.ax30_kinetic_shift
#print axioms EBP.ax30_kinetic_reflection
#print axioms EBP.ax30_kinetic_nonnegative
#print axioms EBP.ax30_free_nonreal_resolvent
#print axioms EBP.ax30_free_negative_resolvent
#print axioms EBP.ax30_twisted_domain_inclusion
#print axioms EBP.ax30_twisted_domain_eq
#print axioms EBP.ax30_wronskian_derivative
#print axioms EBP.ax30_green_identity
#print axioms EBP.ax30_wronskian_solutions
#print axioms EBP.ax30_wronskian_constant
#print axioms EBP.ax30_wronskian_antisymmetric
#print axioms EBP.ax30_monodromy_unimodular
#print axioms EBP.ax30_floquet_characteristic
#print axioms EBP.ax30_floquet_multiplier_nonzero
#print axioms EBP.ax30_floquet_reciprocal
#print axioms EBP.ax30_floquet_trace
#print axioms EBP.ax30_floquet_eigen_characteristic
#print axioms EBP.ax30_floquet_characteristic_eigen
#print axioms EBP.ax30_floquet_unit_trace_bound
#print axioms EBP.ax30_real_band_root
#print axioms EBP.ax30_twisted_boundary_form
#print axioms EBP.ax30_squared_eigenfunction_first_integral
#print axioms EBP.ax30_product_first_derivative
#print axioms EBP.ax30_product_second_derivative
#print axioms EBP.ax30_product_third_derivative
#print axioms EBP.ax30_actual_product_resolvent
#print axioms EBP.ax30_reverse_factor
#print axioms EBP.ax30_factor_smooth_adj
#print axioms EBP.ax30_factor_compact_adj
#print axioms EBP.ax30_darboux_intertwine
#print axioms EBP.ax30_plane_derivative
#print axioms EBP.ax30_plane_second
#print axioms EBP.ax30_plane_free_action
#print axioms EBP.ax30_plane_nonzero
#print axioms EBP.ax30_plane_translation
#print axioms EBP.ax30_plane_period_phase
#print axioms EBP.ax30_plane_boundary
#print axioms EBP.ax30_plane_derivative_boundary
#print axioms EBP.ax30_gauge_first
#print axioms EBP.ax30_gauge_second
#print axioms EBP.ax30_gauge_operator
#print axioms EBP.ax30_stationary_sum
#print axioms EBP.ax30_no_terminating_extension
#print axioms EBP.ax30_fourier_coordinate
#print axioms EBP.ax30_periodic_derivative_coeff
#print axioms EBP.ax30_periodic_second_coeff
#print axioms EBP.ax30_fourier_domain_from_second
#print axioms EBP.ax30_fourier_kinetic_from_second
#print axioms EBP.ax30_configuration_action

#print axioms EBP.ax32_mix_derivative
#print axioms EBP.ax32_mix_initial
#print axioms EBP.ax32_mix_lenard
#print axioms EBP.ax32_mix_congr
#print axioms EBP.ax32_mix_update
#print axioms EBP.ax32_mix_jets
#print axioms EBP.ax32_chain_normalization
#print axioms EBP.ax32_mix_stationary
#print axioms EBP.ax32_chain_terminal_stationary
#print axioms EBP.ax32_background_no_chain

#print axioms EBP.ax33_multiplier_apply
#print axioms EBP.ax33_multiplier_norm
#print axioms EBP.ax33_multiplier_distance
#print axioms EBP.ax33_mode_apply
#print axioms EBP.ax33_mode_compact
#print axioms EBP.ax33_cut_apply
#print axioms EBP.ax33_cut_compact
#print axioms EBP.ax33_cut_error
#print axioms EBP.ax33_multiplier_compact
#print axioms EBP.ax33_inverse_weight_bound
#print axioms EBP.ax33_free_resolvent_norm
#print axioms EBP.ax33_separated_ne
#print axioms EBP.ax33_free_resolvent_coordinate
#print axioms EBP.ax33_free_resolvent_domain
#print axioms EBP.ax33_free_resolvent_right
#print axioms EBP.ax33_free_resolvent_left
#print axioms EBP.ax33_kinetic_gap
#print axioms EBP.ax33_negative_separation
#print axioms EBP.ax33_inverse_weight_tail
#print axioms EBP.ax33_negative_resolvent_compact
#print axioms EBP.ax33_negative_resolvent_norm
#print axioms EBP.ax33_perturbed_resolvent
#print axioms EBP.ax33_fiber_compact_resolvent
#print axioms EBP.ax33_poly_coeff
#print axioms EBP.ax33_poly_eval
#print axioms EBP.ax33_poly_eval_derivative
#print axioms EBP.ax33_poly_eval_jets
#print axioms EBP.ax33_poly_residual_eval
#print axioms EBP.ax33_poly_residual_zero
#print axioms EBP.ax33_poly_bottom
#print axioms EBP.ax33_poly_step
#print axioms EBP.ax33_reverse_chain
#print axioms EBP.ax33_reverse_terminal
#print axioms EBP.ax33_polynomial_stationary
#print axioms EBP.ax33_product_polynomial_residual
#print axioms EBP.ax33_background_no_polynomial_green

#print axioms EBP.ax38_divisor_eval
#print axioms EBP.ax38_divisor_coeff_zero
#print axioms EBP.ax38_divisor_coeff_succ
#print axioms EBP.ax38_divisor_coeff_above
#print axioms EBP.ax38_divisor_monic
#print axioms EBP.ax38_divisor_coeff_smooth
#print axioms EBP.ax38_divisor_polyjet
#print axioms EBP.ax38_divisor_residual
#print axioms EBP.ax38_divisor_stationary
#print axioms EBP.ax38_background_no_finite_divisor

#print axioms EBP.ax39_base_wronskian
#print axioms EBP.ax39_transfer_det
#print axioms EBP.ax39_transfer_unimodular
#print axioms EBP.ax39_transfer_action_first
#print axioms EBP.ax39_transfer_action_second
#print axioms EBP.ax39_transfer_derivative_first
#print axioms EBP.ax39_transfer_derivative_second
#print axioms EBP.ax39_scalar_dirichlet_zero
#print axioms EBP.ax39_bloch_dirichlet
#print axioms EBP.ax39_bloch_product
#print axioms EBP.ax39_bloch_trace
#print axioms EBP.ax39_bloch_product_multiplier
#print axioms EBP.ax39_bloch_discriminant
#print axioms EBP.ax39_green_basis_rescale
#print axioms EBP.ax39_dirichlet_green

#print axioms EBP.ax40_kinetic_nonnegative
#print axioms EBP.ax40_weight_denominator
#print axioms EBP.ax40_weight_nonzero
#print axioms EBP.ax40_weight_inverse
#print axioms EBP.ax40_weight_real
#print axioms EBP.ax40_weight_norm
#print axioms EBP.ax40_weight_continuous
#print axioms EBP.ax40_weight_memLp
#print axioms EBP.ax40_Q_ae
#print axioms EBP.ax40_Q_add
#print axioms EBP.ax40_Q_smul
#print axioms EBP.ax40_Q_injective
#print axioms EBP.ax40_Q_symmetric
#print axioms EBP.ax40_inverse_domain
#print axioms EBP.ax40_inverse_right
#print axioms EBP.ax40_inverse_left
#print axioms EBP.ax40_range_dense
#print axioms EBP.ax40_inverse_symmetric
#print axioms EBP.ax40_inverse_selfadjoint
#print axioms EBP.ax40_position_Q_apply
#print axioms EBP.ax40_position_Q_injective
#print axioms EBP.ax40_position_Q_symmetric
#print axioms EBP.ax40_shifted_selfadjoint
#print axioms EBP.ax40_free_selfadjoint
#print axioms EBP.ax40_free_closed
#print axioms EBP.ax40_free_dense
#print axioms EBP.ax40_free_action
#print axioms EBP.ax40_free_fourier_domain
#print axioms EBP.ax40_free_fourier_action
#print axioms EBP.ax40_momentum_range_iff
#print axioms EBP.ax40_free_domain_weighted
#print axioms EBP.ax40_schrodinger_domain
#print axioms EBP.ax40_schrodinger_selfadjoint
#print axioms EBP.ax40_schrodinger_closed
#print axioms EBP.ax40_schrodinger_dense
#print axioms EBP.ax40_schrodinger_action
#print axioms EBP.ax40_kinetic_temperate
#print axioms EBP.ax40_schwartz_K_fourier
#print axioms EBP.ax40_schwartz_K_laplacian
#print axioms EBP.ax40_schwartz_fourier_L2
#print axioms EBP.ax40_schwartz_domain
#print axioms EBP.ax40_schwartz_action
#print axioms EBP.ax40_schwartz_differential_action
#print axioms EBP.ax40_schrodinger_schwartz_action
#print axioms EBP.ax40_scalar_det_derivative
#print axioms EBP.ax40_scalar_trace_derivative
#print axioms EBP.ax40_scalar_discriminant_zero
#print axioms EBP.ax40_scalar_discriminant_derivative
#print axioms EBP.ax40_cancel_common_factor
#print axioms EBP.ax40_cancel_ratio
#print axioms EBP.ax40_product_tail_limit
#print axioms EBP.ax40_product_tail_ratio
#print axioms EBP.ax40_entire_unit_constant
#print axioms EBP.ax40_entire_polynomial
#print axioms EBP.ax40_entire_polynomial_family

#print axioms EBP.ax41_schwartz_coe

#print axioms EBP.ax46_regular_eval
#print axioms EBP.ax46_regular_add
#print axioms EBP.ax46_regular_sub
#print axioms EBP.ax46_regular_smul
#print axioms EBP.ax46_temperate_localized_fourier
#print axioms EBP.ax46_temperate_localized_rapid
#print axioms EBP.ax46_rapid_mono
#print axioms EBP.ax46_rapid_add
#print axioms EBP.ax46_rapid_neg
#print axioms EBP.ax46_rapid_sub
#print axioms EBP.ax46_rapid_regular
#print axioms EBP.ax46_rapid_regular_iff
#print axioms EBP.ax46_vacuum_regular_conic
#print axioms EBP.ax46_subtraction
#print axioms EBP.ax46_state_difference
#print axioms EBP.ax46_reference_shift
#print axioms EBP.ax46_jet_distribution
#print axioms EBP.ax46_diagonal_continuous
#print axioms EBP.ax46_coincidence_limit
#print axioms EBP.ax46_coincidence_path
#print axioms EBP.ax46_coincidence_continuous
#print axioms EBP.ax46_mixed_limit
#print axioms EBP.ax46_split_limit
#print axioms EBP.ax46_split_continuous
#print axioms EBP.ax46_density_difference
#print axioms EBP.ax46_pressure_difference
#print axioms EBP.ax46_density_parameter_injective
#print axioms EBP.ax46_trace_independent
#print axioms EBP.ax46_reconstruction_unique
#print axioms EBP.ax46_actual_source_unique

#print axioms EBP.ax47_regular_direction_iff
#print axioms EBP.ax47_wavefront_regular_invariance
#print axioms EBP.ax47_regular_direction_scale
#print axioms EBP.ax47_regular_direction_open
#print axioms EBP.ax47_curvature_coefficient_flrw
#print axioms EBP.ax47_curvature_coefficient_euler
#print axioms EBP.ax47_normalized_curvature_trace
#print axioms EBP.ax47_curvature_trace_scheme_difference
#print axioms EBP.ax47_curvature_coefficient_flat

#print axioms EBP.ax49_cutoff_exists
#print axioms EBP.ax49_conformal_regular_forward
#print axioms EBP.ax49_conformal_regular_iff
#print axioms EBP.ax49_conformal_wavefront
#print axioms EBP.ax49_conic_exclusion
#print axioms EBP.ax49_antidiagonal_exclusion
#print axioms EBP.ax49_wavefront_antidiagonal
#print axioms EBP.ax49_radial_integrating_factor
#print axioms EBP.ax49_radial_transport_unique
#print axioms EBP.ax49_hadamard_transport_normalize
#print axioms EBP.ax49_hadamard_transport_coincidence
#print axioms EBP.ax49_v0_from_transport
#print axioms EBP.ax49_v1_from_transport
#print axioms EBP.ax49_interpolation_coefficient
#print axioms EBP.ax49_interpolation_smooth_coefficients
#print axioms EBP.ax49_entire_smooth_polynomial_family
#print axioms EBP.ax49_polynomial_jet_recovery
#print axioms EBP.ax49_entire_product_stationary
#print axioms EBP.ax49_null_exclusion
#print axioms EBP.ax49_wavefront_future_null
#print axioms EBP.ax49_canonical_norm_summable
#print axioms EBP.ax49_canonical_multipliable
#print axioms EBP.ax49_canonical_hasProd
#print axioms EBP.ax49_canonical_zeros
#print axioms EBP.ax49_anomaly_transport_reduction

#print axioms EBP.ax51_shift_smooth
#print axioms EBP.ax51_shift_hasDerivAt
#print axioms EBP.ax51_ode_second
#print axioms EBP.ax51_dirichlet_smooth
#print axioms EBP.ax51_dirichlet_derivative
#print axioms EBP.ax51_A_derivative
#print axioms EBP.ax51_D_derivative
#print axioms EBP.ax51_C_derivative
#print axioms EBP.ax51_trace_constant
#print axioms EBP.ax51_dirichlet_second
#print axioms EBP.ax51_dirichlet_third
#print axioms EBP.ax51_transfer_det_entries
#print axioms EBP.ax51_dirichlet_discriminant
#print axioms EBP.ax51_repeated_eigen_scalar
#print axioms EBP.ax51_scalar_dirichlet_jets
#print axioms EBP.ax51_jet_const_mul
#print axioms EBP.ax51_dirichlet_scaled_residual
#print axioms EBP.ax51_entire_dirichlet_stationary
#print axioms EBP.ax51_background_no_dirichlet_quotient
#print axioms EBP.ax51_jet_add
#print axioms EBP.ax51_solution_linear
#print axioms EBP.ax51_solution_span
#print axioms EBP.ax51_solution_initial
#print axioms EBP.ax51_solution_shift
#print axioms EBP.ax51_bloch_from_endpoint_eigenvector
#print axioms EBP.ax51_multiplier_memLp
#print axioms EBP.ax51_mul_ae
#print axioms EBP.ax51_mul_add
#print axioms EBP.ax51_mul_smul
#print axioms EBP.ax51_mul_norm
#print axioms EBP.ax51_multiplier_ae
#print axioms EBP.ax51_multiplier_norm
#print axioms EBP.ax51_weight_continuous
#print axioms EBP.ax51_weight_bound
#print axioms EBP.ax51_free_resolvent_fourier
#print axioms EBP.ax51_free_resolvent_norm
#print axioms EBP.ax51_free_resolvent_coordinate
#print axioms EBP.ax51_free_resolvent_domain
#print axioms EBP.ax51_free_resolvent_right
#print axioms EBP.ax51_free_resolvent_left
#print axioms EBP.ax51_negative_separation
#print axioms EBP.ax51_nonreal_separation
#print axioms EBP.ax51_schrodinger_resolvent
#print axioms EBP.ax51_negative_schrodinger_resolvent
#print axioms EBP.ax51_canonical_local_uniform
#print axioms EBP.ax51_canonical_entire

#print axioms EBP.ax54_resolvent_lower_estimate
#print axioms EBP.ax54_weyl_spectrum
#print axioms EBP.ax54_bloch_derivative
#print axioms EBP.ax54_periodic_real_bound
#print axioms EBP.ax54_unit_bloch_bounds
#print axioms EBP.ax54_chi_smooth
#print axioms EBP.ax54_chi_support
#print axioms EBP.ax54_chi_one
#print axioms EBP.ax54_chi_derivative_bounds
#print axioms EBP.ax54_scaled_smooth
#print axioms EBP.ax54_scaled_deriv
#print axioms EBP.ax54_scaled_second
#print axioms EBP.ax54_scaled_support
#print axioms EBP.ax54_cutoff_residual
#print axioms EBP.ax54_schwartz_residual
#print axioms EBP.ax54_interval_indicator_norm
#print axioms EBP.ax54_local_mass
#print axioms EBP.ax54_bloch_trial_estimates
#print axioms EBP.ax54_unit_bloch_spectrum
#print axioms EBP.ax54_band_subset_spectrum
#print axioms EBP.ax54_gap_root
#print axioms EBP.ax54_eigenvectors_det_ne
#print axioms EBP.ax54_gap_bloch_pair
#print axioms EBP.ax54_bloch_exp_bound
#print axioms EBP.ax54_gap_decay_rate
#print axioms EBP.ax54_green_exp_bound
#print axioms EBP.ax54_green_jump
#print axioms EBP.ax54_green_trial_equation

#print axioms EBP.ax59_uniform_local
#print axioms EBP.ax59_paste
#print axioms EBP.ax59_large_intervals
#print axioms EBP.ax59_interval_unique
#print axioms EBP.ax59_global_linear_ode
#print axioms EBP.ax59_field_lipschitz
#print axioms EBP.ax59_smooth_system
#print axioms EBP.ax59_schrodinger_ivp
#print axioms EBP.ax59_fundamental_exists
#print axioms EBP.ax59_weighted_cauchy
#print axioms EBP.ax59_schur_integrated
#print axioms EBP.ax59_right_inverse_implies_left

#print axioms EBP.ax64_band_from_periodic_potential
#print axioms EBP.ax64_gap_green_construction
#print axioms EBP.ax64_complex_kernel_schur
#print axioms EBP.ax64_extend_core_right_inverse
#print axioms EBP.ax64_forced_smooth_system
#print axioms EBP.ax64_schwartz_forced_identity

-- EBP-CACHE-BOUNDARY: active research follows
namespace EBP

section AX67CompactGreen
open MeasureTheory Set Filter
open scoped Topology SchwartzMap LinearPMap InnerProductSpace ENNReal

/-- Every derivative of a Bloch solution has the same multiplier. -/
theorem ax67_bloch_all_jets (u : ℝ → ℂ) (T : ℝ) (l : ℂ)
    (hu : atSmooth u) (hp : ∀ t, u (t+T)=l*u t) (n : ℕ) :
    ∀ t, agActual u n (t+T)=l*agActual u n t := by
  induction n with
  | zero => exact hp
  | succ n ih => exact ax54_bloch_derivative _ T l (at_smooth_actual u hu n) ih

/-- The finite-interval formula has a genuine smooth solution for smooth sources. -/
theorem ax67_green_smooth (V p q F : ℝ → ℂ) (E W : ℂ) (a b : ℝ)
    (hV : atSmooth V) (hp : atSmooth p) (hq : atSmooth q) (hF : atSmooth F)
    (hpE : ∀ t, atL V p t=E*p t) (hqE : ∀ t, atL V q t=E*q t)
    (hW : ∀ t, ax30Wronskian p q t=W) (hn : W≠0) :
    atSmooth (ax54GreenTrial p q F W a b) := by
  let I : ℝ → ℂ := fun x => ∫ y in a..x, p y*F y
  let J : ℝ → ℂ := fun x => ∫ y in x..b, q y*F y
  have hP := hp.continuous.mul hF.continuous
  have hQ := hq.continuous.mul hF.continuous
  have hi (x : ℝ) : HasDerivAt I (p x*F x) x :=
    (intervalIntegral.integral_hasStrictDerivAt_right (hP.intervalIntegrable (μ := volume) a x)
      (hP.stronglyMeasurableAtFilter _ _) hP.continuousAt).hasDerivAt
  have hj (x : ℝ) : HasDerivAt J (-(q x*F x)) x := by
    have h := (intervalIntegral.integral_hasStrictDerivAt_right (hQ.intervalIntegrable (μ := volume) b x)
      (hQ.stronglyMeasurableAtFilter _ _) hQ.continuousAt).hasDerivAt.neg
    have he : J = -(fun z : ℝ => ∫ y in b..z, q y*F y) := by
      funext z
      exact intervalIntegral.integral_symm (f := fun y : ℝ => q y*F y) b z
    rw [he]
    exact h
  let U := ax54GreenTrial p q F W a b
  let Z : ℝ → ℂ := fun x => -(deriv q x*I x+deriv p x*J x)/W
  have hu (x : ℝ) : HasDerivAt U (Z x) x := by
    have h := ((((at_smooth_all_jets q hq 0 x).hasDerivAt.mul (hi x)).add
      ((at_smooth_all_jets p hp 0 x).hasDerivAt.mul (hj x))).neg.div_const W)
    simp only [agActual] at h
    change HasDerivAt U _ x at h
    convert h using 1; dsimp [Z]; ring
  have hd : deriv U=Z := funext (fun x => (hu x).deriv)
  have hz (x : ℝ) : HasDerivAt Z ((V x-E)*U x-F x) x := by
    have h := ((((at_smooth_all_jets (deriv q) (at_smooth_deriv q hq) 0 x).hasDerivAt.mul (hi x)).add
      ((at_smooth_all_jets (deriv p) (at_smooth_deriv p hp) 0 x).hasDerivAt.mul (hj x))).neg.div_const W)
    simp only [agActual] at h
    change HasDerivAt Z _ x at h
    have he := ax54_green_trial_equation V p q F E W a b hp hq hF.continuous hpE hqE hW hn x
    change -deriv (deriv U) x+V x*U x-E*U x=F x at he
    rw [hd] at he
    have hzval : deriv Z x=(V x-E)*U x-F x := by linear_combination -he
    rw [← hzval]
    exact h.differentiableAt.hasDerivAt
  exact (ax64_forced_smooth_system V F U Z E hV hF hu hz).1

/-- No forcing remains in the exterior intervals. The integral formula
therefore reduces exactly to one decaying Bloch wave on each end. -/
theorem ax67_green_tails (p q F : ℝ → ℂ) (W : ℂ) (a b : ℝ) (_hab : a≤b)
    (hp : Continuous p) (hq : Continuous q) (hF : Continuous F)
    (hs : ∀ t, t≤a ∨ b≤t → F t=0) :
    (∀ t, t<a → ax54GreenTrial p q F W a b t=
      (-(∫ y in a..b, q y*F y)/W)*p t) ∧
    (∀ t, b<t → ax54GreenTrial p q F W a b t=
      (-(∫ y in a..b, p y*F y)/W)*q t) := by
  have hP := hp.mul hF
  have hQ := hq.mul hF
  have zeroLeft (u : ℝ → ℂ) (t : ℝ) (ht : t≤a) : (∫ y in t..a, u y*F y)=0 := by
    calc
      _ = ∫ y in t..a, (0:ℂ) := by
        apply intervalIntegral.integral_congr
        intro y hy
        rw [Set.uIcc_of_le ht] at hy
        change u y * F y = 0
        rw [hs y (Or.inl hy.2),mul_zero]
      _ = 0 := by simp
  have zeroRight (u : ℝ → ℂ) (t : ℝ) (ht : b≤t) : (∫ y in b..t, u y*F y)=0 := by
    calc
      _ = ∫ y in b..t, (0:ℂ) := by
        apply intervalIntegral.integral_congr
        intro y hy
        rw [Set.uIcc_of_le ht] at hy
        change u y * F y = 0
        rw [hs y (Or.inr hy.1),mul_zero]
      _ = 0 := by simp
  constructor
  · intro t ht
    have h1 : (∫ y in a..t, p y*F y)=0 := by
      calc
        _ = -(∫ y in t..a, p y*F y) := intervalIntegral.integral_symm _ _
        _ = 0 := by rw [zeroLeft p t ht.le,neg_zero]
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hQ.intervalIntegrable (μ := volume) t a) (hQ.intervalIntegrable (μ := volume) a b)
    change (∫ y in t..a, q y*F y)+(∫ y in a..b, q y*F y)=(∫ y in t..b, q y*F y) at h2
    rw [zeroLeft q t ht.le,zero_add] at h2
    rw [ax54GreenTrial,h1,← h2]
    ring
  · intro t ht
    have h1 : (∫ y in t..b, q y*F y)=0 := by
      calc
        _ = -(∫ y in b..t, q y*F y) := intervalIntegral.integral_symm _ _
        _ = 0 := by rw [zeroRight q t ht.le,neg_zero]
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hP.intervalIntegrable (μ := volume) a b) (hP.intervalIntegrable (μ := volume) b t)
    change (∫ y in a..b, p y*F y)+(∫ y in b..t, p y*F y)=(∫ y in a..t, p y*F y) at h2
    rw [zeroRight p t ht.le,add_zero] at h2
    rw [ax54GreenTrial,h1,← h2]
    ring

/-- Exponential tails, including every jet, follow from the actual Bloch multipliers. -/
theorem ax67_green_jet_tails (p q F : ℝ → ℂ) (W l : ℂ) (T α R : ℝ)
    (hT : T≠0) (_hα : 0<α) (hR : 0<R)
    (hp : atSmooth p) (hq : atSmooth q) (hF : Continuous F)
    (hpT : ∀ t, p (t+T)=l⁻¹*p t) (hqT : ∀ t, q (t+T)=l*q t)
    (hep : Real.exp (-α*T)*‖l⁻¹‖=1) (heq : Real.exp (α*T)*‖l‖=1)
    (hs : ∀ t, t≤ -R ∨ R≤t → F t=0) (n : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ t, R < |t| →
      ‖agActual (ax54GreenTrial p q F W (-R) R) n t‖ ≤ C*Real.exp (-α*|t|) := by
  obtain ⟨hl,hr⟩ := ax67_green_tails p q F W (-R) R (by linarith) hp.continuous hq.continuous hF hs
  obtain ⟨A,hA,hAb⟩ := ax54_bloch_exp_bound (agActual p n) T (-α) l⁻¹ hT
    (at_smooth_actual p hp n).continuous (ax67_bloch_all_jets p T l⁻¹ hp hpT n) hep
  obtain ⟨B,hB,hBb⟩ := ax54_bloch_exp_bound (agActual q n) T α l hT
    (at_smooth_actual q hq n).continuous (ax67_bloch_all_jets q T l hq hqT n) heq
  let c : ℂ := -(∫ y in (-R)..R, q y*F y)/W
  let d : ℂ := -(∫ y in (-R)..R, p y*F y)/W
  refine ⟨‖c‖*A+‖d‖*B,by positivity,?_⟩
  intro t ht
  by_cases ht0 : t<0
  · have htL : t< -R := by rw [abs_of_neg ht0] at ht; linarith
    have hj := at_local_jet_transfer (ax54GreenTrial p q F W (-R) R) (fun x => c*p x)
      (Iio (-R)) isOpen_Iio (fun x hx => hl x hx) n t htL
    rw [hj,ax51_jet_const_mul p hp c n,norm_mul]
    rw [neg_neg] at hAb
    rw [abs_of_neg ht0,show -α * -t=α*t by ring]
    calc
      _ ≤ ‖c‖*(A*Real.exp (α*t)) := mul_le_mul_of_nonneg_left (hAb t) (norm_nonneg _)
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg (norm_nonneg d) hB) (Real.exp_pos (α*t)).le]
  · have htP : R<t := by simpa only [abs_of_nonneg (le_of_not_gt ht0)] using ht
    have hj := at_local_jet_transfer (ax54GreenTrial p q F W (-R) R) (fun x => d*q x)
      (Ioi R) isOpen_Ioi (fun x hx => hr x hx) n t htP
    rw [hj,ax51_jet_const_mul q hq d n,norm_mul,abs_of_nonneg (le_of_not_gt ht0)]
    calc
      _ ≤ ‖d‖*(B*Real.exp (-α*t)) := mul_le_mul_of_nonneg_left (hBb t) (norm_nonneg _)
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg (norm_nonneg c) hA) (Real.exp_pos (-α*t)).le]

/-- Polynomial weights are dominated by an exponential of positive rate. -/
theorem ax67_exp_weight (α : ℝ) (hα : 0<α) (k : ℕ) (r : ℝ) (hr : 0≤r) :
    r^k * Real.exp (-α*r) ≤ (k.factorial : ℝ)/α^k := by
  have hf : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have ha : 0 < α^k := pow_pos hα k
  have h : (α*r)^k / (k.factorial : ℝ) ≤ Real.exp (α*r) :=
    Real.pow_div_factorial_le_exp (α*r) (mul_nonneg hα.le hr) k
  have h1 : α^k*r^k ≤ Real.exp (α*r)*(k.factorial : ℝ) := by
    simpa only [mul_pow] using (div_le_iff₀ hf).mp h
  have hx : Real.exp (α*r)*Real.exp (-α*r)=1 := by
    rw [← Real.exp_add, show α*r + -α*r = 0 by ring, Real.exp_zero]
  have hb : r^k * Real.exp (-α*r) * α^k ≤ (k.factorial : ℝ) := by
    calc
      _ = (α^k*r^k)*Real.exp (-α*r) := by ring
      _ ≤ (Real.exp (α*r)*(k.factorial : ℝ))*Real.exp (-α*r) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = (k.factorial : ℝ)*(Real.exp (α*r)*Real.exp (-α*r)) := by ring
      _ = (k.factorial : ℝ) := by rw [hx,mul_one]
  exact (le_div_iff₀ ha).mpr hb

/-- A smooth function with exponential tails of all actual jets is Schwartz. -/
theorem ax67_schwartz_of_jet_tails (u : ℝ → ℂ) (hu : atSmooth u) (α R : ℝ)
    (hα : 0<α) (hR : 0<R)
    (ht : ∀ n : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ t, R < |t| →
      ‖agActual u n t‖≤C*Real.exp (-α*|t|)) :
    ∃ U : SchwartzMap ℝ ℂ, (U : ℝ → ℂ)=u := by
  have hj (n : ℕ) : iteratedDeriv n u=agActual u n := by
    induction n with
    | zero => simp only [iteratedDeriv_zero,agActual]
    | succ n ih => simp only [iteratedDeriv_succ,ih,agActual]
  refine ⟨{toFun := u, smooth' := hu, decay' := ?_},rfl⟩
  intro k n
  obtain ⟨C,hC,hCb⟩ := ht n
  let w : ℝ → ℝ := fun t => ‖t‖^k * ‖agActual u n t‖
  have hw : Continuous w := (continuous_norm.pow k).mul (at_smooth_actual u hu n).continuous.norm
  have hne : (Icc (-R) R).Nonempty := ⟨0,by linarith,by linarith⟩
  obtain ⟨z,_,hz⟩ := isCompact_Icc.exists_isMaxOn hne hw.continuousOn
  refine ⟨max (w z) (C*((k.factorial : ℝ)/α^k)),?_⟩
  intro t
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,hj]
  by_cases h : R < |t|
  · apply le_trans _ (le_max_right _ _)
    rw [Real.norm_eq_abs]
    calc
      _ ≤ |t|^k*(C*Real.exp (-α*|t|)) := mul_le_mul_of_nonneg_left (hCb t h) (by positivity)
      _ = C*(|t|^k*Real.exp (-α*|t|)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (ax67_exp_weight α hα k |t| (abs_nonneg _)) hC
  · exact (hz (abs_le.mp (le_of_not_gt h))).trans (le_max_left _ _)

/-- A compact smooth source at an actual monodromy gap has a Schwartz
solution of the inhomogeneous equation. This constructs the source solution
without assuming a Green map or a domain identity. -/
theorem ax67_gap_schwartz_solution (V f g F : ℝ → ℂ) (T E D R : ℝ)
    (hT : 0<T) (hR : 0<R) (hV : atSmooth V) (hp : Function.Periodic V T)
    (hf : atSmooth f) (hg : atSmooth g) (hF : atSmooth F)
    (hfe : ∀ t, atL V f t=(E:ℂ)*f t) (hge : ∀ t, atL V g t=(E:ℂ)*g t)
    (hf0 : f 0=1) (hf1 : deriv f 0=0) (hg0 : g 0=0) (hg1 : deriv g 0=1)
    (hD : f T+deriv g T=(D:ℂ)) (hgap : 2 < |D|)
    (hs : ∀ t, t≤ -R ∨ R≤t → F t=0) :
    ∃ U : SchwartzMap ℝ ℂ, ∀ t, atL V U t-(E:ℂ)*U t=F t := by
  obtain ⟨l,p,q,hl0,hl1,hpS,hqS,hpE,hqE,hpT,hqT,hW⟩ :=
    ax54_gap_bloch_pair V f g T E D hp hf hg hfe hge hf0 hf1 hg0 hg1 hD hgap
  obtain ⟨α,hα,heq,hep⟩ := ax54_gap_decay_rate T hT l hl0 hl1
  let W := ax30Wronskian p q 0
  have hWc (t : ℝ) : ax30Wronskian p q t=W :=
    ax30_wronskian_constant V p q (E:ℂ) hpS hqS hpE hqE t 0
  let u := ax54GreenTrial p q F W (-R) R
  have hu : atSmooth u := ax67_green_smooth V p q F (E:ℂ) W (-R) R hV hpS hqS hF hpE hqE hWc hW
  obtain ⟨U,hU⟩ := ax67_schwartz_of_jet_tails u hu α R hα hR
    (ax67_green_jet_tails p q F W l T α R hT.ne' hα hR hpS hqS hF.continuous hpT hqT hep heq hs)
  refine ⟨U,fun t => ?_⟩
  rw [hU]
  exact ax54_green_trial_equation V p q F (E:ℂ) W (-R) R hpS hqS hF.continuous hpE hqE hWc hW t

/-- The constructed solution belongs to the actual Fourier Schrödinger domain
and solves the equation in L² for every compact Schwartz source. -/
theorem ax67_gap_compact_source_range (v : Lp ℂ ⊤ (volume : Measure ℝ))
    (V f g : ℝ → ℂ) (F : SchwartzMap ℝ ℂ) (T E D R : ℝ)
    (hv : (fun t => v t) =ᵐ[volume] V) (hT : 0<T) (hR : 0<R)
    (hV : atSmooth V) (hp : Function.Periodic V T)
    (hf : atSmooth f) (hg : atSmooth g)
    (hfe : ∀ t, atL V f t=(E:ℂ)*f t) (hge : ∀ t, atL V g t=(E:ℂ)*g t)
    (hf0 : f 0=1) (hf1 : deriv f 0=0) (hg0 : g 0=0) (hg1 : deriv g 0=1)
    (hD : f T+deriv g T=(D:ℂ)) (hgap : 2 < |D|)
    (hs : ∀ t, t≤ -R ∨ R≤t → F t=0) :
    ∃ u : (ax40Schrodinger v).domain,
      ax40Schrodinger v u-(E:ℂ) • u.val=F.toLp 2 (volume : Measure ℝ) := by
  obtain ⟨U,hU⟩ := ax67_gap_schwartz_solution V f g F T E D R hT hR hV hp hf hg
    (F.smooth _) hfe hge hf0 hf1 hg0 hg1 hD hgap hs
  exact ⟨⟨U.toLp 2 (volume : Measure ℝ),ax40_schwartz_domain U⟩,
    ax64_schwartz_forced_identity v V hv (E:ℂ) U F hU⟩

end AX67CompactGreen

end EBP

#print axioms EBP.ax67_bloch_all_jets
#print axioms EBP.ax67_green_smooth
#print axioms EBP.ax67_green_tails
#print axioms EBP.ax67_green_jet_tails
#print axioms EBP.ax67_exp_weight
#print axioms EBP.ax67_schwartz_of_jet_tails
#print axioms EBP.ax67_gap_schwartz_solution
#print axioms EBP.ax67_gap_compact_source_range

namespace EBP
section AX68Resolvent
open MeasureTheory Set Filter
open scoped Topology LinearPMap InnerProductSpace SchwartzMap ENNReal

/-- The compact source space is a dense complex subspace of the actual L². -/
noncomputable def ax68Source : Submodule ℂ ax40L2 where
  carrier := {f | ∃ F : ℝ → ℂ, (fun t => f t) =ᵐ[volume] F ∧ HasCompactSupport F ∧ atSmooth F}
  zero_mem' := ⟨0, Lp.coeFn_zero ℂ 2 volume, by exact HasCompactSupport.zero, contDiff_const⟩
  add_mem' := by
    rintro x y ⟨F,hF,hFc,hFs⟩ ⟨G,hG,hGc,hGs⟩
    refine ⟨F+G,?_,hFc.add hGc,hFs.add hGs⟩
    filter_upwards [Lp.coeFn_add x y,hF,hG] with t h₁ h₂ h₃
    simpa only [Pi.add_apply,h₂,h₃] using h₁
  smul_mem' := by
    rintro c x ⟨F,hF,hFc,hFs⟩
    refine ⟨c • F,?_,?_,?_⟩
    · filter_upwards [Lp.coeFn_smul c x,hF] with t h₁ h₂
      simpa only [Pi.smul_apply,h₂] using h₁
    · change HasCompactSupport ((fun _ : ℝ => c) * F)
      exact hFc.mul_left
    · exact hFs.const_smul c

theorem ax68_source_dense : Dense (ax68Source : Set ax40L2) := by
  exact Lp.dense_hasCompactSupport_contDiff (E := ℝ) (F := ℂ)
    (μ := volume) (p := 2) (by norm_num)

/-- Choose a compact Schwartz representative with support strictly inside [-R,R]. -/
theorem ax68_source_rep (x : ax68Source) : ∃ (F : SchwartzMap ℝ ℂ) (R : ℝ),
    0 < R ∧ F.toLp 2 (volume : Measure ℝ)=x.val ∧
    ∀ t, t≤ -R ∨ R≤t → F t=0 := by
  obtain ⟨f,hf,hc,hs⟩ := x.property
  let F := hc.toSchwartzMap hs
  obtain ⟨r,hr⟩ : ∃ r : ℝ, tsupport f ⊆ Metric.ball (0:ℝ) r := by
    exact hc.isBounded.subset_ball 0
  let R := max 1 (r+1)
  have hR : 0 < R := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨F,R,hR,?_,?_⟩
  · apply Lp.ext
    exact (ax41_schwartz_coe F).trans hf.symm
  · intro t ht
    have hn : t ∉ tsupport f := by
      intro h
      have hb := hr h
      rw [Metric.mem_ball,Real.dist_eq,sub_zero] at hb
      have hrr : r<R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      rcases ht with ht | ht
      · have h₀ : t<0 := by linarith
        rw [abs_of_neg h₀] at hb
        linarith
      · have h₀ : 0≤t := by linarith
        rw [abs_of_nonneg h₀] at hb
        linarith
    change f t=0
    exact image_eq_zero_of_notMem_tsupport hn

/-- Real positive scaling of the elementary exponential integral. -/
theorem ax73_exp_right_integrable (a : ℝ) (ha : 0<a) (x : ℝ) :
    IntegrableOn (fun y : ℝ => Real.exp (-(a*y))) (Ioi x) := by
  exact (integrableOn_Ioi_comp_mul_left_iff (fun z : ℝ => Real.exp (-z)) x ha).mpr
    (integrableOn_exp_neg_Ioi (a*x))

theorem ax73_exp_right_value (a : ℝ) (ha : 0<a) (x : ℝ) :
    (∫ y in Ioi x, Real.exp (-(a*y))) = Real.exp (-(a*x))/a := by
  calc
    _ = a⁻¹ • (∫ z in Ioi (a*x), Real.exp (-z)) :=
      integral_comp_mul_left_Ioi (fun z : ℝ => Real.exp (-z)) x ha
    _ = _ := by rw [integral_exp_neg_Ioi, smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- Reflection supplies the other half-line without complex exponential integrals. -/
theorem ax73_exp_left_integrable (a : ℝ) (ha : 0<a) (x : ℝ) :
    IntegrableOn (fun y : ℝ => Real.exp (a*y)) (Iic x) := by
  have hi : IntegrableOn (fun y : ℝ => Real.exp (a*y)) (Iio x) := by
    simpa only [Function.comp_def, mul_neg, neg_neg] using
      (ax73_exp_right_integrable a ha (-x)).comp_neg_Iio
  have hs : IntegrableOn (fun y : ℝ => Real.exp (a*y)) ({x} : Set ℝ) := by
    exact integrableOn_singleton (hx := by rw [measure_singleton]; exact ENNReal.zero_lt_top)
  have hset : Iio x ∪ ({x} : Set ℝ) = Iic x := by
    ext y
    simp only [mem_union, mem_Iio, mem_singleton_iff, mem_Iic]
    exact ⟨fun h => h.elim le_of_lt le_of_eq, lt_or_eq_of_le⟩
  rw [← hset]
  exact hi.union hs

theorem ax73_exp_left_value (a : ℝ) (ha : 0<a) (x : ℝ) :
    (∫ y in Iic x, Real.exp (a*y)) = Real.exp (a*x)/a := by
  have h := integral_comp_neg_Iic x (fun z : ℝ => Real.exp (-(a*z)))
  simp only [mul_neg, neg_neg] at h
  exact h.trans (by simpa only [mul_neg, neg_neg] using ax73_exp_right_value a ha (-x))

/-- Half-line integrals give a uniform full-line exponential Schur majorant. -/
theorem ax68_exp_integral (a : ℝ) (ha : 0<a) (x : ℝ) :
    Integrable (fun y : ℝ => Real.exp (-a*|x-y|)) ∧
    (∫ y : ℝ, Real.exp (-a*|x-y|))=2/a := by
  let k : ℝ → ℝ := fun y => Real.exp (-a*|x-y|)
  have hL : EqOn k (fun y => Real.exp (-a*x)*Real.exp (a*y)) (Iic x) := by
    intro y hy
    dsimp [k]
    rw [abs_of_nonneg (sub_nonneg.mpr hy), ← Real.exp_add]
    rw [show -a*(x-y) = -a*x+a*y by ring]
  have hR : EqOn k (fun y => Real.exp (a*x)*Real.exp (-(a*y))) (Ioi x) := by
    intro y hy
    dsimp [k]
    rw [abs_of_nonpos (sub_nonpos.mpr hy.le), ← Real.exp_add]
    rw [show -a* -(x-y) = a*x + -(a*y) by ring]
  have iL : IntegrableOn k (Iic x) :=
    IntegrableOn.congr_fun ((ax73_exp_left_integrable a ha x).const_mul (Real.exp (-a*x)))
      hL.symm measurableSet_Iic
  have iR : IntegrableOn k (Ioi x) :=
    IntegrableOn.congr_fun ((ax73_exp_right_integrable a ha x).const_mul (Real.exp (a*x)))
      hR.symm measurableSet_Ioi
  have hi : Integrable k := by
    have h := iL.union iR
    rw [Iic_union_Ioi, integrableOn_univ] at h
    exact h
  refine ⟨hi, ?_⟩
  have hs : (∫ y in Iic x, k y)+(∫ y in Ioi x,k y)=∫ y,k y := by
    rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi iL iR,
      Iic_union_Ioi, Measure.restrict_univ]
  have h₁ : Real.exp (-a*x)*Real.exp (a*x)=1 := by
    rw [← Real.exp_add,show -a*x+a*x=0 by ring,Real.exp_zero]
  have h₂ : Real.exp (a*x)*Real.exp (-(a*x))=1 := by
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  have eL : (∫ y in Iic x, k y)=1/a := by
    rw [setIntegral_congr_fun measurableSet_Iic hL, integral_const_mul,
      ax73_exp_left_value a ha x, ← mul_div_assoc, h₁]
  have eR : (∫ y in Ioi x, k y)=1/a := by
    rw [setIntegral_congr_fun measurableSet_Ioi hR, integral_const_mul,
      ax73_exp_right_value a ha x, ← mul_div_assoc, h₂]
  change (∫ y,k y)=2/a
  rw [← hs,eL,eR]
  ring

/-- The true Green kernel is jointly continuous. -/
theorem ax68_green_continuous (p q : ℝ → ℂ) (W : ℂ) (hp : Continuous p) (hq : Continuous q) :
    Continuous (Function.uncurry (ax54Green p q W)) := by
  change Continuous (fun z : ℝ × ℝ => -(p (min z.1 z.2)*q (max z.1 z.2))/W)
  exact ((hp.comp (continuous_fst.min continuous_snd)).mul
    (hq.comp (continuous_fst.max continuous_snd))).neg.div_const W

theorem ax68_green_symm (p q : ℝ → ℂ) (W : ℂ) (x y : ℝ) :
    ax54Green p q W x y=ax54Green p q W y x := by simp only [ax54Green,min_comm x y,max_comm x y]

/-- Both actual kernel marginals satisfy the Schur bound, with a finite constant. -/
theorem ax68_green_marginals (p q : ℝ → ℂ) (W : ℂ) (a C : ℝ) (ha : 0<a) (hC : 0≤C)
    (h : ∀ x y, ‖ax54Green p q W x y‖≤C*Real.exp (-a*|x-y|)) :
    ∃ M : ℝ, 0≤M ∧ (∀ x, (∫⁻ y, ‖ax54Green p q W x y‖ₑ) ≤ ENNReal.ofReal M) ∧
      ∀ y, (∫⁻ x, ‖ax54Green p q W x y‖ₑ) ≤ ENNReal.ofReal M := by
  refine ⟨C*(2/a),by positivity,?_,?_⟩
  · intro x
    obtain ⟨hi,he⟩ := ax68_exp_integral a ha x
    have hj := hi.const_mul C
    calc
      _ ≤ ∫⁻ y, ENNReal.ofReal (C*Real.exp (-a*|x-y|)) := by
        apply lintegral_mono
        intro y
        calc
          ‖ax54Green p q W x y‖ₑ = ENNReal.ofReal ‖ax54Green p q W x y‖ := (ofReal_norm _).symm
          _ ≤ _ := ENNReal.ofReal_le_ofReal (h x y)
      _ = ENNReal.ofReal (C*(2/a)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hj (Eventually.of_forall (fun y => mul_nonneg hC (Real.exp_pos _).le)),integral_const_mul,he]
  · intro y
    have hrow : (∫⁻ x, ‖ax54Green p q W y x‖ₑ) ≤ ENNReal.ofReal (C*(2/a)) := by
      obtain ⟨hi,he⟩ := ax68_exp_integral a ha y
      have hj := hi.const_mul C
      calc
        _ ≤ ∫⁻ x, ENNReal.ofReal (C*Real.exp (-a*|y-x|)) := by
          apply lintegral_mono
          intro x
          calc
            ‖ax54Green p q W y x‖ₑ = ENNReal.ofReal ‖ax54Green p q W y x‖ := (ofReal_norm _).symm
            _ ≤ _ := ENNReal.ofReal_le_ofReal (h y x)
        _ = _ := by rw [← ofReal_integral_eq_lintegral_ofReal hj (Eventually.of_forall (fun x => mul_nonneg hC (Real.exp_pos _).le)),integral_const_mul,he]
    simpa only [ax68_green_symm p q W y] using hrow

/-- Oriented finite integrals of a compact source equal the full half-line integrals. -/
theorem ax68_half_integrals (f : ℝ → ℂ) (a b : ℝ) (_hc : Continuous f)
    (hs : ∀ t, t≤a ∨ b≤t → f t=0) (x : ℝ) :
    (∫ y in a..x,f y)=(∫ y in Iic x,f y) ∧
    (∫ y in x..b,f y)=(∫ y in Ioi x,f y) := by
  constructor
  · by_cases h : a≤x
    · rw [intervalIntegral.integral_of_le h,← integral_indicator measurableSet_Ioc,← integral_indicator measurableSet_Iic]
      apply integral_congr_ae
      exact Eventually.of_forall (fun y => by
        by_cases hy : y≤a
        · simp [Set.indicator,hs y (Or.inl hy)]
        · by_cases hx : y≤x <;> simp [Set.indicator,hx,lt_of_not_ge hy])
    · have hxa := le_of_not_ge h
      rw [intervalIntegral.integral_of_ge hxa]
      have hz₁ : (∫ y in Ioc x a,f y)=0 := by
        apply setIntegral_eq_zero_of_forall_eq_zero
        intro y hy
        exact hs y (Or.inl hy.2)
      have hz₂ : (∫ y in Iic x,f y)=0 := by
        apply setIntegral_eq_zero_of_forall_eq_zero
        intro y hy
        exact hs y (Or.inl (hy.trans hxa))
      rw [hz₁,hz₂,neg_zero]
  · by_cases h : x≤b
    · rw [intervalIntegral.integral_of_le h,← integral_indicator measurableSet_Ioc,← integral_indicator measurableSet_Ioi]
      apply integral_congr_ae
      exact Eventually.of_forall (fun y => by
        by_cases hy : b≤y
        · simp [Set.indicator,hs y (Or.inr hy)]
        · by_cases hx : x<y
          · simp only [Set.indicator, mem_Ioc, mem_Ioi, hx, (lt_of_not_ge hy).le, and_self, if_true]
          · simp only [Set.indicator, mem_Ioc, mem_Ioi, hx, false_and, if_false])
    · have hbx := le_of_not_ge h
      rw [intervalIntegral.integral_of_ge hbx]
      have hz₁ : (∫ y in Ioc b x,f y)=0 := by
        apply setIntegral_eq_zero_of_forall_eq_zero
        intro y hy
        exact hs y (Or.inr hy.1.le)
      have hz₂ : (∫ y in Ioi x,f y)=0 := by
        apply setIntegral_eq_zero_of_forall_eq_zero
        intro y hy
        exact hs y (Or.inr (hbx.trans hy.le))
      rw [hz₁,hz₂,neg_zero]

/-- The finite variation-of-constants expression is exactly the full integral kernel. -/
theorem ax68_trial_integral (p q F : ℝ → ℂ) (W : ℂ) (R : ℝ) (_hR : 0<R)
    (hp : Continuous p) (hq : Continuous q) (hF : Continuous F)
    (hs : ∀ t, t≤ -R ∨ R≤t → F t=0) (x : ℝ) :
    ax54GreenTrial p q F W (-R) R x=∫ y, ax54Green p q W x y*F y := by
  have hc : HasCompactSupport F := by
    apply HasCompactSupport.intro (K := Icc (-R) R) isCompact_Icc
    intro t ht
    apply hs
    by_cases h : t≤ -R
    · exact Or.inl h
    · exact Or.inr (by by_contra! hn; exact ht ⟨le_of_lt (lt_of_not_ge h),hn.le⟩)
  have hK : Continuous (fun y => ax54Green p q W x y*F y) := by
    exact ((ax68_green_continuous p q W hp hq).comp (continuous_const.prodMk continuous_id)).mul hF
  have hcs : HasCompactSupport (fun y => ax54Green p q W x y*F y) := by
    change HasCompactSupport ((fun y => ax54Green p q W x y) * F)
    exact hc.mul_left
  have hi : Integrable (fun y : ℝ => ax54Green p q W x y*F y) volume := hK.integrable_of_hasCompactSupport hcs
  have hL := (ax68_half_integrals (fun y => p y*F y) (-R) R (hp.mul hF)
    (fun y hy => by rw [hs y hy,mul_zero]) x).1
  have hU := (ax68_half_integrals (fun y => q y*F y) (-R) R (hq.mul hF)
    (fun y hy => by rw [hs y hy,mul_zero]) x).2
  have hsum : (∫ y in Iic x, ax54Green p q W x y*F y)+
      (∫ y in Ioi x, ax54Green p q W x y*F y)=∫ y, ax54Green p q W x y*F y := by
    simpa [compl_Iic] using integral_add_compl measurableSet_Iic hi
  rw [ax54GreenTrial,hL,hU,← hsum]
  have h₁ : EqOn (fun y => ax54Green p q W x y*F y)
      (fun y => (-q x/W)*(p y*F y)) (Iic x) := by
    intro y hy
    change (-(p (min x y)*q (max x y))/W)*F y = _
    rw [min_eq_right hy,max_eq_left hy]
    ring
  have h₂ : EqOn (fun y => ax54Green p q W x y*F y)
      (fun y => (-p x/W)*(q y*F y)) (Ioi x) := by
    intro y hy
    change (-(p (min x y)*q (max x y))/W)*F y = _
    rw [min_eq_left hy.le,max_eq_right hy.le]
    ring
  rw [setIntegral_congr_fun measurableSet_Iic h₁,setIntegral_congr_fun measurableSet_Ioi h₂,
    integral_const_mul,integral_const_mul]
  ring

/-- Convert the exact integrated square estimate to an L² norm estimate. -/
theorem ax68_L2_square (u : ax40L2) :
    (∫⁻ t : ℝ, ‖u t‖ₑ^2)=ENNReal.ofReal (‖u‖^2) := by
  have h : eLpNorm (fun t => u t) 2 volume = (∫⁻ t : ℝ, ‖u t‖ₑ^2) ^ (1/2:ℝ) := by
    rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num)]
    norm_num [eLpNorm']
  have he : ‖u‖ₑ = (∫⁻ t : ℝ, ‖u t‖ₑ^2) ^ (1/2:ℝ) := by
    rw [Lp.enorm_def]
    exact h
  have hh := congrArg (fun z : ℝ≥0∞ => z^2) he
  have hr (z : ℝ≥0∞) : (z ^ (1/2:ℝ))^ (2:ℕ) = z := by
    rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
    norm_num
  rw [hr] at hh
  have hn : ‖u‖ₑ = ENNReal.ofReal ‖u‖ := (ofReal_norm _).symm
  rw [hn,← ENNReal.ofReal_pow (norm_nonneg _)] at hh
  exact hh.symm

/-- Actual compact source solutions obey the uniform Schur bound. -/
theorem ax68_schwartz_kernel_bound (K : ℝ → ℝ → ℂ) (hK : Measurable (Function.uncurry K))
    (M : ℝ) (hM : 0≤M) (hr : ∀ x,(∫⁻ y, ‖K x y‖ₑ) ≤ ENNReal.ofReal M)
    (hc : ∀ y,(∫⁻ x, ‖K x y‖ₑ) ≤ ENNReal.ofReal M) (U F : SchwartzMap ℝ ℂ)
    (he : ∀ x,U x=∫ y,K x y*F y) :
    ‖U.toLp 2 (volume : Measure ℝ)‖≤M*‖F.toLp 2 (volume : Measure ℝ)‖ := by
  have h := ax64_complex_kernel_schur K F hK F.continuous.measurable _ _ hr hc
  have hu : (∫⁻ x, ‖∫ y,K x y*F y‖ₑ^2) = ∫⁻ x, ‖U.toLp 2 (volume : Measure ℝ) x‖ₑ^2 := by
    apply lintegral_congr_ae
    filter_upwards [ax41_schwartz_coe U] with x hx
    rw [hx,he x]
  have hf : (∫⁻ y, ‖F y‖ₑ^2) = ∫⁻ y, ‖F.toLp 2 (volume : Measure ℝ) y‖ₑ^2 := by
    apply lintegral_congr_ae
    filter_upwards [ax41_schwartz_coe F] with y hy
    rw [hy]
  rw [hu,hf,ax68_L2_square,ax68_L2_square,← ENNReal.ofReal_mul hM,
    ← ENNReal.ofReal_mul (mul_nonneg hM hM)] at h
  have hsq : ‖U.toLp 2 (volume : Measure ℝ)‖^2 ≤ (M*‖F.toLp 2 (volume : Measure ℝ)‖)^2 := by
    rw [mul_pow]
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (by simpa only [pow_two] using h)
  nlinarith [norm_nonneg (U.toLp 2 (volume : Measure ℝ)),mul_nonneg hM (norm_nonneg (F.toLp 2 (volume : Measure ℝ)))]

/-- Construct the actual bounded source solution; the constant is independent of support. -/
theorem ax68_gap_bounded_source (v : Lp ℂ ⊤ (volume : Measure ℝ))
    (V f g : ℝ → ℂ) (T E D : ℝ) (hv : (fun t => v t) =ᵐ[volume] V) (hT : 0<T)
    (hV : atSmooth V) (hp : Function.Periodic V T) (hf : atSmooth f) (hg : atSmooth g)
    (hfe : ∀ t, atL V f t=(E:ℂ)*f t) (hge : ∀ t, atL V g t=(E:ℂ)*g t)
    (hf0 : f 0=1) (hf1 : deriv f 0=0) (hg0 : g 0=0) (hg1 : deriv g 0=1)
    (hD : f T+deriv g T=(D:ℂ)) (hgap : 2 < |D|) :
    ∃ M : ℝ, 0≤M ∧ ∀ x : ax68Source, ∃ u : (ax40Schrodinger v).domain,
      ax40Schrodinger v u-(E:ℂ) • u.val=x.val ∧ ‖u.val‖≤M*‖x.val‖ := by
  obtain ⟨l,p,q,hl0,hl1,hpS,hqS,hpE,hqE,hpT,hqT,hW⟩ :=
    ax54_gap_bloch_pair V f g T E D hp hf hg hfe hge hf0 hf1 hg0 hg1 hD hgap
  obtain ⟨a,ha,heq,hep⟩ := ax54_gap_decay_rate T hT l hl0 hl1
  obtain ⟨A,hA,hAb⟩ := ax54_bloch_exp_bound p T (-a) l⁻¹ hT.ne' hpS.continuous hpT hep
  obtain ⟨B,hB,hBb⟩ := ax54_bloch_exp_bound q T a l hT.ne' hqS.continuous hqT heq
  let W := ax30Wronskian p q 0
  have hWc (t : ℝ) : ax30Wronskian p q t=W :=
    ax30_wronskian_constant V p q (E:ℂ) hpS hqS hpE hqE t 0
  have hb := ax54_green_exp_bound p q W a A B hA hB (fun t => by simpa only [neg_neg] using hAb t) hBb
  obtain ⟨M,hM,hr,hc⟩ := ax68_green_marginals p q W a (A*B/‖W‖) ha (by positivity) hb
  refine ⟨M,hM,?_⟩
  intro x
  obtain ⟨F,R,hR,hFx,hs⟩ := ax68_source_rep x
  let u := ax54GreenTrial p q F W (-R) R
  have hu : atSmooth u := ax67_green_smooth V p q F (E:ℂ) W (-R) R hV hpS hqS (F.smooth _) hpE hqE hWc hW
  obtain ⟨U,hU⟩ := ax67_schwartz_of_jet_tails u hu a R ha hR
    (ax67_green_jet_tails p q F W l T a R hT.ne' ha hR hpS hqS F.continuous hpT hqT hep heq hs)
  have he (t : ℝ) : atL V U t-(E:ℂ)*U t=F t := by
    rw [hU]
    exact ax54_green_trial_equation V p q F (E:ℂ) W (-R) R hpS hqS F.continuous hpE hqE hWc hW t
  have hK (t : ℝ) : U t=∫ y, ax54Green p q W t y*F y := by
    rw [hU]
    exact ax68_trial_integral p q F W R hR hpS.continuous hqS.continuous F.continuous hs t
  refine ⟨⟨U.toLp 2 (volume : Measure ℝ),ax40_schwartz_domain U⟩,?_,?_⟩
  · rw [← hFx]
    exact ax64_schwartz_forced_identity v V hv (E:ℂ) U F he
  · rw [← hFx]
    exact ax68_schwartz_kernel_bound _ (ax68_green_continuous p q W hpS.continuous hqS.continuous).measurable M hM hr hc U F hK

/-- The shifted operator is a linear map on the actual unbounded domain. -/
noncomputable def ax68Shift (v : Lp ℂ ⊤ (volume : Measure ℝ)) (E : ℂ) :
    (ax40Schrodinger v).domain →ₗ[ℂ] ax40L2 :=
  (ax40Schrodinger v).toFun-E • (ax40Schrodinger v).domain.subtype

/-- Dense solvability plus symmetry implies uniqueness at real energy. -/
theorem ax68_dense_shift_injective (v : Lp ℂ ⊤ (volume : Measure ℝ)) (E : ℝ)
    (hs : (ax40Schrodinger v).IsFormalAdjoint (ax40Schrodinger v))
    (hd : Dense ((ax68Shift v (E:ℂ)).range : Set ax40L2)) :
    Function.Injective (ax68Shift v (E:ℂ)) := by
  apply (LinearMap.ker_eq_bot).mp
  apply le_antisymm _ bot_le
  intro z hz
  have h0 : ax68Shift v (E:ℂ) z=0 := hz
  have hzA : ax40Schrodinger v z=(E:ℂ) • z.val := sub_eq_zero.mp h0
  have ho (w : (ax40Schrodinger v).domain) : inner ℂ z.val (ax68Shift v (E:ℂ) w)=0 := by
    change inner ℂ z.val (ax40Schrodinger v w-(E:ℂ) • w.val)=0
    rw [inner_sub_right,← hs z w,hzA,inner_smul_left,inner_smul_right]
    simp
  have hc : IsClosed {y : ax40L2 | inner ℂ z.val y=0} := isClosed_eq (by fun_prop) continuous_const
  have hsub : ((ax68Shift v (E:ℂ)).range : Set ax40L2) ⊆ {y : ax40L2 | inner ℂ z.val y=0} := by
    rintro y ⟨w,rfl⟩
    exact ho w
  have hself : inner ℂ z.val z.val=0 := closure_minimal hsub hc (hd z.val)
  have hval := inner_self_eq_zero.mp hself
  have hz0 : z = 0 := Subtype.ext hval
  subst z
  exact Submodule.zero_mem _

/-- The uniform bounded right solutions construct a linear inverse on the dense source space.
The verified closed-graph extension and symmetry then give the two-sided resolvent. -/
theorem ax68_bounded_source_resolvent (v : Lp ℂ ⊤ (volume : Measure ℝ)) (E : ℝ)
    (hv : ∀ᵐ x ∂(volume : Measure ℝ), (starRingEnd ℂ) (v x)=v x)
    (M : ℝ) (_hM : 0≤M)
    (hsol : ∀ x : ax68Source, ∃ u : (ax40Schrodinger v).domain,
      ax40Schrodinger v u-(E:ℂ) • u.val=x.val ∧ ‖u.val‖≤M*‖x.val‖) :
    ax54Resolvent v (E:ℂ) := by
  let S := ax68Shift v (E:ℂ)
  have hs := LinearPMap.adjoint_isFormalAdjoint (ax40_schrodinger_dense v)
  rw [LinearPMap.isSelfAdjoint_def.mp (ax40_schrodinger_selfadjoint v hv)] at hs
  have hd : Dense (S.range : Set ax40L2) := by
    apply ax68_source_dense.mono
    intro y hy
    obtain ⟨u,hu,_⟩ := hsol ⟨y,hy⟩
    exact ⟨u,hu⟩
  have hinj : Function.Injective S := ax68_dense_shift_injective v E hs hd
  choose U hU hnorm using hsol
  have hSU (x : ax68Source) : S (U x)=x.val := hU x
  let B : ax68Source →ₗ[ℂ] ax40L2 := {
    toFun := fun x => (U x).val
    map_add' := by
      intro x y
      have h : U (x+y)=U x+U y := by
        apply hinj
        rw [hSU,map_add,hSU,hSU]
        rfl
      exact congrArg Subtype.val h
    map_smul' := by
      intro c x
      have h : U (c • x)=c • U x := by
        apply hinj
        rw [hSU,map_smul,hSU]
        rfl
      exact congrArg Subtype.val h }
  let R := B.mkContinuous M (fun x => hnorm x)
  have hdom (x : ax68Source) : R x ∈ (ax40Schrodinger v).domain := (U x).property
  have hr (x : ax68Source) : ax40Schrodinger v ⟨R x,hdom x⟩-(E:ℂ) • R x=x.val := hU x
  exact ax64_extend_core_right_inverse v E hv hs ax68Source ax68_source_dense R hdom hr

/-- Full resolvent in every genuine real monodromy gap. -/
theorem ax68_gap_resolvent (v : Lp ℂ ⊤ (volume : Measure ℝ))
    (V f g : ℝ → ℂ) (T E D : ℝ) (hv : (fun t => v t) =ᵐ[volume] V)
    (hreal : ∀ᵐ x ∂(volume : Measure ℝ), (starRingEnd ℂ) (v x)=v x) (hT : 0<T)
    (hV : atSmooth V) (hp : Function.Periodic V T) (hf : atSmooth f) (hg : atSmooth g)
    (hfe : ∀ t, atL V f t=(E:ℂ)*f t) (hge : ∀ t, atL V g t=(E:ℂ)*g t)
    (hf0 : f 0=1) (hf1 : deriv f 0=0) (hg0 : g 0=0) (hg1 : deriv g 0=1)
    (hD : f T+deriv g T=(D:ℂ)) (hgap : 2 < |D|) : ax54Resolvent v (E:ℂ) := by
  obtain ⟨M,hM,hsol⟩ := ax68_gap_bounded_source v V f g T E D hv hT hV hp hf hg hfe hge hf0 hf1 hg0 hg1 hD hgap
  exact ax68_bounded_source_resolvent v E hreal M hM hsol

/-- Both inclusions of the real Floquet spectral identity for the exact whole-line operator. -/
theorem ax68_real_floquet (v : Lp ℂ ⊤ (volume : Measure ℝ))
    (V f g : ℝ → ℂ) (T E D : ℝ) (hv : (fun t => v t) =ᵐ[volume] V)
    (hreal : ∀ᵐ x ∂(volume : Measure ℝ), (starRingEnd ℂ) (v x)=v x) (hT : 0<T)
    (hV : atSmooth V) (hp : Function.Periodic V T) (hf : atSmooth f) (hg : atSmooth g)
    (hfe : ∀ t, atL V f t=(E:ℂ)*f t) (hge : ∀ t, atL V g t=(E:ℂ)*g t)
    (hf0 : f 0=1) (hf1 : deriv f 0=0) (hg0 : g 0=0) (hg1 : deriv g 0=1)
    (hD : f T+deriv g T=(D:ℂ)) :
    (E:ℂ) ∈ ax54Spectrum v ↔ |D|≤2 := by
  constructor
  · intro hs
    by_contra! hg'
    exact hs (ax68_gap_resolvent v V f g T E D hv hreal hT hV hp hf hg hfe hge hf0 hf1 hg0 hg1 hD hg')
  · exact ax54_band_subset_spectrum v V f g hv T hT.ne' E D hp hf hg hfe hge hf0 hf1 hg0 hg1 hD

end AX68Resolvent
end EBP

#print axioms EBP.ax68_source_dense
#print axioms EBP.ax68_source_rep
#print axioms EBP.ax73_exp_right_integrable
#print axioms EBP.ax73_exp_right_value
#print axioms EBP.ax73_exp_left_integrable
#print axioms EBP.ax73_exp_left_value
#print axioms EBP.ax68_exp_integral
#print axioms EBP.ax68_green_continuous
#print axioms EBP.ax68_green_symm
#print axioms EBP.ax68_green_marginals
#print axioms EBP.ax68_half_integrals
#print axioms EBP.ax68_trial_integral
#print axioms EBP.ax68_L2_square
#print axioms EBP.ax68_schwartz_kernel_bound
#print axioms EBP.ax68_gap_bounded_source
#print axioms EBP.ax68_dense_shift_injective
#print axioms EBP.ax68_bounded_source_resolvent
#print axioms EBP.ax68_gap_resolvent
#print axioms EBP.ax68_real_floquet


/-! AX76: independent analytic and graph-theoretic completion package.
Generic proofs adapted from the supplied SAPHillSpectralCompletion source,
not imported from SAP. The specific EBP spectral classification and
high-energy ODE estimates remain separate from these generic lemmas. -/
namespace EBP
namespace AX76
open Set Filter MeasureTheory Polynomial
open scoped Topology MeasureTheory Polynomial NNReal LinearPMap InnerProductSpace

theorem ax76_complex_norm_square (z : ℂ) : ‖z‖^2=z.re^2+z.im^2 := by
  rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sq_sqrt (by positivity)]

theorem ax76_entire_dslope (f : ℂ → ℂ) (hf : ∀ z, AnalyticAt ℂ f z) (a : ℂ) :
    ∀ z, AnalyticAt ℂ (dslope f a) z := by
  have hd : DifferentiableOn ℂ f (Set.univ : Set ℂ) := fun z _ => (hf z).differentiableAt.differentiableWithinAt
  have hb := (Complex.differentiableOn_dslope (show (Set.univ : Set ℂ) ∈ 𝓝 a from univ_mem)).2 hd
  have hc : Differentiable ℂ (dslope f a) := fun z =>
    (hb z (Set.mem_univ z)).differentiableAt univ_mem
  exact hc.analyticAt

theorem ax76_entire_linear_factor (f : ℂ → ℂ) (hf : ∀ z, AnalyticAt ℂ f z)
    (a : ℂ) (ha : f a = 0) :
    ∃ g : ℂ → ℂ, (∀ z, AnalyticAt ℂ g z) ∧ g a = deriv f a ∧
      ∀ z, f z=(z-a)*g z := by
  refine ⟨dslope f a,ax76_entire_dslope f hf a,dslope_same f a,?_⟩
  intro z
  simpa only [ha,sub_zero,smul_eq_mul] using (sub_smul_dslope f a z).symm

theorem ax76_cancel_power_centre (f g : ℂ → ℂ) (a : ℂ) (n : ℕ)
    (hf : ContinuousAt f a) (hg : ContinuousAt g a)
    (he : ∀ z, (z-a)^n*f z=(z-a)^n*g z) : f a=g a := by
  have heq : f =ᶠ[𝓝[≠] a] g := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hn : z≠a := by simpa using hz
    exact mul_left_cancel₀ (pow_ne_zero n (sub_ne_zero.mpr hn)) (he z)
  have ht : Tendsto f (𝓝[≠] a) (𝓝 (f a)) := hf.mono_left nhdsWithin_le_nhds
  have ht' : Tendsto g (𝓝[≠] a) (𝓝 (g a)) := hg.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique ht (ht'.congr' heq.symm)

theorem ax76_entire_quadratic_factor (f K : ℂ → ℂ) (a : ℂ)
    (hf : ∀ z, AnalyticAt ℂ f z) (hK : Continuous K)
    (he : ∀ z, f z=(z-a)^2*K z) :
    ∀ z, AnalyticAt ℂ K z := by
  have h0 : f a=0 := by rw [he]; simp
  obtain ⟨g,hg,_,hfg⟩ := ax76_entire_linear_factor f hf a h0
  have hprod : ∀ z, (z-a)*g z=(z-a)*((z-a)*K z) := by
    intro z
    rw [← hfg,he]
    ring
  have hprod' : ∀ z, (z-a)^1*g z=(z-a)^1*((z-a)*K z) := by
    simpa only [pow_one] using hprod
  have hg0 : g a=0 := by
    have hc := ax76_cancel_power_centre g (fun z => (z-a)*K z) a 1 (hg a).continuousAt
      ((continuous_id.sub continuous_const).mul hK).continuousAt hprod'
    simpa using hc
  obtain ⟨j,hj,_,hgj⟩ := ax76_entire_linear_factor g hg a hg0
  have hh : ∀ z, (z-a)^2*j z=(z-a)^2*K z := by
    intro z
    calc
      (z-a)^2*j z=(z-a)*g z := by rw [hgj]; ring
      _=f z := (hfg z).symm
      _=_ := he z
  have heq : j=K := by
    funext z
    by_cases hz : z=a
    · subst z
      exact ax76_cancel_power_centre j K a 2 (hj a).continuousAt hK.continuousAt hh
    · exact mul_left_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr hz)) (hh z)
  rw [← heq]
  exact hj

theorem ax76_resonance_quotient_local (D Q R K V : ℂ → ℂ) (a : ℂ)
    (hK : AnalyticAt ℂ K a) (hV : AnalyticAt ℂ V a) (hR : AnalyticAt ℂ R a)
    (hn : K a≠0) (hD : ∀ z, D z=(z-a)^2*K z)
    (hQ : ∀ z, Q z=(z-a)*V z) :
    ∃ U : ℂ → ℂ, AnalyticAt ℂ U a ∧ ∀ z, D z≠0 → U z=R z*(Q z)^2/D z := by
  refine ⟨fun z => R z*(V z)^2/K z, (hR.mul (hV.pow 2)).div hK hn, ?_⟩
  intro z hz
  have hd := hD z
  have hk : K z≠0 := by intro h; apply hz; rw [hd,h,mul_zero]
  have ha : z-a≠0 := by intro h; apply hz; rw [hd,h]; simp
  rw [hD,hQ]
  field_simp

theorem ax76_entire_factor_isolated (D K : ℂ → ℂ) (a : ℂ) (n : ℕ)
    (hK : ContinuousAt K a) (hn : K a≠0) (he : ∀ z, D z=(z-a)^n*K z) :
    ∀ᶠ z in 𝓝 a, z=a ∨ D z≠0 := by
  have hnear : ∀ᶠ z in 𝓝 a, K z≠0 :=
    hK (isOpen_ne.mem_nhds hn)
  filter_upwards [hnear] with z hz
  by_cases h : z=a
  · exact Or.inl h
  · exact Or.inr (by rw [he]; exact mul_ne_zero (pow_ne_zero n (sub_ne_zero.mpr h)) hz)

noncomputable def ax76ComplexEndpointProduct (A : Finset ℝ) (z : ℂ) : ℂ :=
  ∏ e ∈ A, (z-(e:ℂ))

theorem ax76_complex_endpoint_product_entire (A : Finset ℝ) (a : ℂ) :
    AnalyticAt ℂ (ax76ComplexEndpointProduct A) a := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    have heq : ax76ComplexEndpointProduct ∅ = fun _ : ℂ => (1:ℂ) := by
      funext z
      simp [ax76ComplexEndpointProduct]
    rw [heq]
    exact analyticAt_const
  | @insert e A he ih =>
    have hlin : AnalyticAt ℂ (fun z : ℂ => z-(e:ℂ)) a := analyticAt_id.sub analyticAt_const
    have heq : ax76ComplexEndpointProduct (insert e A) =
        fun z => (z-(e:ℂ))*ax76ComplexEndpointProduct A z := by
      funext z
      simp only [ax76ComplexEndpointProduct,Finset.prod_insert he]
    rw [heq]
    exact hlin.mul ih

theorem ax76_complex_endpoint_product_zero_iff (A : Finset ℝ) (z : ℂ) :
    ax76ComplexEndpointProduct A z=0 ↔ ∃ e ∈ A, z=(e:ℂ) := by
  classical
  unfold ax76ComplexEndpointProduct
  rw [Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨e,he,hz⟩
    exact ⟨e,he,sub_eq_zero.mp hz⟩
  · rintro ⟨e,he,hz⟩
    exact ⟨e,he,sub_eq_zero.mpr hz⟩

theorem ax76_complex_endpoint_product_simple_factor (A : Finset ℝ) (e : ℝ) (he : e∈A) :
    ∃ V : ℂ → ℂ, (∀ z, AnalyticAt ℂ V z) ∧ V (e:ℂ)≠0 ∧
      ∀ z, ax76ComplexEndpointProduct A z=(z-(e:ℂ))*V z := by
  classical
  refine ⟨ax76ComplexEndpointProduct (A.erase e),ax76_complex_endpoint_product_entire _,?_,?_⟩
  · intro h
    obtain ⟨f,hf,hfe⟩ := (ax76_complex_endpoint_product_zero_iff _ _).1 h
    have h : e=f := by exact_mod_cast hfe
    subst f
    exact (Finset.notMem_erase e A) hf
  · intro z
    have hA : insert e (A.erase e)=A := Finset.insert_erase he
    conv_lhs => rw [← hA]
    simp only [ax76ComplexEndpointProduct,Finset.prod_insert (Finset.notMem_erase e A)]

theorem ax76_simple_edge_quotient_local (D Q R K V : ℂ → ℂ) (a : ℂ)
    (hK : AnalyticAt ℂ K a) (hQ : AnalyticAt ℂ Q a) (hV : AnalyticAt ℂ V a)
    (hn : K a≠0) (hD : ∀ z, D z=(z-a)*K z)
    (hR : ∀ z, R z=(z-a)*V z) :
    ∃ U : ℂ → ℂ, AnalyticAt ℂ U a ∧ ∀ z, D z≠0 → U z=R z*(Q z)^2/D z := by
  refine ⟨fun z => V z*(Q z)^2/K z,(hV.mul (hQ.pow 2)).div hK hn,?_⟩
  intro z hz
  have hk : K z≠0 := by intro h; apply hz; rw [hD,h,mul_zero]
  have ha : z-a≠0 := by intro h; apply hz; rw [hD,h,zero_mul]
  rw [hD,hR]
  field_simp

theorem ax76_glue_analytic_quotient (D N : ℂ → ℂ)
    (hi : ∀ a, ∀ᶠ z in 𝓝 a, z=a ∨ D z≠0)
    (hl : ∀ a, ∃ V : ℂ → ℂ, AnalyticAt ℂ V a ∧ ∀ z, D z≠0 → V z=N z/D z) :
    ∃ U : ℂ → ℂ, (∀ a, AnalyticAt ℂ U a) ∧ ∀ z, D z≠0 → U z=N z/D z := by
  classical
  choose V hV he using hl
  refine ⟨fun z => V z z,?_,fun z hz => he z z hz⟩
  intro a
  apply (hV a).congr
  filter_upwards [hi a] with z hz
  rcases hz with h|h
  · subst z
    rfl
  · exact (he a z h).trans (he z z h).symm

theorem ax76_analytic_quotient_unique (D N U V : ℂ → ℂ)
    (hi : ∀ a, ∀ᶠ z in 𝓝 a, z=a ∨ D z≠0)
    (hU : Continuous U) (hV : Continuous V)
    (hu : ∀ z, D z≠0 → U z=N z/D z)
    (hv : ∀ z, D z≠0 → V z=N z/D z) : U=V := by
  funext a
  have he : U =ᶠ[𝓝[≠] a] V := by
    filter_upwards [(hi a).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hn
    have hne : z≠a := hn
    exact (hu z (hz.resolve_left hne)).trans (hv z (hz.resolve_left hne)).symm
  exact tendsto_nhds_unique (hU.continuousAt.mono_left nhdsWithin_le_nhds)
    ((hV.continuousAt.mono_left nhdsWithin_le_nhds).congr' he.symm)

theorem ax76_analytic_quotient_identity (D N U : ℂ → ℂ)
    (hi : ∀ a, ∀ᶠ z in 𝓝 a, z=a ∨ D z≠0)
    (hD : Continuous D) (hN : Continuous N) (hU : Continuous U)
    (hu : ∀ z, D z≠0 → U z=N z/D z) : ∀ z, D z*U z=N z := by
  intro a
  have he : (fun z => D z*U z) =ᶠ[𝓝[≠] a] N := by
    filter_upwards [(hi a).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hn
    have hne : z≠a := hn
    have hd := hz.resolve_left hne
    change D z*U z=N z
    rw [hu z hd]
    field_simp
  exact tendsto_nhds_unique ((hD.mul hU).continuousAt.mono_left nhdsWithin_le_nhds)
    ((hN.continuousAt.mono_left nhdsWithin_le_nhds).congr' he.symm)

theorem ax76_entire_simple_zero_factor (f : ℂ → ℂ) (hf : ∀ z, AnalyticAt ℂ f z)
    (a : ℂ) (ha : f a=0) (v : ℂ) (hv : v≠0) (hd : HasDerivAt f v a) :
    ∃ g : ℂ → ℂ, (∀ z, AnalyticAt ℂ g z) ∧ g a≠0 ∧ ∀ z, f z=(z-a)*g z := by
  obtain ⟨g,hg,he,hf'⟩ := ax76_entire_linear_factor f hf a ha
  exact ⟨g,hg,by rwa [he,hd.deriv],hf'⟩

theorem ax76_reduced_square_cancel_centre (D R Q U K V : ℂ → ℂ) (a : ℂ)
    (hK : ContinuousAt K a) (hV : ContinuousAt V a) (hR : ContinuousAt R a)
    (hU : ContinuousAt U a) (hD : ∀ z, D z=(z-a)^2*K z)
    (hQ : ∀ z, Q z=(z-a)*V z) (he : ∀ z, D z*U z=R z*(Q z)^2) :
    K a*U a=R a*(V a)^2 := by
  apply ax76_cancel_power_centre (fun z => K z*U z) (fun z => R z*(V z)^2) a 2
    (hK.mul hU) (hR.mul (hV.pow 2))
  intro z
  have hh := he z
  rw [hD,hQ] at hh
  linear_combination hh

theorem ax76_reduced_square_simple_edge_centre (D R Q U K V : ℂ → ℂ) (a : ℂ)
    (hK : ContinuousAt K a) (hV : ContinuousAt V a) (hQ : ContinuousAt Q a)
    (hU : ContinuousAt U a) (hD : ∀ z, D z=(z-a)*K z)
    (hR : ∀ z, R z=(z-a)*V z) (he : ∀ z, D z*U z=R z*(Q z)^2) :
    K a*U a=V a*(Q a)^2 := by
  apply ax76_cancel_power_centre (fun z => K z*U z) (fun z => V z*(Q z)^2) a 1
    (hK.mul hU) (hV.mul (hQ.pow 2))
  intro z
  have hh := he z
  rw [hD,hR] at hh
  simpa only [pow_one,mul_assoc] using hh

theorem ax76_contour_sine_square (z : ℂ) :
    ‖Complex.sin z‖^2 = Real.sin z.re^2 + Real.sinh z.im^2 := by
  have hr : (Complex.sin z).re = Real.sin z.re * Real.cosh z.im := by
    rw [Complex.sin_eq]
    simp [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh,
      ← Complex.ofReal_sinh, Complex.mul_re, Complex.add_re]
  have hi : (Complex.sin z).im = Real.cos z.re * Real.sinh z.im := by
    rw [Complex.sin_eq]
    simp [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh,
      ← Complex.ofReal_sinh, Complex.mul_re, Complex.mul_im, Complex.add_im]
  rw [ax76_complex_norm_square,hr,hi]
  simp only [mul_pow, Real.cosh_sq]
  have h := Real.sin_sq_add_cos_sq z.re
  linear_combination (Real.sinh z.im)^2*h

theorem ax76_contour_sinh_abs_square (y : ℝ) :
    Real.sinh y^2 = Real.sinh |y|^2 := by
  rcases le_total 0 y with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, Real.sinh_neg]; ring

theorem ax76_contour_large_imag (z : ℂ) (h : 1 ≤ |z.im|) :
    Real.exp |z.im| / 4 ≤ ‖Complex.sin z‖ := by
  have he : 2 ≤ Real.exp |z.im| := by
    have hh := Real.add_one_le_exp |z.im|
    linarith
  have hn : Real.exp (-|z.im|) ≤ 1 := by
    calc
      _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  have hs : Real.exp |z.im| / 4 ≤ Real.sinh |z.im| := by
    rw [Real.sinh_eq]
    linarith
  have hsq := ax76_contour_sine_square z
  rw [ax76_contour_sinh_abs_square] at hsq
  have hh : Real.sinh |z.im| ≤ ‖Complex.sin z‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    nlinarith [sq_nonneg (Real.sin z.re)]
  exact hs.trans hh

noncomputable def ax76ContourRadius (n : ℕ) : ℝ :=
  Real.pi/2+(n:ℝ)*(2*Real.pi)

theorem ax76_contour_radius_cofinal (M : ℝ) : ∃ n : ℕ, M ≤ ax76ContourRadius n := by
  obtain ⟨n,hn⟩ := exists_nat_gt (M/(2*Real.pi))
  refine ⟨n,?_⟩
  have h := (div_lt_iff₀ (show 0 < 2*Real.pi by positivity)).mp hn
  unfold ax76ContourRadius
  linarith [Real.pi_pos]

theorem ax76_contour_radius_sine (n : ℕ) (d : ℝ) :
    Real.sin (ax76ContourRadius n-d) = Real.cos d := by
  unfold ax76ContourRadius
  rw [show Real.pi/2+(n:ℝ)*(2*Real.pi)-d = (Real.pi/2-d)+(n:ℝ)*(2*Real.pi) by ring,
    Real.sin_add_nat_mul_two_pi, Real.sin_sub, Real.sin_pi_div_two, Real.cos_pi_div_two]
  ring

theorem ax76_contour_real_deficit (z : ℂ) (r : ℝ) (hr : ‖z‖=r)
    (hr1 : 1≤r) (hi : |z.im|≤1) :
    0 ≤ r-|z.re| ∧ r-|z.re| ≤ 1/r := by
  have hx := Complex.abs_re_le_norm z
  rw [hr] at hx
  have hs := ax76_complex_norm_square z
  rw [hr,← sq_abs z.re,← sq_abs z.im] at hs
  have h1 : |z.im|^2≤1 := by nlinarith [abs_nonneg z.im]
  have h2 : (r-|z.re|)*r ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (abs_nonneg z.re)]
  exact ⟨sub_nonneg.mpr hx,(le_div_iff₀ (by linarith : 0<r)).2 h2⟩

theorem ax76_contour_uniform_sine : ∃ c : ℝ, 0<c ∧ ∃ R : ℝ, 1≤R ∧
    ∀ n : ℕ, R≤ax76ContourRadius n → ∀ z : ℂ, ‖z‖=ax76ContourRadius n →
      c*Real.exp |z.im| ≤ ‖Complex.sin z‖ := by
  have hc : ContinuousAt Real.cos 0 := Real.continuous_cos.continuousAt
  have he : ∀ᶠ d : ℝ in 𝓝 0, (1/2:ℝ)<Real.cos d :=
    hc ((isOpen_lt continuous_const continuous_id).mem_nhds (by norm_num : (1/2:ℝ)<Real.cos 0))
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp he
  let c := min (1/4:ℝ) (1/(2*Real.exp 1))
  let R := max 1 (2/ε)
  refine ⟨c,lt_min (by norm_num) (by positivity),R,le_max_left _ _,?_⟩
  intro n hn z hz
  by_cases hi : 1≤|z.im|
  · calc
      _ ≤ (1/4:ℝ)*Real.exp |z.im| := mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le
      _ = Real.exp |z.im|/4 := by ring
      _ ≤ _ := ax76_contour_large_imag z hi
  · let r := ax76ContourRadius n
    have hr1 : 1≤r := (le_max_left _ _).trans hn
    have hd := ax76_contour_real_deficit z r hz hr1 (le_of_lt (lt_of_not_ge hi))
    have hr2 : 2/ε≤r := (le_max_right _ _).trans hn
    have hprod := (div_le_iff₀ hε).1 hr2
    have hsmall : r-|z.re|<ε := by
      have hh : 1/r<ε := (div_lt_iff₀ (by linarith : 0<r)).2 (by nlinarith)
      exact lt_of_le_of_lt hd.2 hh
    have hmem : r-|z.re| ∈ Metric.ball (0:ℝ) ε := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hd.1]
      exact hsmall
    have hcos : (1/2:ℝ)<Real.cos (r-|z.re|) := hball hmem
    have hsin : Real.sin |z.re| = Real.cos (r-|z.re|) := by
      have h := ax76_contour_radius_sine n (r-|z.re|)
      change Real.sin (r-(r-|z.re|)) = _ at h
      simpa only [sub_sub_cancel] using h
    have habs : |Real.sin z.re| = Real.sin |z.re| := by
      rcases le_total 0 z.re with h|h
      · rw [abs_of_nonneg h] at hsin hcos
        have hpos : 0 < Real.sin z.re := by linarith only [hsin,hcos]
        rw [abs_of_nonneg h,abs_of_pos hpos]
      · rw [abs_of_nonpos h,Real.sin_neg] at hsin
        rw [abs_of_nonpos h] at hcos
        have hneg : Real.sin z.re < 0 := by linarith only [hsin,hcos]
        rw [abs_of_neg hneg,abs_of_nonpos h,Real.sin_neg]
    have hnorm : |Real.sin z.re|≤‖Complex.sin z‖ := by
      apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [sq_abs,ax76_contour_sine_square]
      nlinarith [sq_nonneg (Real.sinh z.im)]
    have hexp : Real.exp |z.im|≤Real.exp 1 := Real.exp_le_exp.mpr (le_of_lt (lt_of_not_ge hi))
    calc
      _ ≤ (1/(2*Real.exp 1))*Real.exp |z.im| := mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le
      _ ≤ (1/(2*Real.exp 1))*Real.exp 1 := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = 1/2 := by field_simp
      _ ≤ _ := by rw [habs,hsin] at hnorm; linarith

theorem ax76_entire_polynomial_of_circle_growth (n : ℕ) (f : ℂ → ℂ)
    (hf : ∀ z, AnalyticAt ℂ f z) (C : ℝ) (hC : 0≤C)
    (hg : ∀ M : ℝ, ∃ r : ℝ, max 1 M≤r ∧ ∀ z : ℂ, ‖z‖=r → ‖f z‖≤C*r^n) :
    ∃ P : Polynomial ℂ, ∀ z, f z=P.eval z := by
  induction n generalizing f C with
  | zero =>
    have hb (z : ℂ) : ‖f z‖≤C := by
      obtain ⟨r,hr,hs⟩ := hg (‖z‖+1)
      have hr0 : 0<r := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hr)
      have hd : DiffContOnCl ℂ f (Metric.ball (0:ℂ) r) :=
        (show DifferentiableOn ℂ f (closure (Metric.ball (0:ℂ) r)) from
          fun a _ => (hf a).differentiableAt.differentiableWithinAt).diffContOnCl
      apply Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hd
      · intro a ha
        change a ∈ closure (Metric.ball (0:ℂ) r) \ interior (Metric.ball (0:ℂ) r) at ha
        have hsub : closure (Metric.ball (0:ℂ) r) ⊆ Metric.closedBall (0:ℂ) r :=
          closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
        have hle : ‖a‖ ≤ r := by
          have h := hsub ha.1
          simpa only [Metric.mem_closedBall,dist_zero_right] using h
        have hge : r ≤ ‖a‖ := by
          apply le_of_not_gt
          intro h
          apply ha.2
          rw [Metric.isOpen_ball.interior_eq]
          simpa only [Metric.mem_ball,dist_zero_right] using h
        simpa using hs a (le_antisymm hle hge)
      · apply subset_closure
        rw [Metric.mem_ball,dist_zero_right]
        have h := (le_max_right 1 (‖z‖+1)).trans hr
        linarith
    have hbd : Bornology.IsBounded (Set.range f) := by
      have hball : Bornology.IsBounded (Metric.closedBall (0:ℂ) C) := Metric.isBounded_closedBall
      apply hball.subset
      rintro _ ⟨z,rfl⟩
      simpa only [Metric.mem_closedBall,dist_zero_right] using hb z
    have hd : Differentiable ℂ f := fun z => (hf z).differentiableAt
    exact ⟨Polynomial.C (f 0),fun z => by simpa using hd.apply_eq_apply_of_bounded hbd z 0⟩
  | succ n ih =>
    let g := dslope f 0
    have ha := ax76_entire_dslope f hf 0
    have he (z : ℂ) : f z-f 0=z*g z := by
      simpa [g,smul_eq_mul] using (sub_smul_dslope f 0 z).symm
    have hg' : ∀ M : ℝ, ∃ r : ℝ, max 1 M≤r ∧ ∀ z : ℂ, ‖z‖=r →
        ‖g z‖≤(C+‖f 0‖)*r^n := by
      intro M
      obtain ⟨r,hr,hs⟩ := hg M
      refine ⟨r,hr,?_⟩
      intro z hz
      have hr1 : 1≤r := (le_max_left _ _).trans hr
      have hr0 : 0<r := by linarith
      have hh := norm_sub_le (f z) (f 0)
      rw [he,norm_mul,hz] at hh
      have hp : 1≤r^(n+1) := one_le_pow₀ hr1
      have hc := mul_le_mul_of_nonneg_left hp (norm_nonneg (f 0))
      apply (le_of_mul_le_mul_left _ hr0)
      calc
        r*‖g z‖ ≤ ‖f z‖+‖f 0‖ := hh
        _ ≤ C*r^(n+1)+‖f 0‖ := add_le_add_left (hs z hz) _
        _ ≤ C*r^(n+1)+‖f 0‖*r^(n+1) := by linarith only [hc]
        _ = r*((C+‖f 0‖)*r^n) := by rw [pow_succ]; ring
    obtain ⟨P,hP⟩ := ih g ha (C+‖f 0‖) (add_nonneg hC (norm_nonneg _)) hg'
    refine ⟨Polynomial.C (f 0)+Polynomial.X*P,?_⟩
    intro z
    simp only [Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_X,← hP]
    linear_combination he z

theorem ax76_contour_endpoint_growth (A : Finset ℝ) : ∃ C : ℝ, 0<C ∧
    ∀ z : ℂ, 1≤‖z‖ → ‖ax76ComplexEndpointProduct A z‖≤C*‖z‖^A.card := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    exact ⟨1,by norm_num,by intro z _; simp [ax76ComplexEndpointProduct]⟩
  | @insert a A ha ih =>
    obtain ⟨C,hC,hb⟩ := ih
    refine ⟨(1+|a|)*C,by positivity,?_⟩
    intro z hz
    have h1 : ‖z-(a:ℂ)‖≤(1+|a|)*‖z‖ := by
      have h := norm_sub_le z (a:ℂ)
      rw [Complex.norm_real,Real.norm_eq_abs] at h
      nlinarith [mul_nonneg (abs_nonneg a) (sub_nonneg.mpr hz)]
    rw [ax76ComplexEndpointProduct,Finset.prod_insert ha,norm_mul,Finset.card_insert_of_notMem ha]
    change ‖z-(a:ℂ)‖*‖ax76ComplexEndpointProduct A z‖≤_
    calc
      _ ≤ ((1+|a|)*‖z‖)*(C*‖z‖^A.card) :=
        mul_le_mul h1 (hb z hz) (norm_nonneg _) (by positivity)
      _ = _ := by rw [pow_succ]; ring

def AX76ExactDoubleZero (f : ℂ → ℂ) (a : ℂ) : Prop :=
  ∃ K : ℂ → ℂ, ContinuousAt K a ∧ K a ≠ 0 ∧
    ∀ᶠ z in 𝓝 a, f z = (z-a)^2*K z

theorem ax76_punctured_continuous_eq (f g : ℂ → ℂ) (a : ℂ)
    (hf : ContinuousAt f a) (hg : ContinuousAt g a)
    (he : f =ᶠ[𝓝[≠] a] g) : f a=g a := by
  exact tendsto_nhds_unique (hf.mono_left nhdsWithin_le_nhds)
    ((hg.mono_left nhdsWithin_le_nhds).congr' he.symm)

theorem ax76_exact_double_zero_value {f : ℂ → ℂ} {a : ℂ}
    (h : AX76ExactDoubleZero f a) : f a=0 := by
  obtain ⟨K,_,_,he⟩ := h
  have ha := mem_of_mem_nhds he
  simpa using ha

theorem ax76_exact_double_zero_isolated {f : ℂ → ℂ} {a : ℂ}
    (h : AX76ExactDoubleZero f a) : ∀ᶠ z in 𝓝 a, z=a ∨ f z≠0 := by
  obtain ⟨K,hK,hn,he⟩ := h
  filter_upwards [he,hK (isOpen_ne.mem_nhds hn)] with z hz hk
  by_cases hza : z=a
  · exact Or.inl hza
  · exact Or.inr (by rw [hz]; exact mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hza)) hk)

theorem ax76_exact_double_zero_factor_unique {f K V : ℂ → ℂ} {a : ℂ}
    (hK : ContinuousAt K a) (hV : ContinuousAt V a)
    (he : ∀ᶠ z in 𝓝 a, f z=(z-a)^2*K z)
    (hv : ∀ᶠ z in 𝓝 a, f z=(z-a)^2*V z) : K a=V a := by
  apply ax76_punctured_continuous_eq K V a hK hV
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,hv.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with z hz hw hza
  exact mul_left_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr (show z≠a from hza))) (hz.symm.trans hw)

theorem ax76_cancel_linear_everywhere (f g : ℂ → ℂ) (a : ℂ)
    (hf : ContinuousAt f a) (hg : ContinuousAt g a)
    (h : ∀ z, (z-a)*f z=(z-a)*g z) : ∀ z, f z=g z := by
  intro z
  by_cases hz : z=a
  · subst z
    exact ax76_cancel_power_centre f g a 1 hf hg (by simpa only [pow_one] using h)
  · exact mul_left_cancel₀ (sub_ne_zero.mpr hz) (h z)

theorem ax76_exact_double_zero_of_quotient (D R Q U : ℂ → ℂ) (a : ℂ)
    (hD : ContinuousAt D a) (hR : ContinuousAt R a)
    (hnD : D a≠0) (hnR : R a≠0)
    (V : ℂ → ℂ) (hV : ContinuousAt V a) (hnV : V a≠0)
    (hQ : ∀ z, Q z=(z-a)*V z)
    (he : ∀ z, D z*U z=R z*(Q z)^2) : AX76ExactDoubleZero U a := by
  refine ⟨fun z => R z*(V z)^2/D z,(hR.mul (hV.pow 2)).div hD hnD,
    div_ne_zero (mul_ne_zero hnR (pow_ne_zero 2 hnV)) hnD,?_⟩
  filter_upwards [hD (isOpen_ne.mem_nhds hnD)] with z hz
  have h := he z
  rw [hQ] at h
  calc
    U z = (R z*((z-a)*V z)^2)/D z := (eq_div_iff hz).2 (by linear_combination h)
    _ = (z-a)^2*(R z*(V z)^2/D z) := by ring

theorem ax76_exact_double_zero_at_simple_edge (D R Q U K V W : ℂ → ℂ) (a : ℂ)
    (hK : ContinuousAt K a) (hV : ContinuousAt V a) (hQ : ContinuousAt Q a)
    (hU : ContinuousAt U a) (hW : ContinuousAt W a)
    (hnK : K a≠0) (hnV : V a≠0) (hnW : W a≠0)
    (hd : ∀ z, D z=(z-a)*K z) (hr : ∀ z, R z=(z-a)*V z)
    (hq : ∀ z, Q z=(z-a)*W z) (he : ∀ z, D z*U z=R z*(Q z)^2) :
    AX76ExactDoubleZero U a := by
  have hh : ∀ z, K z*U z=V z*(Q z)^2 := by
    apply ax76_cancel_linear_everywhere (fun z => K z*U z) (fun z => V z*(Q z)^2) a
      (hK.mul hU) (hV.mul (hQ.pow 2))
    intro z
    have h := he z
    rw [hd,hr] at h
    simpa only [mul_assoc] using h
  exact ax76_exact_double_zero_of_quotient K V Q U a hK hV hnK hnV W hW hnW hq hh

theorem ax76_complex_polynomial_eval_ext (P Q : Polynomial ℂ)
    (h : ∀ z : ℂ, P.eval z=Q.eval z) : P=Q := by
  apply sub_eq_zero.mp
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply (Set.infinite_univ : (Set.univ : Set ℂ).Infinite).mono
  intro z _
  change (P-Q).eval z=0
  rw [Polynomial.eval_sub,h z,sub_self]

theorem ax76_complex_polynomial_root_division (P : Polynomial ℂ) (a : ℂ)
    (h : P.eval a=0) : ∃ Q : Polynomial ℂ, P=(Polynomial.X-C a)*Q := by
  exact Polynomial.dvd_iff_isRoot.mpr h

theorem ax76_complex_polynomial_linear_eval (P Q : Polynomial ℂ) (a : ℂ)
    (h : P=(Polynomial.X-C a)*Q) : ∀ z : ℂ, P.eval z=(z-a)*Q.eval z := by
  intro z
  rw [h]
  simp only [Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]

theorem ax76_complex_polynomial_double_division (P : Polynomial ℂ) (a : ℂ)
    (h : AX76ExactDoubleZero (fun z => P.eval z) a) :
    ∃ Q : Polynomial ℂ, P=(Polynomial.X-C a)^2*Q ∧ Q.eval a≠0 := by
  have ha := ax76_exact_double_zero_value h
  obtain ⟨K,hK,hnK,he⟩ := h
  obtain ⟨P1,hP1⟩ := ax76_complex_polynomial_root_division P a ha
  have h1 := ax76_complex_polynomial_linear_eval P P1 a hP1
  have h1e : (fun z => P1.eval z) =ᶠ[𝓝[≠] a] (fun z => (z-a)*K z) := by
    filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hza
    apply mul_left_cancel₀ (sub_ne_zero.mpr (show z≠a from hza))
    calc
      (z-a)*P1.eval z=P.eval z := (h1 z).symm
      _=(z-a)^2*K z := hz
      _=(z-a)*((z-a)*K z) := by ring
  have h1a := ax76_punctured_continuous_eq (fun z => P1.eval z) (fun z => (z-a)*K z) a
    P1.continuousAt ((continuous_id.sub continuous_const).continuousAt.mul hK) h1e
  have hz1 : P1.eval a=0 := by simpa using h1a
  obtain ⟨P2,hP2⟩ := ax76_complex_polynomial_root_division P1 a hz1
  have h2 := ax76_complex_polynomial_linear_eval P1 P2 a hP2
  have hprod : P=(Polynomial.X-C a)^2*P2 := by rw [hP1,hP2]; ring
  refine ⟨P2,hprod,?_⟩
  have hnear : (fun z => P2.eval z) =ᶠ[𝓝[≠] a] K := by
    filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hza
    apply mul_left_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr (show z≠a from hza)))
    calc
      (z-a)^2*P2.eval z=P.eval z := by rw [h1 z,h2 z]; ring
      _=(z-a)^2*K z := hz
  have hcentre := ax76_punctured_continuous_eq (fun z => P2.eval z) K a P2.continuousAt hK hnear
  rw [hcentre]
  exact hnK

theorem ax76_polynomial_double_eval (P Q : Polynomial ℂ) (a : ℂ)
    (h : P=(Polynomial.X-C a)^2*Q) : ∀ z : ℂ, P.eval z=(z-a)^2*Q.eval z := by
  intro z
  rw [h]
  simp only [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]

theorem ax76_polynomial_double_remove_root (P Q : Polynomial ℂ) (a b : ℂ)
    (h : P=(Polynomial.X-C a)^2*Q) (hb : b≠a) : Q.eval b=0 ↔ P.eval b=0 := by
  rw [ax76_polynomial_double_eval P Q a h b]
  exact ⟨fun hz => by rw [hz,mul_zero],fun hz =>
    (mul_eq_zero.mp hz).resolve_left (pow_ne_zero 2 (sub_ne_zero.mpr hb))⟩

theorem ax76_polynomial_double_remove_local (P Q : Polynomial ℂ) (a b : ℂ)
    (h : P=(Polynomial.X-C a)^2*Q) (hb : b≠a)
    (hd : AX76ExactDoubleZero (fun z => P.eval z) b) :
    AX76ExactDoubleZero (fun z => Q.eval z) b := by
  obtain ⟨K,hK,hnK,he⟩ := hd
  have hden : ContinuousAt (fun z : ℂ => (z-a)^2) b := ((continuous_id.sub continuous_const).pow 2).continuousAt
  have hn : (b-a)^2≠0 := pow_ne_zero 2 (sub_ne_zero.mpr hb)
  refine ⟨fun z => K z/(z-a)^2,hK.div hden hn,div_ne_zero hnK hn,?_⟩
  filter_upwards [he,hden (isOpen_ne.mem_nhds hn)] with z hz hza
  have hp := ax76_polynomial_double_eval P Q a h z
  calc
    Q.eval z = P.eval z/(z-a)^2 := (eq_div_iff hza).2 (by linear_combination -hp)
    _ = (z-b)^2*(K z/(z-a)^2) := by rw [hz]; ring

noncomputable def ax76ComplexDivisorPolynomial (B : Finset ℝ) : Polynomial ℂ :=
  ∏ e ∈ B, (Polynomial.X-C (e:ℂ))

theorem ax76_complex_divisor_polynomial_monic (B : Finset ℝ) :
    (ax76ComplexDivisorPolynomial B).Monic := by
  classical
  unfold ax76ComplexDivisorPolynomial
  induction B using Finset.induction_on with
  | empty => simp
  | @insert e B he ih =>
    rw [Finset.prod_insert he]
    exact (monic_X_sub_C (e:ℂ)).mul ih

theorem ax76_complex_divisor_polynomial_eval (B : Finset ℝ) (z : ℂ) :
    (ax76ComplexDivisorPolynomial B).eval z=ax76ComplexEndpointProduct B z := by
  classical
  unfold ax76ComplexDivisorPolynomial ax76ComplexEndpointProduct
  induction B using Finset.induction_on with
  | empty => simp
  | @insert e B he ih =>
    rw [Finset.prod_insert he,Finset.prod_insert he,Polynomial.eval_mul,ih]
    simp

theorem ax76_complex_divisor_polynomial_natDegree (B : Finset ℝ) :
    (ax76ComplexDivisorPolynomial B).natDegree=B.card := by
  classical
  induction B using Finset.induction_on with
  | empty => simp [ax76ComplexDivisorPolynomial]
  | @insert e B he ih =>
    have hB := (ax76_complex_divisor_polynomial_monic B).ne_zero
    rw [ax76ComplexDivisorPolynomial,Finset.prod_insert he,Finset.card_insert_of_notMem he]
    change ((Polynomial.X-C (e:ℂ))*ax76ComplexDivisorPolynomial B).natDegree=B.card+1
    rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero (e:ℂ)) hB,
      Polynomial.natDegree_X_sub_C,ih]
    omega

theorem ax76_complex_divisor_polynomial_root_iff (B : Finset ℝ) (z : ℂ) :
    (ax76ComplexDivisorPolynomial B).eval z=0 ↔ ∃ e∈B, z=(e:ℂ) := by
  rw [ax76_complex_divisor_polynomial_eval,ax76_complex_endpoint_product_zero_iff]

theorem ax76_complex_rootfree_polynomial_constant (P : Polynomial ℂ)
    (h : ∀ z : ℂ, P.eval z≠0) : ∃ c : ℂ, c≠0 ∧ P=C c := by
  have hd : P.degree=0 := by
    by_contra hn
    obtain ⟨a,ha⟩ := IsAlgClosed.exists_root P hn
    exact h a ha
  have he := Polynomial.eq_C_of_degree_eq_zero hd
  refine ⟨P.coeff 0,?_,he⟩
  intro hz
  apply h 0
  rw [he,hz]
  simp

theorem ax76_polynomial_double_divisor_factorization (B : Finset ℝ) (P : Polynomial ℂ)
    (hroot : ∀ z : ℂ, P.eval z=0 ↔ ∃ e∈B, z=(e:ℂ))
    (hdouble : ∀ z : ℂ, P.eval z=0 → AX76ExactDoubleZero (fun w => P.eval w) z) :
    ∃ c : ℂ, c≠0 ∧ P=C c*(ax76ComplexDivisorPolynomial B)^2 := by
  classical
  induction B using Finset.induction_on generalizing P with
  | empty =>
    obtain ⟨c,hc,he⟩ := ax76_complex_rootfree_polynomial_constant P (by
      intro z hz
      obtain ⟨e,hm,_⟩ := (hroot z).1 hz
      simp at hm)
    exact ⟨c,hc,by simpa [ax76ComplexDivisorPolynomial] using he⟩
  | @insert e B he ih =>
    have hz : P.eval (e:ℂ)=0 := (hroot _).2 ⟨e,Finset.mem_insert_self _ _,rfl⟩
    obtain ⟨Q,hQ,hQe⟩ := ax76_complex_polynomial_double_division P (e:ℂ) (hdouble _ hz)
    have hrootQ (z : ℂ) : Q.eval z=0 ↔ ∃ b∈B, z=(b:ℂ) := by
      by_cases hz' : z=(e:ℂ)
      · subst z
        constructor
        · intro h; exact (hQe h).elim
        · rintro ⟨b,hb,hbe⟩
          have h : e=b := by exact_mod_cast hbe
          subst b
          exact (he hb).elim
      · rw [ax76_polynomial_double_remove_root P Q (e:ℂ) z hQ hz',hroot]
        constructor
        · rintro ⟨b,hb,hzb⟩
          rcases Finset.mem_insert.mp hb with h|h
          · subst b; exact (hz' hzb).elim
          · exact ⟨b,h,hzb⟩
        · rintro ⟨b,hb,hzb⟩
          exact ⟨b,Finset.mem_insert_of_mem hb,hzb⟩
    have hdQ (z : ℂ) (hzQ : Q.eval z=0) : AX76ExactDoubleZero (fun w => Q.eval w) z := by
      have hne : z≠(e:ℂ) := by intro hh; rw [hh] at hzQ; exact hQe hzQ
      exact ax76_polynomial_double_remove_local P Q (e:ℂ) z hQ hne
        (hdouble z ((ax76_polynomial_double_remove_root P Q (e:ℂ) z hQ hne).1 hzQ))
    obtain ⟨c,hc,hcQ⟩ := ih Q hrootQ hdQ
    refine ⟨c,hc,?_⟩
    have hprod : ax76ComplexDivisorPolynomial (insert e B)=(Polynomial.X-C (e:ℂ))*ax76ComplexDivisorPolynomial B := by
      simp only [ax76ComplexDivisorPolynomial,Finset.prod_insert he]
    rw [hQ,hcQ,hprod]
    change (Polynomial.X-C (e:ℂ))^2*(C c*(ax76ComplexDivisorPolynomial B)^2)=
      C c*((Polynomial.X-C (e:ℂ))*ax76ComplexDivisorPolynomial B)^2
    ring

theorem ax76_complex_endpoint_product_at_imaginary_ne_zero (A : Finset ℝ) :
    ax76ComplexEndpointProduct A Complex.I≠0 := by
  intro h
  obtain ⟨e,_,he⟩ := (ax76_complex_endpoint_product_zero_iff A Complex.I).1 h
  have hi := congrArg Complex.im he
  norm_num at hi

theorem ax76_complex_endpoint_product_isolated (A : Finset ℝ) (a : ℂ) :
    ∀ᶠ z in 𝓝 a, z=a ∨ ax76ComplexEndpointProduct A z≠0 := by
  by_cases h : ax76ComplexEndpointProduct A a=0
  · obtain ⟨e,he,ha⟩ := (ax76_complex_endpoint_product_zero_iff A a).1 h
    obtain ⟨V,hV,hn,hf⟩ := ax76_complex_endpoint_product_simple_factor A e he
    rw [ha]
    apply ax76_entire_factor_isolated _ V _ 1 (hV _).continuousAt hn
    intro z
    simpa only [pow_one] using hf z
  · have hc := (ax76_complex_endpoint_product_entire A a).continuousAt
    filter_upwards [hc (isOpen_ne.mem_nhds h)] with z hz
    exact Or.inr hz

theorem ax76_entire_divisor_quotient (A : Finset ℝ) (Q : ℂ → ℂ)
    (hQ : ∀ z, AnalyticAt ℂ Q z) (hz : ∀ e∈A, Q (e:ℂ)=0) :
    ∃ H : ℂ → ℂ, (∀ z, AnalyticAt ℂ H z) ∧
      ∀ z, ax76ComplexEndpointProduct A z*H z=Q z := by
  let P := ax76ComplexEndpointProduct A
  have hi := ax76_complex_endpoint_product_isolated A
  have hl (a : ℂ) : ∃ V : ℂ → ℂ, AnalyticAt ℂ V a ∧ ∀ z, P z≠0 → V z=Q z/P z := by
    by_cases ha : P a=0
    · obtain ⟨e,he,hae⟩ := (ax76_complex_endpoint_product_zero_iff A a).1 ha
      obtain ⟨K,hK,hn,hP⟩ := ax76_complex_endpoint_product_simple_factor A e he
      obtain ⟨W,hW,_,hWQ⟩ := ax76_entire_linear_factor Q hQ (e:ℂ) (hz e he)
      refine ⟨fun z => W z/K z,?_,?_⟩
      · rw [hae]
        exact (hW _).div (hK _) hn
      · intro z hne
        have hne' : z-(e:ℂ)≠0 := by
          intro h
          apply hne
          change ax76ComplexEndpointProduct A z = 0
          rw [hP,h,zero_mul]
        have hk : K z≠0 := by
          intro h
          apply hne
          change ax76ComplexEndpointProduct A z = 0
          rw [hP,h,mul_zero]
        change W z / K z = Q z / ax76ComplexEndpointProduct A z
        rw [hWQ,hP]
        field_simp
    · exact ⟨fun z => Q z/P z,(hQ a).div (ax76_complex_endpoint_product_entire A a) ha,fun _ _ => rfl⟩
  obtain ⟨H,hH,hh⟩ := ax76_glue_analytic_quotient P Q hi hl
  have hcP : Continuous P := continuous_iff_continuousAt.mpr (fun z => (ax76_complex_endpoint_product_entire A z).continuousAt)
  have hcQ : Continuous Q := continuous_iff_continuousAt.mpr (fun z => (hQ z).continuousAt)
  have hcH : Continuous H := continuous_iff_continuousAt.mpr (fun z => (hH z).continuousAt)
  exact ⟨H,hH,ax76_analytic_quotient_identity P Q H hi hcP hcQ hcH hh⟩

theorem ax76_entire_eq_of_local_eq (f g : ℂ → ℂ) (a : ℂ)
    (hf : ∀ z, AnalyticAt ℂ f z) (hg : ∀ z, AnalyticAt ℂ g z)
    (he : f =ᶠ[𝓝 a] g) : f=g := by
  have h1 : AnalyticOnNhd ℂ f Set.univ := fun z _ => hf z
  have h2 : AnalyticOnNhd ℂ g Set.univ := fun z _ => hg z
  exact h1.eq_of_eventuallyEq h2 he

theorem ax76_entire_cancel_nonzero (F f g : ℂ → ℂ) (a : ℂ)
    (hF : ContinuousAt F a) (hn : F a≠0)
    (hf : ∀ z, AnalyticAt ℂ f z) (hg : ∀ z, AnalyticAt ℂ g z)
    (he : ∀ z, F z*f z=F z*g z) : f=g := by
  apply ax76_entire_eq_of_local_eq f g a hf hg
  filter_upwards [hF (isOpen_ne.mem_nhds hn)] with z hz
  exact mul_left_cancel₀ hz (he z)

theorem ax76_entire_square_sign (f g : ℂ → ℂ) (a : ℂ)
    (hf : ∀ z, AnalyticAt ℂ f z) (hg : ∀ z, AnalyticAt ℂ g z)
    (hn : f a+g a≠0) (he : ∀ z, (f z)^2=(g z)^2) : f=g := by
  apply ax76_entire_cancel_nonzero (fun z => f z+g z) f g a
    ((hf a).continuousAt.add (hg a).continuousAt) hn hf hg
  intro z
  linear_combination he z

section GraphInverseDefinition
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
def AX76GraphInverse (G : Submodule ℂ (H × H)) (z : ℂ) (B : H →L[ℂ] H) : Prop :=
  (∀ f, (B f,f+z • B f)∈G) ∧ (∀ p∈G, B (p.2-z • p.1)=p.1)

end GraphInverseDefinition

section SymmetricGraph
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def AX76GraphSymmetric (G : Submodule ℂ (H × H)) : Prop :=
  ∀ p r : H × H, p∈G → r∈G → inner ℂ p.1 r.2=inner ℂ p.2 r.1

noncomputable def ax76GraphShift (G : Submodule ℂ (H × H)) (z : ℂ) : G →L[ℂ] H :=
  ((ContinuousLinearMap.snd ℂ H H)-z • (ContinuousLinearMap.fst ℂ H H)).comp G.subtypeL

omit [CompleteSpace H] in
theorem ax76_symmetric_graph_imaginary {G : Submodule ℂ (H × H)}
    (hG : AX76GraphSymmetric G) (z : ℂ) (p : G) :
    (inner ℂ p.val.1 (ax76GraphShift G z p)).im= -z.im*‖p.val.1‖^2 := by
  have h := hG p.val p.val p.property p.property
  have hc := inner_conj_symm (𝕜:=ℂ) p.val.1 p.val.2
  have he := congrArg Complex.im hc
  have hi : (inner ℂ p.val.1 p.val.2).im=0 := by
    rw [← h] at he
    change -(inner ℂ p.val.1 p.val.2).im=(inner ℂ p.val.1 p.val.2).im at he
    linarith
  change (inner ℂ p.val.1 (p.val.2-z • p.val.1)).im= _
  rw [inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K]
  have hre : ((↑‖p.val.1‖ : ℂ)^2).re = ‖p.val.1‖^2 := by rw [← Complex.ofReal_pow]; rfl
  have him : ((↑‖p.val.1‖ : ℂ)^2).im = 0 := by rw [← Complex.ofReal_pow]; rfl
  simp [Complex.sub_im,Complex.mul_im,hi,hre,him]

omit [CompleteSpace H] in
theorem ax76_symmetric_graph_lower {G : Submodule ℂ (H × H)}
    (hG : AX76GraphSymmetric G) (z : ℂ) (p : G) :
    |z.im| * ‖p.val.1‖ ≤ ‖ax76GraphShift G z p‖ := by
  have h := Complex.abs_im_le_norm (inner ℂ p.val.1 (ax76GraphShift G z p))
  rw [ax76_symmetric_graph_imaginary hG z p,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg ‖p.val.1‖)] at h
  have hc := h.trans (norm_inner_le_norm p.val.1 (ax76GraphShift G z p))
  by_cases hz : ‖p.val.1‖=0
  · simp [hz]
  · have hp : 0 < ‖p.val.1‖ := lt_of_le_of_ne (norm_nonneg _) (fun hzero => hz hzero.symm)
    by_contra hn
    have hlt : ‖ax76GraphShift G z p‖ < |z.im| * ‖p.val.1‖ := lt_of_not_ge hn
    have hm := mul_lt_mul_of_pos_left hlt hp
    nlinarith only [hc,hm]

omit [CompleteSpace H] in
theorem ax76_symmetric_graph_shift_bound {G : Submodule ℂ (H × H)}
    (hG : AX76GraphSymmetric G) {z : ℂ} (hz : z.im≠0) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : G, ‖p‖ ≤ C*‖ax76GraphShift G z p‖ := by
  let A := 1/|z.im|
  have hA : 0 < A := one_div_pos.mpr (abs_pos.mpr hz)
  refine ⟨A+1+‖z‖*A,by positivity,?_⟩
  intro p
  have hl := ax76_symmetric_graph_lower hG z p
  have hx : ‖p.val.1‖ ≤ A*‖ax76GraphShift G z p‖ := by
    dsimp [A]
    rw [one_div_mul_eq_div]
    exact (le_div_iff₀ (abs_pos.mpr hz)).mpr (by simpa only [mul_comm] using hl)
  have he : p.val.2=ax76GraphShift G z p+z • p.val.1 := by
    change p.val.2=(p.val.2-z • p.val.1)+z • p.val.1
    abel
  have hy : ‖p.val.2‖ ≤ (1+‖z‖*A)*‖ax76GraphShift G z p‖ := by
    calc
      _ = ‖ax76GraphShift G z p+z • p.val.1‖ := congrArg norm he
      _ ≤ ‖ax76GraphShift G z p‖+‖z • p.val.1‖ := norm_add_le _ _
      _ = ‖ax76GraphShift G z p‖+‖z‖*‖p.val.1‖ := by rw [norm_smul]
      _ ≤ ‖ax76GraphShift G z p‖+‖z‖*(A*‖ax76GraphShift G z p‖) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hx (norm_nonneg _)) _
      _ = _ := by ring
  change max ‖p.val.1‖ ‖p.val.2‖ ≤ _
  apply max_le
  · exact hx.trans (mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg (norm_nonneg z) hA.le]) (norm_nonneg _))
  · exact hy.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

omit [CompleteSpace H] in
theorem ax76_symmetric_graph_antilipschitz {G : Submodule ℂ (H × H)}
    (hG : AX76GraphSymmetric G) {z : ℂ} (hz : z.im≠0) :
    ∃ C : ℝ≥0, AntilipschitzWith C (ax76GraphShift G z) := by
  obtain ⟨C,hC,hb⟩ := ax76_symmetric_graph_shift_bound hG hz
  refine ⟨⟨C,hC.le⟩,AntilipschitzWith.of_le_mul_dist ?_⟩
  intro x y
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  exact hb (x-y)

theorem ax76_symmetric_graph_closed_range {G : Submodule ℂ (H × H)}
    (hG : AX76GraphSymmetric G) (hclosed : IsClosed (↑G : Set (H × H))) {z : ℂ} (hz : z.im≠0) :
    IsClosed (Set.range (ax76GraphShift G z)) := by
  let : CompleteSpace G := hclosed.completeSpace_coe
  obtain ⟨C,hC⟩ := ax76_symmetric_graph_antilipschitz hG hz
  exact hC.isClosed_range (ax76GraphShift G z).uniformContinuous

theorem ax76_symmetric_graph_dense_onto {G : Submodule ℂ (H × H)}
    (hG : AX76GraphSymmetric G) (hclosed : IsClosed (↑G : Set (H × H))) {z : ℂ} (hz : z.im≠0)
    (hd : Dense (Set.range (ax76GraphShift G z))) : Function.Surjective (ax76GraphShift G z) := by
  intro y
  have h := hd y
  rw [(ax76_symmetric_graph_closed_range hG hclosed hz).closure_eq] at h
  exact h

omit [CompleteSpace H] in
theorem ax76_symmetric_graph_onto_inverse {G : Submodule ℂ (H × H)}
    (hG : AX76GraphSymmetric G) {z : ℂ} (hz : z.im≠0)
    (ho : Function.Surjective (ax76GraphShift G z)) :
    ∃ B : H →L[ℂ] H, AX76GraphInverse G z B := by
  obtain ⟨K,_,hb⟩ := ax76_symmetric_graph_shift_bound hG hz
  obtain ⟨C,hC⟩ := ax76_symmetric_graph_antilipschitz hG hz
  let e : G ≃ₗ[ℂ] H := LinearEquiv.ofBijective (ax76GraphShift G z).toLinearMap ⟨hC.injective,ho⟩
  have hbound (f : H) : ‖e.symm f‖ ≤ K*‖f‖ := by
    have hh := hb (e.symm f)
    have he : ax76GraphShift G z (e.symm f)=f := e.apply_symm_apply f
    rwa [he] at hh
  let J : H →L[ℂ] G := e.symm.toLinearMap.mkContinuous K hbound
  let B : H →L[ℂ] H := (ContinuousLinearMap.fst ℂ H H).comp (G.subtypeL.comp J)
  refine ⟨B,?_,?_⟩
  · intro f
    have he : (e.symm f).val.2-z • (e.symm f).val.1=f := e.apply_symm_apply f
    have h : f+z • (e.symm f).val.1=(e.symm f).val.2 := by
      calc
        f+z • (e.symm f).val.1 = ((e.symm f).val.2-z • (e.symm f).val.1)+z • (e.symm f).val.1 := congrArg (fun w => w+z • (e.symm f).val.1) he.symm
        _ = _ := sub_add_cancel _ _
    change ((e.symm f).val.1,f+z • (e.symm f).val.1)∈G
    rw [h]
    exact (e.symm f).property
  · intro p hp
    have he : e ⟨p,hp⟩=p.2-z • p.1 := rfl
    change (e.symm (p.2-z • p.1)).val.1=p.1
    rw [← he,e.symm_apply_apply]

theorem ax76_symmetric_graph_dense_inverse {G : Submodule ℂ (H × H)}
    (hG : AX76GraphSymmetric G) (hclosed : IsClosed (↑G : Set (H × H))) {z : ℂ} (hz : z.im≠0)
    (hd : Dense (Set.range (ax76GraphShift G z))) : ∃ B : H →L[ℂ] H, AX76GraphInverse G z B :=
  ax76_symmetric_graph_onto_inverse hG hz (ax76_symmetric_graph_dense_onto hG hclosed hz hd)

omit [CompleteSpace H] in
theorem ax76_symmetric_graph_adjoint_le {G : Submodule ℂ (H × H)}
    (hG : AX76GraphSymmetric G) : G ≤ G.adjoint := by
  intro p hp
  apply (Submodule.mem_adjoint_iff _ _).2
  intro a b hab
  exact sub_eq_zero.mpr (hG (a,b) p hab hp).symm

omit [CompleteSpace H] in
theorem ax76_symmetric_graph_adjoint_eq_of_two_onto {G : Submodule ℂ (H × H)}
    (hG : AX76GraphSymmetric G) (z : ℂ)
    (h1 : Function.Surjective (ax76GraphShift G z))
    (h2 : Function.Surjective (ax76GraphShift G (star z))) : G.adjoint=G := by
  apply le_antisymm _ (ax76_symmetric_graph_adjoint_le hG)
  intro p hp
  obtain ⟨x,hx⟩ := h1 (p.2-z • p.1)
  have hx' : x.val.2-z • x.val.1=p.2-z • p.1 := hx
  let d := p.1-x.val.1
  have he : p.2-x.val.2=z • d := by
    dsimp [d]
    apply sub_eq_zero.mp
    rw [smul_sub]
    calc
      _ = (p.2-z • p.1)-(x.val.2-z • x.val.1) := by abel
      _ = 0 := by rw [hx',sub_self]
  have hxa : x.val∈G.adjoint := ax76_symmetric_graph_adjoint_le hG x.property
  have hpa : p-x.val∈G.adjoint := G.adjoint.sub_mem hp hxa
  have hd : (d,z • d)∈G.adjoint := by
    change (p.1-x.val.1,z • d)∈G.adjoint
    rw [← he]
    exact hpa
  obtain ⟨u,hu⟩ := h2 d
  have hh := (Submodule.mem_adjoint_iff _ _).1 hd u.val.1 u.val.2 u.property
  have hz0 : inner ℂ (ax76GraphShift G (star z) u) d=0 := by
    change inner ℂ (u.val.2-star z • u.val.1) d=0
    rw [inner_sub_left,inner_smul_left]
    change inner ℂ u.val.2 d - star (star z) * inner ℂ u.val.1 d = 0
    rw [star_star,← inner_smul_right]
    exact hh
  rw [hu] at hz0
  have hd0 : d=0 := inner_self_eq_zero.mp hz0
  have hp1 : p.1=x.val.1 := sub_eq_zero.mp hd0
  have hp2 : p.2=x.val.2 := sub_eq_zero.mp (by rw [he,hd0,smul_zero])
  have hp' : p=x.val := Prod.ext hp1 hp2
  rw [hp']
  exact x.property

theorem ax76_selfadjoint_graph_shift_onto {G : Submodule ℂ (H × H)}
    (hG : AX76GraphSymmetric G) (hclosed : IsClosed (↑G : Set (H × H)))
    (ha : G.adjoint=G) {z : ℂ} (hz : z.im≠0) : Function.Surjective (ax76GraphShift G z) := by
  let T := ax76GraphShift G z
  let R := T.toLinearMap.range
  have hcl : IsClosed (↑R : Set H) := ax76_symmetric_graph_closed_range hG hclosed hz
  have hortho : Rᗮ=⊥ := by
    apply le_antisymm _ bot_le
    intro w hw
    have horth : ∀ p : G, inner ℂ (T p) w=0 := fun p => hw (T p) ⟨p,rfl⟩
    have hg : (w,star z • w)∈G := by
      rw [← ha]
      apply (Submodule.mem_adjoint_iff _ _).2
      intro a b hab
      have h := horth ⟨(a,b),hab⟩
      change inner ℂ (b-z • a) w=0 at h
      rw [inner_sub_left,inner_smul_left] at h
      rw [inner_smul_right]
      exact h
    have hconj : (star z : ℂ).im≠0 := by simpa using hz
    have hl := ax76_symmetric_graph_lower hG (star z) ⟨(w,star z • w),hg⟩
    change |(star z : ℂ).im| * ‖w‖ ≤ ‖star z • w-star z • w‖ at hl
    rw [sub_self,norm_zero] at hl
    have hw0 : ‖w‖=0 := by
      by_contra hn
      exact (not_lt_of_ge hl) (mul_pos (abs_pos.mpr hconj) (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)))
    rw [norm_eq_zero.mp hw0]
    exact Submodule.zero_mem _
  have htop : R.topologicalClosure=⊤ := Submodule.topologicalClosure_eq_top_iff.mpr hortho
  have hr : R=⊤ := by rw [← htop]; exact hcl.submodule_topologicalClosure_eq.symm
  intro w
  have hw : w∈R := by rw [hr]; trivial
  exact hw

theorem ax76_selfadjoint_graph_nonreal_inverse {G : Submodule ℂ (H × H)}
    (hG : AX76GraphSymmetric G) (hclosed : IsClosed (↑G : Set (H × H)))
    (ha : G.adjoint=G) (z : ℂ) (hz : z.im≠0) :
    ∃ B : H →L[ℂ] H, AX76GraphInverse G z B :=
  ax76_symmetric_graph_onto_inverse hG hz (ax76_selfadjoint_graph_shift_onto hG hclosed ha hz)

end SymmetricGraph

/-- The selfadjoint graph theorem is applied to the actual EBP Fourier
Schrodinger operator, not to SAP's different graph realization. -/
theorem ax76_actual_nonreal_resolvent (v : Lp ℂ ⊤ (volume : Measure ℝ))
    (hv : ∀ᵐ x ∂(volume : Measure ℝ), (starRingEnd ℂ) (v x)=v x)
    (z : ℂ) (hz : z.im≠0) : ax54Resolvent v z := by
  let A := ax40Schrodinger v
  have hsa : IsSelfAdjoint A := ax40_schrodinger_selfadjoint v hv
  have hd : Dense (A.domain : Set ax40L2) := ax40_schrodinger_dense v
  have hc : IsClosed (A.graph : Set (ax40L2 × ax40L2)) := ax40_schrodinger_closed v hv
  have hs := LinearPMap.adjoint_isFormalAdjoint hd
  rw [LinearPMap.isSelfAdjoint_def.mp hsa] at hs
  have hG : AX76GraphSymmetric A.graph := by
    intro p r hp hr
    have hpD := LinearPMap.mem_domain_of_mem_graph hp
    have hrD := LinearPMap.mem_domain_of_mem_graph hr
    have hpA := (A.image_iff hpD).mpr hp
    have hrA := (A.image_iff hrD).mpr hr
    rw [hpA,hrA]
    exact (hs ⟨p.1,hpD⟩ ⟨r.1,hrD⟩).symm
  have ha : A.graph.adjoint=A.graph := by
    rw [← LinearPMap.adjoint_graph_eq_graph_adjoint hd]
    exact congrArg LinearPMap.graph (LinearPMap.isSelfAdjoint_def.mp hsa)
  obtain ⟨B,hB⟩ := ax76_selfadjoint_graph_nonreal_inverse hG hc ha z hz
  have hD (f : ax40L2) : B f∈A.domain := LinearPMap.mem_domain_of_mem_graph (hB.1 f)
  refine ⟨B,hD,?_,?_⟩
  · intro f
    have he : f+z • B f=A ⟨B f,hD f⟩ := (A.image_iff (hD f)).mpr (hB.1 f)
    change A ⟨B f,hD f⟩-z • B f=f
    rw [← he,add_sub_cancel_right]
  · intro x
    have hp : (x.val,A x)∈A.graph := (A.image_iff x.property).mp rfl
    exact hB.2 _ hp

theorem ax76_actual_spectrum_real (v : Lp ℂ ⊤ (volume : Measure ℝ))
    (hv : ∀ᵐ x ∂(volume : Measure ℝ), (starRingEnd ℂ) (v x)=v x)
    (z : ℂ) (hz : z∈ax54Spectrum v) : z.im=0 := by
  by_contra hn
  exact hz (ax76_actual_nonreal_resolvent v hv z hn)

/-- The full complex spectral set is reduced to the previously verified real
Floquet identity. Trace reality is explicit here, not inferred from a
postulated spectral curve. -/
theorem ax76_complex_spectrum_of_real_trace (v : Lp ℂ ⊤ (volume : Measure ℝ))
    (V : ℝ → ℂ) (T : ℝ) (hv : (fun t => v t) =ᵐ[volume] V)
    (hreal : ∀ᵐ x ∂(volume : Measure ℝ), (starRingEnd ℂ) (v x)=v x)
    (hT : 0<T) (hV : atSmooth V) (hp : Function.Periodic V T)
    (D : ℝ → ℝ)
    (htrace : ∀ E : ℝ, ∃ f g : ℝ → ℂ, atSmooth f ∧ atSmooth g ∧
      (∀ t, atL V f t=(E:ℂ)*f t) ∧ (∀ t, atL V g t=(E:ℂ)*g t) ∧
      f 0=1 ∧ deriv f 0=0 ∧ g 0=0 ∧ deriv g 0=1 ∧ f T+deriv g T=(D E:ℂ)) :
    ax54Spectrum v={z : ℂ | ∃ E : ℝ, z=(E:ℂ) ∧ |D E|≤2} := by
  ext z
  constructor
  · intro hz
    have hi := ax76_actual_spectrum_real v hreal z hz
    have he : z=(z.re:ℂ) := by apply Complex.ext <;> simp [hi]
    obtain ⟨f,g,hf,hg,hfe,hge,hf0,hf1,hg0,hg1,hD⟩ := htrace z.re
    refine ⟨z.re,he,?_⟩
    apply (ax68_real_floquet v V f g T z.re (D z.re) hv hreal hT hV hp hf hg hfe hge hf0 hf1 hg0 hg1 hD).mp
    rw [← he]
    exact hz
  · rintro ⟨E,rfl,hE⟩
    obtain ⟨f,g,hf,hg,hfe,hge,hf0,hf1,hg0,hg1,hD⟩ := htrace E
    exact (ax68_real_floquet v V f g T E (D E) hv hreal hT hV hp hf hg hfe hge hf0 hf1 hg0 hg1 hD).mpr hE

/-- Assemble local analytic cancellation into an entire reduced square.
The hypotheses distinguish simple edges from double resonances; none of
these conditions is asserted automatically for the EBP potential here. -/
theorem ax76_reduced_entire_of_zero_classification (D Q R : ℂ → ℂ)
    (hD : ∀ a, AnalyticAt ℂ D a) (hQ : ∀ a, AnalyticAt ℂ Q a)
    (hR : ∀ a, AnalyticAt ℂ R a)
    (hc : ∀ a, D a=0 →
      (∃ K V : ℂ → ℂ, (∀ z, AnalyticAt ℂ K z) ∧ (∀ z, AnalyticAt ℂ V z) ∧
        K a≠0 ∧ (∀ z, D z=(z-a)*K z) ∧ (∀ z, R z=(z-a)*V z)) ∨
      (∃ K V : ℂ → ℂ, (∀ z, AnalyticAt ℂ K z) ∧ (∀ z, AnalyticAt ℂ V z) ∧
        K a≠0 ∧ (∀ z, D z=(z-a)^2*K z) ∧ (∀ z, Q z=(z-a)*V z))) :
    ∃ U : ℂ → ℂ, (∀ a, AnalyticAt ℂ U a) ∧ ∀ z, D z*U z=R z*(Q z)^2 := by
  have hi (a : ℂ) : ∀ᶠ z in 𝓝 a, z=a ∨ D z≠0 := by
    by_cases ha : D a=0
    · rcases hc a ha with ⟨K,V,hK,hV,hn,he,hr⟩ | ⟨K,V,hK,hV,hn,he,hq⟩
      · apply ax76_entire_factor_isolated D K a 1 (hK a).continuousAt hn
        intro z
        simpa only [pow_one] using he z
      · exact ax76_entire_factor_isolated D K a 2 (hK a).continuousAt hn he
    · filter_upwards [(hD a).continuousAt (isOpen_ne.mem_nhds ha)] with z hz
      exact Or.inr hz
  have hl (a : ℂ) : ∃ U : ℂ → ℂ, AnalyticAt ℂ U a ∧
      ∀ z, D z≠0 → U z=R z*(Q z)^2/D z := by
    by_cases ha : D a=0
    · rcases hc a ha with ⟨K,V,hK,hV,hn,he,hr⟩ | ⟨K,V,hK,hV,hn,he,hq⟩
      · exact ax76_simple_edge_quotient_local D Q R K V a (hK a) (hQ a) (hV a) hn he hr
      · exact ax76_resonance_quotient_local D Q R K V a (hK a) (hV a) (hR a) hn he hq
    · exact ⟨fun z => R z*(Q z)^2/D z, ((hR a).mul ((hQ a).pow 2)).div (hD a) ha, fun _ _ => rfl⟩
  obtain ⟨U,hU,he⟩ := ax76_glue_analytic_quotient D (fun z => R z*(Q z)^2) hi hl
  have hd : Continuous D := continuous_iff_continuousAt.mpr (fun a => (hD a).continuousAt)
  have hq : Continuous Q := continuous_iff_continuousAt.mpr (fun a => (hQ a).continuousAt)
  have hr : Continuous R := continuous_iff_continuousAt.mpr (fun a => (hR a).continuousAt)
  have hu : Continuous U := continuous_iff_continuousAt.mpr (fun a => (hU a).continuousAt)
  exact ⟨U,hU,ax76_analytic_quotient_identity D _ U hi hd (hr.mul (hq.pow 2)) hu he⟩

/-- Given the actual reduced-square estimates and exact moving zero set,
polynomial factorization is a conclusion, not a hypothesis. -/
theorem ax76_reduced_square_factorization (U : ℂ → ℂ) (A : Finset ℝ) (n : ℕ)
    (hU : ∀ z, AnalyticAt ℂ U z) (C : ℝ) (hC : 0≤C)
    (hg : ∀ M : ℝ, ∃ r : ℝ, max 1 M≤r ∧ ∀ z : ℂ, ‖z‖=r → ‖U z‖≤C*r^n)
    (hz : ∀ z : ℂ, U z=0 ↔ ∃ a∈A, z=(a:ℂ))
    (hm : ∀ z : ℂ, U z=0 → AX76ExactDoubleZero U z) :
    ∃ c : ℂ, c≠0 ∧ ∀ z, U z=c*(ax76ComplexEndpointProduct A z)^2 := by
  obtain ⟨P,hP⟩ := ax76_entire_polynomial_of_circle_growth n U hU C hC hg
  have hr (z : ℂ) : P.eval z=0 ↔ ∃ a∈A, z=(a:ℂ) := by rw [← hP]; exact hz z
  have he : (fun z => P.eval z)=U := funext (fun z => (hP z).symm)
  have hd (z : ℂ) (h : P.eval z=0) : AX76ExactDoubleZero (fun w => P.eval w) z := by
    rw [he]
    exact hm z (by rwa [hP])
  obtain ⟨c,hc,hf⟩ := ax76_polynomial_double_divisor_factorization A P hr hd
  refine ⟨c,hc,fun z => ?_⟩
  rw [hP,hf,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,ax76_complex_divisor_polynomial_eval]

/-- Real projection of a smooth solution commutes with the actual differential
operator at real potential and energy. -/
theorem ax76_real_projection (V u : ℝ → ℂ) (E : ℝ)
    (hV : ∀ t, (V t).im=0) (hu : atSmooth u)
    (he : ∀ t, atL V u t=(E:ℂ)*u t) :
    atSmooth (fun t => ((u t).re:ℂ)) ∧
      (∀ t, deriv (fun r => ((u r).re:ℂ)) t=((deriv u t).re:ℂ)) ∧
      ∀ t, atL V (fun r => ((u r).re:ℂ)) t=(E:ℂ)*((u t).re:ℂ) := by
  have hproj (f : ℝ → ℂ) (hf : atSmooth f) :
      deriv (fun r => ((f r).re:ℂ))=fun r => ((deriv f r).re:ℂ) := by
    funext t
    have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
      (at_smooth_all_jets f hf 0 t).hasDerivAt
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hd).deriv
  have h1 := hproj u hu
  have h2 := hproj (deriv u) (at_smooth_deriv u hu)
  refine ⟨Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp hu),
    fun t => congrFun h1 t,fun t => ?_⟩
  change -deriv (deriv (fun r => ((u r).re:ℂ))) t+V t*((u t).re:ℂ)=(E:ℂ)*((u t).re:ℂ)
  have hsecond : deriv (deriv (fun r => ((u r).re:ℂ))) t =
      ((((V t-(E:ℂ))*u t).re):ℂ) := by
    calc
      _ = deriv (fun r => ((deriv u r).re:ℂ)) t :=
        congrFun (congrArg (fun f : ℝ → ℂ => deriv f) h1) t
      _ = ((deriv (deriv u) t).re:ℂ) := congrFun h2 t
      _ = _ := congrArg (fun z : ℂ => (z.re:ℂ))
        (ax51_ode_second V u (E:ℂ) t (he t))
  rw [hsecond]
  apply Complex.ext
  · simp [Complex.mul_re,Complex.sub_re,Complex.sub_im,hV]; ring
  · simp [Complex.mul_im,hV]

/-- Uniqueness of the actual normalized fundamental system. -/
theorem ax76_fundamental_unique (V f g F G : ℝ → ℂ) (E : ℂ)
    (hf : atSmooth f) (hg : atSmooth g) (hF : atSmooth F) (hG : atSmooth G)
    (hfe : ∀ t, atL V f t=E*f t) (hge : ∀ t, atL V g t=E*g t)
    (hFe : ∀ t, atL V F t=E*F t) (hGe : ∀ t, atL V G t=E*G t)
    (hf0 : f 0=1) (hf1 : deriv f 0=0) (hg0 : g 0=0) (hg1 : deriv g 0=1)
    (hF0 : F 0=1) (hF1 : deriv F 0=0) (hG0 : G 0=0) (hG1 : deriv G 0=1) :
    F=f ∧ G=g := by
  constructor
  · funext t
    rw [ax51_solution_initial V f g F E hf hg hF hfe hge hFe hf0 hf1 hg0 hg1 t,hF0,hF1]
    simp
  · funext t
    rw [ax51_solution_initial V f g G E hf hg hG hfe hge hGe hf0 hf1 hg0 hg1 t,hG0,hG1]
    simp

/-- Construct an actual real trace from the globally existing normalized
fundamental solutions; the trace reality hypothesis is discharged. -/
theorem ax76_fundamental_real_trace (V : ℝ → ℂ) (T E : ℝ) (hT : T≠0)
    (hV : atSmooth V) (hp : Function.Periodic V T) (hr : ∀ t, (V t).im=0) :
    ∃ D : ℝ, ∃ f g : ℝ → ℂ, atSmooth f ∧ atSmooth g ∧
      (∀ t, atL V f t=(E:ℂ)*f t) ∧ (∀ t, atL V g t=(E:ℂ)*g t) ∧
      f 0=1 ∧ deriv f 0=0 ∧ g 0=0 ∧ deriv g 0=1 ∧ f T+deriv g T=(D:ℂ) := by
  obtain ⟨f,g,hf,hg,hf0,hf1,hg0,hg1,hfe,hge⟩ := ax59_fundamental_exists V (E:ℂ) T hT hV hp
  obtain ⟨hF,hdF,hFe⟩ := ax76_real_projection V f E hr hf hfe
  obtain ⟨hG,hdG,hGe⟩ := ax76_real_projection V g E hr hg hge
  refine ⟨(f T).re+(deriv g T).re,fun t => ((f t).re:ℂ),fun t => ((g t).re:ℂ),
    hF,hG,hFe,hGe,?_,?_,?_,?_,?_⟩
  · simp [hf0]
  · rw [hdF,hf1]; simp
  · simp [hg0]
  · rw [hdG,hg1]; simp
  · rw [hdG,Complex.ofReal_add]

/-- Complete complex spectrum of the actual whole-line operator in terms
of the genuine real monodromy trace of a smooth real periodic potential. -/
theorem ax76_actual_complex_floquet (v : Lp ℂ ⊤ (volume : Measure ℝ))
    (V : ℝ → ℂ) (T : ℝ) (hv : (fun t => v t) =ᵐ[volume] V)
    (hreal : ∀ᵐ x ∂(volume : Measure ℝ), (starRingEnd ℂ) (v x)=v x)
    (hT : 0<T) (hV : atSmooth V) (hp : Function.Periodic V T)
    (hr : ∀ t, (V t).im=0) :
    ∃ D : ℝ → ℝ,
      (∀ E : ℝ, ∃ f g : ℝ → ℂ, atSmooth f ∧ atSmooth g ∧
        (∀ t, atL V f t=(E:ℂ)*f t) ∧ (∀ t, atL V g t=(E:ℂ)*g t) ∧
        f 0=1 ∧ deriv f 0=0 ∧ g 0=0 ∧ deriv g 0=1 ∧ f T+deriv g T=(D E:ℂ)) ∧
      ax54Spectrum v={z : ℂ | ∃ E : ℝ, z=(E:ℂ) ∧ |D E|≤2} := by
  classical
  choose D hD using (fun E : ℝ => ax76_fundamental_real_trace V T E hT.ne' hV hp hr)
  exact ⟨D,hD,ax76_complex_spectrum_of_real_trace v V T hv hreal hT hV hp D hD⟩

end AX76
end EBP

#print axioms EBP.AX76.ax76_complex_norm_square
#print axioms EBP.AX76.ax76_entire_dslope
#print axioms EBP.AX76.ax76_entire_linear_factor
#print axioms EBP.AX76.ax76_cancel_power_centre
#print axioms EBP.AX76.ax76_entire_quadratic_factor
#print axioms EBP.AX76.ax76_resonance_quotient_local
#print axioms EBP.AX76.ax76_entire_factor_isolated
#print axioms EBP.AX76.ax76_complex_endpoint_product_entire
#print axioms EBP.AX76.ax76_complex_endpoint_product_zero_iff
#print axioms EBP.AX76.ax76_complex_endpoint_product_simple_factor
#print axioms EBP.AX76.ax76_simple_edge_quotient_local
#print axioms EBP.AX76.ax76_glue_analytic_quotient
#print axioms EBP.AX76.ax76_analytic_quotient_unique
#print axioms EBP.AX76.ax76_analytic_quotient_identity
#print axioms EBP.AX76.ax76_entire_simple_zero_factor
#print axioms EBP.AX76.ax76_reduced_square_cancel_centre
#print axioms EBP.AX76.ax76_reduced_square_simple_edge_centre
#print axioms EBP.AX76.ax76_contour_sine_square
#print axioms EBP.AX76.ax76_contour_sinh_abs_square
#print axioms EBP.AX76.ax76_contour_large_imag
#print axioms EBP.AX76.ax76_contour_radius_cofinal
#print axioms EBP.AX76.ax76_contour_radius_sine
#print axioms EBP.AX76.ax76_contour_real_deficit
#print axioms EBP.AX76.ax76_contour_uniform_sine
#print axioms EBP.AX76.ax76_entire_polynomial_of_circle_growth
#print axioms EBP.AX76.ax76_contour_endpoint_growth
#print axioms EBP.AX76.ax76_punctured_continuous_eq
#print axioms EBP.AX76.ax76_exact_double_zero_value
#print axioms EBP.AX76.ax76_exact_double_zero_isolated
#print axioms EBP.AX76.ax76_exact_double_zero_factor_unique
#print axioms EBP.AX76.ax76_cancel_linear_everywhere
#print axioms EBP.AX76.ax76_exact_double_zero_of_quotient
#print axioms EBP.AX76.ax76_exact_double_zero_at_simple_edge
#print axioms EBP.AX76.ax76_complex_polynomial_eval_ext
#print axioms EBP.AX76.ax76_complex_polynomial_root_division
#print axioms EBP.AX76.ax76_complex_polynomial_linear_eval
#print axioms EBP.AX76.ax76_complex_polynomial_double_division
#print axioms EBP.AX76.ax76_polynomial_double_eval
#print axioms EBP.AX76.ax76_polynomial_double_remove_root
#print axioms EBP.AX76.ax76_polynomial_double_remove_local
#print axioms EBP.AX76.ax76_complex_divisor_polynomial_monic
#print axioms EBP.AX76.ax76_complex_divisor_polynomial_eval
#print axioms EBP.AX76.ax76_complex_divisor_polynomial_natDegree
#print axioms EBP.AX76.ax76_complex_divisor_polynomial_root_iff
#print axioms EBP.AX76.ax76_complex_rootfree_polynomial_constant
#print axioms EBP.AX76.ax76_polynomial_double_divisor_factorization
#print axioms EBP.AX76.ax76_complex_endpoint_product_at_imaginary_ne_zero
#print axioms EBP.AX76.ax76_complex_endpoint_product_isolated
#print axioms EBP.AX76.ax76_entire_divisor_quotient
#print axioms EBP.AX76.ax76_entire_eq_of_local_eq
#print axioms EBP.AX76.ax76_entire_cancel_nonzero
#print axioms EBP.AX76.ax76_entire_square_sign
#print axioms EBP.AX76.ax76_symmetric_graph_imaginary
#print axioms EBP.AX76.ax76_symmetric_graph_lower
#print axioms EBP.AX76.ax76_symmetric_graph_shift_bound
#print axioms EBP.AX76.ax76_symmetric_graph_antilipschitz
#print axioms EBP.AX76.ax76_symmetric_graph_closed_range
#print axioms EBP.AX76.ax76_symmetric_graph_dense_onto
#print axioms EBP.AX76.ax76_symmetric_graph_onto_inverse
#print axioms EBP.AX76.ax76_symmetric_graph_dense_inverse
#print axioms EBP.AX76.ax76_symmetric_graph_adjoint_le
#print axioms EBP.AX76.ax76_symmetric_graph_adjoint_eq_of_two_onto
#print axioms EBP.AX76.ax76_selfadjoint_graph_shift_onto
#print axioms EBP.AX76.ax76_selfadjoint_graph_nonreal_inverse
#print axioms EBP.AX76.ax76_actual_nonreal_resolvent
#print axioms EBP.AX76.ax76_actual_spectrum_real
#print axioms EBP.AX76.ax76_complex_spectrum_of_real_trace
#print axioms EBP.AX76.ax76_reduced_entire_of_zero_classification
#print axioms EBP.AX76.ax76_reduced_square_factorization
#print axioms EBP.AX76.ax76_real_projection
#print axioms EBP.AX76.ax76_fundamental_unique
#print axioms EBP.AX76.ax76_fundamental_real_trace
#print axioms EBP.AX76.ax76_actual_complex_floquet


/-! AX77: actual entire energy frames and high-energy contour reconstruction.
Adapted from the supplied SAP source without external project imports.
The original equation uses q=-V. The remaining local zero classification
is explicitly exposed in the final theorem, not asserted as an axiom. -/
namespace EBP
namespace AX77
open Set Filter MeasureTheory Polynomial
open scoped Topology MeasureTheory Polynomial NNReal ENNReal


theorem ax77_cross_bound (a b : ℝ) : |2*a*b| ≤ a^2+b^2 := by
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg (a+b),sq_nonneg (a-b)]

theorem ax77_periodic_potential_bound (q : ℝ → ℝ) (L : ℝ) (hL : L≠0)
    (hq : Continuous q) (hp : Function.Periodic q L) :
    ∃ Q : ℝ, 0≤Q ∧ ∀ t, |q t|≤Q := by
  apply ax54_periodic_real_bound (fun t => |q t|) L hL hq.abs
  intro t
  change |q (t+L)|=|q t|
  rw [hp t]

theorem ax77_characteristic_eigenvector {a b c d m : ℂ}
    (h : m^2-(a+d)*m+(a*d-b*c)=0) :
    ∃ x y : ℂ, (x≠0 ∨ y≠0) ∧ a*x+b*y=m*x ∧ c*x+d*y=m*y := by
  apply ax30_floquet_characteristic_eigen a b c d m
  linear_combination h

theorem ax77_energy_gronwall (D d : ℝ → ℝ) (k : ℝ)
    (hd : ∀ t, HasDerivAt D (d t) t) (hb : ∀ t, |d t|≤k*D t) (t : ℝ) :
    D t≤Real.exp (k*|t|)*D 0 := by
  have hplus (s : ℝ) : HasDerivAt (fun x => Real.exp (k*x)*D x)
      (Real.exp (k*s)*(k*D s+d s)) s := by
    have hk : HasDerivAt (fun x : ℝ => k*x) k s := by
      simpa using (hasDerivAt_id s).const_mul k
    have he : HasDerivAt (fun x : ℝ => Real.exp (k*x))
        (Real.exp (k*s)*k) s := hk.exp
    exact (he.mul (hd s)).congr_deriv (by ring)
  have hminus (s : ℝ) : HasDerivAt (fun x => Real.exp (-k*x)*D x)
      (Real.exp (-k*s)*(d s-k*D s)) s := by
    have hk : HasDerivAt (fun x : ℝ => -k*x) (-k) s := by
      simpa using (hasDerivAt_id s).const_mul (-k)
    have he : HasDerivAt (fun x : ℝ => Real.exp (-k*x))
        (Real.exp (-k*s)*(-k)) s := hk.exp
    exact (he.mul (hd s)).congr_deriv (by ring)
  have hm : Monotone (fun x => Real.exp (k*x)*D x) := by
    apply monotone_of_deriv_nonneg (fun s => (hplus s).differentiableAt)
    intro s
    rw [(hplus s).deriv]
    exact mul_nonneg (Real.exp_pos _).le (by linarith [(abs_le.mp (hb s)).1])
  have ha : Antitone (fun x => Real.exp (-k*x)*D x) := by
    apply antitone_of_deriv_nonpos (fun s => (hminus s).differentiableAt)
    intro s
    rw [(hminus s).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [(abs_le.mp (hb s)).2])
  by_cases ht : 0≤t
  · have h := ha ht
    change Real.exp (-k*t)*D t≤Real.exp (-k*0)*D 0 at h
    rw [mul_zero,Real.exp_zero,one_mul] at h
    have hp := mul_le_mul_of_nonneg_left h (Real.exp_pos (k*t)).le
    rw [← mul_assoc,← Real.exp_add,show k*t+ -k*t=0 by ring,Real.exp_zero,one_mul] at hp
    rw [abs_of_nonneg ht]
    exact hp
  · have ht' : t≤0 := le_of_not_ge ht
    have h := hm ht'
    change Real.exp (k*t)*D t≤Real.exp (k*0)*D 0 at h
    rw [mul_zero,Real.exp_zero,one_mul] at h
    have hp := mul_le_mul_of_nonneg_left h (Real.exp_pos (-k*t)).le
    rw [← mul_assoc,← Real.exp_add,show -k*t+k*t=0 by ring,Real.exp_zero,one_mul] at hp
    rw [abs_of_nonpos ht',show k*(-t)= -k*t by ring]
    exact hp


def AX77ComplexODESolution (q : ℝ → ℝ) (E : ℂ) (y p : ℝ → ℂ) : Prop :=
  (∀ t, HasDerivAt y (p t) t) ∧
  (∀ t, HasDerivAt p (-(E+(q t : ℂ))*y t) t)


structure AX77ComplexEnergyFrame (q : ℝ → ℝ) (E : ℂ) where
  y : ℝ → ℂ
  p : ℝ → ℂ
  z : ℝ → ℂ
  r : ℝ → ℂ
  first : AX77ComplexODESolution q E y p
  second : AX77ComplexODESolution q E z r
  y0 : y 0=1
  p0 : p 0=0
  z0 : z 0=0
  r0 : r 0=1


theorem ax77_complex_energy_frame_exists (q : ℝ → ℝ) (E : ℂ) (L : ℝ) (hL : L≠0)
    (hq : Continuous q) (hp : Function.Periodic q L) : Nonempty (AX77ComplexEnergyFrame q E) := by
  let V : ℝ → ℂ := fun t => -(q t : ℂ)
  have hV : Continuous V := (Complex.continuous_ofReal.comp hq).neg
  have hper : Function.Periodic (fun t => ‖V t-E‖) L := by
    intro t
    change ‖-(q (t+L):ℂ)-E‖=‖-(q t:ℂ)-E‖
    rw [hp t]
  obtain ⟨M,hM,hb⟩ := ax54_periodic_real_bound _ L hL (hV.sub continuous_const).norm hper
  let K : ℝ≥0 := ⟨M,hM⟩
  have hsol (a b : ℂ) : ∃ y p : ℝ → ℂ, y 0=a ∧ p 0=b ∧ AX77ComplexODESolution q E y p := by
    obtain ⟨z,hz,hdz⟩ := ax59_global_linear_ode (ax59Field V E) (1+K)
      (ax59_field_lipschitz V E K hb) (fun t => by simp [ax59Field])
      (fun x => by unfold ax59Field; exact continuous_const.prodMk ((hV.sub continuous_const).mul continuous_const)) (a,b)
    refine ⟨fun t => (z t).1,fun t => (z t).2,congrArg Prod.fst hz,congrArg Prod.snd hz,?_,?_⟩
    · intro t
      exact (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t (hdz t)
    · intro t
      have h := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t (hdz t)
      change HasDerivAt (fun t => (z t).2) ((V t-E)*(z t).1) t at h
      exact h.congr_deriv (by dsimp [V]; ring)
  obtain ⟨y,p,hy,hp0,hf⟩ := hsol 1 0
  obtain ⟨z,r,hz,hr,hg⟩ := hsol 0 1
  exact ⟨⟨y,p,z,r,hf,hg,hy,hp0,hz,hr⟩⟩


noncomputable def ax77ComplexEnergyFrame (q : ℝ → ℝ) (L : ℝ) (hL : 0<L)
    (hq : Continuous q) (hp : Function.Periodic q L) (E : ℂ) : AX77ComplexEnergyFrame q E :=
  Classical.choice (ax77_complex_energy_frame_exists q E L hL.ne' hq hp)


theorem ax77_complex_ode_wronskian {q : ℝ → ℝ} {E : ℂ} {y p z r : ℝ → ℂ}
    (h : AX77ComplexODESolution q E y p) (g : AX77ComplexODESolution q E z r) (s t : ℝ) :
    y s*r s-p s*z s=y t*r t-p t*z t := by
  have hd (x : ℝ) : HasDerivAt (fun x => y x*r x-p x*z x) 0 x :=
    (((h.1 x).mul (g.2 x)).sub ((h.2 x).mul (g.1 x))).congr_deriv (by ring)
  exact is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) s t


theorem ax77_complex_ode_frame_det {q : ℝ → ℝ} {E : ℂ} (F : AX77ComplexEnergyFrame q E) (t : ℝ) :
    F.y t*F.r t-F.z t*F.p t=1 := by
  have h := ax77_complex_ode_wronskian F.first F.second 0 t
  rw [F.y0,F.p0,F.z0,F.r0] at h
  linear_combination -h


theorem ax77_complex_ode_coordinates {q : ℝ → ℝ} {E : ℂ} (F : AX77ComplexEnergyFrame q E)
    {y p : ℝ → ℂ} (h : AX77ComplexODESolution q E y p) (t : ℝ) :
    y t=y 0*F.y t+p 0*F.z t ∧ p t=y 0*F.p t+p 0*F.r t := by
  have ha := ax77_complex_ode_wronskian h F.second 0 t
  have hb := ax77_complex_ode_wronskian F.first h 0 t
  rw [F.z0,F.r0] at ha
  rw [F.y0,F.p0] at hb
  have ha' : y 0=y t*F.r t-p t*F.z t := by linear_combination ha
  have hb' : p 0=F.y t*p t-F.p t*y t := by linear_combination hb
  rw [ha',hb']
  exact ⟨by linear_combination -y t*(ax77_complex_ode_frame_det F t),
    by linear_combination -p t*(ax77_complex_ode_frame_det F t)⟩


theorem ax77_complex_ode_linear_solution {q : ℝ → ℝ} {E : ℂ} {y p z r : ℝ → ℂ}
    (h : AX77ComplexODESolution q E y p) (g : AX77ComplexODESolution q E z r) (A B : ℂ) :
    AX77ComplexODESolution q E (fun t => A*y t+B*z t) (fun t => A*p t+B*r t) := by
  constructor
  · intro t
    exact ((h.1 t).const_mul A).add ((g.1 t).const_mul B)
  · intro t
    exact (((h.2 t).const_mul A).add ((g.2 t).const_mul B)).congr_deriv (by ring)


theorem ax77_complex_solution_components {q : ℝ → ℝ} {E : ℂ} {y p : ℝ → ℂ}
    (h : AX77ComplexODESolution q E y p) (t : ℝ) :
    HasDerivAt (fun x => (y x).re) (p t).re t ∧
    HasDerivAt (fun x => (y x).im) (p t).im t ∧
    HasDerivAt (fun x => (p x).re) (-(E.re+q t)*(y t).re+E.im*(y t).im) t ∧
    HasDerivAt (fun x => (p x).im) (-(E.re+q t)*(y t).im-E.im*(y t).re) t := by
  refine ⟨Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (h.1 t),
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (h.1 t),?_,?_⟩
  · have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (h.2 t)
    apply hd.congr_deriv
    change (-(E+(q t : ℂ))*y t).re=_
    simp [Complex.mul_re,Complex.add_re,Complex.add_im,Complex.neg_re,Complex.neg_im]
  · have hd := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (h.2 t)
    apply hd.congr_deriv
    change (-(E+(q t : ℂ))*y t).im=_
    simp [Complex.mul_im,Complex.add_re,Complex.add_im,Complex.neg_re,Complex.neg_im]
    ring


noncomputable def ax77ComplexFlux (y p : ℝ → ℂ) (t : ℝ) : ℝ :=
  (y t).re*(p t).im-(y t).im*(p t).re


noncomputable def ax77ComplexMass (y : ℝ → ℂ) (t : ℝ) : ℝ := (y t).re^2+(y t).im^2


theorem ax77_complex_flux_derivative {q : ℝ → ℝ} {E : ℂ} {y p : ℝ → ℂ}
    (h : AX77ComplexODESolution q E y p) (t : ℝ) :
    HasDerivAt (ax77ComplexFlux y p) (-E.im*ax77ComplexMass y t) t := by
  obtain ⟨ha,hb,hc,hd⟩ := ax77_complex_solution_components h t
  apply ((ha.mul hd).sub (hb.mul hc)).congr_deriv
  unfold ax77ComplexMass
  ring


theorem ax77_complex_mass_integral_positive {q : ℝ → ℝ} {E : ℂ} {y p : ℝ → ℂ} {L : ℝ}
    (h : AX77ComplexODESolution q E y p) (hL : 0<L) (hn : y 0≠0 ∨ p 0≠0) :
    0<(∫ t in 0..L,ax77ComplexMass y t) := by
  have ha : Continuous (fun x => (y x).re) := continuous_iff_continuousAt.mpr
    (fun x => (ax77_complex_solution_components h x).1.continuousAt)
  have hb : Continuous (fun x => (y x).im) := continuous_iff_continuousAt.mpr
    (fun x => (ax77_complex_solution_components h x).2.1.continuousAt)
  have hc : Continuous (ax77ComplexMass y) := (ha.pow 2).add (hb.pow 2)
  apply intervalIntegral.integral_pos hL hc.continuousOn
  · intro t _
    unfold ax77ComplexMass
    positivity
  · by_contra! hz
    have hzr (t : ℝ) (ht : t∈Icc (0:ℝ) L) : (y t).re=0 := by
      have he := hz t ht
      unfold ax77ComplexMass at he
      nlinarith [sq_nonneg (y t).im]
    have hzi (t : ℝ) (ht : t∈Icc (0:ℝ) L) : (y t).im=0 := by
      have he := hz t ht
      unfold ax77ComplexMass at he
      nlinarith [sq_nonneg (y t).re]
    have hmem : (0:ℝ)∈Icc (0:ℝ) L := ⟨le_rfl,hL.le⟩
    have hy0 : y 0=0 := Complex.ext (by simpa using hzr 0 hmem) (by simpa using hzi 0 hmem)
    have hu : UniqueDiffWithinAt ℝ (Icc (0:ℝ) L) 0 := uniqueDiffOn_Icc hL 0 hmem
    have hdr : HasDerivWithinAt (fun x => (y x).re) 0 (Icc (0:ℝ) L) 0 := by
      apply (hasDerivAt_const (x:=(0:ℝ)) (c:=(0:ℝ))).hasDerivWithinAt.congr
      · exact hzr
      · exact hzr 0 hmem
    have hdi : HasDerivWithinAt (fun x => (y x).im) 0 (Icc (0:ℝ) L) 0 := by
      apply (hasDerivAt_const (x:=(0:ℝ)) (c:=(0:ℝ))).hasDerivWithinAt.congr
      · exact hzi
      · exact hzi 0 hmem
    have hpr : (p 0).re=0 := (((ax77_complex_solution_components h 0).1.hasDerivWithinAt).derivWithin hu).symm.trans (hdr.derivWithin hu)
    have hpi : (p 0).im=0 := (((ax77_complex_solution_components h 0).2.1.hasDerivWithinAt).derivWithin hu).symm.trans (hdi.derivWithin hu)
    have hp0 : p 0=0 := Complex.ext (by simpa using hpr) (by simpa using hpi)
    exact hn.elim (fun hh => hh hy0) (fun hh => hh hp0)


theorem ax77_complex_boundary_energy_real {q : ℝ → ℝ} {E : ℂ} {y p : ℝ → ℂ} {L : ℝ}
    (h : AX77ComplexODESolution q E y p) (hL : 0<L) (hn : y 0≠0 ∨ p 0≠0)
    (hb : ax77ComplexFlux y p L=ax77ComplexFlux y p 0) : E.im=0 := by
  have ha : Continuous (fun x => (y x).re) := continuous_iff_continuousAt.mpr
    (fun x => (ax77_complex_solution_components h x).1.continuousAt)
  have hi : Continuous (fun x => (y x).im) := continuous_iff_continuousAt.mpr
    (fun x => (ax77_complex_solution_components h x).2.1.continuousAt)
  have hc : Continuous (ax77ComplexMass y) := (ha.pow 2).add (hi.pow 2)
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=L)
    (fun t _ => ax77_complex_flux_derivative h t)
    ((continuous_const.mul hc).intervalIntegrable 0 L)
  rw [intervalIntegral.integral_const_mul,hb,sub_self] at hInt
  have hpos := ax77_complex_mass_integral_positive h hL hn
  have hn' : -E.im=0 := (mul_eq_zero.mp hInt).resolve_right hpos.ne'
  exact neg_eq_zero.mp hn'


theorem ax77_complex_dirichlet_zero_real {q : ℝ → ℝ} {E : ℂ} {L : ℝ}
    (F : AX77ComplexEnergyFrame q E) (hL : 0<L) (hz : F.z L=0) : E.im=0 := by
  apply ax77_complex_boundary_energy_real F.second hL (Or.inr ?_) ?_
  · rw [F.r0]
    exact one_ne_zero
  · simp [ax77ComplexFlux,hz,F.z0]


theorem ax77_complex_boundary_multiplier_real {q : ℝ → ℝ} {E m : ℂ} {y p : ℝ → ℂ} {L : ℝ}
    (h : AX77ComplexODESolution q E y p) (hL : 0<L) (hn : y 0≠0 ∨ p 0≠0)
    (hm : m.re^2+m.im^2=1) (hy : y L=m*y 0) (hp : p L=m*p 0) : E.im=0 := by
  apply ax77_complex_boundary_energy_real h hL hn
  unfold ax77ComplexFlux
  rw [hy,hp]
  simp only [Complex.mul_re,Complex.mul_im]
  linear_combination ((y 0).re*(p 0).im-(y 0).im*(p 0).re)*hm


theorem ax77_complex_trace_edge_real {q : ℝ → ℝ} {E : ℂ} {L : ℝ}
    (F : AX77ComplexEnergyFrame q E) (hL : 0<L) (he : (F.y L+F.r L)^2=4) : E.im=0 := by
  have hh : (F.y L+F.r L-2)*(F.y L+F.r L+2)=0 := by linear_combination he
  have hm : ∃ m : ℂ, m.re^2+m.im^2=1 ∧
      m^2-(F.y L+F.r L)*m+(F.y L*F.r L-F.z L*F.p L)=0 := by
    rcases mul_eq_zero.mp hh with h | h
    · refine ⟨1,by norm_num,?_⟩
      linear_combination -h+ax77_complex_ode_frame_det F L
    · refine ⟨-1,by norm_num,?_⟩
      linear_combination h+ax77_complex_ode_frame_det F L
  obtain ⟨m,hu,hchar⟩ := hm
  obtain ⟨x,y,hv⟩ := ax77_characteristic_eigenvector hchar
  let u := fun t => x*F.y t+y*F.z t
  let p := fun t => x*F.p t+y*F.r t
  have hs : AX77ComplexODESolution q E u p := ax77_complex_ode_linear_solution F.first F.second x y
  have h0 : u 0=x := by simp [u,F.y0,F.z0]
  have h1 : p 0=y := by simp [p,F.p0,F.r0]
  apply ax77_complex_boundary_multiplier_real hs hL ?_ hu ?_ ?_
  · rw [h0,h1]
    exact hv.1
  · rw [h0]
    change x*F.y L+y*F.z L=m*x
    linear_combination hv.2.1
  · rw [h1]
    change x*F.p L+y*F.r L=m*y
    linear_combination hv.2.2


theorem ax77_complex_mixed_wronskian_integral {q : ℝ → ℝ} {E B : ℂ}
    {y p z r : ℝ → ℂ} (hy : AX77ComplexODESolution q E y p)
    (hz : AX77ComplexODESolution q B z r) (a b : ℝ) :
    y b*r b-p b*z b-(y a*r a-p a*z a)=(E-B)*(∫ t in a..b,y t*z t) := by
  have hd (t : ℝ) : HasDerivAt (fun x => y x*r x-p x*z x) ((E-B)*(y t*z t)) t :=
    (((hy.1 t).mul (hz.2 t)).sub ((hy.2 t).mul (hz.1 t))).congr_deriv (by ring)
  have hc : Continuous (fun t => y t*z t) :=
    (continuous_iff_continuousAt.mpr (fun t => (hy.1 t).continuousAt)).mul
      (continuous_iff_continuousAt.mpr (fun t => (hz.1 t).continuousAt))
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=a) (b:=b)
    (fun t _ => hd t) ((continuous_const.mul hc).intervalIntegrable a b)
  rw [intervalIntegral.integral_const_mul] at hh
  exact hh.symm


theorem ax77_complex_mixed_frame_transfer {q : ℝ → ℝ} {E B : ℂ}
    (F : AX77ComplexEnergyFrame q E) (G : AX77ComplexEnergyFrame q B) (L : ℝ) :
    F.r L*G.y L-F.z L*G.p L=1+(B-E)*(∫ t in 0..L,F.z t*G.y t) ∧
    F.y L*G.p L-F.p L*G.y L=-(B-E)*(∫ t in 0..L,F.y t*G.y t) ∧
    F.r L*G.z L-F.z L*G.r L=(B-E)*(∫ t in 0..L,F.z t*G.z t) ∧
    F.y L*G.r L-F.p L*G.z L=1-(B-E)*(∫ t in 0..L,F.y t*G.z t) := by
  have h1 := ax77_complex_mixed_wronskian_integral F.second G.first 0 L
  have h2 := ax77_complex_mixed_wronskian_integral F.first G.first 0 L
  have h3 := ax77_complex_mixed_wronskian_integral F.second G.second 0 L
  have h4 := ax77_complex_mixed_wronskian_integral F.first G.second 0 L
  rw [F.z0,F.r0,G.y0,G.p0] at h1
  rw [F.y0,F.p0,G.y0,G.p0] at h2
  rw [F.z0,F.r0,G.z0,G.r0] at h3
  rw [F.y0,F.p0,G.z0,G.r0] at h4
  exact ⟨by linear_combination -h1,by linear_combination h2,
    by linear_combination -h3,by linear_combination h4⟩


theorem ax77_complex_mixed_trace_difference {q : ℝ → ℝ} {E B : ℂ}
    (F : AX77ComplexEnergyFrame q E) (G : AX77ComplexEnergyFrame q B) (L : ℝ) :
    G.y L+G.r L-(F.y L+F.r L)=(B-E)*
      (F.y L*(∫ t in 0..L,F.z t*G.y t)-F.z L*(∫ t in 0..L,F.y t*G.y t)+
       F.p L*(∫ t in 0..L,F.z t*G.z t)-F.r L*(∫ t in 0..L,F.y t*G.z t)) := by
  obtain ⟨h1,h2,h3,h4⟩ := ax77_complex_mixed_frame_transfer F G L
  linear_combination F.y L*h1+F.z L*h2+F.p L*h3+F.r L*h4-
    (G.y L+G.r L)*(ax77_complex_ode_frame_det F L)


noncomputable def ax77ComplexRebasedFrame {q : ℝ → ℝ} {E : ℂ}
    (F : AX77ComplexEnergyFrame q E) (t : ℝ) : AX77ComplexEnergyFrame (fun x => q (x+t)) E := by
  have hy : AX77ComplexODESolution (fun x => q (x+t)) E (fun x => F.y (x+t)) (fun x => F.p (x+t)) := by
    constructor
    · intro x
      have hs : HasDerivAt (fun u : ℝ => u+t) 1 x := by
        simpa only [id_eq] using (hasDerivAt_id x).add_const t
      simpa only [Function.comp_def,one_smul] using (F.first.1 (x+t)).scomp x hs
    · intro x
      have hs : HasDerivAt (fun u : ℝ => u+t) 1 x := by
        simpa only [id_eq] using (hasDerivAt_id x).add_const t
      simpa only [Function.comp_def,one_smul] using (F.first.2 (x+t)).scomp x hs
  have hz : AX77ComplexODESolution (fun x => q (x+t)) E (fun x => F.z (x+t)) (fun x => F.r (x+t)) := by
    constructor
    · intro x
      have hs : HasDerivAt (fun u : ℝ => u+t) 1 x := by
        simpa only [id_eq] using (hasDerivAt_id x).add_const t
      simpa only [Function.comp_def,one_smul] using (F.second.1 (x+t)).scomp x hs
    · intro x
      have hs : HasDerivAt (fun u : ℝ => u+t) 1 x := by
        simpa only [id_eq] using (hasDerivAt_id x).add_const t
      simpa only [Function.comp_def,one_smul] using (F.second.2 (x+t)).scomp x hs
  refine ⟨_,_,_,_,ax77_complex_ode_linear_solution hy hz (F.r t) (-F.p t),
    ax77_complex_ode_linear_solution hy hz (-F.z t) (F.y t),?_,?_,?_,?_⟩
  · simp only [zero_add]
    linear_combination ax77_complex_ode_frame_det F t
  · simp only [zero_add]
    ring
  · simp only [zero_add]
    ring
  · simp only [zero_add]
    linear_combination ax77_complex_ode_frame_det F t


noncomputable def ax77ComplexMovingDirichlet {q : ℝ → ℝ} {E : ℂ}
    (F : AX77ComplexEnergyFrame q E) (L t : ℝ) : ℂ :=
  F.y t*F.z (t+L)-F.z t*F.y (t+L)


theorem ax77_complex_rebased_dirichlet {q : ℝ → ℝ} {E : ℂ}
    (F : AX77ComplexEnergyFrame q E) (L t : ℝ) :
    (ax77ComplexRebasedFrame F t).z L=ax77ComplexMovingDirichlet F L t := by
  change -F.z t*F.y (L+t)+F.y t*F.z (L+t)=_
  unfold ax77ComplexMovingDirichlet
  rw [add_comm L t]
  ring


theorem ax77_complex_moving_dirichlet_zero_real {q : ℝ → ℝ} {E : ℂ} {L : ℝ}
    (F : AX77ComplexEnergyFrame q E) (hL : 0<L) (t : ℝ)
    (hz : ax77ComplexMovingDirichlet F L t=0) : E.im=0 :=
  ax77_complex_dirichlet_zero_real (ax77ComplexRebasedFrame F t) hL
    ((ax77_complex_rebased_dirichlet F L t).trans hz)


noncomputable def ax77ComplexWeightedEnergy (rho : ℝ) (y p : ℝ → ℂ) (t : ℝ) : ℝ :=
  rho^2*((y t).re^2+(y t).im^2)+(p t).re^2+(p t).im^2


theorem ax77_complex_weighted_energy_derivative {q : ℝ → ℝ} {E : ℂ} {y p : ℝ → ℂ}
    (h : AX77ComplexODESolution q E y p) (rho t : ℝ) :
    HasDerivAt (ax77ComplexWeightedEnergy rho y p)
      ((rho^2-(E.re+q t))*(2*(y t).re*(p t).re+2*(y t).im*(p t).im)+
        E.im*(2*(y t).im*(p t).re-2*(y t).re*(p t).im)) t := by
  obtain ⟨hy,hi,hp,hj⟩ := ax77_complex_solution_components h t
  exact (((((hy.pow 2).add (hi.pow 2)).const_mul (rho^2)).add (hp.pow 2)).add (hj.pow 2)).congr_deriv (by ring)


theorem ax77_complex_weighted_cross_bound (rho x y v w : ℝ) :
    |rho*(2*x*v+2*y*w)|≤rho^2*(x^2+y^2)+v^2+w^2 ∧
    |rho*(2*y*v-2*x*w)|≤rho^2*(x^2+y^2)+v^2+w^2 := by
  have h1 := ax77_cross_bound (rho*x) v
  have h2 := ax77_cross_bound (rho*y) w
  have h3 := ax77_cross_bound (rho*y) v
  have h4 := ax77_cross_bound (rho*x) w
  have he1 : rho*(2*x*v+2*y*w)=2*(rho*x)*v+2*(rho*y)*w := by ring
  have he2 : rho*(2*y*v-2*x*w)=2*(rho*y)*v+ -(2*(rho*x)*w) := by ring
  constructor
  · rw [he1]
    calc
      _ ≤ |2*(rho*x)*v|+|2*(rho*y)*w| := abs_add_le _ _
      _ ≤ (rho*x)^2+v^2+((rho*y)^2+w^2) := add_le_add h1 h2
      _ = _ := by ring
  · rw [he2]
    calc
      _ ≤ |2*(rho*y)*v|+|-(2*(rho*x)*w)| := abs_add_le _ _
      _ ≤ (rho*y)^2+v^2+((rho*x)^2+w^2) := by rw [abs_neg]; exact add_le_add h3 h4
      _ = _ := by ring


theorem ax77_complex_weighted_energy_bound {q : ℝ → ℝ} {E : ℂ} {y p : ℝ → ℂ}
    (h : AX77ComplexODESolution q E y p) (rho : ℝ) (hr : 0<rho)
    (hA : ∀ t, |E.re+q t|≤rho^2) (hB : |E.im|≤rho^2) (t : ℝ) :
    ax77ComplexWeightedEnergy rho y p t≤Real.exp (3*rho*|t|)*ax77ComplexWeightedEnergy rho y p 0 := by
  let D := ax77ComplexWeightedEnergy rho y p
  let d := fun t => (rho^2-(E.re+q t))*(2*(y t).re*(p t).re+2*(y t).im*(p t).im)+
        E.im*(2*(y t).im*(p t).re-2*(y t).re*(p t).im)
  apply ax77_energy_gronwall D d (3*rho) (ax77_complex_weighted_energy_derivative h rho) ?_ t
  intro s
  obtain ⟨h1,h2⟩ := ax77_complex_weighted_cross_bound rho (y s).re (y s).im (p s).re (p s).im
  change _≤D s at h1 h2
  have hcoef : |rho^2-(E.re+q s)|≤2*rho^2 := by
    have hq := abs_le.mp (hA s)
    exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  let u := 2*(y s).re*(p s).re+2*(y s).im*(p s).im
  let v := 2*(y s).im*(p s).re-2*(y s).re*(p s).im
  change |rho*u|≤D s at h1
  change |rho*v|≤D s at h2
  have ha : |(rho^2-(E.re+q s))*u|≤2*rho*D s := by
    rw [abs_mul]
    have hu : rho*|u|≤D s := by simpa only [abs_mul,abs_of_pos hr] using h1
    calc
      _ ≤ (2*rho^2)*|u| := mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
      _ = (2*rho)*(rho*|u|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hu (by positivity)
  have hb : |E.im*v|≤rho*D s := by
    rw [abs_mul]
    have hv : rho*|v|≤D s := by simpa only [abs_mul,abs_of_pos hr] using h2
    calc
      _ ≤ rho^2*|v| := mul_le_mul_of_nonneg_right hB (abs_nonneg _)
      _ = rho*(rho*|v|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hv hr.le
  change |(rho^2-(E.re+q s))*u+E.im*v|≤3*rho*D s
  calc
    _ ≤ |(rho^2-(E.re+q s))*u|+|E.im*v| := abs_add_le _ _
    _ ≤ 2*rho*D s+rho*D s := add_le_add ha hb
    _ = _ := by ring


theorem ax77_complex_dirichlet_growth {q : ℝ → ℝ} {E : ℂ}
    (F : AX77ComplexEnergyFrame q E) (Q : ℝ) (hQ : 0≤Q) (hq : ∀ t, |q t|≤Q) (t : ℝ) :
    let rho := Real.sqrt (1+|E.re|+|E.im|+Q)
    rho^2*ax77ComplexMass F.z t≤Real.exp (3*rho*|t|) := by
  let rho := Real.sqrt (1+|E.re|+|E.im|+Q)
  have hs : rho^2=1+|E.re|+|E.im|+Q := Real.sq_sqrt (by linarith [abs_nonneg E.re,abs_nonneg E.im])
  have hr : 0<rho := Real.sqrt_pos.2 (by linarith [abs_nonneg E.re,abs_nonneg E.im])
  have ha (s : ℝ) : |E.re+q s|≤rho^2 := by
    rw [hs]
    exact (abs_add_le _ _).trans (by linarith [hq s,abs_nonneg E.im])
  have hb : |E.im|≤rho^2 := by rw [hs]; linarith [abs_nonneg E.re]
  have h := ax77_complex_weighted_energy_bound F.second rho hr ha hb t
  have h0 : ax77ComplexWeightedEnergy rho F.z F.r 0=1 := by
    norm_num [ax77ComplexWeightedEnergy,F.z0,F.r0]
  rw [h0,mul_one] at h
  unfold ax77ComplexWeightedEnergy at h
  unfold ax77ComplexMass
  exact le_trans (by nlinarith [sq_nonneg (F.r t).re,sq_nonneg (F.r t).im]) h


theorem ax77_complex_moving_dirichlet_growth {q : ℝ → ℝ} {E : ℂ}
    (F : AX77ComplexEnergyFrame q E) (Q : ℝ) (hQ : 0≤Q) (hq : ∀ t, |q t|≤Q) (L t : ℝ) :
    let rho := Real.sqrt (1+|E.re|+|E.im|+Q)
    rho^2*((ax77ComplexMovingDirichlet F L t).re^2+(ax77ComplexMovingDirichlet F L t).im^2)
      ≤Real.exp (3*rho*|L|) := by
  have h := ax77_complex_dirichlet_growth (ax77ComplexRebasedFrame F t) Q hQ (fun x => hq (x+t)) L
  dsimp only at h ⊢
  unfold ax77ComplexMass at h
  rw [ax77_complex_rebased_dirichlet] at h
  exact h


theorem ax77_complex_normalized_bound {q : ℝ → ℝ} {E : ℂ} {y p : ℝ → ℂ}
    (h : AX77ComplexODESolution q E y p) (rho : ℝ) (hr : 1≤rho)
    (hA : ∀ t, |E.re+q t|≤rho^2) (hB : |E.im|≤rho^2)
    (h0 : ax77ComplexWeightedEnergy rho y p 0≤rho^2) (t : ℝ) :
    ‖y t‖≤rho*Real.exp (3*rho*|t|) ∧ ‖p t‖≤rho*Real.exp (3*rho*|t|) := by
  have hG := ax77_complex_weighted_energy_bound h rho (by linarith) hA hB t
  have hG' := hG.trans (mul_le_mul_of_nonneg_left h0 (Real.exp_pos _).le)
  let C := Real.exp (3*rho*|t|)
  have hC : 1≤C := by
    dsimp [C]
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by positivity)
  have hD : rho^2*‖y t‖^2+‖p t‖^2≤C*rho^2 := by
    rw [AX76.ax76_complex_norm_square (y t),AX76.ax76_complex_norm_square (p t)]
    unfold ax77ComplexWeightedEnergy at hG'
    dsimp [C]
    linarith only [hG']
  have hr2 : 1≤rho^2 := by nlinarith [sq_nonneg (rho-1)]
  have hy : ‖y t‖^2≤rho^2*‖y t‖^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hr2) (sq_nonneg ‖y t‖)]
  have hy' : ‖y t‖^2≤C*rho^2 := by nlinarith [sq_nonneg ‖p t‖]
  have hp' : ‖p t‖^2≤C*rho^2 := by nlinarith [mul_nonneg (sq_nonneg rho) (sq_nonneg ‖y t‖)]
  have hcc : C*rho^2≤(rho*C)^2 := by
    have hh : 0≤C*(C-1) := mul_nonneg (by linarith) (by linarith)
    nlinarith [mul_nonneg (sq_nonneg rho) hh]
  change ‖y t‖≤rho*C ∧ ‖p t‖≤rho*C
  exact ⟨le_of_sq_le_sq (hy'.trans hcc) (mul_nonneg (by linarith) (by linarith)),
    le_of_sq_le_sq (hp'.trans hcc) (mul_nonneg (by linarith) (by linarith))⟩


theorem ax77_complex_frame_uniform_bound {q : ℝ → ℝ} {E : ℂ}
    (F : AX77ComplexEnergyFrame q E) (rho : ℝ) (hr : 1≤rho)
    (hA : ∀ t, |E.re+q t|≤rho^2) (hB : |E.im|≤rho^2) (t : ℝ) :
    ‖F.y t‖≤rho*Real.exp (3*rho*|t|) ∧ ‖F.p t‖≤rho*Real.exp (3*rho*|t|) ∧
    ‖F.z t‖≤rho*Real.exp (3*rho*|t|) ∧ ‖F.r t‖≤rho*Real.exp (3*rho*|t|) := by
  obtain ⟨hy,hp⟩ := ax77_complex_normalized_bound F.first rho hr hA hB (by
    simp [ax77ComplexWeightedEnergy,F.y0,F.p0]) t
  obtain ⟨hz,hh⟩ := ax77_complex_normalized_bound F.second rho hr hA hB (by
    simp [ax77ComplexWeightedEnergy,F.z0,F.r0]
    rw [abs_of_nonneg (show 0≤rho by linarith)]
    exact hr) t
  exact ⟨hy,hp,hz,hh⟩


noncomputable def ax77ComplexPairWeight (E B : ℂ) (Q : ℝ) : ℝ :=
  1+|E.re|+|E.im|+|B.re|+|B.im|+Q


noncomputable def ax77ComplexPairBound (E B : ℂ) (Q t : ℝ) : ℝ :=
  let rho := ax77ComplexPairWeight E B Q
  rho*Real.exp (3*rho*|t|)


theorem ax77_complex_pair_bound_continuous (E : ℂ) (Q : ℝ) :
    Continuous (fun x : ℂ × ℝ => ax77ComplexPairBound E x.1 Q x.2) := by
  unfold ax77ComplexPairBound ax77ComplexPairWeight
  dsimp only
  fun_prop


theorem ax77_complex_pair_weight_ge_one (E B : ℂ) {Q : ℝ} (hQ : 0≤Q) :
    1≤ax77ComplexPairWeight E B Q := by
  unfold ax77ComplexPairWeight
  linarith [abs_nonneg E.re,abs_nonneg E.im,abs_nonneg B.re,abs_nonneg B.im]


theorem ax77_complex_pair_frame_bound {q : ℝ → ℝ} {E B : ℂ}
    (F : AX77ComplexEnergyFrame q E) (G : AX77ComplexEnergyFrame q B)
    (Q : ℝ) (hQ : 0≤Q) (hq : ∀ t, |q t|≤Q) {s t : ℝ} (hst : |s|≤|t|) :
    let C := ax77ComplexPairBound E B Q t
    (‖F.y s‖≤C ∧ ‖F.p s‖≤C ∧ ‖F.z s‖≤C ∧ ‖F.r s‖≤C) ∧
    (‖G.y s‖≤C ∧ ‖G.p s‖≤C ∧ ‖G.z s‖≤C ∧ ‖G.r s‖≤C) := by
  let rho := ax77ComplexPairWeight E B Q
  have hr : 1≤rho := ax77_complex_pair_weight_ge_one E B hQ
  have hr2 : rho≤rho^2 := by nlinarith [sq_nonneg (rho-1)]
  have hE (x : ℝ) : |E.re+q x|≤rho^2 := by
    apply (abs_add_le _ _).trans
    refine le_trans ?_ hr2
    dsimp [rho,ax77ComplexPairWeight]
    linarith [hq x,abs_nonneg E.im,abs_nonneg B.re,abs_nonneg B.im]
  have hB (x : ℝ) : |B.re+q x|≤rho^2 := by
    apply (abs_add_le _ _).trans
    refine le_trans ?_ hr2
    dsimp [rho,ax77ComplexPairWeight]
    linarith [hq x,abs_nonneg E.re,abs_nonneg E.im,abs_nonneg B.im]
  have hEi : |E.im|≤rho^2 := by
    refine le_trans ?_ hr2
    dsimp [rho,ax77ComplexPairWeight]
    linarith [abs_nonneg E.re,abs_nonneg B.re,abs_nonneg B.im]
  have hBi : |B.im|≤rho^2 := by
    refine le_trans ?_ hr2
    dsimp [rho,ax77ComplexPairWeight]
    linarith [abs_nonneg E.re,abs_nonneg E.im,abs_nonneg B.re]
  have hh : rho*Real.exp (3*rho*|s|)≤rho*Real.exp (3*rho*|t|) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hst (by positivity))) (by linarith)
  obtain ⟨a,b,c,d⟩ := ax77_complex_frame_uniform_bound F rho hr hE hEi s
  obtain ⟨e,f,g,h⟩ := ax77_complex_frame_uniform_bound G rho hr hB hBi s
  exact ⟨⟨a.trans hh,b.trans hh,c.trans hh,d.trans hh⟩,
    ⟨e.trans hh,f.trans hh,g.trans hh,h.trans hh⟩⟩


theorem ax77_complex_interval_abs_le {s t : ℝ} (h : s∈Set.uIoc 0 t) : |s|≤|t| := by
  rcases le_total 0 t with ht | ht
  · rw [Set.uIoc_of_le ht] at h
    rw [abs_of_nonneg h.1.le,abs_of_nonneg ht]
    exact h.2
  · rw [Set.uIoc_of_ge ht] at h
    rw [abs_of_nonpos h.2,abs_of_nonpos ht]
    exact neg_le_neg h.1.le


theorem ax77_complex_mixed_integral_bound {f g : ℝ → ℂ} (C t : ℝ) (hC : 0≤C)
    (hf : ∀ s, |s|≤|t| → ‖f s‖≤C) (hg : ∀ s, |s|≤|t| → ‖g s‖≤C) :
    ‖∫ s in 0..t,f s*g s‖≤C^2*|t| := by
  have hh (s : ℝ) (hs : s∈Set.uIoc 0 t) : ‖f s*g s‖≤C^2 := by
    rw [norm_mul,pow_two]
    exact mul_le_mul (hf s (ax77_complex_interval_abs_le hs))
      (hg s (ax77_complex_interval_abs_le hs)) (norm_nonneg _) hC
  simpa only [sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const hh


theorem ax77_complex_frame_difference {q : ℝ → ℝ} {E B : ℂ}
    (F : AX77ComplexEnergyFrame q E) (G : AX77ComplexEnergyFrame q B) (t : ℝ) :
    G.y t-F.y t=(B-E)*(F.y t*(∫ s in 0..t,F.z s*G.y s)-F.z t*(∫ s in 0..t,F.y s*G.y s)) ∧
    G.p t-F.p t=(B-E)*(F.p t*(∫ s in 0..t,F.z s*G.y s)-F.r t*(∫ s in 0..t,F.y s*G.y s)) ∧
    G.z t-F.z t=(B-E)*(F.y t*(∫ s in 0..t,F.z s*G.z s)-F.z t*(∫ s in 0..t,F.y s*G.z s)) ∧
    G.r t-F.r t=(B-E)*(F.p t*(∫ s in 0..t,F.z s*G.z s)-F.r t*(∫ s in 0..t,F.y s*G.z s)) := by
  obtain ⟨h1,h2,h3,h4⟩ := ax77_complex_mixed_frame_transfer F G t
  have hd := ax77_complex_ode_frame_det F t
  exact ⟨by linear_combination F.y t*h1+F.z t*h2-G.y t*hd,
    by linear_combination F.p t*h1+F.r t*h2-G.p t*hd,
    by linear_combination F.y t*h3+F.z t*h4-G.z t*hd,
    by linear_combination F.p t*h3+F.r t*h4-G.r t*hd⟩


theorem ax77_complex_difference_majorant {q : ℝ → ℝ} {E B : ℂ}
    (F : AX77ComplexEnergyFrame q E) (G : AX77ComplexEnergyFrame q B)
    (Q : ℝ) (hQ : 0≤Q) (hq : ∀ t, |q t|≤Q) (t : ℝ) :
    let C := ax77ComplexPairBound E B Q t
    let A := ‖B-E‖*(2*C^3*|t|)
    ‖G.y t-F.y t‖≤A ∧ ‖G.p t-F.p t‖≤A ∧
      ‖G.z t-F.z t‖≤A ∧ ‖G.r t-F.r t‖≤A := by
  let C := ax77ComplexPairBound E B Q t
  have hb (s : ℝ) (hs : |s|≤|t|) := ax77_complex_pair_frame_bound F G Q hQ hq hs
  have hC : 0≤C := (norm_nonneg _).trans (hb t le_rfl).1.1
  obtain ⟨hy,hp,hz,hr⟩ := (hb t le_rfl).1
  have ha (f g : ℂ) (I J : ℂ) (hf : ‖f‖≤C) (hg : ‖g‖≤C)
      (hI : ‖I‖≤C^2*|t|) (hJ : ‖J‖≤C^2*|t|) :
      ‖(B-E)*(f*I-g*J)‖≤‖B-E‖*(2*C^3*|t|) := by
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    calc
      _ ≤ ‖f*I‖+‖g*J‖ := norm_sub_le _ _
      _ ≤ C*(C^2*|t|)+C*(C^2*|t|) := by
        rw [norm_mul,norm_mul]
        exact add_le_add (mul_le_mul hf hI (norm_nonneg _) hC)
          (mul_le_mul hg hJ (norm_nonneg _) hC)
      _ = _ := by ring
  have Izy := ax77_complex_mixed_integral_bound (f:=F.z) (g:=G.y) C t hC
    (fun s hs => (hb s hs).1.2.2.1) (fun s hs => (hb s hs).2.1)
  have Iyy := ax77_complex_mixed_integral_bound (f:=F.y) (g:=G.y) C t hC
    (fun s hs => (hb s hs).1.1) (fun s hs => (hb s hs).2.1)
  have Izz := ax77_complex_mixed_integral_bound (f:=F.z) (g:=G.z) C t hC
    (fun s hs => (hb s hs).1.2.2.1) (fun s hs => (hb s hs).2.2.2.1)
  have Iyz := ax77_complex_mixed_integral_bound (f:=F.y) (g:=G.z) C t hC
    (fun s hs => (hb s hs).1.1) (fun s hs => (hb s hs).2.2.2.1)
  obtain ⟨a,b,c,d⟩ := ax77_complex_frame_difference F G t
  exact ⟨by rw [a]; exact ha _ _ _ _ hy hz Izy Iyy,
    by rw [b]; exact ha _ _ _ _ hp hr Izy Iyy,
    by rw [c]; exact ha _ _ _ _ hy hz Izz Iyz,
    by rw [d]; exact ha _ _ _ _ hp hr Izz Iyz⟩


theorem ax77_complex_joint_of_majorant (f : ℂ → ℝ → ℂ) (Q : ℝ)
    (ht : ∀ E, Continuous (f E))
    (hd : ∀ E B t, ‖f B t-f E t‖≤‖B-E‖*(2*(ax77ComplexPairBound E B Q t)^3*|t|)) :
    Continuous (fun x : ℂ × ℝ => f x.1 x.2) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hC : ContinuousAt (fun u : ℂ × ℝ => ax77ComplexPairBound x.1 u.1 Q u.2) x :=
    (ax77_complex_pair_bound_continuous x.1 Q).continuousAt
  have hD : ContinuousAt (fun u : ℂ × ℝ => ‖u.1-x.1‖*(2*(ax77ComplexPairBound x.1 u.1 Q u.2)^3*|u.2|)) x := by
    exact ((continuous_fst.sub continuous_const).norm.continuousAt).mul
      ((continuousAt_const.mul (hC.pow 3)).mul continuous_snd.abs.continuousAt)
  have hD0 : Tendsto (fun u : ℂ × ℝ => ‖u.1-x.1‖*(2*(ax77ComplexPairBound x.1 u.1 Q u.2)^3*|u.2|))
      (𝓝 x) (𝓝 0) := by
    simpa only [sub_self,norm_zero,zero_mul] using hD.tendsto
  have hT : Tendsto (fun u : ℂ × ℝ => f x.1 u.2) (𝓝 x) (𝓝 (f x.1 x.2)) :=
    ((ht x.1).comp continuous_snd).continuousAt.tendsto
  have hZ : Tendsto (fun u : ℂ × ℝ => f u.1 u.2-f x.1 u.2) (𝓝 x) (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (Filter.Eventually.of_forall (fun u => dist_nonneg)) _ hD0
    exact Filter.Eventually.of_forall (fun u => by rw [dist_zero_right]; exact hd x.1 u.1 u.2)
  have hh := hZ.add hT
  rw [ContinuousAt]
  simpa only [sub_add_cancel,zero_add] using hh


theorem ax77_complex_frame_joint {q : ℝ → ℝ} (F : ∀ E : ℂ, AX77ComplexEnergyFrame q E)
    (Q : ℝ) (hQ : 0≤Q) (hq : ∀ t, |q t|≤Q) :
    Continuous (fun x : ℂ × ℝ => (F x.1).y x.2) ∧
    Continuous (fun x : ℂ × ℝ => (F x.1).p x.2) ∧
    Continuous (fun x : ℂ × ℝ => (F x.1).z x.2) ∧
    Continuous (fun x : ℂ × ℝ => (F x.1).r x.2) := by
  have hy := ax77_complex_joint_of_majorant (fun E t => (F E).y t) Q
    (fun E => continuous_iff_continuousAt.mpr (fun t => ((F E).first.1 t).continuousAt))
    (fun E B t => (ax77_complex_difference_majorant (F E) (F B) Q hQ hq t).1)
  have hp := ax77_complex_joint_of_majorant (fun E t => (F E).p t) Q
    (fun E => continuous_iff_continuousAt.mpr (fun t => ((F E).first.2 t).continuousAt))
    (fun E B t => (ax77_complex_difference_majorant (F E) (F B) Q hQ hq t).2.1)
  have hz := ax77_complex_joint_of_majorant (fun E t => (F E).z t) Q
    (fun E => continuous_iff_continuousAt.mpr (fun t => ((F E).second.1 t).continuousAt))
    (fun E B t => (ax77_complex_difference_majorant (F E) (F B) Q hQ hq t).2.2.1)
  have hr := ax77_complex_joint_of_majorant (fun E t => (F E).r t) Q
    (fun E => continuous_iff_continuousAt.mpr (fun t => ((F E).second.2 t).continuousAt))
    (fun E B t => (ax77_complex_difference_majorant (F E) (F B) Q hQ hq t).2.2.2)
  exact ⟨hy,hp,hz,hr⟩


theorem ax77_complex_actual_frame_joint {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L) :
    Continuous (fun x : ℂ × ℝ => (ax77ComplexEnergyFrame q L hL hq hp x.1).y x.2) ∧
    Continuous (fun x : ℂ × ℝ => (ax77ComplexEnergyFrame q L hL hq hp x.1).p x.2) ∧
    Continuous (fun x : ℂ × ℝ => (ax77ComplexEnergyFrame q L hL hq hp x.1).z x.2) ∧
    Continuous (fun x : ℂ × ℝ => (ax77ComplexEnergyFrame q L hL hq hp x.1).r x.2) := by
  obtain ⟨Q,hQ,hb⟩ := ax77_periodic_potential_bound q L hL.ne' hq hp
  exact ax77_complex_frame_joint (ax77ComplexEnergyFrame q L hL hq hp) Q hQ hb


theorem ax77_complex_mixed_integral_continuous {f : ℝ → ℂ} {g : ℂ → ℝ → ℂ}
    (hf : Continuous f) (hg : Continuous (Function.uncurry g)) (t : ℝ) :
    Continuous (fun E => ∫ s in 0..t,f s*g E s) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) _ 0 t
  exact (hf.comp continuous_snd).mul hg


theorem ax77_complex_derivative_from_factor (f C : ℂ → ℂ) (E : ℂ)
    (hc : ContinuousAt C E) (he : ∀ B, f B-f E=(B-E)*C B) :
    HasDerivAt f (C E) E := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  have ht : Tendsto C (𝓝[≠] E) (𝓝 (C E)) := hc.tendsto.mono_left nhdsWithin_le_nhds
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with B hB
  have hn : B≠E := hB
  change C B=slope f E B
  rw [slope_fun_def_field]
  change C B=(f B-f E)/(B-E)
  rw [he B]
  field_simp [sub_ne_zero.mpr hn]


theorem ax77_complex_frame_y_energy_derivative {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L) (E : ℂ) (t : ℝ) :
    let F := ax77ComplexEnergyFrame q L hL hq hp E
    HasDerivAt (fun B => (ax77ComplexEnergyFrame q L hL hq hp B).y t)
      (F.y t*(∫ s in 0..t,F.z s*F.y s)-F.z t*(∫ s in 0..t,F.y s*F.y s)) E := by
  let F := ax77ComplexEnergyFrame q L hL hq hp E
  let G := ax77ComplexEnergyFrame q L hL hq hp
  let C := fun B => F.y t*(∫ s in 0..t,F.z s*(G B).y s)-F.z t*(∫ s in 0..t,F.y s*(G B).y s)
  change HasDerivAt (fun B => (G B).y t) (C E) E
  apply ax77_complex_derivative_from_factor
  · have hz : Continuous F.z := continuous_iff_continuousAt.mpr (fun s => (F.second.1 s).continuousAt)
    have hy : Continuous F.y := continuous_iff_continuousAt.mpr (fun s => (F.first.1 s).continuousAt)
    have hg : Continuous (Function.uncurry (fun B s => (G B).y s)) :=
      (ax77_complex_actual_frame_joint hL hq hp).1
    exact ((continuous_const.mul (ax77_complex_mixed_integral_continuous hz hg t)).sub
      (continuous_const.mul (ax77_complex_mixed_integral_continuous hy hg t))).continuousAt
  · intro B
    exact (ax77_complex_frame_difference F (G B) t).1


theorem ax77_complex_frame_p_energy_derivative {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L) (E : ℂ) (t : ℝ) :
    let F := ax77ComplexEnergyFrame q L hL hq hp E
    HasDerivAt (fun B => (ax77ComplexEnergyFrame q L hL hq hp B).p t)
      (F.p t*(∫ s in 0..t,F.z s*F.y s)-F.r t*(∫ s in 0..t,F.y s*F.y s)) E := by
  let F := ax77ComplexEnergyFrame q L hL hq hp E
  let G := ax77ComplexEnergyFrame q L hL hq hp
  let C := fun B => F.p t*(∫ s in 0..t,F.z s*(G B).y s)-F.r t*(∫ s in 0..t,F.y s*(G B).y s)
  change HasDerivAt (fun B => (G B).p t) (C E) E
  apply ax77_complex_derivative_from_factor
  · have hz : Continuous F.z := continuous_iff_continuousAt.mpr (fun s => (F.second.1 s).continuousAt)
    have hy : Continuous F.y := continuous_iff_continuousAt.mpr (fun s => (F.first.1 s).continuousAt)
    have hg : Continuous (Function.uncurry (fun B s => (G B).y s)) :=
      (ax77_complex_actual_frame_joint hL hq hp).1
    exact ((continuous_const.mul (ax77_complex_mixed_integral_continuous hz hg t)).sub
      (continuous_const.mul (ax77_complex_mixed_integral_continuous hy hg t))).continuousAt
  · intro B
    exact (ax77_complex_frame_difference F (G B) t).2.1


theorem ax77_complex_frame_z_energy_derivative {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L) (E : ℂ) (t : ℝ) :
    let F := ax77ComplexEnergyFrame q L hL hq hp E
    HasDerivAt (fun B => (ax77ComplexEnergyFrame q L hL hq hp B).z t)
      (F.y t*(∫ s in 0..t,F.z s*F.z s)-F.z t*(∫ s in 0..t,F.y s*F.z s)) E := by
  let F := ax77ComplexEnergyFrame q L hL hq hp E
  let G := ax77ComplexEnergyFrame q L hL hq hp
  let C := fun B => F.y t*(∫ s in 0..t,F.z s*(G B).z s)-F.z t*(∫ s in 0..t,F.y s*(G B).z s)
  change HasDerivAt (fun B => (G B).z t) (C E) E
  apply ax77_complex_derivative_from_factor
  · have hz : Continuous F.z := continuous_iff_continuousAt.mpr (fun s => (F.second.1 s).continuousAt)
    have hy : Continuous F.y := continuous_iff_continuousAt.mpr (fun s => (F.first.1 s).continuousAt)
    have hg : Continuous (Function.uncurry (fun B s => (G B).z s)) :=
      (ax77_complex_actual_frame_joint hL hq hp).2.2.1
    exact ((continuous_const.mul (ax77_complex_mixed_integral_continuous hz hg t)).sub
      (continuous_const.mul (ax77_complex_mixed_integral_continuous hy hg t))).continuousAt
  · intro B
    exact (ax77_complex_frame_difference F (G B) t).2.2.1


theorem ax77_complex_frame_r_energy_derivative {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L) (E : ℂ) (t : ℝ) :
    let F := ax77ComplexEnergyFrame q L hL hq hp E
    HasDerivAt (fun B => (ax77ComplexEnergyFrame q L hL hq hp B).r t)
      (F.p t*(∫ s in 0..t,F.z s*F.z s)-F.r t*(∫ s in 0..t,F.y s*F.z s)) E := by
  let F := ax77ComplexEnergyFrame q L hL hq hp E
  let G := ax77ComplexEnergyFrame q L hL hq hp
  let C := fun B => F.p t*(∫ s in 0..t,F.z s*(G B).z s)-F.r t*(∫ s in 0..t,F.y s*(G B).z s)
  change HasDerivAt (fun B => (G B).r t) (C E) E
  apply ax77_complex_derivative_from_factor
  · have hz : Continuous F.z := continuous_iff_continuousAt.mpr (fun s => (F.second.1 s).continuousAt)
    have hy : Continuous F.y := continuous_iff_continuousAt.mpr (fun s => (F.first.1 s).continuousAt)
    have hg : Continuous (Function.uncurry (fun B s => (G B).z s)) :=
      (ax77_complex_actual_frame_joint hL hq hp).2.2.1
    exact ((continuous_const.mul (ax77_complex_mixed_integral_continuous hz hg t)).sub
      (continuous_const.mul (ax77_complex_mixed_integral_continuous hy hg t))).continuousAt
  · intro B
    exact (ax77_complex_frame_difference F (G B) t).2.2.2


theorem ax77_complex_frame_entire {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L) (t : ℝ) :
    let F := ax77ComplexEnergyFrame q L hL hq hp
    (∀ E, AnalyticAt ℂ (fun B => (F B).y t) E) ∧
    (∀ E, AnalyticAt ℂ (fun B => (F B).p t) E) ∧
    (∀ E, AnalyticAt ℂ (fun B => (F B).z t) E) ∧
    (∀ E, AnalyticAt ℂ (fun B => (F B).r t) E) := by
  let F := ax77ComplexEnergyFrame q L hL hq hp
  have hy : Differentiable ℂ (fun B => (F B).y t) :=
    fun E => (ax77_complex_frame_y_energy_derivative hL hq hp E t).differentiableAt
  have hpD : Differentiable ℂ (fun B => (F B).p t) :=
    fun E => (ax77_complex_frame_p_energy_derivative hL hq hp E t).differentiableAt
  have hz : Differentiable ℂ (fun B => (F B).z t) :=
    fun E => (ax77_complex_frame_z_energy_derivative hL hq hp E t).differentiableAt
  have hr : Differentiable ℂ (fun B => (F B).r t) :=
    fun E => (ax77_complex_frame_r_energy_derivative hL hq hp E t).differentiableAt
  exact ⟨hy.analyticAt,hpD.analyticAt,hz.analyticAt,hr.analyticAt⟩


noncomputable def ax77ComplexEnergyTrace {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L) (E : ℂ) : ℂ :=
  (ax77ComplexEnergyFrame q L hL hq hp E).y L+(ax77ComplexEnergyFrame q L hL hq hp E).r L


theorem ax77_complex_trace_entire {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L) (E : ℂ) :
    AnalyticAt ℂ (ax77ComplexEnergyTrace hL hq hp) E := by
  obtain ⟨hy,_,_,hr⟩ := ax77_complex_frame_entire hL hq hp L
  exact (hy E).add (hr E)


theorem ax77_complex_discriminant_entire {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L) (E : ℂ) :
    AnalyticAt ℂ (fun B => 1-(ax77ComplexEnergyTrace hL hq hp B/2)^2) E := by
  simp only [div_eq_mul_inv]
  exact analyticAt_const.sub (((ax77_complex_trace_entire hL hq hp E).mul (show AnalyticAt ℂ (fun _ : ℂ => (2:ℂ)⁻¹) E from analyticAt_const)).pow 2)


theorem ax77_complex_moving_dirichlet_entire {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L) (E : ℂ) (t : ℝ) :
    AnalyticAt ℂ (fun B => ax77ComplexMovingDirichlet (ax77ComplexEnergyFrame q L hL hq hp B) L t) E := by
  obtain ⟨hy,_,hz,_⟩ := ax77_complex_frame_entire hL hq hp t
  obtain ⟨hy',_,hz',_⟩ := ax77_complex_frame_entire hL hq hp (t+L)
  exact ((hy E).mul (hz' E)).sub ((hz E).mul (hy' E))


noncomputable def ax77ComplexDiscriminant {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L) (E : ℂ) : ℂ :=
  1-(ax77ComplexEnergyTrace hL hq hp E/2)^2


theorem ax77_complex_discriminant_zero_real {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L) (E : ℂ)
    (hz : ax77ComplexDiscriminant hL hq hp E=0) : E.im=0 := by
  apply ax77_complex_trace_edge_real (ax77ComplexEnergyFrame q L hL hq hp E) hL
  unfold ax77ComplexDiscriminant ax77ComplexEnergyTrace at hz
  linear_combination -4*hz


noncomputable def ax77ComplexMixedGram {q : ℝ → ℝ} {E B : ℂ}
    (F : AX77ComplexEnergyFrame q E) (G : AX77ComplexEnergyFrame q B) (L : ℝ) : ℂ :=
  (∫ t in 0..L,F.y t*G.y t)*(∫ t in 0..L,F.z t*G.z t)-
  (∫ t in 0..L,F.z t*G.y t)*(∫ t in 0..L,F.y t*G.z t)


theorem ax77_complex_scalar_edge_trace_exact {q : ℝ → ℝ} {E B : ℂ} {L : ℝ} {s : ℂ}
    (F : AX77ComplexEnergyFrame q E) (G : AX77ComplexEnergyFrame q B)
    (hs : s^2=1) (ha : F.y L=s) (hb : F.z L=0) (hc : F.p L=0) (hd : F.r L=s) :
    2-s*(G.y L+G.r L)=(B-E)^2*ax77ComplexMixedGram F G L := by
  obtain ⟨h1,h2,h3,h4⟩ := ax77_complex_mixed_frame_transfer F G L
  simp only [ha,hb,hc,hd,zero_mul,sub_zero] at h1 h2 h3 h4
  have hx : s*G.y L-1=(B-E)*(∫ t in 0..L,F.z t*G.y t) := by linear_combination h1
  have hy : s*G.r L-1=-(B-E)*(∫ t in 0..L,F.y t*G.z t) := by linear_combination h4
  have hz : s*G.z L=(B-E)*(∫ t in 0..L,F.z t*G.z t) := by linear_combination h3
  have hw : s*G.p L=-(B-E)*(∫ t in 0..L,F.y t*G.y t) := by linear_combination h2
  have hh : (s*G.y L-1)*(s*G.r L-1)-(s*G.z L)*(s*G.p L)=
      (B-E)^2*ax77ComplexMixedGram F G L := by
    rw [hx,hy,hz,hw]
    unfold ax77ComplexMixedGram
    ring
  linear_combination hh-s^2*ax77_complex_ode_frame_det G L-hs


theorem ax77_complex_mixed_gram_continuous {q : ℝ → ℝ} {L : ℝ} {E : ℂ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (F : AX77ComplexEnergyFrame q E) :
    Continuous (fun B => ax77ComplexMixedGram F (ax77ComplexEnergyFrame q L hL hq hp B) L) := by
  have hy : Continuous F.y := continuous_iff_continuousAt.mpr (fun t => (F.first.1 t).continuousAt)
  have hz : Continuous F.z := continuous_iff_continuousAt.mpr (fun t => (F.second.1 t).continuousAt)
  obtain ⟨hY,_,hZ,_⟩ := ax77_complex_actual_frame_joint hL hq hp
  exact ((ax77_complex_mixed_integral_continuous (g := fun B t => (ax77ComplexEnergyFrame q L hL hq hp B).y t) hy hY L).mul
    (ax77_complex_mixed_integral_continuous (g := fun B t => (ax77ComplexEnergyFrame q L hL hq hp B).z t) hz hZ L)).sub
    ((ax77_complex_mixed_integral_continuous (g := fun B t => (ax77ComplexEnergyFrame q L hL hq hp B).y t) hz hY L).mul
      (ax77_complex_mixed_integral_continuous (g := fun B t => (ax77ComplexEnergyFrame q L hL hq hp B).z t) hy hZ L))


theorem ax77_complex_real_energy_of_im_zero (z : ℂ) (hz : z.im=0) : (z.re:ℂ)=z := by
  apply Complex.ext
  · simp
  · simpa only [Complex.ofReal_im] using hz.symm


theorem ax77_complex_square_energy_defect (w : ℂ) :
    ‖((‖w‖^2:ℝ):ℂ)-w^2‖=2*‖w‖*|w.im| := by
  have h := AX76.ax76_complex_norm_square w
  have hs : ‖((‖w‖^2:ℝ):ℂ)-w^2‖^2=(2*‖w‖*|w.im|)^2 := by
    rw [AX76.ax76_complex_norm_square]
    simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,pow_two,Complex.mul_re,Complex.mul_im,zero_sub]
    have ha : |w.im| * |w.im| = w.im * w.im := by
      simpa only [pow_two] using sq_abs w.im
    have hb : ‖w‖*‖w‖=w.re*w.re+w.im*w.im := by simpa only [pow_two] using h
    calc
      _ = 4 * (w.re*w.re+w.im*w.im) * (w.im*w.im) := by rw [hb]; ring
      _ = 4 * (‖w‖*‖w‖) * (|w.im| * |w.im|) := by rw [hb,ha]
      _ = _ := by ring
  have hn : 0≤2*‖w‖*|w.im| := by positivity
  nlinarith [norm_nonneg (((‖w‖^2:ℝ):ℂ)-w^2)]


theorem ax77_complex_perturbed_energy_defect (w : ℂ) (q Q : ℝ) (hq : |q|≤Q) :
    ‖((‖w‖^2:ℝ):ℂ)-(w^2+(q:ℂ))‖≤2*‖w‖*|w.im|+Q := by
  calc
    _ = ‖(((‖w‖^2:ℝ):ℂ)-w^2)-(q:ℂ)‖ := by congr 1; ring
    _ ≤ ‖((‖w‖^2:ℝ):ℂ)-w^2‖+‖(q:ℂ)‖ := norm_sub_le _ _
    _ ≤ _ := by rw [ax77_complex_square_energy_defect,Complex.norm_real,Real.norm_eq_abs]; linarith


theorem ax77_complex_weighted_cross_norm (rho : ℝ) (_hr : 0<rho) (y p : ℂ) :
    rho*(2*‖y‖*‖p‖)≤rho^2*‖y‖^2+‖p‖^2 := by
  nlinarith [sq_nonneg (rho*‖y‖-‖p‖)]


theorem ax77_complex_weighted_energy_norm (rho : ℝ) (y p : ℝ → ℂ) (t : ℝ) :
    ax77ComplexWeightedEnergy rho y p t=rho^2*‖y t‖^2+‖p t‖^2 := by
  unfold ax77ComplexWeightedEnergy
  rw [AX76.ax76_complex_norm_square,AX76.ax76_complex_norm_square]
  ring


theorem ax77_complex_weighted_energy_derivative_product {q : ℝ → ℝ} {E : ℂ} {y p : ℝ → ℂ}
    (h : AX77ComplexODESolution q E y p) (rho t : ℝ) :
    HasDerivAt (ax77ComplexWeightedEnergy rho y p)
      (2*((((rho^2:ℝ):ℂ)-(E+(q t:ℂ)))*y t*star (p t)).re) t := by
  apply (ax77_complex_weighted_energy_derivative h rho t).congr_deriv
  simp only [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
    Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.star_def,
    Complex.conj_re,Complex.conj_im,add_zero,zero_sub]
  ring


theorem ax77_complex_weighted_energy_sharp_derivative {q : ℝ → ℝ} {w : ℂ} {y p : ℝ → ℂ}
    (hw : w≠0) (Q : ℝ) (hQ : 0≤Q) (hq : ∀ t, |q t|≤Q) (t : ℝ) :
    |2*((((‖w‖^2:ℝ):ℂ)-(w^2+(q t:ℂ)))*y t*star (p t)).re| ≤
      (2*|w.im|+Q/‖w‖)*ax77ComplexWeightedEnergy ‖w‖ y p t := by
  let C := (((‖w‖^2:ℝ):ℂ)-(w^2+(q t:ℂ)))
  have hr : 0<‖w‖ := norm_pos_iff.mpr hw
  have hC := ax77_complex_perturbed_energy_defect w (q t) Q (hq t)
  have hx := ax77_complex_weighted_cross_norm ‖w‖ hr (y t) (p t)
  have hk : 0≤2*|w.im|+Q/‖w‖ := by positivity
  change |2*(C*y t*star (p t)).re|≤_
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2),ax77_complex_weighted_energy_norm]
  calc
    _ ≤ 2*‖C*y t*star (p t)‖ := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)
    _ = ‖C‖*(2*‖y t‖*‖p t‖) := by rw [norm_mul,norm_mul,norm_star]; ring
    _ ≤ (2*‖w‖*|w.im|+Q)*(2*‖y t‖*‖p t‖) := mul_le_mul_of_nonneg_right hC (by positivity)
    _ = (2*|w.im|+Q/‖w‖)*(‖w‖*(2*‖y t‖*‖p t‖)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hx hk


theorem ax77_complex_weighted_energy_sharp_bound {q : ℝ → ℝ} {w : ℂ} {y p : ℝ → ℂ}
    (h : AX77ComplexODESolution q (w^2) y p) (hw : w≠0)
    (Q : ℝ) (hQ : 0≤Q) (hq : ∀ t, |q t|≤Q) (t : ℝ) :
    ax77ComplexWeightedEnergy ‖w‖ y p t≤
      Real.exp ((2*|w.im|+Q/‖w‖)*|t|)*ax77ComplexWeightedEnergy ‖w‖ y p 0 := by
  exact ax77_energy_gronwall _ _ _ (fun s => ax77_complex_weighted_energy_derivative_product h ‖w‖ s)
    (fun s => ax77_complex_weighted_energy_sharp_derivative hw Q hQ hq s) t


theorem ax77_complex_frame_sharp_bound {q : ℝ → ℝ} {w : ℂ}
    (F : AX77ComplexEnergyFrame q (w^2)) (hw : w≠0)
    (Q : ℝ) (hQ : 0≤Q) (hq : ∀ t, |q t|≤Q) (t : ℝ) :
    let M := Real.exp ((2*|w.im|+Q/‖w‖)*|t|)
    ‖w‖^2*‖F.y t‖^2+‖F.p t‖^2≤M*‖w‖^2 ∧
      ‖w‖^2*‖F.z t‖^2+‖F.r t‖^2≤M := by
  have hy := ax77_complex_weighted_energy_sharp_bound F.first hw Q hQ hq t
  have hz := ax77_complex_weighted_energy_sharp_bound F.second hw Q hQ hq t
  rw [ax77_complex_weighted_energy_norm,ax77_complex_weighted_energy_norm,F.y0,F.p0] at hy
  rw [ax77_complex_weighted_energy_norm,ax77_complex_weighted_energy_norm,F.z0,F.r0] at hz
  constructor
  · simpa using hy
  · simpa using hz


theorem ax77_complex_moving_dirichlet_sharp_bound {q : ℝ → ℝ} {w : ℂ}
    (F : AX77ComplexEnergyFrame q (w^2)) (hw : w≠0)
    (Q : ℝ) (hQ : 0≤Q) (hq : ∀ t, |q t|≤Q) (L t : ℝ) :
    ‖w‖^2*‖ax77ComplexMovingDirichlet F L t‖^2≤
      Real.exp ((2*|w.im|+Q/‖w‖)*|L|) := by
  have h := (ax77_complex_frame_sharp_bound (ax77ComplexRebasedFrame F t) hw Q hQ
    (fun x => hq (x+t)) L).2
  rw [ax77_complex_rebased_dirichlet] at h
  exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) h


theorem ax77_complex_cos_real_derivative (w : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.cos (w*(s:ℂ))) (-w*Complex.sin (w*(t:ℂ))) t := by
  have ha : HasDerivAt (fun s : ℝ => w*(s:ℂ)) w t := by
    simpa using ((Complex.ofRealCLM.hasFDerivAt).hasDerivAt.const_mul w :
      HasDerivAt (fun s : ℝ => w*(s:ℂ)) (w*Complex.ofRealCLM 1) t)
  have hc := ((Complex.hasDerivAt_cos (w*(t:ℂ))).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t ha
  apply hc.congr_deriv
  change w * (-Complex.sin (w*(t:ℂ))) = _
  ring


theorem ax77_complex_sin_real_derivative (w : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.sin (w*(s:ℂ))) (w*Complex.cos (w*(t:ℂ))) t := by
  have ha : HasDerivAt (fun s : ℝ => w*(s:ℂ)) w t := by
    simpa using ((Complex.ofRealCLM.hasFDerivAt).hasDerivAt.const_mul w :
      HasDerivAt (fun s : ℝ => w*(s:ℂ)) (w*Complex.ofRealCLM 1) t)
  have hc := ((Complex.hasDerivAt_sin (w*(t:ℂ))).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t ha
  apply hc.congr_deriv
  change w * Complex.cos (w*(t:ℂ)) = _
  rfl


noncomputable def ax77FreeComplexFrame (w : ℂ) (hw : w≠0) : AX77ComplexEnergyFrame (fun _ => 0) (w^2) where
  y t := Complex.cos (w*(t:ℂ))
  p t := -w*Complex.sin (w*(t:ℂ))
  z t := Complex.sin (w*(t:ℂ))/w
  r t := Complex.cos (w*(t:ℂ))
  first := by
    constructor
    · exact ax77_complex_cos_real_derivative w
    · intro t
      apply ((ax77_complex_sin_real_derivative w t).const_mul (-w)).congr_deriv
      simp only [Complex.ofReal_zero,add_zero]
      ring
  second := by
    constructor
    · intro t
      apply ((ax77_complex_sin_real_derivative w t).div_const w).congr_deriv
      field_simp
    · intro t
      apply (ax77_complex_cos_real_derivative w t).congr_deriv
      simp only [Complex.ofReal_zero,add_zero]
      field_simp
  y0 := by simp
  p0 := by simp
  z0 := by simp
  r0 := by simp


theorem ax77_complex_mixed_potential_wronskian {q v : ℝ → ℝ} {E : ℂ}
    {y p z r : ℝ → ℂ} (hy : AX77ComplexODESolution q E y p)
    (hz : AX77ComplexODESolution v E z r) (hq : Continuous q) (hv : Continuous v) (a b : ℝ) :
    y b*r b-p b*z b-(y a*r a-p a*z a)=
      ∫ t in a..b, ((q t:ℂ)-(v t:ℂ))*y t*z t := by
  have hd (t : ℝ) : HasDerivAt (fun x => y x*r x-p x*z x)
      (((q t:ℂ)-(v t:ℂ))*y t*z t) t :=
    (((hy.1 t).mul (hz.2 t)).sub ((hy.2 t).mul (hz.1 t))).congr_deriv (by ring)
  have hcq : Continuous (fun t => (q t:ℂ)) := Complex.continuous_ofReal.comp hq
  have hcv : Continuous (fun t => (v t:ℂ)) := Complex.continuous_ofReal.comp hv
  have hcy : Continuous y := continuous_iff_continuousAt.mpr (fun t => (hy.1 t).continuousAt)
  have hcz : Continuous z := continuous_iff_continuousAt.mpr (fun t => (hz.1 t).continuousAt)
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=a) (b:=b)
    (fun t _ => hd t) (((hcq.sub hcv).mul hcy).mul hcz |>.intervalIntegrable a b)).symm


theorem ax77_complex_free_transfer {q : ℝ → ℝ} {w : ℂ}
    (F : AX77ComplexEnergyFrame q (w^2)) (hw : w≠0) (hq : Continuous q) (t : ℝ) :
    let G := ax77FreeComplexFrame w hw
    G.r t*F.y t-G.z t*F.p t=1+ (∫ s in 0..t,(q s:ℂ)*G.z s*F.y s) ∧
    G.y t*F.p t-G.p t*F.y t= -(∫ s in 0..t,(q s:ℂ)*G.y s*F.y s) ∧
    G.r t*F.z t-G.z t*F.r t= (∫ s in 0..t,(q s:ℂ)*G.z s*F.z s) ∧
    G.y t*F.r t-G.p t*F.z t=1-(∫ s in 0..t,(q s:ℂ)*G.y s*F.z s) := by
  let G := ax77FreeComplexFrame w hw
  have h1 := ax77_complex_mixed_potential_wronskian G.second F.first continuous_const hq 0 t
  have h2 := ax77_complex_mixed_potential_wronskian G.first F.first continuous_const hq 0 t
  have h3 := ax77_complex_mixed_potential_wronskian G.second F.second continuous_const hq 0 t
  have h4 := ax77_complex_mixed_potential_wronskian G.first F.second continuous_const hq 0 t
  simp only [Complex.ofReal_zero,zero_sub,neg_mul,intervalIntegral.integral_neg,
    G.y0,G.p0,G.z0,G.r0,F.y0,F.p0,F.z0,F.r0,mul_zero,mul_one] at h1 h2 h3 h4
  exact ⟨by linear_combination -h1,by linear_combination h2,
    by linear_combination -h3,by linear_combination h4⟩


theorem ax77_complex_free_frame_difference {q : ℝ → ℝ} {w : ℂ}
    (F : AX77ComplexEnergyFrame q (w^2)) (hw : w≠0) (hq : Continuous q) (t : ℝ) :
    let G := ax77FreeComplexFrame w hw
    F.y t-G.y t=G.y t*(∫ s in 0..t,(q s:ℂ)*G.z s*F.y s)-G.z t*(∫ s in 0..t,(q s:ℂ)*G.y s*F.y s) ∧
    F.p t-G.p t=G.p t*(∫ s in 0..t,(q s:ℂ)*G.z s*F.y s)-G.r t*(∫ s in 0..t,(q s:ℂ)*G.y s*F.y s) ∧
    F.z t-G.z t=G.y t*(∫ s in 0..t,(q s:ℂ)*G.z s*F.z s)-G.z t*(∫ s in 0..t,(q s:ℂ)*G.y s*F.z s) ∧
    F.r t-G.r t=G.p t*(∫ s in 0..t,(q s:ℂ)*G.z s*F.z s)-G.r t*(∫ s in 0..t,(q s:ℂ)*G.y s*F.z s) := by
  let G := ax77FreeComplexFrame w hw
  obtain ⟨h1,h2,h3,h4⟩ := ax77_complex_free_transfer F hw hq t
  have hd := ax77_complex_ode_frame_det G t
  exact ⟨by linear_combination G.y t*h1+G.z t*h2-F.y t*hd,
    by linear_combination G.p t*h1+G.r t*h2-F.p t*hd,
    by linear_combination G.y t*h3+G.z t*h4-F.z t*hd,
    by linear_combination G.p t*h3+G.r t*h4-F.r t*hd⟩


noncomputable def ax77HighEnvelope (w : ℂ) (Q t : ℝ) : ℝ :=
  Real.exp ((|w.im|+Q/(2*‖w‖))*t)


theorem ax77_high_envelope_square (w : ℂ) (Q t : ℝ) (hw : w ≠ 0) :
    (ax77HighEnvelope w Q t)^2 = Real.exp ((2*|w.im|+Q/‖w‖)*t) := by
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  unfold ax77HighEnvelope
  rw [pow_two, ← Real.exp_add]
  congr 1
  field_simp; ring


theorem ax77_high_envelope_pos (w : ℂ) (Q t : ℝ) : 0 < ax77HighEnvelope w Q t :=
  Real.exp_pos _


theorem ax77_high_frame_norms {q : ℝ → ℝ} {w : ℂ}
    (F : AX77ComplexEnergyFrame q (w^2)) (hw : w ≠ 0)
    (Q : ℝ) (hQ : 0 ≤ Q) (hq : ∀ s, |q s| ≤ Q) (t : ℝ) :
    ‖F.y t‖ ≤ ax77HighEnvelope w Q |t| ∧
    ‖F.p t‖ ≤ ‖w‖*ax77HighEnvelope w Q |t| ∧
    ‖w‖*‖F.z t‖ ≤ ax77HighEnvelope w Q |t| ∧
    ‖F.r t‖ ≤ ax77HighEnvelope w Q |t| := by
  obtain ⟨hy,hz⟩ := ax77_complex_frame_sharp_bound F hw Q hQ hq t
  rw [← ax77_high_envelope_square w Q |t| hw] at hy hz
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hm := ax77_high_envelope_pos w Q |t|
  have hy' : ‖w‖^2*‖F.y t‖^2 ≤ (ax77HighEnvelope w Q |t|)^2*‖w‖^2 :=
    le_trans (le_add_of_nonneg_right (sq_nonneg _)) hy
  have hy'' : ‖F.y t‖^2 ≤ (ax77HighEnvelope w Q |t|)^2 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < ‖w‖^2)
    calc
      ‖w‖^2*‖F.y t‖^2 ≤ (ax77HighEnvelope w Q |t|)^2*‖w‖^2 := hy'
      _ = _ := mul_comm _ _
  have hp' : ‖F.p t‖^2 ≤ (‖w‖*ax77HighEnvelope w Q |t|)^2 := by
    calc
      _ ≤ ‖w‖^2*‖F.y t‖^2+‖F.p t‖^2 := le_add_of_nonneg_left (by positivity)
      _ ≤ _ := hy.trans_eq (by ring)
  have hz' : (‖w‖*‖F.z t‖)^2 ≤ (ax77HighEnvelope w Q |t|)^2 := by
    rw [mul_pow]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans hz
  have hr' : ‖F.r t‖^2 ≤ (ax77HighEnvelope w Q |t|)^2 :=
    (le_add_of_nonneg_left (by positivity)).trans hz
  exact ⟨by nlinarith [norm_nonneg (F.y t)],by nlinarith [norm_nonneg (F.p t),mul_nonneg hn.le hm.le],
    by nlinarith [mul_nonneg hn.le (norm_nonneg (F.z t))],by nlinarith [norm_nonneg (F.r t)]⟩


theorem ax77_high_free_trig (w : ℂ) (hw : w ≠ 0) (t : ℝ) :
    ‖Complex.sin (w*(t:ℂ))‖ ≤ Real.exp (|w.im| * |t|) ∧
    ‖Complex.cos (w*(t:ℂ))‖ ≤ Real.exp (|w.im| * |t|) := by
  have h := ax77_high_frame_norms (ax77FreeComplexFrame w hw) hw 0 (le_refl 0)
    (fun _ => by simp) t
  have hz := h.2.2.1
  have hy := h.1
  change ‖w‖*‖Complex.sin (w*(t:ℂ))/w‖ ≤ _ at hz
  rw [norm_div, mul_comm ‖w‖,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hw)] at hz
  exact ⟨by simpa [ax77HighEnvelope] using hz,by simpa [ax77FreeComplexFrame,ax77HighEnvelope] using hy⟩


theorem ax77_high_backward_sine (w : ℂ) (hw : w ≠ 0) (T : ℝ) :
    AX77ComplexODESolution (fun _ => 0) (w^2)
      (fun s : ℝ => Complex.sin (w*((s-T:ℝ):ℂ))/w)
      (fun s : ℝ => Complex.cos (w*((s-T:ℝ):ℂ))) := by
  constructor
  · intro s
    have hs := (hasDerivAt_id s).sub_const T
    have hd := ((ax77_complex_sin_real_derivative w (s-T)).div_const w).scomp s hs
    have he : w * Complex.cos (w*((s-T:ℝ):ℂ)) / w = Complex.cos (w*((s-T:ℝ):ℂ)) :=
      (div_eq_iff hw).2 (mul_comm _ _)
    simpa only [Function.comp_def,id_eq,one_smul,he] using hd
  · intro s
    have hs := (hasDerivAt_id s).sub_const T
    have hd := (ax77_complex_cos_real_derivative w (s-T)).scomp s hs
    have he : -(w^2 + ((0:ℝ):ℂ)) * (Complex.sin (w*((s-T:ℝ):ℂ))/w) =
        -w * Complex.sin (w*((s-T:ℝ):ℂ)) := by
      rw [← mul_div_assoc]
      apply (div_eq_iff hw).2
      simp only [Complex.ofReal_zero,add_zero]
      ring
    simpa only [Function.comp_def,id_eq,one_smul,he] using hd


theorem ax77_high_backward_cosine (w : ℂ) (T : ℝ) :
    AX77ComplexODESolution (fun _ => 0) (w^2)
      (fun s : ℝ => Complex.cos (w*((s-T:ℝ):ℂ)))
      (fun s : ℝ => -w*Complex.sin (w*((s-T:ℝ):ℂ))) := by
  constructor
  · intro s
    simpa [Function.comp_def] using (ax77_complex_cos_real_derivative w (s-T)).scomp s ((hasDerivAt_id s).sub_const T)
  · intro s
    have hd := ((ax77_complex_sin_real_derivative w (s-T)).const_mul (-w)).scomp s ((hasDerivAt_id s).sub_const T)
    have he : -(w^2 + ((0:ℝ):ℂ)) * Complex.cos (w*((s-T:ℝ):ℂ)) =
        -w * (w * Complex.cos (w*((s-T:ℝ):ℂ))) := by
      simp only [Complex.ofReal_zero,add_zero]
      ring
    simpa only [Function.comp_def,id_eq,one_smul,he] using hd


theorem ax77_high_volterra_position {q : ℝ → ℝ} {w : ℂ} {y p : ℝ → ℂ}
    (h : AX77ComplexODESolution q (w^2) y p) (hw : w ≠ 0) (hq : Continuous q) (T : ℝ) :
    y T = y 0*Complex.cos (w*(T:ℂ)) + p 0*(Complex.sin (w*(T:ℂ))/w) -
      ∫ s in 0..T, (q s:ℂ)*(Complex.sin (w*((T-s:ℝ):ℂ))/w)*y s := by
  -- Normalize the integral pointwise before using the endpoint equality.
  have hi : (∫ s in 0..T, (-(q s:ℂ))*(Complex.sin (w*((s-T:ℝ):ℂ))/w)*y s) =
      ∫ s in 0..T, (q s:ℂ)*(Complex.sin (w*((T-s:ℝ):ℂ))/w)*y s := by
    congr 1
    funext s
    rw [show s-T=-(T-s) by ring,Complex.ofReal_neg,mul_neg,Complex.sin_neg,neg_div]
    ring
  -- The simplifier may normalize the negative signs on either side of the integral.
  have hm' : -(y T) - (-(Complex.sin (w*(T:ℂ))/w)*p 0-Complex.cos (w*(T:ℂ))*y 0) =
      ∫ s in 0..T, (q s:ℂ)*(Complex.sin (w*((T-s:ℝ):ℂ))/w)*y s := by
    have hh := ax77_complex_mixed_potential_wronskian (ax77_high_backward_sine w hw T) h continuous_const hq 0 T
    change (Complex.sin (w*((T-T:ℝ):ℂ))/w)*p T-Complex.cos (w*((T-T:ℝ):ℂ))*y T-
      ((Complex.sin (w*((0-T:ℝ):ℂ))/w)*p 0-Complex.cos (w*((0-T:ℝ):ℂ))*y 0) =
      (∫ s in 0..T, (((0:ℝ):ℂ)-(q s:ℂ))*(Complex.sin (w*((s-T:ℝ):ℂ))/w)*y s) at hh
    simp only [Complex.ofReal_zero,zero_sub] at hh
    rw [hi] at hh
    simpa only [sub_self,Complex.ofReal_zero,mul_zero,Complex.sin_zero,Complex.cos_zero,
      zero_div,zero_mul,one_mul,zero_sub,Complex.ofReal_neg,mul_neg,Complex.sin_neg,Complex.cos_neg,neg_div] using hh
  linear_combination -hm'


theorem ax77_high_volterra_velocity {q : ℝ → ℝ} {w : ℂ} {y p : ℝ → ℂ}
    (h : AX77ComplexODESolution q (w^2) y p) (hq : Continuous q) (T : ℝ) :
    p T = -w*Complex.sin (w*(T:ℂ))*y 0 + Complex.cos (w*(T:ℂ))*p 0 -
      ∫ s in 0..T, (q s:ℂ)*Complex.cos (w*((T-s:ℝ):ℂ))*y s := by
  have hh := ax77_complex_mixed_potential_wronskian (ax77_high_backward_cosine w T) h continuous_const hq 0 T
  change Complex.cos (w*((T-T:ℝ):ℂ))*p T-(-w*Complex.sin (w*((T-T:ℝ):ℂ)))*y T-
    (Complex.cos (w*((0-T:ℝ):ℂ))*p 0-(-w*Complex.sin (w*((0-T:ℝ):ℂ)))*y 0) =
    (∫ s in 0..T, (((0:ℝ):ℂ)-(q s:ℂ))*Complex.cos (w*((s-T:ℝ):ℂ))*y s) at hh
  have hi : (∫ s in 0..T, (((0:ℝ):ℂ)-(q s:ℂ))*Complex.cos (w*((s-T:ℝ):ℂ))*y s) =
      -(∫ s in 0..T, (q s:ℂ)*Complex.cos (w*((T-s:ℝ):ℂ))*y s) := by
    rw [← intervalIntegral.integral_neg]
    congr 1
    funext s
    rw [show s-T=-(T-s) by ring,Complex.ofReal_neg,mul_neg,Complex.cos_neg,Complex.ofReal_zero,zero_sub]
    ring
  rw [hi] at hh
  simp only [sub_self,Complex.ofReal_zero,mul_zero,Complex.sin_zero,Complex.cos_zero,
    mul_zero,zero_mul,one_mul,sub_zero,zero_sub,Complex.ofReal_neg,mul_neg,Complex.sin_neg,Complex.cos_neg] at hh
  linear_combination hh


theorem ax77_high_envelope_split (w : ℂ) (Q T s : ℝ) (hQ : 0 ≤ Q) (hs : 0 ≤ s) (hst : s ≤ T) :
    Real.exp (|w.im| * |T-s|)*ax77HighEnvelope w Q |s| ≤ ax77HighEnvelope w Q T := by
  unfold ax77HighEnvelope
  rw [← Real.exp_add,abs_of_nonneg (sub_nonneg.mpr hst),abs_of_nonneg hs]
  apply Real.exp_le_exp.mpr
  have h : 0 ≤ Q/(2*‖w‖) := by positivity
  nlinarith [mul_nonneg h (sub_nonneg.mpr hst)]


theorem ax77_high_volterra_integral {q : ℝ → ℝ} {w : ℂ} {y : ℝ → ℂ}
    (hw : w ≠ 0) (Q B T : ℝ) (hQ : 0 ≤ Q) (hB : 0 ≤ B) (hT : 0 ≤ T)
    (hq : ∀ s, |q s| ≤ Q) (hy : ∀ s, 0 ≤ s → s ≤ T → ‖y s‖ ≤ B*ax77HighEnvelope w Q s) :
    ‖∫ s in 0..T, (q s:ℂ)*(Complex.sin (w*((T-s:ℝ):ℂ))/w)*y s‖ ≤
      Q*B*T*ax77HighEnvelope w Q T/‖w‖ ∧
    ‖∫ s in 0..T, (q s:ℂ)*Complex.cos (w*((T-s:ℝ):ℂ))*y s‖ ≤
      Q*B*T*ax77HighEnvelope w Q T := by
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hb (s : ℝ) (hs : s ∈ Set.uIoc 0 T) :
      ‖(q s:ℂ)‖*‖Complex.sin (w*((T-s:ℝ):ℂ))‖*‖y s‖ ≤ Q*B*ax77HighEnvelope w Q T ∧
      ‖(q s:ℂ)‖*‖Complex.cos (w*((T-s:ℝ):ℂ))‖*‖y s‖ ≤ Q*B*ax77HighEnvelope w Q T := by
    rw [Set.uIoc_of_le hT] at hs
    obtain ⟨hsi,hco⟩ := ax77_high_free_trig w hw (T-s)
    have hys := hy s hs.1.le hs.2
    have hqs : ‖(q s:ℂ)‖ ≤ Q := by simpa [Complex.norm_real,Real.norm_eq_abs] using hq s
    have hsplit := ax77_high_envelope_split w Q T s hQ hs.1.le hs.2
    rw [abs_of_nonneg hs.1.le] at hsplit
    have haux (a : ℝ) (ha : 0 ≤ a) (hb' : a ≤ Real.exp (|w.im| * |T-s|)) :
        ‖(q s:ℂ)‖*a*‖y s‖ ≤ Q*B*ax77HighEnvelope w Q T := by
      calc
        _ ≤ (Q*Real.exp (|w.im| * |T-s|))*(B*ax77HighEnvelope w Q s) :=
          mul_le_mul (mul_le_mul hqs hb' ha hQ) hys (norm_nonneg _) (by positivity)
        _ = (Q*B)*(Real.exp (|w.im| * |T-s|)*ax77HighEnvelope w Q s) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hsplit (mul_nonneg hQ hB)
    exact ⟨haux _ (norm_nonneg _) hsi,haux _ (norm_nonneg _) hco⟩
  have hs (s : ℝ) (hs : s ∈ Set.uIoc 0 T) :
      ‖(q s:ℂ)*(Complex.sin (w*((T-s:ℝ):ℂ))/w)*y s‖ ≤ Q*B*ax77HighEnvelope w Q T/‖w‖ := by
    rw [norm_mul,norm_mul,norm_div]
    calc
      _ = (‖(q s:ℂ)‖*‖Complex.sin (w*((T-s:ℝ):ℂ))‖*‖y s‖)/‖w‖ := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (hb s hs).1 hn.le
  have hc (s : ℝ) (hs : s ∈ Set.uIoc 0 T) :
      ‖(q s:ℂ)*Complex.cos (w*((T-s:ℝ):ℂ))*y s‖ ≤ Q*B*ax77HighEnvelope w Q T := by
    simpa only [norm_mul] using (hb s hs).2
  constructor
  · calc
      _ ≤ (Q*B*ax77HighEnvelope w Q T/‖w‖) * |T-0| := intervalIntegral.norm_integral_le_of_norm_le_const hs
      _ = _ := by rw [sub_zero,abs_of_nonneg hT]; ring
  · calc
      _ ≤ Q*B*ax77HighEnvelope w Q T * |T-0| := intervalIntegral.norm_integral_le_of_norm_le_const hc
      _ = _ := by rw [sub_zero,abs_of_nonneg hT]; ring


theorem ax77_high_frame_comparison {q : ℝ → ℝ} {w : ℂ}
    (F : AX77ComplexEnergyFrame q (w^2)) (hw : w ≠ 0) (hq : Continuous q)
    (Q T : ℝ) (hQ : 0 ≤ Q) (hT : 0 ≤ T) (hb : ∀ s, |q s| ≤ Q) :
    let M := ax77HighEnvelope w Q T
    ‖F.y T-Complex.cos (w*(T:ℂ))‖ ≤ Q*T*M/‖w‖ ∧
    ‖F.p T+w*Complex.sin (w*(T:ℂ))‖ ≤ Q*T*M ∧
    ‖F.z T-Complex.sin (w*(T:ℂ))/w‖ ≤ Q*T*M/‖w‖^2 ∧
    ‖F.r T-Complex.cos (w*(T:ℂ))‖ ≤ Q*T*M/‖w‖ := by
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hy (s : ℝ) (hs : 0 ≤ s) (_ : s ≤ T) : ‖F.y s‖ ≤ 1*ax77HighEnvelope w Q s := by
    simpa [abs_of_nonneg hs] using (ax77_high_frame_norms F hw Q hQ hb s).1
  have hz (s : ℝ) (hs : 0 ≤ s) (_ : s ≤ T) : ‖F.z s‖ ≤ (1/‖w‖)*ax77HighEnvelope w Q s := by
    have hh := (ax77_high_frame_norms F hw Q hQ hb s).2.2.1
    rw [abs_of_nonneg hs] at hh
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ hn]
    simpa only [mul_comm ‖w‖] using hh
  obtain ⟨h1,h2⟩ := ax77_high_volterra_integral hw Q 1 T hQ (by norm_num) hT hb hy
  obtain ⟨h3,h4⟩ := ax77_high_volterra_integral hw Q (1/‖w‖) T hQ (by positivity) hT hb hz
  have e1 := ax77_high_volterra_position F.first hw hq T
  have e2 := ax77_high_volterra_velocity F.first hq T
  have e3 := ax77_high_volterra_position F.second hw hq T
  have e4 := ax77_high_volterra_velocity F.second hq T
  simp only [F.y0,F.p0,F.z0,F.r0,one_mul,mul_one,zero_mul,mul_zero,add_zero,zero_add] at e1 e2 e3 e4
  dsimp
  constructor
  · rw [e1,sub_sub_cancel_left,norm_neg]
    simpa only [mul_one] using h1
  constructor
  · rw [e2]
    rw [show -w*Complex.sin (w*(T:ℂ))-(∫ s in 0..T,(q s:ℂ)*Complex.cos (w*((T-s:ℝ):ℂ))*F.y s)+w*Complex.sin (w*(T:ℂ)) = -(∫ s in 0..T,(q s:ℂ)*Complex.cos (w*((T-s:ℝ):ℂ))*F.y s) by ring,norm_neg]
    simpa only [mul_one] using h2
  constructor
  · rw [e3,sub_sub_cancel_left,norm_neg]
    convert h3 using 1; field_simp
  · rw [e4,sub_sub_cancel_left,norm_neg]
    convert h4 using 1; field_simp


theorem ax77_high_trace_comparison {q : ℝ → ℝ} {L : ℝ}
    (hL : 0 < L) (hq : Continuous q) (hp : Function.Periodic q L)
    (w : ℂ) (hw : w ≠ 0) (Q : ℝ) (hQ : 0 ≤ Q) (hb : ∀ s, |q s| ≤ Q) :
    ‖ax77ComplexEnergyTrace hL hq hp (w^2)-2*Complex.cos (w*(L:ℂ))‖ ≤
      2*Q*L*ax77HighEnvelope w Q L/‖w‖ := by
  let F := ax77ComplexEnergyFrame q L hL hq hp (w^2)
  have h := ax77_high_frame_comparison F hw hq Q L hQ hL.le hb
  change ‖F.y L+F.r L-2*Complex.cos (w*(L:ℂ))‖ ≤ _
  rw [show F.y L+F.r L-2*Complex.cos (w*(L:ℂ)) =
    (F.y L-Complex.cos (w*(L:ℂ)))+(F.r L-Complex.cos (w*(L:ℂ))) by ring]
  have hsum := add_le_add h.1 h.2.2.2
  exact (norm_add_le _ _).trans (hsum.trans_eq (by ring))


theorem ax77_high_moving_dirichlet_comparison {q : ℝ → ℝ} {L : ℝ}
    (hL : 0 < L) (hq : Continuous q) (hp : Function.Periodic q L)
    (w : ℂ) (hw : w ≠ 0) (Q : ℝ) (hQ : 0 ≤ Q) (hb : ∀ s, |q s| ≤ Q) (t : ℝ) :
    ‖ax77ComplexMovingDirichlet (ax77ComplexEnergyFrame q L hL hq hp (w^2)) L t-
      Complex.sin (w*(L:ℂ))/w‖ ≤ Q*L*ax77HighEnvelope w Q L/‖w‖^2 := by
  let F := ax77ComplexEnergyFrame q L hL hq hp (w^2)
  have hc : Continuous (fun s => q (s+t)) := hq.comp (continuous_id.add continuous_const)
  have h := ax77_high_frame_comparison (ax77ComplexRebasedFrame F t) hw hc Q L hQ hL.le (fun s => hb (s+t))
  have hz := h.2.2.1
  rw [ax77_complex_rebased_dirichlet] at hz
  exact hz


theorem ax77_high_scaled_dirichlet_comparison {q : ℝ → ℝ} {L : ℝ}
    (hL : 0 < L) (hq : Continuous q) (hp : Function.Periodic q L)
    (w : ℂ) (hw : w ≠ 0) (Q : ℝ) (hQ : 0 ≤ Q) (hb : ∀ s, |q s| ≤ Q) (t : ℝ) :
    ‖w*ax77ComplexMovingDirichlet (ax77ComplexEnergyFrame q L hL hq hp (w^2)) L t-
      Complex.sin (w*(L:ℂ))‖ ≤ Q*L*ax77HighEnvelope w Q L/‖w‖ := by
  let D := ax77ComplexMovingDirichlet (ax77ComplexEnergyFrame q L hL hq hp (w^2)) L t
  have h := ax77_high_moving_dirichlet_comparison hL hq hp w hw Q hQ hb t
  change ‖w*D-Complex.sin (w*(L:ℂ))‖ ≤ _
  rw [show w*D-Complex.sin (w*(L:ℂ)) = w*(D-Complex.sin (w*(L:ℂ))/w) by field_simp]
  rw [norm_mul]
  calc
    _ ≤ ‖w‖*(Q*L*ax77HighEnvelope w Q L/‖w‖^2) := mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ = _ := by field_simp


theorem ax77_high_discriminant_comparison {q : ℝ → ℝ} {L : ℝ}
    (hL : 0 < L) (hq : Continuous q) (hp : Function.Periodic q L)
    (w : ℂ) (hw : w ≠ 0) (Q : ℝ) (hQ : 0 ≤ Q) (hb : ∀ s, |q s| ≤ Q) :
    let M := ax77HighEnvelope w Q L
    let B := Q*L*M/‖w‖
    ‖ax77ComplexDiscriminant hL hq hp (w^2)-(Complex.sin (w*(L:ℂ)))^2‖ ≤
      B*(2*Real.exp (|w.im| * L)+B) := by
  let c := Complex.cos (w*(L:ℂ))
  let s := Complex.sin (w*(L:ℂ))
  let d := ax77ComplexEnergyTrace hL hq hp (w^2)/2
  let B := Q*L*ax77HighEnvelope w Q L/‖w‖
  have hd := ax77_high_trace_comparison hL hq hp w hw Q hQ hb
  have he : ‖d-c‖ ≤ B := by
    have hh : ‖2*(d-c)‖ ≤ 2*B := by
      change ‖2*(ax77ComplexEnergyTrace hL hq hp (w^2)/2-c)‖ ≤ _
      rw [show 2*(ax77ComplexEnergyTrace hL hq hp (w^2)/2-c) = ax77ComplexEnergyTrace hL hq hp (w^2)-2*c by ring]
      convert hd using 1; ring
    rw [norm_mul,show ‖(2:ℂ)‖=2 by norm_num] at hh
    linarith
  have hc : ‖c‖ ≤ Real.exp (|w.im| * L) := by
    simpa [c,abs_of_nonneg hL.le] using (ax77_high_free_trig w hw L).2
  have hsum : ‖d+c‖ ≤ 2*Real.exp (|w.im| * L)+B := by
    rw [show d+c=(d-c)+2*c by ring]
    have hh := norm_add_le (d-c) (2*c)
    rw [norm_mul,show ‖(2:ℂ)‖=2 by norm_num] at hh
    linarith
  have hid : ax77ComplexDiscriminant hL hq hp (w^2)-s^2 = -(d-c)*(d+c) := by
    have h := Complex.sin_sq_add_cos_sq (w*(L:ℂ))
    change s^2+c^2=1 at h
    change 1-d^2-s^2 = _
    linear_combination -h
  change ‖ax77ComplexDiscriminant hL hq hp (w^2)-s^2‖ ≤ _
  rw [hid,norm_mul,norm_neg]
  have hB : 0 ≤ B := div_nonneg (mul_nonneg (mul_nonneg hQ hL.le)
    (ax77_high_envelope_pos w Q L).le) (norm_nonneg _)
  exact mul_le_mul he hsum (norm_nonneg _) hB


theorem ax77_high_discriminant_lower {q : ℝ → ℝ} {L : ℝ}
    (hL : 0 < L) (hq : Continuous q) (hp : Function.Periodic q L)
    (w : ℂ) (hw : w ≠ 0) (Q : ℝ) (hQ : 0 ≤ Q) (hb : ∀ s, |q s| ≤ Q) :
    let B := Q*L*ax77HighEnvelope w Q L/‖w‖
    ‖Complex.sin (w*(L:ℂ))‖^2-B*(2*Real.exp (|w.im| * L)+B) ≤
      ‖ax77ComplexDiscriminant hL hq hp (w^2)‖ := by
  have h := ax77_high_discriminant_comparison hL hq hp w hw Q hQ hb
  let D := ax77ComplexDiscriminant hL hq hp (w^2)
  let s := Complex.sin (w*(L:ℂ))
  have ht := norm_add_le (s^2-D) D
  rw [sub_add_cancel,norm_pow, norm_sub_rev] at ht
  change ‖D-s^2‖ ≤ Q*L*ax77HighEnvelope w Q L/‖w‖*(2*Real.exp (|w.im| * L)+Q*L*ax77HighEnvelope w Q L/‖w‖) at h
  change ‖s‖^2-Q*L*ax77HighEnvelope w Q L/‖w‖*(2*Real.exp (|w.im| * L)+Q*L*ax77HighEnvelope w Q L/‖w‖) ≤ ‖D‖
  linarith


theorem ax77_contour_error_envelope (w : ℂ) (Q L : ℝ) (hQ : 0≤Q) (hL : 0≤L)
    (hw : 1≤‖w‖) :
    Q*L*ax77HighEnvelope w Q L/‖w‖ ≤
      (Q*L*Real.exp (Q*L/2)/‖w‖)*Real.exp (|w.im| * L) := by
  have hr : 0<‖w‖ := by linarith
  have hq : Q*L/(2*‖w‖)≤Q*L/2 := by
    apply (div_le_iff₀ (by positivity : 0<2*‖w‖)).2
    nlinarith [mul_nonneg (mul_nonneg hQ hL) (sub_nonneg.mpr hw)]
  have he : ax77HighEnvelope w Q L ≤ Real.exp (|w.im| * L)*Real.exp (Q*L/2) := by
    unfold ax77HighEnvelope
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hh : (|w.im| + Q/(2*‖w‖))*L=|w.im| * L+Q*L/(2*‖w‖) := by ring
    rw [hh]
    linarith
  calc
    _ ≤ Q*L*(Real.exp (|w.im| * L)*Real.exp (Q*L/2))/‖w‖ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (mul_nonneg hQ hL)) hr.le
    _ = _ := by ring


theorem ax77_contour_actual_separation {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (Q : ℝ) (hQ : 0≤Q) (hb : ∀ s, |q s|≤Q)
    (c : ℝ) (hc : 0<c) (a : ℝ) (ha : 0≤a) (ha1 : a≤1) (ha2 : 6*a≤c^2)
    (w : ℂ) (hw : 1≤‖w‖)
    (hsmall : Q*L*Real.exp (Q*L/2)/‖w‖≤a)
    (hs : c*Real.exp (|w.im| * L)≤‖Complex.sin (w*(L:ℂ))‖) (t : ℝ) :
    c^2/2*(Real.exp (|w.im| * L))^2 ≤ ‖ax77ComplexDiscriminant hL hq hp (w^2)‖ ∧
    ‖w*ax77ComplexMovingDirichlet (ax77ComplexEnergyFrame q L hL hq hp (w^2)) L t‖≤
      2*Real.exp (|w.im| * L) := by
  let e := Real.exp (|w.im| * L)
  let B := Q*L*ax77HighEnvelope w Q L/‖w‖
  have he : 0<e := Real.exp_pos _
  have hw0 : w≠0 := by intro h; rw [h,norm_zero] at hw; norm_num at hw
  have hB : 0≤B := div_nonneg (mul_nonneg (mul_nonneg hQ hL.le)
    (ax77_high_envelope_pos w Q L).le) (norm_nonneg _)
  have hBe : B≤a*e := (ax77_contour_error_envelope w Q L hQ hL.le hw).trans
    (mul_le_mul_of_nonneg_right hsmall he.le)
  have hsin : c^2*e^2≤‖Complex.sin (w*(L:ℂ))‖^2 := by
    have h := mul_le_mul hs hs (mul_nonneg hc.le he.le) (norm_nonneg _)
    nlinarith
  have herr : B*(2*e+B)≤c^2/2*e^2 := by
    have h1 : 2*e+B≤3*e := by
      have hh := mul_le_mul_of_nonneg_right ha1 he.le
      linarith
    calc
      _ ≤ (a*e)*(3*e) := mul_le_mul hBe h1 (add_nonneg (by positivity) hB) (mul_nonneg ha he.le)
      _ = (3*a)*e^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg e)
  constructor
  · have hh := ax77_high_discriminant_lower hL hq hp w hw0 Q hQ hb
    change ‖Complex.sin (w*(L:ℂ))‖^2-B*(2*e+B)≤_ at hh
    change c^2/2*e^2≤_
    nlinarith only [hh,hsin,herr]
  · let D := ax77ComplexMovingDirichlet (ax77ComplexEnergyFrame q L hL hq hp (w^2)) L t
    let s := Complex.sin (w*(L:ℂ))
    have hh := ax77_high_scaled_dirichlet_comparison hL hq hp w hw0 Q hQ hb t
    change ‖w*D-s‖≤B at hh
    have ht : ‖s‖≤e := by
      simpa [s,e,abs_of_nonneg hL.le] using (ax77_high_free_trig w hw0 L).1
    have h := norm_add_le (w*D-s) s
    rw [sub_add_cancel] at h
    have h1 := mul_le_mul_of_nonneg_right ha1 he.le
    change ‖w*D‖≤2*e
    nlinarith only [h,hh,ht,hBe,h1]


theorem ax77_contour_reduced_bound {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (A : Finset ℝ) (U : ℂ → ℂ) (t : ℝ)
    (hU : ∀ z, ax77ComplexDiscriminant hL hq hp z*U z=AX76.ax76ComplexEndpointProduct A z*
      (ax77ComplexMovingDirichlet (ax77ComplexEnergyFrame q L hL hq hp z) L t)^2)
    (w : ℂ) (hw : 1≤‖w‖) (c e : ℝ) (hc : 0<c) (he : 0<e)
    (hd : c^2/2*e^2≤‖ax77ComplexDiscriminant hL hq hp (w^2)‖)
    (hm : ‖w*ax77ComplexMovingDirichlet (ax77ComplexEnergyFrame q L hL hq hp (w^2)) L t‖≤2*e) :
    ‖U (w^2)‖≤(8/c^2)*‖AX76.ax76ComplexEndpointProduct A (w^2)‖/‖w‖^2 := by
  let D := ax77ComplexMovingDirichlet (ax77ComplexEnergyFrame q L hL hq hp (w^2)) L t
  let R := AX76.ax76ComplexEndpointProduct A (w^2)
  have hr : 0<‖w‖ := by linarith
  have hh := congrArg norm (hU (w^2))
  simp only [norm_mul,norm_pow] at hh
  change ‖ax77ComplexDiscriminant hL hq hp (w^2)‖*‖U (w^2)‖=‖R‖*‖D‖^2 at hh
  change ‖w*D‖≤2*e at hm
  rw [norm_mul] at hm
  have hs : ‖w‖^2*‖D‖^2≤4*e^2 := by
    have h := mul_le_mul hm hm (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
    nlinarith
  have h1 := mul_le_mul_of_nonneg_right hd (norm_nonneg (U (w^2)))
  rw [hh] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖w‖)
  have h3 := mul_le_mul_of_nonneg_left hs (norm_nonneg R)
  have h4 : (c^2/2*e^2*‖w‖^2)*‖U (w^2)‖≤‖R‖*(4*e^2) := by
    calc
      _ = ‖w‖^2*(c^2/2*e^2*‖U (w^2)‖) := by ring
      _ ≤ ‖w‖^2*(‖R‖*‖D‖^2) := h2
      _ = ‖R‖*(‖w‖^2*‖D‖^2) := by ring
      _ ≤ _ := h3
  apply (le_div_iff₀ (sq_pos_of_pos hr)).2
  apply (le_of_mul_le_mul_left _ (show 0<c^2/2*e^2 by positivity))
  calc
    _ = (c^2/2*e^2*‖w‖^2)*‖U (w^2)‖ := by ring
    _ ≤ ‖R‖*(4*e^2) := h4
    _ = _ := by field_simp; ring


theorem ax77_reduced_square_polynomial {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L)
    (A : Finset ℝ) (U : ℂ → ℂ) (t : ℝ)
    (haU : ∀ z, AnalyticAt ℂ U z)
    (hU : ∀ z, ax77ComplexDiscriminant hL hq hp z*U z=AX76.ax76ComplexEndpointProduct A z*
      (ax77ComplexMovingDirichlet (ax77ComplexEnergyFrame q L hL hq hp z) L t)^2) :
    ∃ P : Polynomial ℂ, ∀ z, U z=P.eval z := by
  obtain ⟨Q,hQ,hb⟩ := ax77_periodic_potential_bound q L hL.ne' hq hp
  obtain ⟨c,hc,R,_,hsep⟩ := AX76.ax76_contour_uniform_sine
  obtain ⟨C,hC,hprod⟩ := AX76.ax76_contour_endpoint_growth A
  let a := min 1 (c^2/6)
  have ha : 0<a := lt_min zero_lt_one (by positivity)
  have ha1 : a≤1 := min_le_left _ _
  have ha2 : 6*a≤c^2 := by have h : a≤c^2/6 := min_le_right _ _; linarith
  let K := Q*L*Real.exp (Q*L/2)
  apply AX76.ax76_entire_polynomial_of_circle_growth A.card U haU (8/c^2*C) (by positivity)
  intro M
  let N := max 1 (max (max 1 M) (K/a))
  obtain ⟨n,hn⟩ := AX76.ax76_contour_radius_cofinal (max R (L*N))
  let r := AX76.ax76ContourRadius n/L
  have hrN : N≤r := (le_div_iff₀ hL).2 (by
    have h := (le_max_right R (L*N)).trans hn
    simpa [mul_comm] using h)
  have hr1 : 1≤r := (le_max_left _ _).trans hrN
  have hrM : max 1 M≤r := (le_max_left (max 1 M) (K/a)).trans ((le_max_right 1 _).trans hrN)
  have hrK : K/a≤r := (le_max_right (max 1 M) (K/a)).trans ((le_max_right 1 _).trans hrN)
  have hr0 : 0<r := by linarith
  have hsqr : r≤r^2 := by nlinarith
  refine ⟨r^2,hrM.trans hsqr,?_⟩
  intro z hz
  obtain ⟨w,hwz⟩ := Complex.isSquare z
  have hwz' : w^2=z := by simpa [pow_two] using hwz.symm
  have hwn : ‖w‖=r := by
    have h := congrArg norm hwz'
    rw [norm_pow,hz] at h
    exact le_antisymm (le_of_sq_le_sq h.le hr0.le) (le_of_sq_le_sq h.ge (norm_nonneg _))
  have hwr : 1≤‖w‖ := by rwa [hwn]
  have hnorm : ‖w*(L:ℂ)‖=AX76.ax76ContourRadius n := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hL,hwn]
    dsimp [r]
    field_simp
  have him : (w*(L:ℂ)).im=w.im*L := by simp [Complex.mul_im]
  have hsin := hsep n ((le_max_left R (L*N)).trans hn) (w*(L:ℂ)) hnorm
  rw [him,abs_mul,abs_of_pos hL] at hsin
  have hsmall : Q*L*Real.exp (Q*L/2)/‖w‖≤a := by
    rw [hwn]
    exact (div_le_iff₀ hr0).2 (by
      have h := (div_le_iff₀ ha).1 hrK
      simpa [K,mul_comm] using h)
  have h := ax77_contour_actual_separation hL hq hp Q hQ hb c hc a ha.le ha1 ha2 w hwr hsmall hsin t
  have hu := ax77_contour_reduced_bound hL hq hp A U t hU w hwr c _ hc (Real.exp_pos _) h.1 h.2
  rw [hwz',hwn] at hu
  have hR := hprod z (by rw [hz]; nlinarith)
  have hR0 : 0≤8/c^2*‖AX76.ax76ComplexEndpointProduct A z‖ := by positivity
  calc
    _ ≤ (8/c^2)*‖AX76.ax76ComplexEndpointProduct A z‖/r^2 := hu
    _ ≤ (8/c^2)*‖AX76.ax76ComplexEndpointProduct A z‖ := (div_le_iff₀ (by positivity : 0<r^2)).2 (by
      nlinarith [mul_nonneg hR0 (show 0≤r^2-1 by nlinarith)])
    _ ≤ (8/c^2)*(C*‖z‖^A.card) := mul_le_mul_of_nonneg_left hR (by positivity)
    _ = _ := by rw [hz]; ring


noncomputable def ax77RealContourRoot (L : ℝ) (n : ℕ) : ℝ := AX76.ax76ContourRadius n/L


noncomputable def ax77RealContourEnergy (L : ℝ) (n : ℕ) : ℝ := (ax77RealContourRoot L n)^2


theorem ax77_real_contour_radius_monotone : Monotone AX76.ax76ContourRadius := by
  intro m n h
  have hc : (m:ℝ)≤(n:ℝ) := by exact_mod_cast h
  unfold AX76.ax76ContourRadius
  linarith only [mul_le_mul_of_nonneg_right hc (show 0≤2*Real.pi by positivity)]


theorem ax77_real_contour_root_pos (L : ℝ) (hL : 0<L) (n : ℕ) : 0<ax77RealContourRoot L n := by
  unfold ax77RealContourRoot AX76.ax76ContourRadius
  positivity


theorem ax77_real_contour_root_tendsto (L : ℝ) (hL : 0<L) :
    Tendsto (ax77RealContourRoot L) atTop atTop := by
  apply tendsto_atTop.2
  intro M
  obtain ⟨N,hN⟩ := AX76.ax76_contour_radius_cofinal (L*M)
  filter_upwards [eventually_ge_atTop N] with n hn
  unfold ax77RealContourRoot
  apply (le_div_iff₀ hL).2
  rw [mul_comm M L]
  exact hN.trans (ax77_real_contour_radius_monotone hn)


theorem ax77_real_contour_energy_tendsto (L : ℝ) (hL : 0<L) :
    Tendsto (ax77RealContourEnergy L) atTop atTop := by
  apply tendsto_atTop.2
  intro M
  have hr : ∀ᶠ n : ℕ in atTop, max 1 M≤ax77RealContourRoot L n :=
    (ax77_real_contour_root_tendsto L hL) (eventually_ge_atTop (max 1 M))
  filter_upwards [hr] with n hn
  have h1 := (le_max_left 1 M).trans hn
  have h2 := (le_max_right 1 M).trans hn
  unfold ax77RealContourEnergy
  nlinarith only [h1,h2,mul_nonneg (show 0≤ax77RealContourRoot L n by linarith) (sub_nonneg.mpr h1)]


theorem ax77_real_contour_sine_one (L : ℝ) (hL : 0<L) (n : ℕ) :
    Complex.sin ((ax77RealContourRoot L n:ℂ)*(L:ℂ))=1 := by
  have hr : ax77RealContourRoot L n*L=AX76.ax76ContourRadius n := by
    unfold ax77RealContourRoot
    exact div_mul_cancel₀ _ hL.ne'
  rw [← Complex.ofReal_mul,hr,← Complex.ofReal_sin]
  have hs : Real.sin (AX76.ax76ContourRadius n)=1 := by
    simpa using AX76.ax76_contour_radius_sine n 0
  rw [hs,Complex.ofReal_one]


theorem ax77_real_contour_estimates {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L) :
    ∃ K : ℝ, 0≤K ∧ ∀ n : ℕ, 1≤ax77RealContourRoot L n → ∀ t : ℝ,
      ‖(ax77RealContourRoot L n:ℂ)*ax77ComplexMovingDirichlet
        (ax77ComplexEnergyFrame q L hL hq hp (ax77RealContourEnergy L n:ℂ)) L t-1‖≤K/ax77RealContourRoot L n ∧
      ‖ax77ComplexDiscriminant hL hq hp (ax77RealContourEnergy L n:ℂ)-1‖≤
        (K/ax77RealContourRoot L n)*(2+K/ax77RealContourRoot L n) := by
  obtain ⟨Q,hQ,hb⟩ := ax77_periodic_potential_bound q L hL.ne' hq hp
  let K := Q*L*Real.exp (Q*L/2)
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  intro n hn t
  let r := ax77RealContourRoot L n
  let w : ℂ := (r:ℂ)
  let B := Q*L*ax77HighEnvelope w Q L/‖w‖
  have hr : 0<r := ax77_real_contour_root_pos L hL n
  have hw : w≠0 := by dsimp [w]; exact_mod_cast hr.ne'
  have hnorm : ‖w‖=r := by simp [w,Complex.norm_real,abs_of_pos hr]
  have him : w.im=0 := Complex.ofReal_im r
  have he : (ax77RealContourEnergy L n:ℂ)=w^2 := by
    simp only [ax77RealContourEnergy,Complex.ofReal_pow,w,r]
  have hsin : Complex.sin (w*(L:ℂ))=1 := ax77_real_contour_sine_one L hL n
  have hwr : 1≤‖w‖ := by rwa [hnorm]
  have hB : B≤K/r := by
    have h := ax77_contour_error_envelope w Q L hQ hL.le hwr
    change B≤(K/‖w‖)*Real.exp (|w.im| * L) at h
    simpa only [hnorm,him,abs_zero,zero_mul,Real.exp_zero,mul_one] using h
  have hB0 : 0≤B := div_nonneg (mul_nonneg (mul_nonneg hQ hL.le)
    (ax77_high_envelope_pos w Q L).le) (norm_nonneg _)
  rw [he]
  constructor
  · have h := ax77_high_scaled_dirichlet_comparison hL hq hp w hw Q hQ hb t
    change ‖w*ax77ComplexMovingDirichlet (ax77ComplexEnergyFrame q L hL hq hp (w^2)) L t-
      Complex.sin (w*(L:ℂ))‖≤B at h
    rw [hsin] at h
    exact h.trans hB
  · have h := ax77_high_discriminant_comparison hL hq hp w hw Q hQ hb
    change ‖ax77ComplexDiscriminant hL hq hp (w^2)-(Complex.sin (w*(L:ℂ)))^2‖≤
      B*(2*Real.exp (|w.im| * L)+B) at h
    rw [hsin,one_pow,him,abs_zero,zero_mul,Real.exp_zero,mul_one] at h
    exact h.trans (mul_le_mul hB (by linarith only [hB]) (by linarith only [hB0]) (hB0.trans hB))


theorem ax77_real_contour_normalized_limits {q : ℝ → ℝ} {L : ℝ}
    (hL : 0<L) (hq : Continuous q) (hp : Function.Periodic q L) (t : ℝ) :
    Tendsto (fun n : ℕ => (ax77RealContourRoot L n:ℂ)*ax77ComplexMovingDirichlet
        (ax77ComplexEnergyFrame q L hL hq hp (ax77RealContourEnergy L n:ℂ)) L t) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => ax77ComplexDiscriminant hL hq hp (ax77RealContourEnergy L n:ℂ)) atTop (𝓝 1) := by
  obtain ⟨K,_,hest⟩ := ax77_real_contour_estimates hL hq hp
  have hr := ax77_real_contour_root_tendsto L hL
  have hlarge : ∀ᶠ n : ℕ in atTop, 1≤ax77RealContourRoot L n := hr (eventually_ge_atTop 1)
  have hk : Tendsto (fun n : ℕ => K/ax77RealContourRoot L n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x:=K)).mul (tendsto_inv_atTop_zero.comp hr)
  have hk2 : Tendsto (fun n : ℕ => (K/ax77RealContourRoot L n)*(2+K/ax77RealContourRoot L n)) atTop (𝓝 0) := by
    simpa using hk.mul ((tendsto_const_nhds (x:=(2:ℝ))).add hk)
  constructor
  · apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => dist_nonneg)) _ hk
    filter_upwards [hlarge] with n hn
    simpa only [dist_eq_norm] using (hest n hn t).1
  · apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => dist_nonneg)) _ hk2
    filter_upwards [hlarge] with n hn
    simpa only [dist_eq_norm] using (hest n hn t).2


theorem ax77_real_contour_energy_pos (L : ℝ) (hL : 0<L) (n : ℕ) :
    0<ax77RealContourEnergy L n := sq_pos_of_pos (ax77_real_contour_root_pos L hL n)


/-- A smooth real EBP potential induces exactly the same normalized ODE frame.
The SAP sign convention is q=-V. -/
theorem ax77_frame_actual (q : ℝ → ℝ) (L : ℝ) (hL : 0<L)
    (hq : Continuous q) (hp : Function.Periodic q L) (E : ℂ)
    (hV : atSmooth (fun t => -(q t:ℂ))) :
    let F := ax77ComplexEnergyFrame q L hL hq hp E
    atSmooth F.y ∧ atSmooth F.z ∧
      (∀ t, deriv F.y t=F.p t) ∧ (∀ t, deriv F.z t=F.r t) ∧
      (∀ t, atL (fun s => -(q s:ℂ)) F.y t=E*F.y t) ∧
      (∀ t, atL (fun s => -(q s:ℂ)) F.z t=E*F.z t) := by
  dsimp only
  let F := ax77ComplexEnergyFrame q L hL hq hp E
  have hs (y p : ℝ → ℂ) (h : AX77ComplexODESolution q E y p) :
      atSmooth y ∧ (∀ t, deriv y t=p t) ∧
      ∀ t, atL (fun s => -(q s:ℂ)) y t=E*y t := by
    have hh (t : ℝ) : HasDerivAt p ((-(q t:ℂ)-E)*y t) t :=
      (h.2 t).congr_deriv (by ring)
    obtain ⟨hy,_⟩ := ax59_smooth_system (fun s => -(q s:ℂ)) y p E hV h.1 hh
    have he : deriv y=p := funext fun t => (h.1 t).deriv
    refine ⟨hy,fun t => congrFun he t,fun t => ?_⟩
    change -deriv (deriv y) t+(-(q t:ℂ))*y t=E*y t
    rw [he,(hh t).deriv]
    ring
  obtain ⟨hy,hdy,hey⟩ := hs F.y F.p F.first
  obtain ⟨hz,hdz,hez⟩ := hs F.z F.r F.second
  exact ⟨hy,hz,hdy,hdz,hey,hez⟩

/-- Actual reduced-square polynomiality, with no assumed polynomial-growth bound.
The remaining premise is the local zero-order classification of the actual discriminant. -/
theorem ax77_actual_reduced_polynomial (q : ℝ → ℝ) (L : ℝ) (hL : 0<L)
    (hq : Continuous q) (hp : Function.Periodic q L) (A : Finset ℝ) (t : ℝ)
    (hc : ∀ a : ℂ, ax77ComplexDiscriminant hL hq hp a=0 →
      (∃ K V : ℂ → ℂ, (∀ z, AnalyticAt ℂ K z) ∧ (∀ z, AnalyticAt ℂ V z) ∧
        K a≠0 ∧ (∀ z, ax77ComplexDiscriminant hL hq hp z=(z-a)*K z) ∧
        (∀ z, AX76.ax76ComplexEndpointProduct A z=(z-a)*V z)) ∨
      (∃ K V : ℂ → ℂ, (∀ z, AnalyticAt ℂ K z) ∧ (∀ z, AnalyticAt ℂ V z) ∧
        K a≠0 ∧ (∀ z, ax77ComplexDiscriminant hL hq hp z=(z-a)^2*K z) ∧
        (∀ z, ax77ComplexMovingDirichlet (ax77ComplexEnergyFrame q L hL hq hp z) L t=(z-a)*V z))) :
    ∃ P : Polynomial ℂ, ∀ z,
      ax77ComplexDiscriminant hL hq hp z*P.eval z=AX76.ax76ComplexEndpointProduct A z*
        (ax77ComplexMovingDirichlet (ax77ComplexEnergyFrame q L hL hq hp z) L t)^2 := by
  obtain ⟨U,hU,he⟩ := AX76.ax76_reduced_entire_of_zero_classification
    (ax77ComplexDiscriminant hL hq hp)
    (fun z => ax77ComplexMovingDirichlet (ax77ComplexEnergyFrame q L hL hq hp z) L t)
    (AX76.ax76ComplexEndpointProduct A)
    (ax77_complex_discriminant_entire hL hq hp)
    (fun z => ax77_complex_moving_dirichlet_entire hL hq hp z t)
    (AX76.ax76_complex_endpoint_product_entire A) hc
  obtain ⟨P,hP⟩ := ax77_reduced_square_polynomial hL hq hp A U t hU he
  exact ⟨P,fun z => by rw [← hP z]; exact he z⟩

end AX77
end EBP

#print axioms EBP.AX77.ax77_cross_bound
#print axioms EBP.AX77.ax77_periodic_potential_bound
#print axioms EBP.AX77.ax77_characteristic_eigenvector
#print axioms EBP.AX77.ax77_energy_gronwall
#print axioms EBP.AX77.ax77_complex_energy_frame_exists
#print axioms EBP.AX77.ax77_complex_ode_wronskian
#print axioms EBP.AX77.ax77_complex_ode_frame_det
#print axioms EBP.AX77.ax77_complex_ode_coordinates
#print axioms EBP.AX77.ax77_complex_ode_linear_solution
#print axioms EBP.AX77.ax77_complex_solution_components
#print axioms EBP.AX77.ax77_complex_flux_derivative
#print axioms EBP.AX77.ax77_complex_mass_integral_positive
#print axioms EBP.AX77.ax77_complex_boundary_energy_real
#print axioms EBP.AX77.ax77_complex_dirichlet_zero_real
#print axioms EBP.AX77.ax77_complex_boundary_multiplier_real
#print axioms EBP.AX77.ax77_complex_trace_edge_real
#print axioms EBP.AX77.ax77_complex_mixed_wronskian_integral
#print axioms EBP.AX77.ax77_complex_mixed_frame_transfer
#print axioms EBP.AX77.ax77_complex_mixed_trace_difference
#print axioms EBP.AX77.ax77_complex_rebased_dirichlet
#print axioms EBP.AX77.ax77_complex_moving_dirichlet_zero_real
#print axioms EBP.AX77.ax77_complex_weighted_energy_derivative
#print axioms EBP.AX77.ax77_complex_weighted_cross_bound
#print axioms EBP.AX77.ax77_complex_weighted_energy_bound
#print axioms EBP.AX77.ax77_complex_dirichlet_growth
#print axioms EBP.AX77.ax77_complex_moving_dirichlet_growth
#print axioms EBP.AX77.ax77_complex_normalized_bound
#print axioms EBP.AX77.ax77_complex_frame_uniform_bound
#print axioms EBP.AX77.ax77_complex_pair_bound_continuous
#print axioms EBP.AX77.ax77_complex_pair_weight_ge_one
#print axioms EBP.AX77.ax77_complex_pair_frame_bound
#print axioms EBP.AX77.ax77_complex_interval_abs_le
#print axioms EBP.AX77.ax77_complex_mixed_integral_bound
#print axioms EBP.AX77.ax77_complex_frame_difference
#print axioms EBP.AX77.ax77_complex_difference_majorant
#print axioms EBP.AX77.ax77_complex_joint_of_majorant
#print axioms EBP.AX77.ax77_complex_frame_joint
#print axioms EBP.AX77.ax77_complex_actual_frame_joint
#print axioms EBP.AX77.ax77_complex_mixed_integral_continuous
#print axioms EBP.AX77.ax77_complex_derivative_from_factor
#print axioms EBP.AX77.ax77_complex_frame_y_energy_derivative
#print axioms EBP.AX77.ax77_complex_frame_p_energy_derivative
#print axioms EBP.AX77.ax77_complex_frame_z_energy_derivative
#print axioms EBP.AX77.ax77_complex_frame_r_energy_derivative
#print axioms EBP.AX77.ax77_complex_frame_entire
#print axioms EBP.AX77.ax77_complex_trace_entire
#print axioms EBP.AX77.ax77_complex_discriminant_entire
#print axioms EBP.AX77.ax77_complex_moving_dirichlet_entire
#print axioms EBP.AX77.ax77_complex_discriminant_zero_real
#print axioms EBP.AX77.ax77_complex_scalar_edge_trace_exact
#print axioms EBP.AX77.ax77_complex_mixed_gram_continuous
#print axioms EBP.AX77.ax77_complex_real_energy_of_im_zero
#print axioms EBP.AX77.ax77_complex_square_energy_defect
#print axioms EBP.AX77.ax77_complex_perturbed_energy_defect
#print axioms EBP.AX77.ax77_complex_weighted_cross_norm
#print axioms EBP.AX77.ax77_complex_weighted_energy_norm
#print axioms EBP.AX77.ax77_complex_weighted_energy_derivative_product
#print axioms EBP.AX77.ax77_complex_weighted_energy_sharp_derivative
#print axioms EBP.AX77.ax77_complex_weighted_energy_sharp_bound
#print axioms EBP.AX77.ax77_complex_frame_sharp_bound
#print axioms EBP.AX77.ax77_complex_moving_dirichlet_sharp_bound
#print axioms EBP.AX77.ax77_complex_cos_real_derivative
#print axioms EBP.AX77.ax77_complex_sin_real_derivative
#print axioms EBP.AX77.ax77_complex_mixed_potential_wronskian
#print axioms EBP.AX77.ax77_complex_free_transfer
#print axioms EBP.AX77.ax77_complex_free_frame_difference
#print axioms EBP.AX77.ax77_high_envelope_square
#print axioms EBP.AX77.ax77_high_envelope_pos
#print axioms EBP.AX77.ax77_high_frame_norms
#print axioms EBP.AX77.ax77_high_free_trig
#print axioms EBP.AX77.ax77_high_backward_sine
#print axioms EBP.AX77.ax77_high_backward_cosine
#print axioms EBP.AX77.ax77_high_volterra_position
#print axioms EBP.AX77.ax77_high_volterra_velocity
#print axioms EBP.AX77.ax77_high_envelope_split
#print axioms EBP.AX77.ax77_high_volterra_integral
#print axioms EBP.AX77.ax77_high_frame_comparison
#print axioms EBP.AX77.ax77_high_trace_comparison
#print axioms EBP.AX77.ax77_high_moving_dirichlet_comparison
#print axioms EBP.AX77.ax77_high_scaled_dirichlet_comparison
#print axioms EBP.AX77.ax77_high_discriminant_comparison
#print axioms EBP.AX77.ax77_high_discriminant_lower
#print axioms EBP.AX77.ax77_contour_error_envelope
#print axioms EBP.AX77.ax77_contour_actual_separation
#print axioms EBP.AX77.ax77_contour_reduced_bound
#print axioms EBP.AX77.ax77_reduced_square_polynomial
#print axioms EBP.AX77.ax77_real_contour_radius_monotone
#print axioms EBP.AX77.ax77_real_contour_root_pos
#print axioms EBP.AX77.ax77_real_contour_root_tendsto
#print axioms EBP.AX77.ax77_real_contour_energy_tendsto
#print axioms EBP.AX77.ax77_real_contour_sine_one
#print axioms EBP.AX77.ax77_real_contour_estimates
#print axioms EBP.AX77.ax77_real_contour_normalized_limits
#print axioms EBP.AX77.ax77_real_contour_energy_pos
#print axioms EBP.AX77.ax77_frame_actual
#print axioms EBP.AX77.ax77_actual_reduced_polynomial
