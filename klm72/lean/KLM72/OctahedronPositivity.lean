import Mathlib

/-!
# The octahedron positivity lemma

Let `g w = √w * sin √w` (`w ≥ 0`).  For `α, β, γ : ℝ` put `u₁ = 2π|α|`, `u₂ = 2π|β|`,
`u₃ = 2π|γ|` and `wᵢ = uᵢ²`.  The Fourier transform of the regular octahedron
`{|x| + |y| + |z| ≤ 1} ⊆ ℝ³` at `(α, β, γ)` equals `Φ = -8 * g[w₁, w₂, w₃]`, where
`g[·, ·, ·]` is the second divided difference of `g` (with the confluent definition when points
coincide).  **This closed form is not formalized here**: it is proved in the manuscript
`docs/papers/klm72/main.tex` (Lemma `lem:octformula`) and was checked numerically.

What is formalized is the positivity lemma (Lemma `lem:oct` (b) of the manuscript): if the
pairwise sums of `|α|, |β|, |γ|` are at most `1` (equivalently the pairwise sums of the `uᵢ` are
at most `2π`), then `g[w₁, w₂, w₃] < 0`, i.e. `Φ > 0`.  The statement holds on the whole closed
region, including all confluent (coinciding) configurations.

## Main definitions

* `OctahedronPositivity.g`, `g'`, `g''` : the function `g` and closed forms of its first two
  derivatives (`hasDerivAt_g`, `hasDerivAt_g'` justify them for `w > 0`; at `w = 0` the values
  `g' 0 = 1`, `g'' 0 = -1/3` are the continuous extensions).
* `OctahedronPositivity.dd2` : the second divided difference at three distinct points
  (symmetric form); `dd2_eq` identifies it with the usual recursive form.
* `OctahedronPositivity.octDD` : the second divided difference of `g` with confluent cases.
* `OctahedronPositivity.octPhi` : `Φ(α, β, γ) := -8 * octDD ((2π|α|)²) ((2π|β|)²) ((2π|γ|)²)`.

## Main results

* `strictConcaveOn_g` : `g` is strictly concave on `[0, π²]`.
* `dd2_g_neg` : the distinct-point case.
* `octDD_neg` : the general case, in the variables `uᵢ`.
* `octPhi_pos` : `Φ(α, β, γ) > 0` if `|α| + |β| ≤ 1`, `|α| + |γ| ≤ 1`, `|β| + |γ| ≤ 1`.
-/

namespace OctahedronPositivity

open Real Set

/-- `g w = √w * sin √w`. -/
noncomputable def g (w : ℝ) : ℝ := √w * sin √w

/-- Closed form of the derivative of `g` on `[0, ∞)`: `(sinc √w + cos √w) / 2`. -/
noncomputable def g' (w : ℝ) : ℝ := (sinc √w + cos √w) / 2

/-- Closed form of the second derivative of `g` on `[0, ∞)`:
`(s cos s - sin s - s² sin s) / (4 s³)` with `s = √w`, and `-1/3` at `w = 0`. -/
noncomputable def g'' (w : ℝ) : ℝ :=
  if w = 0 then -1 / 3 else (√w * cos √w - sin √w - √w ^ 2 * sin √w) / (4 * √w ^ 3)

/-- Second divided difference at three distinct points, in symmetric form. -/
noncomputable def dd2 (f : ℝ → ℝ) (a b c : ℝ) : ℝ :=
  f a / ((a - b) * (a - c)) + f b / ((b - a) * (b - c)) + f c / ((c - a) * (c - b))

/-- The second divided difference `g[a, b, c]` of `g`, with the confluent definitions
`g[a, a, c] = (g'(a) - g[a, c]) / (a - c)` and `g[a, a, a] = g''(a) / 2` at coinciding points. -/
noncomputable def octDD (a b c : ℝ) : ℝ :=
  if a = b then (if b = c then g'' a / 2 else (g' a - (g c - g a) / (c - a)) / (a - c))
  else if b = c then (g' b - (g a - g b) / (a - b)) / (b - a)
  else if a = c then (g' a - (g b - g a) / (b - a)) / (a - b)
  else dd2 g a b c

/-- The closed form of the Fourier transform of the regular octahedron `{|x|+|y|+|z| ≤ 1}` at
`(α, β, γ)`.  The identity between this expression and the Fourier integral is *not* formalized;
it is Lemma `lem:octformula` of `docs/papers/klm72/main.tex` and was checked numerically. -/
noncomputable def octPhi (α β γ : ℝ) : ℝ :=
  -8 * octDD ((2 * π * |α|) ^ 2) ((2 * π * |β|) ^ 2) ((2 * π * |γ|) ^ 2)

/-! ### Divided differences -/

theorem dd2_eq (f : ℝ → ℝ) {a b c : ℝ} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    dd2 f a b c = ((f a - f b) / (a - b) - (f b - f c) / (b - c)) / (a - c) := by
  have h1 := sub_ne_zero.2 hab
  have h2 := sub_ne_zero.2 hbc
  have h3 := sub_ne_zero.2 hac
  have h1' := sub_ne_zero.2 hab.symm
  have h2' := sub_ne_zero.2 hbc.symm
  have h3' := sub_ne_zero.2 hac.symm
  unfold dd2
  field_simp
  ring

theorem dd2_neg_of_lt (f : ℝ → ℝ) {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (h : (f c - f b) / (c - b) < (f b - f a) / (b - a)) : dd2 f a b c < 0 := by
  rw [dd2_eq f hab.ne hbc.ne (hab.trans hbc).ne]
  apply div_neg_of_pos_of_neg _ (by linarith)
  rw [← neg_sub (f b) (f a), ← neg_sub b a, neg_div_neg_eq, ← neg_sub (f c) (f b), ← neg_sub c b,
    neg_div_neg_eq]
  linarith

/-! ### Derivatives and concavity of `g` -/

theorem g_sq {u : ℝ} (hu : 0 ≤ u) : g (u ^ 2) = u * sin u := by rw [g, Real.sqrt_sq hu]

theorem g_zero : g 0 = 0 := by simp [g]

theorem g_pi_sq : g (π ^ 2) = 0 := by rw [g_sq pi_pos.le]; simp

theorem continuous_g : Continuous g :=
  Real.continuous_sqrt.mul (Real.continuous_sin.comp Real.continuous_sqrt)

theorem hasDerivAt_g {w : ℝ} (hw : 0 < w) : HasDerivAt g (g' w) w := by
  have hs : 0 < √w := Real.sqrt_pos.2 hw
  have h1 := Real.hasDerivAt_sqrt hw.ne'
  have h2 := h1.mul h1.sin
  have e : g' w = 1 / (2 * √w) * sin √w + √w * (cos √w * (1 / (2 * √w))) := by
    rw [g', Real.sinc_of_ne_zero hs.ne']
    field_simp
  rw [e]
  exact h2

theorem hasDerivAt_g' {w : ℝ} (hw : 0 < w) : HasDerivAt g' (g'' w) w := by
  have hs : 0 < √w := Real.sqrt_pos.2 hw
  have h1 := Real.hasDerivAt_sqrt hw.ne'
  have h2 := ((h1.sin.div h1 hs.ne').add h1.cos).div_const 2
  have e : g'' w = ((cos √w * (1 / (2 * √w)) * √w - sin √w * (1 / (2 * √w))) / √w ^ 2
      + -sin √w * (1 / (2 * √w))) / 2 := by
    simp only [g'', hw.ne', ↓reduceIte]
    field_simp
    ring
  rw [e]
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hw] with x hx
  have : √x ≠ 0 := (Real.sqrt_pos.2 hx).ne'
  simp [g', Real.sinc_of_ne_zero this]

theorem sin_div_lt {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t ≤ π) :
    sin t / t < sin s / s := by
  have := strictConcaveOn_sin_Icc.secant_strict_mono (a := 0) (x := s) (y := t)
    ⟨le_rfl, pi_pos.le⟩ ⟨hs.le, by linarith⟩ ⟨by linarith, ht⟩ hs.ne' (by linarith) hst
  simpa using this

theorem g'_strictAntiOn : StrictAntiOn g' (Ioo 0 (π ^ 2)) := by
  intro x hx y hy hxy
  have hsx : 0 < √x := Real.sqrt_pos.2 hx.1
  have hsy : 0 < √y := Real.sqrt_pos.2 hy.1
  have hlt : √x < √y := Real.sqrt_lt_sqrt hx.1.le hxy
  have hyπ : √y < π := (Real.sqrt_lt' pi_pos).2 hy.2
  have h1 := sin_div_lt hsx hlt hyπ.le
  have h2 := Real.strictAntiOn_cos ⟨hsx.le, by linarith⟩ ⟨hsy.le, hyπ.le⟩ hlt
  simp only [g', Real.sinc_of_ne_zero hsx.ne', Real.sinc_of_ne_zero hsy.ne']
  linarith

/-- `g` is strictly concave on `[0, π²]` (Step 1 of the manuscript proof). -/
theorem strictConcaveOn_g : StrictConcaveOn ℝ (Icc 0 (π ^ 2)) g := by
  apply StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc _ _) continuous_g.continuousOn
  rw [interior_Icc]
  intro x hx y hy hxy
  rw [(hasDerivAt_g hx.1).deriv, (hasDerivAt_g hy.1).deriv]
  exact g'_strictAntiOn hx hy hxy

theorem sq_mem {u : ℝ} (hu : 0 ≤ u) (hπ : u ≤ π) : u ^ 2 ∈ Icc 0 (π ^ 2) :=
  ⟨sq_nonneg u, pow_le_pow_left₀ hu hπ 2⟩

theorem sq_lt {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) : s ^ 2 < t ^ 2 :=
  pow_lt_pow_left₀ hst hs two_ne_zero

/-! ### The key comparison across `π²` (Step 3 of the manuscript proof) -/

/-- If `r > π` and `t + r ≤ 2π`, the secant of `g` from `t²` to `r²` is not steeper than the
secant from `t²` to `π²`. -/
theorem key {t r : ℝ} (ht : 0 ≤ t) (hr : π < r) (h : t + r ≤ 2 * π) :
    (g (r ^ 2) - g (t ^ 2)) / (r ^ 2 - t ^ 2) ≤ (g (π ^ 2) - g (t ^ 2)) / (π ^ 2 - t ^ 2) := by
  have hπ := pi_pos
  obtain ⟨v, rfl⟩ : ∃ v, r = π + v := ⟨r - π, by ring⟩
  have hv : 0 < v := by linarith
  have hvπ : v ≤ π := by linarith
  have htπ : t < π := by linarith
  have hsin : 0 ≤ sin v := sin_nonneg_of_nonneg_of_le_pi hv.le hvπ
  have hb : t ^ 2 < π ^ 2 := sq_lt ht htπ
  have hc : π ^ 2 < (π + v) ^ 2 := sq_lt hπ.le (by linarith)
  -- explicit comparison of `m (π + v)` and `m (π - v)`
  have h1 : g ((π + v) ^ 2) / ((π + v) ^ 2 - π ^ 2) ≤ g ((π - v) ^ 2) / ((π - v) ^ 2 - π ^ 2) := by
    rw [g_sq (by linarith), g_sq (by linarith), Real.sin_pi_sub, Real.sin_add, Real.sin_pi,
      Real.cos_pi]
    rcases eq_or_lt_of_le hvπ with rfl | hvlt
    · simp
    have e1 : (π + v) ^ 2 - π ^ 2 = v * (2 * π + v) := by ring
    have e2 : (π - v) ^ 2 - π ^ 2 = -(v * (2 * π - v)) := by ring
    rw [e1, e2, div_neg, ← neg_div, div_le_div_iff₀ (by positivity)
      (mul_pos hv (by linarith))]
    have : 0 ≤ sin v * v * (2 * π * v) := by positivity
    nlinarith
  -- monotonicity of `m` on `[0, π)`, from concavity
  have h2 : g ((π - v) ^ 2) / ((π - v) ^ 2 - π ^ 2) ≤ g (t ^ 2) / (t ^ 2 - π ^ 2) := by
    rcases eq_or_lt_of_le (show t ≤ π - v by linarith) with rfl | hlt
    · exact le_rfl
    have := strictConcaveOn_g.secant_strict_mono (a := π ^ 2) (x := t ^ 2) (y := (π - v) ^ 2)
      (sq_mem hπ.le le_rfl) (sq_mem ht htπ.le) (sq_mem (by linarith) (by linarith)) hb.ne
      (sq_lt (by linarith) (by linarith)).ne (sq_lt ht hlt)
    simpa [g_pi_sq] using this.le
  have h3 := h1.trans h2
  have hP : 0 < π ^ 2 - t ^ 2 := by linarith
  have hC : 0 < (π + v) ^ 2 - π ^ 2 := by linarith
  have e : g (t ^ 2) / (t ^ 2 - π ^ 2) = -g (t ^ 2) / (π ^ 2 - t ^ 2) := by
    rw [← neg_sub, div_neg, neg_div]
  rw [e] at h3
  set σ := -g (t ^ 2) / (π ^ 2 - t ^ 2) with hσ
  have h4 : g ((π + v) ^ 2) ≤ σ * ((π + v) ^ 2 - π ^ 2) := (div_le_iff₀ hC).1 h3
  have h5 : -g (t ^ 2) = σ * (π ^ 2 - t ^ 2) := by rw [hσ]; field_simp
  rw [g_pi_sq, zero_sub, ← hσ, div_le_iff₀ (by linarith)]
  linarith

/-! ### The distinct-point case -/

theorem slope_lt_ordered {u₁ u₂ u₃ : ℝ} (h3 : 0 ≤ u₃) (h32 : u₃ < u₂) (h21 : u₂ < u₁)
    (h : u₁ + u₂ ≤ 2 * π) :
    (g (u₁ ^ 2) - g (u₂ ^ 2)) / (u₁ ^ 2 - u₂ ^ 2) <
      (g (u₂ ^ 2) - g (u₃ ^ 2)) / (u₂ ^ 2 - u₃ ^ 2) := by
  have h2 : 0 ≤ u₂ := by linarith
  by_cases hπ : u₁ ≤ π
  · exact strictConcaveOn_g.slope_anti_adjacent (sq_mem h3 (by linarith))
      (sq_mem (by linarith) hπ) (sq_lt h3 h32) (sq_lt h2 h21)
  · push Not at hπ
    refine (key h2 hπ (by linarith)).trans_lt ?_
    exact strictConcaveOn_g.slope_anti_adjacent (sq_mem h3 (by linarith))
      (sq_mem pi_pos.le le_rfl) (sq_lt h3 h32) (sq_lt h2 (by linarith))

theorem dd2_g_neg_ordered {u₁ u₂ u₃ : ℝ} (h3 : 0 ≤ u₃) (h32 : u₃ < u₂) (h21 : u₂ < u₁)
    (h : u₁ + u₂ ≤ 2 * π) : dd2 g (u₃ ^ 2) (u₂ ^ 2) (u₁ ^ 2) < 0 :=
  dd2_neg_of_lt g (sq_lt h3 h32) (sq_lt (by linarith) h21) (slope_lt_ordered h3 h32 h21 h)

/-- **Octahedron positivity lemma, distinct points.**  If `u₁, u₂, u₃ ≥ 0` are pairwise distinct
with pairwise sums at most `2π`, then `g[u₁², u₂², u₃²] < 0`. -/
theorem dd2_g_neg {u₁ u₂ u₃ : ℝ} (h1 : 0 ≤ u₁) (h2 : 0 ≤ u₂) (h3 : 0 ≤ u₃)
    (h12 : u₁ + u₂ ≤ 2 * π) (h13 : u₁ + u₃ ≤ 2 * π) (h23 : u₂ + u₃ ≤ 2 * π)
    (n12 : u₁ ≠ u₂) (n13 : u₁ ≠ u₃) (n23 : u₂ ≠ u₃) :
    dd2 g (u₁ ^ 2) (u₂ ^ 2) (u₃ ^ 2) < 0 := by
  rcases lt_or_gt_of_ne n12 with a | a <;> rcases lt_or_gt_of_ne n13 with b | b <;>
    rcases lt_or_gt_of_ne n23 with c | c
  · exact dd2_g_neg_ordered h1 a c (by linarith)
  · rw [show dd2 g (u₁ ^ 2) (u₂ ^ 2) (u₃ ^ 2) = dd2 g (u₁ ^ 2) (u₃ ^ 2) (u₂ ^ 2) by
      unfold dd2; ring]
    exact dd2_g_neg_ordered h1 b c (by linarith)
  · linarith
  · rw [show dd2 g (u₁ ^ 2) (u₂ ^ 2) (u₃ ^ 2) = dd2 g (u₃ ^ 2) (u₁ ^ 2) (u₂ ^ 2) by
      unfold dd2; ring]
    exact dd2_g_neg_ordered h3 b a (by linarith)
  · rw [show dd2 g (u₁ ^ 2) (u₂ ^ 2) (u₃ ^ 2) = dd2 g (u₂ ^ 2) (u₁ ^ 2) (u₃ ^ 2) by
      unfold dd2; ring]
    exact dd2_g_neg_ordered h2 a b (by linarith)
  · linarith
  · rw [show dd2 g (u₁ ^ 2) (u₂ ^ 2) (u₃ ^ 2) = dd2 g (u₂ ^ 2) (u₃ ^ 2) (u₁ ^ 2) by
      unfold dd2; ring]
    exact dd2_g_neg_ordered h2 c b (by linarith)
  · rw [show dd2 g (u₁ ^ 2) (u₂ ^ 2) (u₃ ^ 2) = dd2 g (u₃ ^ 2) (u₂ ^ 2) (u₁ ^ 2) by
      unfold dd2; ring]
    exact dd2_g_neg_ordered h3 c a (by linarith)

/-! ### Confluent cases -/

theorem g'_zero : g' 0 = 1 := by simp [g']

theorem slope_lt_g' {a c : ℝ} (ha : 0 ≤ a) (hac : a < c) (hc : c ≤ π ^ 2) :
    (g c - g a) / (c - a) < g' a := by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hs : 0 < √c := Real.sqrt_pos.2 hac
    rw [g_zero, g'_zero, sub_zero, sub_zero, div_lt_one hac, g]
    nlinarith [Real.sin_lt hs, Real.mul_self_sqrt hac.le]
  · have := strictConcaveOn_g.slope_lt_of_hasDerivAt ⟨ha, by linarith⟩ ⟨by linarith, hc⟩ hac
      (hasDerivAt_g ha')
    rwa [slope_def_field] at this

/-- Double point: `g[t², t², r²] < 0` if `t ≤ π` and `t + r ≤ 2π`. -/
theorem dd_double_neg {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) (htr : t ≠ r) (h1 : t ≤ π)
    (h2 : t + r ≤ 2 * π) :
    (g' (t ^ 2) - (g (r ^ 2) - g (t ^ 2)) / (r ^ 2 - t ^ 2)) / (t ^ 2 - r ^ 2) < 0 := by
  rcases lt_or_gt_of_ne htr with hlt | hlt
  · have hsq := sq_lt ht hlt
    apply div_neg_of_pos_of_neg _ (by linarith)
    rw [sub_pos]
    have htπ : t < π := by
      by_contra hcon
      linarith
    by_cases hrπ : r ≤ π
    · exact slope_lt_g' (sq_nonneg t) hsq (sq_mem hr hrπ).2
    · push Not at hrπ
      exact (key ht hrπ h2).trans_lt (slope_lt_g' (sq_nonneg t) (sq_lt ht htπ) le_rfl)
  · have hsq := sq_lt hr hlt
    have ht' : 0 < t := by linarith
    apply div_neg_of_neg_of_pos _ (by linarith)
    rw [sub_neg]
    have := strictConcaveOn_g.lt_slope_of_hasDerivAt (sq_mem hr (by linarith)) (sq_mem ht h1) hsq
      (hasDerivAt_g (by positivity : (0 : ℝ) < t ^ 2))
    rw [slope_def_field] at this
    rwa [← neg_sub (g (t ^ 2)), ← neg_sub (t ^ 2), neg_div_neg_eq]

theorem mul_cos_lt_sin {u : ℝ} (hu : 0 < u) (hπ : u ≤ π) : u * cos u < sin u := by
  rcases lt_or_ge u (π / 2) with h | h
  · have hc : 0 < cos u := cos_pos_of_mem_Ioo ⟨by linarith, h⟩
    have := Real.lt_tan hu h
    rwa [Real.tan_eq_sin_div_cos, lt_div_iff₀ hc] at this
  · have hc : cos u ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le h (by linarith)
    rcases eq_or_lt_of_le hπ with rfl | hlt
    · simp [pi_pos]
    · have := sin_pos_of_pos_of_lt_pi hu hlt
      nlinarith

/-- Triple point: `g''(u²) < 0` for `0 ≤ u ≤ π`. -/
theorem g''_neg {u : ℝ} (hu : 0 ≤ u) (hπ : u ≤ π) : g'' (u ^ 2) < 0 := by
  rcases eq_or_lt_of_le hu with rfl | hu'
  · norm_num [g'']
  · have hne : u ^ 2 ≠ 0 := by positivity
    simp only [g'', hne, ↓reduceIte, Real.sqrt_sq hu]
    apply div_neg_of_neg_of_pos _ (by positivity)
    have := mul_cos_lt_sin hu' hπ
    have : 0 ≤ u ^ 2 * sin u := mul_nonneg (sq_nonneg u) (sin_nonneg_of_nonneg_of_le_pi hu hπ)
    linarith

/-! ### The main theorem -/

/-- **Octahedron positivity lemma** (Lemma `lem:oct` (b) of the manuscript), in the variables
`uᵢ = 2π|αᵢ|`: if `u₁, u₂, u₃ ≥ 0` have pairwise sums at most `2π`, then the (confluent) second
divided difference `g[u₁², u₂², u₃²]` of `g w = √w sin √w` is negative. -/
theorem octDD_neg {u₁ u₂ u₃ : ℝ} (h1 : 0 ≤ u₁) (h2 : 0 ≤ u₂) (h3 : 0 ≤ u₃)
    (h12 : u₁ + u₂ ≤ 2 * π) (h13 : u₁ + u₃ ≤ 2 * π) (h23 : u₂ + u₃ ≤ 2 * π) :
    octDD (u₁ ^ 2) (u₂ ^ 2) (u₃ ^ 2) < 0 := by
  have hsq : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → (x ^ 2 = y ^ 2 ↔ x = y) := fun hx hy =>
    sq_eq_sq₀ hx hy
  unfold octDD
  simp only [hsq h1 h2, hsq h2 h3, hsq h1 h3]
  split_ifs with e12 e23 e23 e13
  · subst e12
    exact div_neg_of_neg_of_pos (g''_neg h1 (by linarith)) two_pos
  · subst e12
    exact dd_double_neg h1 h3 e23 (by linarith) h13
  · subst e23
    exact dd_double_neg h2 h1 (Ne.symm e12) (by linarith) (by linarith)
  · subst e13
    exact dd_double_neg h1 h2 e12 (by linarith) h12
  · exact dd2_g_neg h1 h2 h3 h12 h13 h23 e12 e13 e23

/-- **Positivity of the Fourier transform of the regular octahedron** (in closed form): if
`|α| + |β| ≤ 1`, `|α| + |γ| ≤ 1` and `|β| + |γ| ≤ 1`, then `Φ(α, β, γ) > 0`.  Here `Φ = octPhi`
is the closed form `-8 g[w₁, w₂, w₃]`; its identification with the Fourier integral is not
formalized (see the module docstring). -/
theorem octPhi_pos {α β γ : ℝ} (hαβ : |α| + |β| ≤ 1) (hαγ : |α| + |γ| ≤ 1)
    (hβγ : |β| + |γ| ≤ 1) : 0 < octPhi α β γ := by
  have hπ := pi_pos
  have := octDD_neg (u₁ := 2 * π * |α|) (u₂ := 2 * π * |β|) (u₃ := 2 * π * |γ|)
    (by positivity) (by positivity) (by positivity) (by nlinarith) (by nlinarith) (by nlinarith)
  unfold octPhi
  linarith

/-- Sanity check against the manuscript: `Φ(1, 0, 0) = 2 / π²`. -/
theorem octPhi_one_zero_zero : octPhi 1 0 0 = 2 / π ^ 2 := by
  have hπ := pi_pos
  have h0 : (2 * π) ^ 2 ≠ 0 := by positivity
  have hg : g ((2 * π) ^ 2) = 0 := by rw [g_sq (by positivity)]; simp
  simp [octPhi, octDD, h0, hg, g_zero, g'_zero]
  field_simp
  ring

end OctahedronPositivity

#print axioms OctahedronPositivity.octDD_neg
#print axioms OctahedronPositivity.octPhi_pos
#print axioms OctahedronPositivity.hasDerivAt_g'
#print axioms OctahedronPositivity.octPhi_one_zero_zero
