import Mathlib

/-!
# The window of a space-tiling zonotope: the algebraic core

This file formalizes the algebraic core of Theorem W(b) of the manuscript
`docs/papers/klm72/main.tex` (Section 4, "Zonotopes"), stated without polytopes.

Let `V` be a finite-dimensional real inner product space and `d : ι → V` a finite family which
spans `V` and is *unimodular*: every basis of `V` chosen from the family generates the same
lattice `Λ = span ℤ (range d)`.  Let `ω : ι → ℝ` be positive weights and, for a subspace `U`,
`Q_U x = ∑_{i, d i ∈ U} ω i ⟪d i, x⟫ d i` (`QU d ω U`); `Q = Q_⊤` is positive definite.
A *flat* is a subspace spanned by the members of the family it contains.

**Theorem** (`zonotope_window_chain`, `zonotope_window_chain_inv`).  Let `s = Q⁻¹ t` and suppose
that `⟪Q⁻¹ t, y⟫ < ⟪Q⁻¹ y, y⟫` for all `y ∈ Λ \ {0}` (i.e. `t ∈ 2W`).  Then there is a chain of
flats `V = U₀ ⊋ U₁ ⊋ ⋯ ⊋ U_k` and vectors `φ₁, …, φ_k` such that for every `j`

* `U_j` is a flat of codimension one in `U_{j-1}`,
* `φ_j ∈ U_{j-1}`, `φ_j ⊥ U_j`, and `⟪d i, φ_j⟫ = ±1` for all `d i ∈ U_{j-1} \ U_j`
  (these three properties determine `φ_j` up to sign; this is `IsFacetNormal`),
* `⟪t_{j-1}, φ_j⟫ ∉ ℤ`, where `t_j = Q_{U_j} (Q⁻¹ t)` (so `t₀ = t`),

and `t_k = 0`.

The pseudo-inverses `Q_U⁺` of the manuscript are avoided: the window condition relative to a flat
`U` (`Window`) is phrased as `⟪s, y⟫ < ⟪z, y⟫` for all `y ∈ Λ ∩ U`, `y ≠ 0`, and all `z` with
`Q_U z = y` (the value `⟪z, y⟫ = ⟪Q_U⁺ y, y⟫` does not depend on `z`).

Auxiliary results: relative unimodularity `Λ ∩ U = span ℤ (range d ∩ U)` for flats
(`lattice_inter_flat`), existence and normalisation of the facet normals
(`isFacetNormal_of_basis`, Lemma 4.3(a)), the fact that integrality against all facet normals
characterizes the lattice (`mem_lattice_of_integral`, Lemma 4.3(c)), Rayleigh monotonicity
(`rayleigh`, Lemma 4.6) and the descent of the window condition (`Window.mono`, Lemma 4.7(c)).
-/

open Submodule Set Module
open scoped RealInnerProductSpace

namespace ZonotopeWindow

variable {ι : Type*} [Fintype ι] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-! ### Definitions -/

section Defs

variable (d : ι → V) (ω : ι → ℝ)

/-- The family `d` is unimodular: every basis of `V` contained in the family generates the
lattice `span ℤ (range d)`. -/
def Unimodular : Prop :=
  ∀ B : Set V, B ⊆ range d → LinearIndepOn ℝ id B → span ℝ B = ⊤ →
    span ℤ B = span ℤ (range d)

/-- A flat: a subspace spanned by the members of the family which it contains. -/
def IsFlat (U : Submodule ℝ V) : Prop := span ℝ (range d ∩ U) = U

open Classical in
/-- The weight of `i` relative to the subspace `U`: `ω i` if `d i ∈ U` and `0` otherwise. -/
noncomputable def wt (U : Submodule ℝ V) (i : ι) : ℝ := if d i ∈ U then ω i else 0

/-- `Q_U = ∑_{i, d i ∈ U} ω i • (d i ⊗ d i)`, as a linear map. -/
noncomputable def QU (U : Submodule ℝ V) : V →ₗ[ℝ] V :=
  ∑ i, wt d ω U i • (innerₛₗ ℝ (d i)).smulRight (d i)

/-- `U'` is a hyperplane flat of `U` and `φ` is its normalised normal inside `U`. -/
structure IsFacetNormal (U U' : Submodule ℝ V) (φ : V) : Prop where
  le : U' ≤ U
  flat : IsFlat d U'
  finrank_eq : finrank ℝ U = finrank ℝ U' + 1
  mem : φ ∈ U
  orth : ∀ x ∈ U', ⟪x, φ⟫ = 0
  unit : ∀ i, d i ∈ U → d i ∉ U' → ⟪d i, φ⟫ = 1 ∨ ⟪d i, φ⟫ = -1

/-- The window condition for `s` relative to `U`: `⟪s, y⟫ < ⟪Q_U⁺ y, y⟫` for all nonzero lattice
vectors `y ∈ U`, where `⟪Q_U⁺ y, y⟫` is expressed as `⟪z, y⟫` for any `z` with `Q_U z = y`. -/
def Window (U : Submodule ℝ V) (s : V) : Prop :=
  ∀ y ∈ U, y ∈ span ℤ (range d) → y ≠ 0 → ∀ z, QU d ω U z = y → ⟪s, y⟫ < ⟪z, y⟫

/-- A chain of flats starting at `U₀` which succeeds at `s`. -/
def HasChain (s : V) (U₀ : Submodule ℝ V) : Prop :=
  ∃ (k : ℕ) (U : Fin (k + 1) → Submodule ℝ V) (φ : Fin k → V),
    U 0 = U₀ ∧
    (∀ j : Fin k, IsFacetNormal d (U j.castSucc) (U j.succ) (φ j) ∧
      ⟪QU d ω (U j.castSucc) s, φ j⟫ ∉ range ((↑) : ℤ → ℝ)) ∧
    QU d ω (U (Fin.last k)) s = 0

end Defs

variable {d : ι → V} {ω : ι → ℝ}

open Classical

/-! ### Basic properties of `Q_U` -/

omit [Fintype ι] in
lemma wt_nonneg (hω : ∀ i, 0 ≤ ω i) (U : Submodule ℝ V) (i : ι) : 0 ≤ wt d ω U i := by
  unfold wt; split_ifs
  · exact hω i
  · exact le_rfl

omit [Fintype ι] in
lemma wt_mono (hω : ∀ i, 0 ≤ ω i) {U U' : Submodule ℝ V} (h : U' ≤ U) (i : ι) :
    wt d ω U' i ≤ wt d ω U i := by
  unfold wt; split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h h1) h2
  · exact hω i
  · exact le_rfl

lemma QU_apply (U : Submodule ℝ V) (x : V) :
    QU d ω U x = ∑ i, wt d ω U i • (⟪d i, x⟫ • d i) := by
  simp [QU, LinearMap.sum_apply]

lemma inner_QU (U : Submodule ℝ V) (x y : V) :
    ⟪QU d ω U x, y⟫ = ∑ i, wt d ω U i * (⟪d i, x⟫ * ⟪d i, y⟫) := by
  simp [QU_apply, sum_inner, real_inner_smul_left]

lemma QU_mem (U : Submodule ℝ V) (x : V) : QU d ω U x ∈ U := by
  rw [QU_apply]
  refine sum_mem fun i _ => ?_
  by_cases h : d i ∈ U
  · exact U.smul_mem _ (U.smul_mem _ h)
  · simp [wt, h]

lemma inner_eq_zero_of_inner_QU (hω : ∀ i, 0 < ω i) {U : Submodule ℝ V} {x : V}
    (h : ⟪QU d ω U x, x⟫ = 0) (i : ι) (hi : d i ∈ U) : ⟪d i, x⟫ = 0 := by
  rw [inner_QU] at h
  have h' := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
    mul_nonneg (wt_nonneg (fun i => (hω i).le) U i) (mul_self_nonneg _))).1 h i (Finset.mem_univ i)
  have hw : wt d ω U i = ω i := by simp [wt, hi]
  rw [hw] at h'
  rcases mul_eq_zero.1 h' with h1 | h1
  · exact absurd h1 (hω i).ne'
  · exact mul_self_eq_zero.1 h1

lemma inner_span_eq_zero {S : Set V} {φ : V} (h : ∀ b ∈ S, ⟪b, φ⟫ = 0) {x : V}
    (hx : x ∈ span ℝ S) : ⟪x, φ⟫ = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add x y _ _ ihx ihy => rw [inner_add_left, ihx, ihy, add_zero]
  | smul a x _ ih => rw [real_inner_smul_left, ih, mul_zero]

lemma inner_span_int {S : Set V} {φ : V} (h : ∀ b ∈ S, ∃ m : ℤ, ⟪b, φ⟫ = m) {x : V}
    (hx : x ∈ span ℤ S) : ∃ m : ℤ, ⟪x, φ⟫ = m := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨m, hm⟩ := ihx
    obtain ⟨m', hm'⟩ := ihy
    exact ⟨m + m', by rw [inner_add_left, hm, hm']; push_cast; rfl⟩
  | smul a x _ ih =>
    obtain ⟨m, hm⟩ := ih
    exact ⟨a * m, by
      rw [← Int.cast_smul_eq_zsmul ℝ a x, real_inner_smul_left, hm]; push_cast; rfl⟩

variable [FiniteDimensional ℝ V]

/-- `Q_U` maps onto the flat `U`. -/
lemma exists_QU_eq (hω : ∀ i, 0 < ω i) {U : Submodule ℝ V} (hU : IsFlat d U) {y : V}
    (hy : y ∈ U) : ∃ z, QU d ω U z = y := by
  have hle : (LinearMap.range (QU d ω U))ᗮ ≤ Uᗮ := by
    intro v hv
    rw [mem_orthogonal] at hv
    have h0 : ⟪QU d ω U v, v⟫ = 0 := hv _ (LinearMap.mem_range_self _ v)
    have hd := inner_eq_zero_of_inner_QU hω h0
    rw [mem_orthogonal]
    intro u hu
    rw [← hU] at hu
    refine inner_span_eq_zero ?_ hu
    rintro b ⟨⟨i, rfl⟩, hb⟩
    exact hd i hb
  have h1 : y ∈ (LinearMap.range (QU d ω U))ᗮᗮ :=
    Submodule.orthogonal_le hle (Submodule.le_orthogonal_orthogonal U hy)
  rw [Submodule.orthogonal_orthogonal] at h1
  exact h1

omit [FiniteDimensional ℝ V] in
/-- Rayleigh monotonicity (Lemma 4.6): `⟪Q_U⁺ y, y⟫ ≤ ⟪Q_{U'}⁺ y, y⟫` for `U' ≤ U`. -/
lemma rayleigh (hω : ∀ i, 0 ≤ ω i) {U U' : Submodule ℝ V} (hle : U' ≤ U) {y z z' : V}
    (hz : QU d ω U z = y) (hz' : QU d ω U' z' = y) : ⟪z, y⟫ ≤ ⟪z', y⟫ := by
  have h1 : ⟪z, y⟫ = ∑ i, wt d ω U i * (⟪d i, z⟫ * ⟪d i, z⟫) := by
    rw [← inner_QU, hz, real_inner_comm]
  have h2 : ⟪z, y⟫ = ∑ i, wt d ω U' i * (⟪d i, z'⟫ * ⟪d i, z⟫) := by
    rw [← inner_QU, hz', real_inner_comm]
  have h3 : ⟪z', y⟫ = ∑ i, wt d ω U' i * (⟪d i, z'⟫ * ⟪d i, z'⟫) := by
    rw [← inner_QU, hz', real_inner_comm]
  have key : 0 ≤ ∑ i, (wt d ω U' i * (⟪d i, z'⟫ * ⟪d i, z'⟫)
      - 2 * (wt d ω U' i * (⟪d i, z'⟫ * ⟪d i, z⟫))
      + wt d ω U i * (⟪d i, z⟫ * ⟪d i, z⟫)) := by
    refine Finset.sum_nonneg fun i _ => ?_
    have e : wt d ω U' i * (⟪d i, z'⟫ * ⟪d i, z'⟫)
        - 2 * (wt d ω U' i * (⟪d i, z'⟫ * ⟪d i, z⟫))
        + wt d ω U i * (⟪d i, z⟫ * ⟪d i, z⟫)
        = wt d ω U' i * (⟪d i, z'⟫ - ⟪d i, z⟫) ^ 2
          + (wt d ω U i - wt d ω U' i) * ⟪d i, z⟫ ^ 2 := by ring
    rw [e]
    exact add_nonneg (mul_nonneg (wt_nonneg hω U' i) (sq_nonneg _))
      (mul_nonneg (sub_nonneg.2 (wt_mono hω hle i)) (sq_nonneg _))
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at key
  linarith

/-- The window condition descends to subflats (Lemma 4.7(c)). -/
lemma Window.mono (hω : ∀ i, 0 < ω i) {U U' : Submodule ℝ V} (hU : IsFlat d U) (hle : U' ≤ U)
    {s : V} (hW : Window d ω U s) : Window d ω U' s := by
  intro y hy hyΛ hy0 z' hz'
  obtain ⟨z, hz⟩ := exists_QU_eq hω hU (hle hy)
  exact (hW y (hle hy) hyΛ hy0 z hz).trans_le (rayleigh (fun i => (hω i).le) hle hz hz')

/-! ### Dual systems of bases -/

omit [FiniteDimensional ℝ V] in
/-- A linearly independent finite set has a dual system inside its span. -/
lemma exists_dual (B : Finset V) (hLI : LinearIndepOn ℝ id (B : Set V)) :
    ∃ ψ : V → V, ∀ b ∈ B, ψ b ∈ span ℝ (B : Set V) ∧
      ∀ b' ∈ B, ⟪b', ψ b⟫ = if b' = b then 1 else 0 := by
  classical
  suffices H : ∀ b ∈ B, ∃ φ : V, φ ∈ span ℝ (B : Set V) ∧
      ∀ b' ∈ B, ⟪b', φ⟫ = if b' = b then 1 else 0 by
    choose ψ hψ using H
    refine ⟨fun b => if h : b ∈ B then ψ b h else 0, fun b hb => ?_⟩
    simp only [hb, ↓reduceDIte]
    exact hψ b hb
  intro b hb
  set W : Submodule ℝ V := span ℝ ((B.erase b : Finset V) : Set V) with hW
  have hLIe : LinearIndepOn ℝ id ((B.erase b : Finset V) : Set V) :=
    hLI.mono (Finset.coe_subset.2 (Finset.erase_subset _ _))
  have hbW : b ∉ W := by
    refine hLIe.notMem_span_iff_id.2 ⟨?_, by simp⟩
    rw [← Finset.coe_insert, Finset.insert_erase hb]
    exact hLI
  have hWB : W ≤ span ℝ (B : Set V) :=
    span_mono (Finset.coe_subset.2 (Finset.erase_subset _ _))
  set φ0 : V := b - W.starProjection b with hφ0
  have h0 : φ0 ∈ Wᗮ := Submodule.sub_starProjection_mem_orthogonal b
  have hP : W.starProjection b ∈ W := Submodule.starProjection_apply_mem W b
  rw [mem_orthogonal] at h0
  have hc : ⟪b, φ0⟫ = ⟪φ0, φ0⟫ := by
    have : b = φ0 + W.starProjection b := by simp [hφ0]
    conv_lhs => rw [this]
    rw [inner_add_left, h0 _ hP, add_zero]
  have hc0 : ⟪b, φ0⟫ ≠ 0 := by
    intro h
    rw [hc] at h
    have h' : φ0 = 0 := inner_self_eq_zero.1 h
    have : b = W.starProjection b := sub_eq_zero.1 h'
    exact hbW (this ▸ hP)
  refine ⟨(⟪b, φ0⟫)⁻¹ • φ0, ?_, ?_⟩
  · exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (subset_span hb) (hWB hP))
  · intro b' hb'
    rw [real_inner_smul_right]
    split_ifs with h
    · rw [h, inv_mul_cancel₀ hc0]
    · rw [h0 b' (subset_span (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨h, hb'⟩))), mul_zero]

omit [FiniteDimensional ℝ V] in
/-- Expansion with respect to a dual system. -/
lemma sum_inner_dual (B : Finset V) (ψ : V → V)
    (hψ : ∀ b ∈ B, ∀ b' ∈ B, ⟪b', ψ b⟫ = if b' = b then 1 else 0) {x : V}
    (hx : x ∈ span ℝ (B : Set V)) : ∑ b ∈ B, ⟪x, ψ b⟫ • b = x := by
  classical
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rw [Finset.sum_congr rfl (fun b hb => by rw [hψ b hb x hx])]
    simp [Finset.mem_coe.1 hx]
  | zero => simp
  | add x y _ _ ihx ihy =>
    simp only [inner_add_left, add_smul, Finset.sum_add_distrib, ihx, ihy]
  | smul a x _ ih =>
    simp only [real_inner_smul_left, mul_smul, ← Finset.smul_sum, ih]

/-! ### Unimodularity relative to a flat -/

omit [FiniteDimensional ℝ V] in
/-- Relative unimodularity: a lattice vector lying in the real span of a linearly independent
subset `B` of the family is an integral combination of `B`. -/
lemma mem_span_int_of_mem_span_real (hspan : span ℝ (range d) = ⊤) (huni : Unimodular d)
    (B : Finset V) (hB : (B : Set V) ⊆ range d) (hLI : LinearIndepOn ℝ id (B : Set V)) {x : V}
    (hxΛ : x ∈ span ℤ (range d)) (hx : x ∈ span ℝ (B : Set V)) : x ∈ span ℤ (B : Set V) := by
  classical
  obtain ⟨Bt', hsub, hBB, hsp, hLI'⟩ := exists_linearIndepOn_id_extension hLI hB
  have hfin : Bt'.Finite := (finite_range d).subset hsub
  obtain ⟨Bt, rfl⟩ : ∃ Bt : Finset V, (Bt : Set V) = Bt' := ⟨hfin.toFinset, hfin.coe_toFinset⟩
  have hspan' : span ℝ (Bt : Set V) = ⊤ := top_unique (hspan ▸ span_le.2 hsp)
  have hxZ : x ∈ span ℤ (Bt : Set V) := by rw [huni _ hsub hLI' hspan']; exact hxΛ
  obtain ⟨ψ, hψ⟩ := exists_dual Bt hLI'
  have hexp := sum_inner_dual Bt ψ (fun b hb => (hψ b hb).2) (x := x) (by rw [hspan']; trivial)
  rw [← hexp]
  refine sum_mem fun b hb => ?_
  by_cases hbB : b ∈ B
  · obtain ⟨m, hm⟩ := inner_span_int (φ := ψ b) (S := (Bt : Set V)) (fun b' hb' => by
      rw [(hψ b hb).2 b' hb']
      split_ifs
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simp⟩) hxZ
    rw [hm, Int.cast_smul_eq_zsmul]
    exact Submodule.smul_mem _ _ (subset_span hbB)
  · have h0 : ⟪x, ψ b⟫ = 0 := inner_span_eq_zero (fun b' hb' => by
      have hne : b' ≠ b := by
        rintro rfl
        exact hbB hb'
      rw [(hψ b hb).2 b' (hBB hb')]
      simp only [hne, ↓reduceIte]) hx
    simp [h0]

omit [FiniteDimensional ℝ V] in
/-- A flat has a basis consisting of members of the family. -/
lemma IsFlat.exists_basis {U : Submodule ℝ V} (hU : IsFlat d U) :
    ∃ B : Finset V, (B : Set V) ⊆ range d ∧ LinearIndepOn ℝ id (B : Set V) ∧
      span ℝ (B : Set V) = U := by
  obtain ⟨B', hsub, -, hsp, hLI⟩ := exists_linearIndepOn_id_extension
    (linearIndepOn_empty ℝ (id : V → V)) (empty_subset (range d ∩ (U : Set V)))
  have hfin : B'.Finite := (finite_range d).subset (hsub.trans inter_subset_left)
  refine ⟨hfin.toFinset, ?_, ?_, ?_⟩
  · rw [hfin.coe_toFinset]; exact hsub.trans inter_subset_left
  · rw [hfin.coe_toFinset]; exact hLI
  · rw [hfin.coe_toFinset]
    exact le_antisymm (span_le.2 fun x hx => (hsub hx).2) (hU.symm.le.trans (span_le.2 hsp))

omit [FiniteDimensional ℝ V] in
/-- Lemma 4.3(b): for a flat `U`, `Λ ∩ U` is generated by the members of the family in `U`. -/
theorem lattice_inter_flat (hspan : span ℝ (range d) = ⊤) (huni : Unimodular d)
    {U : Submodule ℝ V} (hU : IsFlat d U) {x : V} (hxΛ : x ∈ span ℤ (range d)) (hx : x ∈ U) :
    x ∈ span ℤ (range d ∩ U) := by
  obtain ⟨B, hB, hLI, rfl⟩ := hU.exists_basis
  exact span_mono (subset_inter hB subset_span)
    (mem_span_int_of_mem_span_real hspan huni B hB hLI hxΛ hx)

/-! ### Facet normals -/

omit [FiniteDimensional ℝ V] in
/-- Lemma 4.3(a): if `B` is a basis of a flat consisting of members of the family and `φ` is the
element of the dual basis corresponding to `b ∈ B`, then `φ` is the normalised normal of the
hyperplane flat spanned by `B \ {b}`; in particular `⟪d i, φ⟫ = ±1` off that hyperplane. -/
theorem isFacetNormal_of_basis (hspan : span ℝ (range d) = ⊤) (huni : Unimodular d)
    (B : Finset V) (hB : (B : Set V) ⊆ range d) (hLI : LinearIndepOn ℝ id (B : Set V))
    {b : V} (hb : b ∈ B) {φ : V} (hφ : φ ∈ span ℝ (B : Set V)) (hφb : ⟪b, φ⟫ = 1)
    (hφ0 : ∀ b' ∈ B, b' ≠ b → ⟪b', φ⟫ = 0) :
    IsFacetNormal d (span ℝ (B : Set V)) (span ℝ ((B.erase b : Finset V) : Set V)) φ := by
  classical
  have hsubE : ((B.erase b : Finset V) : Set V) ⊆ (B : Set V) :=
    Finset.coe_subset.2 (Finset.erase_subset _ _)
  have hLIe : LinearIndepOn ℝ id ((B.erase b : Finset V) : Set V) := hLI.mono hsubE
  have horth : ∀ x ∈ span ℝ ((B.erase b : Finset V) : Set V), ⟪x, φ⟫ = 0 := fun x hx =>
    inner_span_eq_zero (fun b' hb' =>
      hφ0 b' (Finset.mem_of_mem_erase hb') (Finset.ne_of_mem_erase hb')) hx
  refine ⟨span_mono hsubE, ?_, ?_, hφ, horth, ?_⟩
  · exact le_antisymm (span_le.2 inter_subset_right)
      (span_mono (subset_inter (hsubE.trans hB) subset_span))
  · rw [finrank_span_finset_eq_card hLI, finrank_span_finset_eq_card hLIe,
      Finset.card_erase_of_mem hb]
    have := Finset.card_pos.2 ⟨b, hb⟩
    omega
  · intro i hiU hiW
    -- every `y` in the span of `B` is `⟪y, φ⟫ • b` modulo the hyperplane
    have hH : ∀ y ∈ span ℝ (B : Set V),
        y - ⟪y, φ⟫ • b ∈ span ℝ ((B.erase b : Finset V) : Set V) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        by_cases h : y = b
        · subst h; simp [hφb]
        · rw [hφ0 y hy h]
          simpa using subset_span (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨h, hy⟩))
      | zero => simp
      | add x y _ _ ihx ihy =>
        convert add_mem ihx ihy using 1
        rw [inner_add_left, add_smul]; abel
      | smul a x _ ih =>
        convert Submodule.smul_mem _ a ih using 1
        rw [real_inner_smul_left, mul_smul, smul_sub]
    obtain ⟨m, hm⟩ : ∃ m : ℤ, ⟪d i, φ⟫ = m :=
      inner_span_int (S := (B : Set V)) (fun b' hb' => by
        by_cases h : b' = b
        · exact ⟨1, by simp [h, hφb]⟩
        · exact ⟨0, by simp [hφ0 b' hb' h]⟩)
        (mem_span_int_of_mem_span_real hspan huni B hB hLI (subset_span (mem_range_self i)) hiU)
    have hm0 : m ≠ 0 := by
      rintro rfl
      apply hiW
      simpa [hm] using hH (d i) hiU
    have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm0
    -- exchange `b` for `d i`
    set B2 : Finset V := insert (d i) (B.erase b) with hB2
    have hB2sub : (B2 : Set V) ⊆ range d := by
      intro y hy
      rcases Finset.mem_insert.1 (Finset.mem_coe.1 hy) with rfl | hy
      · exact mem_range_self i
      · exact hB (hsubE hy)
    have hLI2 : LinearIndepOn ℝ id (B2 : Set V) := by
      rw [hB2, Finset.coe_insert]; exact hLIe.id_insert hiW
    have hsub2 : ((B.erase b : Finset V) : Set V) ⊆ (B2 : Set V) :=
      Finset.coe_subset.2 (Finset.subset_insert _ _)
    have hbspan : b ∈ span ℝ (B2 : Set V) := by
      have h1 : d i - (m : ℝ) • b ∈ span ℝ (B2 : Set V) := span_mono hsub2 (hm ▸ hH (d i) hiU)
      have h2 : d i ∈ span ℝ (B2 : Set V) :=
        subset_span (Finset.mem_coe.2 (Finset.mem_insert_self _ _))
      have e : b = (m : ℝ)⁻¹ • (d i - (d i - (m : ℝ) • b)) := by
        rw [sub_sub_cancel, smul_smul, inv_mul_cancel₀ hmR, one_smul]
      rw [e]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ h2 h1)
    have hbint : b ∈ span ℤ (B2 : Set V) :=
      mem_span_int_of_mem_span_real hspan huni B2 hB2sub hLI2 (subset_span (hB hb)) hbspan
    obtain ⟨k, hk⟩ := inner_span_int (S := (B2 : Set V)) (φ := (m : ℝ)⁻¹ • φ) (fun b' hb' => by
      rcases Finset.mem_insert.1 (Finset.mem_coe.1 hb') with rfl | hb'
      · exact ⟨1, by rw [real_inner_smul_right, hm, inv_mul_cancel₀ hmR]; simp⟩
      · exact ⟨0, by rw [real_inner_smul_right, horth b' (subset_span hb')]; simp⟩) hbint
    rw [real_inner_smul_right, hφb, mul_one] at hk
    have hkm : m * k = 1 := by
      have : (m : ℝ) * (k : ℝ) = 1 := by rw [← hk, mul_inv_cancel₀ hmR]
      exact_mod_cast this
    rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one k hkm) with h | h
    · left; rw [hm, h]; simp
    · right; rw [hm, h]; simp

omit [FiniteDimensional ℝ V] in
/-- Lemma 4.3(c): a vector of a flat `U` which pairs integrally with the normals of all
hyperplane flats of `U` belongs to the lattice. -/
theorem mem_lattice_of_integral (hspan : span ℝ (range d) = ⊤) (huni : Unimodular d)
    {U : Submodule ℝ V} (hU : IsFlat d U) {t : V} (ht : t ∈ U)
    (h : ∀ U' φ, IsFacetNormal d U U' φ → ∃ m : ℤ, ⟪t, φ⟫ = m) :
    t ∈ span ℤ (range d) := by
  classical
  obtain ⟨B, hB, hLI, rfl⟩ := hU.exists_basis
  obtain ⟨ψ, hψ⟩ := exists_dual B hLI
  rw [← sum_inner_dual B ψ (fun b hb => (hψ b hb).2) ht]
  refine sum_mem fun b hb => ?_
  have hN := isFacetNormal_of_basis hspan huni B hB hLI hb (hψ b hb).1
    (by rw [(hψ b hb).2 b hb]; simp only [↓reduceIte])
    (fun b' hb' hne => by rw [(hψ b hb).2 b' hb']; simp only [hne, ↓reduceIte])
  obtain ⟨m, hm⟩ := h _ _ hN
  rw [hm, Int.cast_smul_eq_zsmul]
  exact Submodule.smul_mem _ _ (subset_span (hB hb))

/-! ### Chains -/

omit [FiniteDimensional ℝ V] in
lemma HasChain.nil {s : V} {U : Submodule ℝ V} (h : QU d ω U s = 0) : HasChain d ω s U :=
  ⟨0, fun _ => U, Fin.elim0, rfl, fun j => j.elim0, h⟩

omit [FiniteDimensional ℝ V] in
lemma HasChain.cons {s : V} {U U' : Submodule ℝ V} {φ : V} (hN : IsFacetNormal d U U' φ)
    (hnot : ⟪QU d ω U s, φ⟫ ∉ range ((↑) : ℤ → ℝ)) (hc : HasChain d ω s U') :
    HasChain d ω s U := by
  obtain ⟨k, Us, φs, h0, hstep, hlast⟩ := hc
  refine ⟨k + 1, Fin.cons U Us, Fin.cons φ φs, rfl, ?_, ?_⟩
  · intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · rw [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_zero, Fin.cons_succ, h0]
      exact ⟨hN, hnot⟩
    · rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ, Fin.cons_succ]
      exact hstep i
  · rw [← Fin.succ_last, Fin.cons_succ]
    exact hlast

/-- The inductive form of Theorem W(b): for every flat `U`, the window condition relative to `U`
yields a successful chain starting at `U`. -/
theorem hasChain_of_window (hspan : span ℝ (range d) = ⊤) (huni : Unimodular d)
    (hω : ∀ i, 0 < ω i) (s : V) (U : Submodule ℝ V) (hU : IsFlat d U)
    (hW : Window d ω U s) : HasChain d ω s U := by
  induction hn : finrank ℝ U using Nat.strong_induction_on generalizing U with
  | _ n ih =>
    by_cases h0 : QU d ω U s = 0
    · exact HasChain.nil h0
    obtain ⟨U', φ, hN, hnot⟩ : ∃ U' φ, IsFacetNormal d U U' φ ∧
        ⟪QU d ω U s, φ⟫ ∉ range ((↑) : ℤ → ℝ) := by
      by_contra hcon
      push Not at hcon
      have hΛ : QU d ω U s ∈ span ℤ (range d) :=
        mem_lattice_of_integral hspan huni hU (QU_mem U s) (fun U' φ hN => by
          obtain ⟨m, hm⟩ := hcon U' φ hN
          exact ⟨m, hm.symm⟩)
      exact lt_irrefl _ (hW _ (QU_mem U s) hΛ h0 s rfl)
    exact HasChain.cons hN hnot
      (ih (finrank ℝ U') (by rw [← hn, hN.finrank_eq]; omega) U' hN.flat
        (hW.mono hω hU hN.le) rfl)

omit [Fintype ι] [FiniteDimensional ℝ V] in
lemma isFlat_top (hspan : span ℝ (range d) = ⊤) : IsFlat d (⊤ : Submodule ℝ V) := by
  unfold IsFlat
  simpa using hspan

/-- **Theorem W(b), algebraic core** (inverse-free form).  Write `Q = QU d ω ⊤` and `t = Q s`.
If `⟪s, y⟫ < ⟪Q⁻¹ y, y⟫` for all nonzero lattice vectors `y` (i.e. `t ∈ 2W`), then there is a
chain of flats `⊤ = U 0 ⊋ U 1 ⊋ ⋯ ⊋ U k`, each a hyperplane flat of the preceding one with
normalised normal `φ j`, such that `⟪Q_{U j} s, φ j⟫ ∉ ℤ` for all `j < k`, and `Q_{U k} s = 0`. -/
theorem zonotope_window_chain (hspan : span ℝ (range d) = ⊤) (huni : Unimodular d)
    (hω : ∀ i, 0 < ω i) (s : V)
    (hs : ∀ y ∈ span ℤ (range d), y ≠ 0 → ∀ z, QU d ω ⊤ z = y → ⟪s, y⟫ < ⟪z, y⟫) :
    ∃ (k : ℕ) (U : Fin (k + 1) → Submodule ℝ V) (φ : Fin k → V),
      U 0 = ⊤ ∧
      (∀ j : Fin k, IsFacetNormal d (U j.castSucc) (U j.succ) (φ j) ∧
        ⟪QU d ω (U j.castSucc) s, φ j⟫ ∉ range ((↑) : ℤ → ℝ)) ∧
      QU d ω (U (Fin.last k)) s = 0 :=
  hasChain_of_window hspan huni hω s ⊤ (isFlat_top hspan) (fun y _ hy hy0 z hz => hs y hy hy0 z hz)

/-- `Q = QU d ω ⊤` is invertible. -/
theorem exists_Q_equiv (hspan : span ℝ (range d) = ⊤) (hω : ∀ i, 0 < ω i) :
    ∃ Q : V ≃ₗ[ℝ] V, ∀ x, Q x = QU d ω ⊤ x := by
  have hinj : Function.Injective (QU d ω ⊤) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have h0 : ⟪QU d ω ⊤ x, x⟫ = 0 := by rw [hx, inner_zero_left]
    have hd := inner_eq_zero_of_inner_QU hω h0
    have hxx : ⟪x, x⟫ = 0 := by
      refine inner_span_eq_zero (S := range d) ?_ (by rw [hspan]; trivial)
      rintro _ ⟨i, rfl⟩
      exact hd i mem_top
    exact inner_self_eq_zero.1 hxx
  exact ⟨LinearEquiv.ofInjectiveEndo _ hinj, fun x => by
    rw [← LinearEquiv.coe_ofInjectiveEndo _ hinj]⟩

/-- **Theorem W(b), algebraic core**, in the form of the manuscript: if `Q` is the linear
automorphism `x ↦ ∑ i, ω i ⟪d i, x⟫ d i` and `t` satisfies `⟪Q⁻¹ t, y⟫ < ⟪Q⁻¹ y, y⟫` for all
nonzero `y ∈ Λ` (`t ∈ 2W`), then there is a chain of flats `⊤ = U 0 ⊋ ⋯ ⊋ U k` with normalised
normals `φ j` such that, with `t_j = Q_{U j} (Q⁻¹ t)` (so `t_0 = t`), `⟪t_j, φ j⟫ ∉ ℤ` for all
`j < k` and `t_k = 0`. -/
theorem zonotope_window_chain_inv (hspan : span ℝ (range d) = ⊤) (huni : Unimodular d)
    (hω : ∀ i, 0 < ω i) (Q : V ≃ₗ[ℝ] V) (hQ : ∀ x, Q x = QU d ω ⊤ x) (t : V)
    (ht : ∀ y ∈ span ℤ (range d), y ≠ 0 → ⟪Q.symm t, y⟫ < ⟪Q.symm y, y⟫) :
    ∃ (k : ℕ) (U : Fin (k + 1) → Submodule ℝ V) (φ : Fin k → V),
      U 0 = ⊤ ∧ QU d ω (U 0) (Q.symm t) = t ∧
      (∀ j : Fin k, IsFacetNormal d (U j.castSucc) (U j.succ) (φ j) ∧
        ⟪QU d ω (U j.castSucc) (Q.symm t), φ j⟫ ∉ range ((↑) : ℤ → ℝ)) ∧
      QU d ω (U (Fin.last k)) (Q.symm t) = 0 := by
  obtain ⟨k, U, φ, h0, hstep, hlast⟩ := zonotope_window_chain hspan huni hω (Q.symm t)
    (fun y hy hy0 z hz => by
      have : Q.symm y = z := by rw [← hz, ← hQ, Q.symm_apply_apply]
      rw [← this]
      exact ht y hy hy0)
  exact ⟨k, U, φ, h0, by rw [h0, ← hQ, Q.apply_symm_apply], hstep, hlast⟩

end ZonotopeWindow

#print axioms ZonotopeWindow.zonotope_window_chain
#print axioms ZonotopeWindow.zonotope_window_chain_inv
#print axioms ZonotopeWindow.exists_Q_equiv
#print axioms ZonotopeWindow.lattice_inter_flat
