/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LeakRemovalRange.PolyAnalysis
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.Instances.Matrix

/-!
# Generic rank of polynomial matrices

`genRank J` is the rank of a matrix `J` over `ℚ[σ]` computed in the fraction field.
It bounds every specialization rank, is attained by a nonzero minor, and the
real points where it is attained form an open set, dense in the positive orthant.
-/

@[expose] public section

open scoped Topology

namespace LeakRemovalRange

variable {σ ι κ : Type*} [Fintype ι] [Fintype κ]

theorem matrix_det_ne_zero_of_linearIndependent_row {K : Type*} [Field K] {p : Type*}
    [Fintype p] [DecidableEq p] {M : Matrix p p K} (h : LinearIndependent K M.row) :
    M.det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det (A := M)).1
    (Matrix.vecMul_injective_iff_isUnit.1 (Matrix.vecMul_injective_iff.2 h))).ne_zero

theorem matrix_det_submatrix_map {R S : Type*} [CommRing R] [CommRing S] {m n p : Type*}
    [Fintype p] [DecidableEq p] (f : R →+* S) (J : Matrix m n R) (rs : p → m)
    (cs : p → n) : ((J.map f).submatrix rs cs).det = f (J.submatrix rs cs).det :=
  (RingHom.map_det f (J.submatrix rs cs)).symm

theorem matrix_card_le_rank_of_det_ne_zero {K : Type*} [Field K] {m n p : Type*}
    [Fintype n] [Fintype p] [DecidableEq p] (A : Matrix m n K) (rs : p → m) (cs : p → n)
    (h : (A.submatrix rs cs).det ≠ 0) : Fintype.card p ≤ A.rank := by
  rw [← Matrix.rank_of_det_ne_zero h]
  exact Matrix.rank_submatrix_le A rs cs

/-- Every matrix over a field has a nonzero square minor of size equal to its rank. -/
theorem matrix_exists_submatrix_det_ne_zero {K : Type*} [Field K] {m n : Type*} [Fintype m]
    [Fintype n] (A : Matrix m n K) :
    ∃ (rs : Fin A.rank → m) (cs : Fin A.rank → n), (A.submatrix rs cs).det ≠ 0 := by
  classical
  obtain ⟨κ₁, a, ha, hspan, hli⟩ := exists_linearIndependent' K A.row
  let : Fintype κ₁ := Fintype.ofInjective a ha
  have hcard₁ : Fintype.card κ₁ = A.rank := by
    rw [A.rank_eq_finrank_span_row, ← hspan, finrank_span_eq_card hli]
  obtain ⟨e₁⟩ : Nonempty (κ₁ ≃ Fin A.rank) := ⟨Fintype.equivFinOfCardEq hcard₁⟩
  have hliB : LinearIndependent K (A.submatrix (a ∘ e₁.symm) id).row :=
    hli.comp e₁.symm e₁.symm.injective
  have hrankB : (A.submatrix (a ∘ e₁.symm) id).transpose.rank = A.rank := by
    rw [Matrix.rank_transpose, hliB.rank_matrix, Fintype.card_fin]
  obtain ⟨κ₂, c, hc, hspan₂, hli₂⟩ :=
    exists_linearIndependent' K (A.submatrix (a ∘ e₁.symm) id).transpose.row
  let : Fintype κ₂ := Fintype.ofInjective c hc
  have hcard₂' : Fintype.card κ₂ = (A.submatrix (a ∘ e₁.symm) id).transpose.rank := by
    rw [Matrix.rank_eq_finrank_span_row, ← hspan₂, finrank_span_eq_card hli₂]
  obtain ⟨e₂⟩ : Nonempty (κ₂ ≃ Fin A.rank) :=
    ⟨Fintype.equivFinOfCardEq (hcard₂'.trans hrankB)⟩
  have hliC : LinearIndependent K
      ((A.submatrix (a ∘ e₁.symm) id).transpose.submatrix (c ∘ e₂.symm) id).row :=
    hli₂.comp e₂.symm e₂.symm.injective
  have hdet := matrix_det_ne_zero_of_linearIndependent_row hliC
  have hT : ((A.submatrix (a ∘ e₁.symm) id).transpose.submatrix (c ∘ e₂.symm) id).transpose =
      A.submatrix (a ∘ e₁.symm) (c ∘ e₂.symm) := by
    ext i j
    simp [Matrix.transpose_apply, Matrix.submatrix_apply]
  rw [← Matrix.det_transpose, hT] at hdet
  exact ⟨a ∘ e₁.symm, c ∘ e₂.symm, hdet⟩

theorem matrix_algebraMap_fractionRing_ne_zero {R : Type*} [CommRing R] [IsDomain R] {a : R}
    (h : a ≠ 0) : algebraMap R (FractionRing R) a ≠ 0 := fun h0 =>
  h (IsFractionRing.injective R (FractionRing R) (h0.trans (map_zero _).symm))

/-- Rank of a polynomial matrix over the field of rational functions `ℚ(σ)`. -/
noncomputable def genRank (J : Matrix ι κ (MvPolynomial σ ℚ)) : ℕ :=
  (J.map (algebraMap (MvPolynomial σ ℚ) (FractionRing (MvPolynomial σ ℚ)))).rank

theorem parentGenericRank_eq_genRank {n : ℕ} (M : LCM n) :
    parentGenericRank M = genRank (parentJacobian M) :=
  rfl

theorem leaklessGenericRank_eq_genRank {n : ℕ} (M : LCM n) :
    leaklessGenericRank M = genRank (leaklessJacobian M) :=
  rfl

omit [Fintype ι] in
theorem genRank_le_card_width (J : Matrix ι κ (MvPolynomial σ ℚ)) :
    genRank J ≤ Fintype.card κ :=
  Matrix.rank_le_card_width _

theorem genRank_le_card_height (J : Matrix ι κ (MvPolynomial σ ℚ)) :
    genRank J ≤ Fintype.card ι :=
  Matrix.rank_le_card_height _

/-- Every specialization of a polynomial matrix into a field has rank at most the generic
rank. -/
theorem rank_map_le_genRank {K : Type*} [Field K] (φ : MvPolynomial σ ℚ →+* K)
    (J : Matrix ι κ (MvPolynomial σ ℚ)) :
    (J.map φ).rank ≤ genRank J := by
  obtain ⟨rs, cs, hdet⟩ := matrix_exists_submatrix_det_ne_zero (J.map φ)
  rw [matrix_det_submatrix_map] at hdet
  have hne : (J.submatrix rs cs).det ≠ 0 := fun h0 => hdet (by rw [h0, map_zero])
  have hne' : ((J.map (algebraMap (MvPolynomial σ ℚ) (FractionRing (MvPolynomial σ ℚ)))).submatrix
      rs cs).det ≠ 0 := by
    rw [matrix_det_submatrix_map]
    exact matrix_algebraMap_fractionRing_ne_zero hne
  have hle := matrix_card_le_rank_of_det_ne_zero _ rs cs hne'
  rw [Fintype.card_fin] at hle
  exact hle

/-- Specializing variables cannot raise the generic rank. -/
theorem genRank_map_le {τ : Type*} (φ : MvPolynomial σ ℚ →+* MvPolynomial τ ℚ)
    (J : Matrix ι κ (MvPolynomial σ ℚ)) :
    genRank (J.map φ) ≤ genRank J := by
  show ((J.map φ).map (algebraMap (MvPolynomial τ ℚ) (FractionRing (MvPolynomial τ ℚ)))).rank ≤
    genRank J
  rw [Matrix.map_map]
  exact rank_map_le_genRank
    ((algebraMap (MvPolynomial τ ℚ) (FractionRing (MvPolynomial τ ℚ))).comp φ) J

omit [Fintype ι] in
/-- A square minor whose specialization is nonzero bounds the specialized rank below. -/
theorem le_rank_map_of_det_ne_zero {K : Type*} [Field K] (φ : MvPolynomial σ ℚ →+* K)
    (J : Matrix ι κ (MvPolynomial σ ℚ)) {r : ℕ} (rs : Fin r → ι) (cs : Fin r → κ)
    (h : φ (J.submatrix rs cs).det ≠ 0) :
    r ≤ (J.map φ).rank := by
  have h' : ((J.map φ).submatrix rs cs).det ≠ 0 := by
    rw [matrix_det_submatrix_map]
    exact h
  have hle := matrix_card_le_rank_of_det_ne_zero (J.map φ) rs cs h'
  rw [Fintype.card_fin] at hle
  exact hle

/-- The generic rank is attained by a nonzero square minor. -/
theorem exists_minor_det_ne_zero (J : Matrix ι κ (MvPolynomial σ ℚ)) :
    ∃ (rs : Fin (genRank J) → ι) (cs : Fin (genRank J) → κ),
      (J.submatrix rs cs).det ≠ 0 := by
  obtain ⟨rs, cs, hdet⟩ := matrix_exists_submatrix_det_ne_zero
    (J.map (algebraMap (MvPolynomial σ ℚ) (FractionRing (MvPolynomial σ ℚ))))
  refine ⟨rs, cs, fun h0 => hdet ?_⟩
  rw [matrix_det_submatrix_map]
  exact (congrArg (algebraMap (MvPolynomial σ ℚ) (FractionRing (MvPolynomial σ ℚ))) h0).trans
    (map_zero _)

/-- Full generic column rank is witnessed by a row selection with nonzero determinant. -/
theorem exists_rows_det_ne_zero [DecidableEq κ] (J : Matrix ι κ (MvPolynomial σ ℚ))
    (h : genRank J = Fintype.card κ) :
    ∃ rows : κ → ι, (J.submatrix rows id).det ≠ 0 := by
  obtain ⟨rs, cs, hdet⟩ := exists_minor_det_ne_zero J
  have hinj : Function.Injective cs := by
    intro i j hij
    by_contra hne
    exact hdet (Matrix.det_zero_of_column_eq hne fun k => by
      simp only [Matrix.submatrix_apply, hij])
  have hbij : Function.Bijective cs := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hinj, by rw [Fintype.card_fin, h]⟩
  obtain ⟨e, he⟩ : ∃ e : Fin (genRank J) ≃ κ, ∀ x, e x = cs x :=
    ⟨Equiv.ofBijective cs hbij, fun _ => rfl⟩
  have hcs : ∀ x, cs (e.symm x) = x := fun x => by rw [← he, Equiv.apply_symm_apply]
  refine ⟨rs ∘ e.symm, ?_⟩
  have hsub : J.submatrix (rs ∘ e.symm) id = (J.submatrix rs cs).submatrix e.symm e.symm := by
    ext i j
    simp only [Matrix.submatrix_apply, Function.comp_apply, id_eq, hcs]
  rw [hsub, Matrix.det_submatrix_equiv_self]
  exact hdet

omit [Fintype ι] in
theorem genRank_eq_card_of_det_ne_zero [DecidableEq κ] (J : Matrix ι κ (MvPolynomial σ ℚ))
    (rows : κ → ι) (h : (J.submatrix rows id).det ≠ 0) :
    genRank J = Fintype.card κ := by
  refine le_antisymm (genRank_le_card_width J) ?_
  have h' : ((J.map (algebraMap (MvPolynomial σ ℚ) (FractionRing (MvPolynomial σ ℚ)))).submatrix
      rows id).det ≠ 0 := by
    rw [matrix_det_submatrix_map]
    exact matrix_algebraMap_fractionRing_ne_zero h
  exact matrix_card_le_rank_of_det_ne_zero _ rows id h'

variable [Fintype σ]

omit [Fintype σ] in
theorem rank_map_aeval_le_genRank (J : Matrix ι κ (MvPolynomial σ ℚ)) (x : σ → ℝ) :
    (J.map (MvPolynomial.aeval x)).rank ≤ genRank J :=
  rank_map_le_genRank (MvPolynomial.aeval x).toRingHom J

/-- Rank of a continuous real matrix family is lower semicontinuous. -/
theorem eventually_rank_ge {X : Type*} [TopologicalSpace X] {A : X → Matrix ι κ ℝ}
    (hA : Continuous A) (x₀ : X) :
    ∀ᶠ x in 𝓝 x₀, (A x₀).rank ≤ (A x).rank := by
  obtain ⟨rs, cs, hdet⟩ := matrix_exists_submatrix_det_ne_zero (A x₀)
  have hc : Continuous fun x => ((A x).submatrix rs cs).det :=
    (hA.matrix_submatrix rs cs).matrix_det
  filter_upwards [hc.continuousAt.eventually_ne hdet] with x hx
  have hle := matrix_card_le_rank_of_det_ne_zero (A x) rs cs hx
  rw [Fintype.card_fin] at hle
  exact hle

theorem eventually_rank_eq_genRank (J : Matrix ι κ (MvPolynomial σ ℚ)) {x₀ : σ → ℝ}
    (h : (J.map (MvPolynomial.aeval x₀)).rank = genRank J) :
    ∀ᶠ x in 𝓝 x₀, (J.map (MvPolynomial.aeval x)).rank = genRank J := by
  have hA : Continuous fun x : σ → ℝ => J.map (MvPolynomial.aeval x) :=
    continuous_matrix fun i j => by
      simpa only [Matrix.map_apply] using continuous_aeval (J i j)
  filter_upwards [eventually_rank_ge hA x₀] with x hx
  exact le_antisymm (rank_map_aeval_le_genRank J x) (h.symm.le.trans hx)

theorem isOpen_setOf_rank_eq_genRank (J : Matrix ι κ (MvPolynomial σ ℚ)) :
    IsOpen {x : σ → ℝ | (J.map (MvPolynomial.aeval x)).rank = genRank J} :=
  isOpen_iff_mem_nhds.2 fun _ hx => eventually_rank_eq_genRank J hx

/-- The real points of maximal (generic) rank are dense in the positive orthant. -/
theorem posOrthant_subset_closure_rank_eq_genRank (J : Matrix ι κ (MvPolynomial σ ℚ)) :
    PosOrthant σ ⊆
      closure {x ∈ PosOrthant σ | (J.map (MvPolynomial.aeval x)).rank = genRank J} := by
  obtain ⟨rs, cs, hdet⟩ := exists_minor_det_ne_zero J
  refine (subset_closure_aeval_ne_zero hdet isOpen_posOrthant).trans (closure_mono ?_)
  rintro x ⟨hx, hx'⟩
  refine ⟨hx, le_antisymm (rank_map_aeval_le_genRank J x) ?_⟩
  exact le_rank_map_of_det_ne_zero (MvPolynomial.aeval x).toRingHom J rs cs hx'

end LeakRemovalRange
