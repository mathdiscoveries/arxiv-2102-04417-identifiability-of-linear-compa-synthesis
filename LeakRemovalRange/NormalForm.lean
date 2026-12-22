/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LeakRemovalRange.Universal
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
# C5: the centered real-analytic normal form `(x, τ, y) ↦ (x, τ, τ y)`

For a square parent with `ν = d`, every slot is affine in the leak rate `h`:
`F(k, h) = G(k) + h H(k)` and `D(0) = h γ(k)`. On the open dense locus in the positive edge
orthant where an `r × r` minor of `J_G`, the quotient `det(J_F) / h^d` at `h = 0`, and `γ`
are nonzero, the analytic inverse function theorem builds a source chart `Φ₁ = (x, τ, w)` with
`τ = D(0)` and `h = τ / γ(k)`. Along `τ = 0` the remaining `d` slots depend only on `x`
(constant rank `r`), so subtracting them gives a target chart `Ψ₁`. Polynomial divided
differences of `G` express `k(x, τ, w) - k(x, 0, w) = τ • Δ(x, τ, w)` and hence
`Ψ₁ (F (Φ₁⁻¹ (x, τ, w))) = (x, τ, τ • K(x, τ, w))` with `K` real-analytic near `0`.
Comparing Jacobian determinants at `(0, τ, 0)` for `τ → 0` yields `det (D_w K(0)) ≠ 0`, so
`Φ₂(x, τ, w) = (x, τ, K(x, τ, w) - K(0))` and `Ψ₂(x, τ, u) = (x, τ, u - τ • K(0))` finish
the centered normal form.
-/

@[expose] public section

open scoped Topology
open MvPolynomial

namespace LeakRemovalRange

/-! ### Algebraic helpers for square models with `ν = d` -/

theorem eval_zero_optionEquivLeft {n : ℕ} (M : LCM n) (P : MvPolynomial (Option M.edges) ℚ) :
    Polynomial.eval 0 (optionEquivLeft ℚ M.edges P) = setLeakZero M P := by
  have h : (Polynomial.evalRingHom 0).comp (optionEquivLeft ℚ M.edges).toRingEquiv.toRingHom =
      setLeakZero M := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [optionEquivLeft_C, setLeakZero_C]
    · intro v
      cases v with
      | none => simp [optionEquivLeft_X_none, setLeakZero_X_none]
      | some e => simp [optionEquivLeft_X_some, setLeakZero_X_some]
  exact RingHom.congr_fun h P

theorem X_none_dvd_iff_setLeakZero_eq_zero {n : ℕ} (M : LCM n)
    (P : MvPolynomial (Option M.edges) ℚ) :
    (X none : MvPolynomial (Option M.edges) ℚ) ∣ P ↔ setLeakZero M P = 0 := by
  constructor
  · rintro ⟨Q, rfl⟩
    rw [map_mul, setLeakZero_X_none, zero_mul]
  · intro h0
    have hdvd : (Polynomial.X : Polynomial (MvPolynomial M.edges ℚ)) ∣
        optionEquivLeft ℚ M.edges P := by
      rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero, eval_zero_optionEquivLeft]
      exact h0
    have h2 := map_dvd (optionEquivLeft ℚ M.edges).symm hdvd
    rwa [optionEquivLeft_symm_X, AlgEquiv.symm_apply_apply] at h2

theorem parentSlots_card_eq_of_square {n : ℕ} {M : LCM n}
    (hident : IsGenLocallyIdentifiable M) (hsq : excessSlots M = 0) :
    (parentSlots M).card = M.edges.card + 1 := by
  have h1 : parentGenericRank M ≤ Fintype.card (parentSlots M) := by
    rw [parentGenericRank_eq_genRank]
    exact genRank_le_card_height (parentJacobian M)
  rw [Fintype.card_coe] at h1
  unfold IsGenLocallyIdentifiable paramCount at hident
  unfold excessSlots paramCount at hsq
  omega

theorem exists_square_minor_quotient {n : ℕ} {M : LCM n}
    (hident : IsGenLocallyIdentifiable M) (hnu : leakMultiplicity M = defect M)
    (e : Option M.edges ≃ parentSlots M) :
    ∃ Q : MvPolynomial (Option M.edges) ℚ,
      ((parentJacobian M).submatrix e id).det = (X none) ^ (defect M) * Q ∧
      setLeakZero M Q ≠ 0 := by
  obtain ⟨Q, hQ⟩ := leakPowDividesMinors_defect M e
  refine ⟨Q, hQ, fun h0 => ?_⟩
  obtain ⟨Q', hQ'⟩ := (X_none_dvd_iff_setLeakZero_eq_zero M Q).2 h0
  have hdvd : (X none : MvPolynomial (Option M.edges) ℚ) ^ (defect M + 1) ∣
      ((parentJacobian M).submatrix e id).det := by
    refine ⟨Q', ?_⟩
    rw [hQ, hQ', pow_succ]
    ring
  have hall : LeakPowDividesMinors M (defect M + 1) := by
    intro rows
    by_cases hinj : Function.Injective rows
    · have hbij : Function.Bijective (e.symm ∘ rows) :=
        (Fintype.bijective_iff_injective_and_card _).2
          ⟨e.symm.injective.comp hinj, rfl⟩
      let σ : Equiv.Perm (Option M.edges) := Equiv.ofBijective _ hbij
      have hrows : rows = e ∘ σ := by
        funext v
        change rows v = e (e.symm (rows v))
        rw [Equiv.apply_symm_apply]
      have hsub : (parentJacobian M).submatrix rows id =
          ((parentJacobian M).submatrix e id).submatrix σ id := by
        ext i j
        simp [hrows]
      rw [hsub, Matrix.det_permute]
      exact dvd_mul_of_dvd_right hdvd _
    · rw [Function.Injective] at hinj
      push Not at hinj
      obtain ⟨i, j, hij, hne⟩ := hinj
      have hdet0 : ((parentJacobian M).submatrix rows id).det = 0 :=
        Matrix.det_zero_of_row_eq hne (by
          funext v
          simp only [Matrix.submatrix_apply, hij])
      rw [hdet0]
      exact dvd_zero _
  have hle := (leakPowDividesMinors_iff_le hident (defect M + 1)).1 hall
  omega

/-! ### Analytic chart and determinant helpers -/

theorem IsAnalyticChartAt.trans {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Φ₁ : OpenPartialHomeomorph E F} {Φ₂ : OpenPartialHomeomorph F G} {a : E}
    (h₁ : IsAnalyticChartAt Φ₁ a) (h₂ : IsAnalyticChartAt Φ₂ 0) :
    IsAnalyticChartAt (Φ₁.trans Φ₂) a := by
  rcases h₁ with ⟨ha1, h01, han1, hsym1⟩
  rcases h₂ with ⟨ha2, h02, han2, hsym2⟩
  have hsym20 : Φ₂.symm 0 = 0 := by
    rw [← h02]
    exact Φ₂.left_inv ha2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    exact ⟨ha1, by simpa [h01] using ha2⟩
  · rw [OpenPartialHomeomorph.trans_apply, h01, h02]
  · change AnalyticAt ℝ (Φ₂ ∘ Φ₁) a
    exact (by rwa [h01] : AnalyticAt ℝ Φ₂ (Φ₁ a)).comp han1
  · change AnalyticAt ℝ (Φ₁.symm ∘ Φ₂.symm) 0
    exact (by rwa [hsym20] : AnalyticAt ℝ Φ₁.symm (Φ₂.symm 0)).comp hsym2

theorem analyticAt_matrix_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} {A : E → Matrix (Fin r) (Fin r) ℝ} {x₀ : E}
    (hA : ∀ i j, AnalyticAt ℝ (fun x => A x i j) x₀) :
    AnalyticAt ℝ (fun x => (A x).det) x₀ := by
  have heq : (fun x => (A x).det) =
      fun x => ∑ σ : Equiv.Perm (Fin r),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin r, A x (σ i) i := by
    funext x
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  exact Finset.analyticAt_fun_sum Finset.univ fun σ _ =>
    analyticAt_const.fun_mul (Finset.analyticAt_fun_prod Finset.univ fun i _ => hA (σ i) i)

theorem analyticAt_matrix_adjugate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} {A : E → Matrix (Fin r) (Fin r) ℝ} {x₀ : E}
    (hA : ∀ i j, AnalyticAt ℝ (fun x => A x i j) x₀) (i j : Fin r) :
    AnalyticAt ℝ (fun x => (A x).adjugate i j) x₀ := by
  have heq : (fun x => (A x).adjugate i j) =
      fun x => ((A x).updateRow j (Pi.single i (1 : ℝ))).det := by
    funext x
    exact Matrix.adjugate_apply _ i j
  rw [heq]
  refine analyticAt_matrix_det fun a b => ?_
  by_cases ha : a = j
  · subst ha
    simpa only [Matrix.updateRow_self] using analyticAt_const
  · simpa only [Matrix.updateRow_ne ha] using hA a b

/-- Canonical coordinate equivalence between `(Fin r ⊕ Unit ⊕ Fin d) → ℝ` and
`(Fin r → ℝ) × ℝ × (Fin d → ℝ)`. -/
def coordLinearEquiv (r d : ℕ) :
    ((Fin r ⊕ Unit ⊕ Fin d) → ℝ) ≃ₗ[ℝ] ((Fin r → ℝ) × ℝ × (Fin d → ℝ)) where
  toFun f := (fun a => f (Sum.inl a), f (Sum.inr (Sum.inl ())), fun c => f (Sum.inr (Sum.inr c)))
  invFun z := Sum.elim z.1 (Sum.elim (fun _ => z.2.1) z.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := by
    funext x
    rcases x with a | (⟨⟩ | c) <;> rfl
  right_inv z := by
    rcases z with ⟨x, τ, w⟩
    rfl

noncomputable def coordEquiv (r d : ℕ) :
    ((Fin r ⊕ Unit ⊕ Fin d) → ℝ) ≃L[ℝ] ((Fin r → ℝ) × ℝ × (Fin d → ℝ)) :=
  (coordLinearEquiv r d).toContinuousLinearEquiv

/-- Block-grouped equivalence `((Fin r ⊕ Unit) ⊕ Fin d → ℝ) ≃ₗ[ℝ] ((Fin r → ℝ) × ℝ × (Fin d → ℝ))`. -/
def blockLinearEquiv (r d : ℕ) :
    (((Fin r ⊕ Unit) ⊕ Fin d) → ℝ) ≃ₗ[ℝ] ((Fin r → ℝ) × ℝ × (Fin d → ℝ)) where
  toFun f := (fun a => f (Sum.inl (Sum.inl a)), f (Sum.inl (Sum.inr ())), fun c => f (Sum.inr c))
  invFun z := Sum.elim (Sum.elim z.1 (fun _ => z.2.1)) z.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := by
    funext x
    rcases x with (a | ⟨⟩) | c <;> rfl
  right_inv z := by
    rcases z with ⟨x, τ, w⟩
    rfl

/-- Determinant of a block-lower-triangular endomorphism of `(Fin r → ℝ) × ℝ × (Fin d → ℝ)`
fixing the `(x, τ)` components. -/
theorem det_blockLowerTriangular {r d : ℕ}
    (L : ((Fin r → ℝ) × ℝ × (Fin d → ℝ)) →ₗ[ℝ] ((Fin r → ℝ) × ℝ × (Fin d → ℝ)))
    (B : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (h1 : ∀ z, (L z).1 = z.1)
    (h2 : ∀ z, (L z).2.1 = z.2.1)
    (h3 : ∀ w, (L (0, 0, w)).2.2 = B w) :
    LinearMap.det L = LinearMap.det B := by
  let e := blockLinearEquiv r d
  have hconj : LinearMap.det (e.symm.toLinearMap.comp (L.comp e.toLinearMap)) =
      LinearMap.det L := by
    have := LinearMap.det_conj L e.symm
    simpa [LinearEquiv.conj_apply] using this
  rw [← hconj]
  let M : Matrix ((Fin r ⊕ Unit) ⊕ Fin d) ((Fin r ⊕ Unit) ⊕ Fin d) ℝ :=
    LinearMap.toMatrix' (e.symm.toLinearMap.comp (L.comp e.toLinearMap))
  have hdetM : LinearMap.det (e.symm.toLinearMap.comp (L.comp e.toLinearMap)) = M.det := by
    rw [← LinearMap.det_toLin', Matrix.toLin'_toMatrix']
  rw [hdetM]
  let C : Matrix (Fin d) (Fin r ⊕ Unit) ℝ := fun i j => M (Sum.inr i) (Sum.inl j)
  let D : Matrix (Fin d) (Fin d) ℝ := LinearMap.toMatrix' B
  have hM : M = Matrix.fromBlocks (1 : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℝ) 0 C D := by
    ext i j
    rcases i with (a | ⟨⟩) | c <;> rcases j with (a' | ⟨⟩) | c'
    · change (L (e (Pi.single (M := fun _ : (Fin r ⊕ Unit) ⊕ Fin d => ℝ)
          (Sum.inl (Sum.inl a')) (1 : ℝ)))).1 a =
        if (Sum.inl a : Fin r ⊕ Unit) = Sum.inl a' then 1 else 0
      rw [h1]
      change (Pi.single (M := fun _ : (Fin r ⊕ Unit) ⊕ Fin d => ℝ)
          (Sum.inl (Sum.inl a')) (1 : ℝ)) (Sum.inl (Sum.inl a)) = _
      by_cases h : a = a' <;> simp [h]
    · change (L (e (Pi.single (M := fun _ : (Fin r ⊕ Unit) ⊕ Fin d => ℝ)
          (Sum.inl (Sum.inr ())) (1 : ℝ)))).1 a =
        if (Sum.inl a : Fin r ⊕ Unit) = Sum.inr () then 1 else 0
      rw [h1]
      change (Pi.single (M := fun _ : (Fin r ⊕ Unit) ⊕ Fin d => ℝ)
          (Sum.inl (Sum.inr ())) (1 : ℝ)) (Sum.inl (Sum.inl a)) = _
      simp
    · change (L (e (Pi.single (M := fun _ : (Fin r ⊕ Unit) ⊕ Fin d => ℝ)
          (Sum.inr c') (1 : ℝ)))).1 a = 0
      rw [h1]
      change (Pi.single (M := fun _ : (Fin r ⊕ Unit) ⊕ Fin d => ℝ)
          (Sum.inr c') (1 : ℝ)) (Sum.inl (Sum.inl a)) = 0
      simp
    · change (L (e (Pi.single (M := fun _ : (Fin r ⊕ Unit) ⊕ Fin d => ℝ)
          (Sum.inl (Sum.inl a')) (1 : ℝ)))).2.1 =
        if (Sum.inr () : Fin r ⊕ Unit) = Sum.inl a' then 1 else 0
      rw [h2]
      change (Pi.single (M := fun _ : (Fin r ⊕ Unit) ⊕ Fin d => ℝ)
          (Sum.inl (Sum.inl a')) (1 : ℝ)) (Sum.inl (Sum.inr ())) = _
      simp
    · change (L (e (Pi.single (M := fun _ : (Fin r ⊕ Unit) ⊕ Fin d => ℝ)
          (Sum.inl (Sum.inr ())) (1 : ℝ)))).2.1 =
        if (Sum.inr () : Fin r ⊕ Unit) = Sum.inr () then 1 else 0
      rw [h2]
      change (Pi.single (M := fun _ : (Fin r ⊕ Unit) ⊕ Fin d => ℝ)
          (Sum.inl (Sum.inr ())) (1 : ℝ)) (Sum.inl (Sum.inr ())) = _
      simp
    · change (L (e (Pi.single (M := fun _ : (Fin r ⊕ Unit) ⊕ Fin d => ℝ)
          (Sum.inr c') (1 : ℝ)))).2.1 = 0
      rw [h2]
      change (Pi.single (M := fun _ : (Fin r ⊕ Unit) ⊕ Fin d => ℝ)
          (Sum.inr c') (1 : ℝ)) (Sum.inl (Sum.inr ())) = 0
      simp
    · rfl
    · rfl
    · change (L (e (Pi.single (M := fun _ : (Fin r ⊕ Unit) ⊕ Fin d => ℝ)
          (Sum.inr c') (1 : ℝ)))).2.2 c = B (Pi.single c' 1) c
      have harg : e (Pi.single (M := fun _ : (Fin r ⊕ Unit) ⊕ Fin d => ℝ)
            (Sum.inr c') (1 : ℝ)) =
          ((0 : Fin r → ℝ), (0 : ℝ), Pi.single c' (1 : ℝ)) := by
        refine Prod.ext (funext fun a => by simp [e, blockLinearEquiv])
          (Prod.ext (by simp [e, blockLinearEquiv]) (funext fun b => by
            by_cases hb : b = c' <;> simp [e, blockLinearEquiv, hb]))
      rw [harg, h3]
  rw [hM, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, ← LinearMap.det_toLin',
    Matrix.toLin'_toMatrix']

/-- Continuity of `LinearMap.det` on continuous endomorphisms of a finite-dimensional real
space equipped with a coordinate equivalence. -/
theorem continuous_linearMap_det_of_equiv {W ι : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [Fintype ι] [DecidableEq ι]
    (e : (ι → ℝ) ≃L[ℝ] W) :
    Continuous fun T : W →L[ℝ] W => LinearMap.det T.toLinearMap := by
  have heq : (fun T : W →L[ℝ] W => LinearMap.det T.toLinearMap) =
      fun T => (LinearMap.toMatrix'
        (e.symm.toLinearMap.comp (T.toLinearMap.comp e.toLinearMap))).det := by
    funext T
    rw [← LinearMap.det_toLin', Matrix.toLin'_toMatrix']
    have := LinearMap.det_conj T.toLinearMap e.symm.toLinearEquiv
    simpa [LinearEquiv.conj_apply] using this.symm
  rw [heq]
  refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
  have hentry : (fun T : W →L[ℝ] W =>
      LinearMap.toMatrix' (e.symm.toLinearMap.comp (T.toLinearMap.comp e.toLinearMap)) i j) =
      fun T => e.symm (T (e (Pi.single j 1))) i := by
    funext T
    simp [LinearMap.toMatrix'_apply]
  rw [hentry]
  exact ((continuous_apply i).comp e.symm.continuous).comp
    ((ContinuousLinearMap.apply ℝ W (e (Pi.single j 1))).continuous)

/-! ### Partitioning source and target coordinates -/

theorem exists_square_coord_partition {n : ℕ} {M : LCM n}
    (hvalid : IsValidLCM M) (hident : IsGenLocallyIdentifiable M) (hsq : excessSlots M = 0) :
    let r := M.edges.card - defect M
    let d := defect M
    ∃ (h0 : 0 < n) (rs : Fin r → parentSlots M) (cs : Fin r → M.edges)
      (t : Fin d → M.edges) (β : Fin d → parentSlots M)
      (eSrc : Option M.edges ≃ (Fin r ⊕ Unit ⊕ Fin d))
      (eTgt : parentSlots M ≃ (Fin r ⊕ Unit ⊕ Fin d)),
      ((leaklessJacobian M).submatrix rs cs).det ≠ 0 ∧
      (∀ a, eSrc (some (cs a)) = Sum.inl a) ∧
      eSrc none = Sum.inr (Sum.inl ()) ∧
      (∀ c, eSrc (some (t c)) = Sum.inr (Sum.inr c)) ∧
      (∀ a, eTgt (rs a) = Sum.inl a) ∧
      eTgt ⟨(none, ⟨0, h0⟩), none_zero_mem_parentSlots hvalid h0⟩ = Sum.inr (Sum.inl ()) ∧
      (∀ c, eTgt (β c) = Sum.inr (Sum.inr c)) := by
  intro r d
  have h0 : 0 < n := by obtain ⟨hn, -⟩ := hvalid; omega
  let α₀ : parentSlots M := ⟨(none, ⟨0, h0⟩), none_zero_mem_parentSlots hvalid h0⟩
  have hr_eq : r = leaklessGenericRank M := by
    have hle := leaklessGenericRank_le_card M
    dsimp only [r, d, defect]
    omega
  have hrd : r + d = M.edges.card := by
    have hle := leaklessGenericRank_le_card M
    dsimp only [r, d, defect]
    omega
  have hslots : (parentSlots M).card = M.edges.card + 1 :=
    parentSlots_card_eq_of_square hident hsq
  obtain ⟨rs', cs', hdet'⟩ := exists_minor_det_ne_zero (leaklessJacobian M)
  let e_fin : Fin r ≃ Fin (genRank (leaklessJacobian M)) :=
    finCongr (hr_eq.trans (leaklessGenericRank_eq_genRank M))
  let rs : Fin r → parentSlots M := rs' ∘ e_fin
  let cs : Fin r → M.edges := cs' ∘ e_fin
  have hdet : ((leaklessJacobian M).submatrix rs cs).det ≠ 0 := by
    have hsub : (leaklessJacobian M).submatrix rs cs =
        ((leaklessJacobian M).submatrix rs' cs').submatrix e_fin e_fin := by
      ext i j; rfl
    rw [hsub, Matrix.det_submatrix_equiv_self]
    exact hdet'
  have hrs_inj : Function.Injective rs := by
    intro i j hij
    by_contra hne
    exact hdet (Matrix.det_zero_of_row_eq hne (funext fun k => by simp [Matrix.submatrix_apply, hij]))
  have hcs_inj : Function.Injective cs := by
    intro i j hij
    by_contra hne
    exact hdet (Matrix.det_zero_of_column_eq hne fun k => by simp [Matrix.submatrix_apply, hij])
  have hα₀_not : α₀ ∉ Finset.univ.image rs := by
    rw [Finset.mem_image]
    rintro ⟨a, -, ha⟩
    apply hdet
    refine Matrix.det_eq_zero_of_row_eq_zero a fun b => ?_
    simp only [Matrix.submatrix_apply, ha]
    exact congrFun (leaklessJacobian_none_zero hvalid h0) (cs b)
  -- complementary edge indices `t : Fin d → M.edges`
  have htc : ((Finset.univ.image cs)ᶜ : Finset M.edges).card = d := by
    rw [Finset.card_compl, Finset.card_image_of_injective _ hcs_inj, Finset.card_univ,
      Fintype.card_fin, Fintype.card_coe]
    omega
  let et := ((Finset.univ.image cs)ᶜ : Finset M.edges).equivFin.trans (finCongr htc)
  let t : Fin d → M.edges := fun c => (et.symm c).1
  have ht_inj : Function.Injective t := fun c₁ c₂ h =>
    et.symm.injective (Subtype.ext h)
  have hcs_t : ∀ a c, cs a ≠ t c := fun a c h => by
    have hm : t c ∈ (Finset.univ.image cs)ᶜ := (et.symm c).2
    rw [Finset.mem_compl, Finset.mem_image] at hm
    exact hm ⟨a, Finset.mem_univ a, h⟩
  -- complementary target slots `β : Fin d → parentSlots M`
  let S_tgt : Finset (parentSlots M) := insert α₀ (Finset.univ.image rs)
  have hSc : S_tgt.card = r + 1 := by
    rw [Finset.card_insert_of_notMem hα₀_not, Finset.card_image_of_injective _ hrs_inj,
      Finset.card_univ, Fintype.card_fin]
  have hβc : (S_tgtᶜ : Finset (parentSlots M)).card = d := by
    rw [Finset.card_compl, hSc, Fintype.card_coe, hslots]
    omega
  let eβ := (S_tgtᶜ : Finset (parentSlots M)).equivFin.trans (finCongr hβc)
  let β : Fin d → parentSlots M := fun c => (eβ.symm c).1
  have hβ_inj : Function.Injective β := fun c₁ c₂ h =>
    eβ.symm.injective (Subtype.ext h)
  have hβ_ne_α₀ : ∀ c, β c ≠ α₀ := fun c h => by
    have hm : β c ∈ S_tgtᶜ := (eβ.symm c).2
    rw [Finset.mem_compl, h] at hm
    exact hm (Finset.mem_insert_self _ _)
  have hrs_β : ∀ a c, rs a ≠ β c := fun a c h => by
    have hm : β c ∈ S_tgtᶜ := (eβ.symm c).2
    rw [Finset.mem_compl, ← h] at hm
    exact hm (Finset.mem_insert_of_mem (Finset.mem_image_of_mem rs (Finset.mem_univ a)))
  have hrs_ne_α₀ : ∀ a, rs a ≠ α₀ := fun a h =>
    hα₀_not (h ▸ Finset.mem_image_of_mem rs (Finset.mem_univ a))
  -- build `eSrc` and `eTgt` via `Equiv.ofBijective`
  let fSrc : (Fin r ⊕ Unit ⊕ Fin d) → Option M.edges :=
    Sum.elim (some ∘ cs) (Sum.elim (fun _ => none) (some ∘ t))
  have hfSrc_inj : Function.Injective fSrc := by
    rintro (a₁ | (⟨⟩ | c₁)) (a₂ | (⟨⟩ | c₂)) h <;>
      simp only [fSrc, Sum.elim_inl, Sum.elim_inr, Function.comp_apply] at h
    · exact congrArg Sum.inl (hcs_inj (Option.some_injective _ h))
    · exact absurd h (Option.some_ne_none _)
    · exact absurd (Option.some_injective _ h) (hcs_t a₁ c₂)
    · exact absurd h.symm (Option.some_ne_none _)
    · rfl
    · exact absurd h.symm (Option.some_ne_none _)
    · exact absurd (Option.some_injective _ h).symm (hcs_t a₂ c₁)
    · exact absurd h (Option.some_ne_none _)
    · exact congrArg (Sum.inr ∘ Sum.inr) (ht_inj (Option.some_injective _ h))
  have hfSrc_bij : Function.Bijective fSrc :=
    (Fintype.bijective_iff_injective_and_card fSrc).2
      ⟨hfSrc_inj, by
        simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit, Fintype.card_option,
          Fintype.card_coe]
        omega⟩
  let eSrc : Option M.edges ≃ (Fin r ⊕ Unit ⊕ Fin d) := (Equiv.ofBijective fSrc hfSrc_bij).symm
  let fTgt : (Fin r ⊕ Unit ⊕ Fin d) → parentSlots M :=
    Sum.elim rs (Sum.elim (fun _ => α₀) β)
  have hfTgt_inj : Function.Injective fTgt := by
    rintro (a₁ | (⟨⟩ | c₁)) (a₂ | (⟨⟩ | c₂)) h <;>
      simp only [fTgt, Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg Sum.inl (hrs_inj h)
    · exact absurd h (hrs_ne_α₀ a₁)
    · exact absurd h (hrs_β a₁ c₂)
    · exact absurd h.symm (hrs_ne_α₀ a₂)
    · rfl
    · exact absurd h.symm (hβ_ne_α₀ c₂)
    · exact absurd h.symm (hrs_β a₂ c₁)
    · exact absurd h (hβ_ne_α₀ c₁)
    · exact congrArg (Sum.inr ∘ Sum.inr) (hβ_inj h)
  have hfTgt_bij : Function.Bijective fTgt :=
    (Fintype.bijective_iff_injective_and_card fTgt).2
      ⟨hfTgt_inj, by
        simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit, Fintype.card_coe, hslots]
        omega⟩
  let eTgt : parentSlots M ≃ (Fin r ⊕ Unit ⊕ Fin d) := (Equiv.ofBijective fTgt hfTgt_bij).symm
  refine ⟨h0, rs, cs, t, β, eSrc, eTgt, hdet, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a; exact eSrc.apply_symm_apply (Sum.inl a)
  · exact eSrc.apply_symm_apply (Sum.inr (Sum.inl ()))
  · intro c; exact eSrc.apply_symm_apply (Sum.inr (Sum.inr c))
  · intro a; exact eTgt.apply_symm_apply (Sum.inl a)
  · exact eTgt.apply_symm_apply (Sum.inr (Sum.inl ()))
  · intro c; exact eTgt.apply_symm_apply (Sum.inr (Sum.inr c))

/-! ### Evaluation identities for affine leak decomposition -/

theorem aeval_option_elim_zero {n : ℕ} (M : LCM n) (k : M.edges → ℝ)
    (P : MvPolynomial (Option M.edges) ℚ) :
    MvPolynomial.aeval (Option.elim' 0 k) P = MvPolynomial.aeval k (setLeakZero M P) := by
  have h : (MvPolynomial.aeval (R := ℚ) (Option.elim' (0 : ℝ) k)).toRingHom =
      (MvPolynomial.aeval (R := ℚ) k).toRingHom.comp (setLeakZero M) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [setLeakZero_C]
    · intro v; cases v <;> simp [setLeakZero_X_none, setLeakZero_X_some]
  exact RingHom.congr_fun h P

theorem parentMapReal_eq_affine {n : ℕ} (M : LCM n) (q : Option M.edges → ℝ)
    (α : parentSlots M) :
    parentMapReal M q α =
      leaklessMapReal M (fun e => q (some e)) α +
        q none * MvPolynomial.aeval (fun e => q (some e))
          (setLeakZero M (pderiv none (slotPoly M α.1))) := by
  unfold parentMapReal leaklessMapReal
  conv_lhs => rw [slotPoly_eq_affine M α.1]
  simp only [map_add, map_mul, aeval_X, aeval_rename]
  rfl

theorem parentMapReal_none_zero {n : ℕ} (M : LCM n) (h0 : 0 < n) (q : Option M.edges → ℝ)
    (hmem : ((none, ⟨0, h0⟩) : Option M.inputs × Fin n) ∈ parentSlots M) :
    parentMapReal M q ⟨(none, ⟨0, h0⟩), hmem⟩ =
      q none * MvPolynomial.aeval (fun e => q (some e))
        ((-leaklessMatrix M).adjugate M.leak M.leak) := by
  unfold parentMapReal
  rw [slotPoly_none_zero_eq M h0]
  simp only [map_mul, aeval_X, aeval_rename]
  rfl

theorem parentJacobianReal_at_zeroLeak_some {n : ℕ} (M : LCM n) (k : M.edges → ℝ)
    (α : parentSlots M) (e : M.edges) :
    parentJacobianReal M (Option.elim' 0 k) α (some e) = leaklessJacobianReal M k α e := by
  simp only [parentJacobianReal, leaklessJacobianReal, Matrix.map_apply, parentJacobian,
    leaklessJacobian, aeval_option_elim_zero, setLeakZero_pderiv_some]

theorem parentJacobianReal_none_zero_at_zeroLeak {n : ℕ} (M : LCM n) (h0 : 0 < n)
    (k : M.edges → ℝ) (hmem : ((none, ⟨0, h0⟩) : Option M.inputs × Fin n) ∈ parentSlots M)
    (v : Option M.edges) :
    parentJacobianReal M (Option.elim' 0 k) ⟨(none, ⟨0, h0⟩), hmem⟩ v =
      match v with
      | none => MvPolynomial.aeval k ((-leaklessMatrix M).adjugate M.leak M.leak)
      | some _ => 0 := by
  simp only [parentJacobianReal, Matrix.map_apply, parentJacobian]
  rw [slotPoly_none_zero_eq M h0]
  cases v with
  | none =>
    rw [pderiv_mul, pderiv_X_self, pderiv_none_rename_some, one_mul, mul_zero, add_zero,
      aeval_rename]
    rfl
  | some e =>
    rw [pderiv_mul, pderiv_X_of_ne (Option.some_ne_none e).symm, zero_mul, zero_add,
      map_mul, aeval_X, Option.elim'_none, zero_mul]

/-! ### Local normal form at a single generic point `k₀` -/

theorem square_normal_form_at_point {n : ℕ} (M : LCM n)
    (hvalid : IsValidLCM M) (hident : IsGenLocallyIdentifiable M)
    (hsq : excessSlots M = 0)
    (h0 : 0 < n)
    (rs : Fin (M.edges.card - defect M) → parentSlots M)
    (cs : Fin (M.edges.card - defect M) → M.edges)
    (t : Fin (defect M) → M.edges)
    (β : Fin (defect M) → parentSlots M)
    (eSrc : Option M.edges ≃ (Fin (M.edges.card - defect M) ⊕ Unit ⊕ Fin (defect M)))
    (eTgt : parentSlots M ≃ (Fin (M.edges.card - defect M) ⊕ Unit ⊕ Fin (defect M)))
    (heSrc_cs : ∀ a, eSrc (some (cs a)) = Sum.inl a)
    (heSrc_none : eSrc none = Sum.inr (Sum.inl ()))
    (heSrc_t : ∀ c, eSrc (some (t c)) = Sum.inr (Sum.inr c))
    (heTgt_rs : ∀ a, eTgt (rs a) = Sum.inl a)
    (heTgt_α₀ : eTgt ⟨(none, ⟨0, h0⟩), none_zero_mem_parentSlots hvalid h0⟩ = Sum.inr (Sum.inl ()))
    (heTgt_β : ∀ c, eTgt (β c) = Sum.inr (Sum.inr c))
    (Q : MvPolynomial (Option M.edges) ℚ)
    (hQ : ((parentJacobian M).submatrix (eSrc.trans eTgt.symm) id).det =
      (X none) ^ (defect M) * Q)
    (k₀ : M.edges → ℝ)
    (hdet₀ : ((leaklessJacobianReal M k₀).submatrix rs cs).det ≠ 0)
    (hQ₀ : MvPolynomial.aeval k₀ (setLeakZero M Q) ≠ 0)
    (hγ₀ : MvPolynomial.aeval k₀ ((-leaklessMatrix M).adjugate M.leak M.leak) ≠ 0) :
    let p₀ : Option M.edges → ℝ := Option.elim' 0 k₀
    let r := M.edges.card - defect M
    let d := defect M
    ∃ (Φ : OpenPartialHomeomorph (Option M.edges → ℝ)
          ((Fin r → ℝ) × ℝ × (Fin d → ℝ)))
      (Ψ : OpenPartialHomeomorph (parentSlots M → ℝ)
          ((Fin r → ℝ) × ℝ × (Fin d → ℝ))),
      IsAnalyticChartAt Φ p₀ ∧
      IsAnalyticChartAt Ψ (parentMapReal M p₀) ∧
      (∀ᶠ z in 𝓝 (0 : (Fin r → ℝ) × ℝ × (Fin d → ℝ)),
        Ψ (parentMapReal M (Φ.symm z)) = squareNormalForm r d z) ∧
      (∀ᶠ q in 𝓝 p₀, (Φ q).2.1 = 0 ↔ q none = 0) := by
  intro p₀ r d
  let α₀ : parentSlots M := ⟨(none, ⟨0, h0⟩), none_zero_mem_parentSlots hvalid h0⟩
  let V := (Fin r → ℝ) × ℝ × (Fin d → ℝ)
  let γPoly : MvPolynomial M.edges ℚ := (-leaklessMatrix M).adjugate M.leak M.leak
  let γ : (M.edges → ℝ) → ℝ := fun k => MvPolynomial.aeval k γPoly
  let HPoly : parentSlots M → MvPolynomial M.edges ℚ :=
    fun α => setLeakZero M (pderiv none (slotPoly M α.1))
  let y₀ : parentSlots M → ℝ := parentMapReal M p₀
  have hr_eq : r = leaklessGenericRank M := by
    have hle := leaklessGenericRank_le_card M
    dsimp only [r, defect]
    omega
  have hrd : r + d = M.edges.card := by
    have hle := leaklessGenericRank_le_card M
    dsimp only [r, d, defect]
    omega
  have hslots : (parentSlots M).card = M.edges.card + 1 :=
    parentSlots_card_eq_of_square hident hsq
  have hcs_inj : Function.Injective cs := fun a₁ a₂ h => by
    have := congrArg (fun e => eSrc (some e)) h
    rw [heSrc_cs, heSrc_cs] at this
    exact Sum.inl.inj this
  have hcover : ∀ e : M.edges, (∃ a, cs a = e) ∨ ∃ c, t c = e := by
    intro e
    cases h : eSrc (some e) with
    | inl a =>
      left
      refine ⟨a, Option.some_injective _ (eSrc.injective ?_)⟩
      rw [heSrc_cs, h]
    | inr u =>
      cases u with
      | inl u' =>
        cases u'
        exact absurd (eSrc.injective (h.trans heSrc_none.symm)) (Option.some_ne_none e)
      | inr c =>
        right
        refine ⟨c, Option.some_injective _ (eSrc.injective ?_)⟩
        rw [heSrc_t, h]
  have hrank_G_le : ∀ k : M.edges → ℝ, (leaklessJacobianReal M k).rank ≤ r := fun k => by
    rw [hr_eq, leaklessGenericRank_eq_genRank]
    exact rank_map_aeval_le_genRank (leaklessJacobian M) k
  -- Coordinate equivalences on source and target
  let E_src : (Option M.edges → ℝ) ≃L[ℝ] V :=
    (LinearEquiv.piCongrLeft' ℝ (fun _ => ℝ) eSrc).toContinuousLinearEquiv.trans (coordEquiv r d)
  let E_tgt : (parentSlots M → ℝ) ≃L[ℝ] V :=
    (LinearEquiv.piCongrLeft' ℝ (fun _ => ℝ) eTgt).toContinuousLinearEquiv.trans (coordEquiv r d)
  have hE_src_apply : ∀ q : Option M.edges → ℝ,
      E_src q = (fun a => q (some (cs a)), q none, fun c => q (some (t c))) := by
    intro q
    have hcs' : ∀ a, eSrc.symm (Sum.inl a) = some (cs a) := fun a => by
      rw [← heSrc_cs a, Equiv.symm_apply_apply]
    have hnone' : eSrc.symm (Sum.inr (Sum.inl ())) = none := by
      rw [← heSrc_none, Equiv.symm_apply_apply]
    have ht' : ∀ c, eSrc.symm (Sum.inr (Sum.inr c)) = some (t c) := fun c => by
      rw [← heSrc_t c, Equiv.symm_apply_apply]
    refine Prod.ext (funext fun a => ?_) (Prod.ext ?_ (funext fun c => ?_))
    · change q (eSrc.symm (Sum.inl a)) = q (some (cs a)); rw [hcs' a]
    · change q (eSrc.symm (Sum.inr (Sum.inl ()))) = q none; rw [hnone']
    · change q (eSrc.symm (Sum.inr (Sum.inr c))) = q (some (t c)); rw [ht' c]
  have hE_tgt_apply : ∀ y : parentSlots M → ℝ,
      E_tgt y = (fun a => y (rs a), y α₀, fun c => y (β c)) := by
    intro y
    have hrs' : ∀ a, eTgt.symm (Sum.inl a) = rs a := fun a => by
      rw [← heTgt_rs a, Equiv.symm_apply_apply]
    have hα₀' : eTgt.symm (Sum.inr (Sum.inl ())) = α₀ := by
      rw [← heTgt_α₀, Equiv.symm_apply_apply]
    have hβ' : ∀ c, eTgt.symm (Sum.inr (Sum.inr c)) = β c := fun c => by
      rw [← heTgt_β c, Equiv.symm_apply_apply]
    refine Prod.ext (funext fun a => ?_) (Prod.ext ?_ (funext fun c => ?_))
    · change y (eTgt.symm (Sum.inl a)) = y (rs a); rw [hrs' a]
    · change y (eTgt.symm (Sum.inr (Sum.inl ()))) = y α₀; rw [hα₀']
    · change y (eTgt.symm (Sum.inr (Sum.inr c))) = y (β c); rw [hβ' c]
  -- Derivatives of F and G
  let JF : (Option M.edges → ℝ) → ((Option M.edges → ℝ) →L[ℝ] (parentSlots M → ℝ)) :=
    fun q => LinearMap.toContinuousLinearMap (Matrix.toLin' (parentJacobianReal M q))
  have hJFd : ∀ q, HasStrictFDerivAt (parentMapReal M) (JF q) q := fun q =>
    hasStrictFDerivAt_polyMap (fun α : parentSlots M => slotPoly M α.1) q
  let JG : (M.edges → ℝ) → ((M.edges → ℝ) →L[ℝ] (parentSlots M → ℝ)) :=
    fun k => LinearMap.toContinuousLinearMap (Matrix.toLin' (leaklessJacobianReal M k))
  have hJGd : ∀ k, HasStrictFDerivAt (leaklessMapReal M) (JG k) k := fun k =>
    hasStrictFDerivAt_polyMap (fun α : parentSlots M => setLeakZero M (slotPoly M α.1)) k
  -- Step 1: First source chart `Φ₁` via IFT at `p₀`
  let Pr : (parentSlots M → ℝ) →L[ℝ] (Fin r → ℝ) :=
    ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj (rs a)
  let Pα : (parentSlots M → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj α₀
  let Pt : (Option M.edges → ℝ) →L[ℝ] (Fin d → ℝ) :=
    ContinuousLinearMap.pi fun c => ContinuousLinearMap.proj (some (t c))
  let Φ₁_fn : (Option M.edges → ℝ) → V := fun q =>
    (Pr (parentMapReal M q - y₀), Pα (parentMapReal M q), Pt q - Pt p₀)
  let L₁ : (Option M.edges → ℝ) →L[ℝ] V :=
    (Pr.comp (JF p₀)).prod ((Pα.comp (JF p₀)).prod Pt)
  have hΦ₁d : HasStrictFDerivAt Φ₁_fn L₁ p₀ := by
    have h1 : HasStrictFDerivAt (fun q => Pr (parentMapReal M q - y₀)) (Pr.comp (JF p₀)) p₀ :=
      Pr.hasStrictFDerivAt.comp p₀ ((hJFd p₀).sub_const y₀)
    have h2 : HasStrictFDerivAt (fun q => Pα (parentMapReal M q)) (Pα.comp (JF p₀)) p₀ :=
      Pα.hasStrictFDerivAt.comp p₀ (hJFd p₀)
    have h3 : HasStrictFDerivAt (fun q => Pt q - Pt p₀) Pt p₀ :=
      Pt.hasStrictFDerivAt.sub_const (Pt p₀)
    exact h1.prodMk (h2.prodMk h3)
  have hL₁_ker : LinearMap.ker L₁.toLinearMap = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro w hw
    have hwα : (parentJacobianReal M p₀).mulVec w α₀ = 0 := congrArg (fun z : V => z.2.1) hw
    have hwnone : w none = 0 := by
      have hmul : (parentJacobianReal M p₀).mulVec w α₀ = γ k₀ * w none := by
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, p₀]
        rw [parentJacobianReal_none_zero_at_zeroLeak M h0 k₀]
        have hsum0 : ∑ e : M.edges, parentJacobianReal M (Option.elim' 0 k₀) α₀ (some e) *
            w (some e) = 0 :=
          Finset.sum_eq_zero fun e _ => by
            rw [parentJacobianReal_none_zero_at_zeroLeak M h0 k₀]
            simp
        rw [hsum0, add_zero]
      rw [hmul] at hwα
      exact (mul_eq_zero.mp hwα).resolve_left hγ₀
    have hwt : ∀ c, w (some (t c)) = 0 := fun c => congrArg (fun z : V => z.2.2 c) hw
    have hwsome : (fun e => w (some e)) = 0 := by
      refine matrix_mulVec_inj_of_minor (leaklessJacobianReal M k₀) rs cs hcs_inj hdet₀ t
        hcover (fun e => w (some e)) (fun a => ?_) hwt
      have hwa : (parentJacobianReal M p₀).mulVec w (rs a) = 0 := congrArg (fun z : V => z.1 a) hw
      rw [← hwa]
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, hwnone, mul_zero, zero_add, p₀]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [parentJacobianReal_at_zeroLeak_some]
    funext v
    cases v with
    | none => exact hwnone
    | some e => exact congrFun hwsome e
  have hfr_src : Module.finrank ℝ (Option M.edges → ℝ) = Module.finrank ℝ V := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_option, Fintype.card_coe,
      Module.finrank_prod, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun,
      Module.finrank_self]
    omega
  have hL₁_range : LinearMap.range L₁.toLinearMap = ⊤ :=
    (LinearMap.ker_eq_bot_iff_range_eq_top_of_finrank_eq_finrank hfr_src).1 hL₁_ker
  let L₁e : (Option M.edges → ℝ) ≃L[ℝ] V :=
    ContinuousLinearEquiv.ofBijective L₁ hL₁_ker hL₁_range
  have hΦ₁d' : HasStrictFDerivAt Φ₁_fn (L₁e : (Option M.edges → ℝ) →L[ℝ] V) p₀ := hΦ₁d
  let Φ₁ : OpenPartialHomeomorph (Option M.edges → ℝ) V :=
    hΦ₁d'.toOpenPartialHomeomorph Φ₁_fn
  have hp₀_mem : p₀ ∈ Φ₁.source := hΦ₁d'.mem_toOpenPartialHomeomorph_source
  have hΦ₁_apply : ∀ q, Φ₁ q = Φ₁_fn q := fun _ => rfl
  have hΦ₁_p₀ : Φ₁ p₀ = 0 := by
    refine Prod.ext (funext fun a => by simp [hΦ₁_apply, Φ₁_fn, Pr, y₀])
      (Prod.ext ?_ (funext fun c => by simp [hΦ₁_apply, Φ₁_fn, Pt]))
    show parentMapReal M p₀ α₀ = 0
    rw [parentMapReal_none_zero M h0 p₀]
    simp [p₀]
  have hΦ₁_an : ∀ q, AnalyticAt ℝ Φ₁ q := fun q => by
    have hF_an : AnalyticAt ℝ (parentMapReal M) q :=
      analyticAt_polyMap (fun α : parentSlots M => slotPoly M α.1) q
    have ha1 : AnalyticAt ℝ (fun x => Pr (parentMapReal M x - y₀)) q :=
      (Pr.analyticAt _).comp (hF_an.sub analyticAt_const)
    have ha2 : AnalyticAt ℝ (fun x => Pα (parentMapReal M x)) q :=
      (Pα.analyticAt _).comp hF_an
    have ha3 : AnalyticAt ℝ (fun x => Pt x - Pt p₀) q :=
      (Pt.analyticAt q).sub analyticAt_const
    exact ha1.prod (ha2.prod ha3)
  have h0_tgt₁ : (0 : V) ∈ Φ₁.target := hΦ₁_p₀ ▸ Φ₁.map_source hp₀_mem
  have hΦ₁_symm_0 : Φ₁.symm 0 = p₀ := by rw [← hΦ₁_p₀]; exact Φ₁.left_inv hp₀_mem
  have hΦ₁_symm_an : AnalyticAt ℝ Φ₁.symm 0 := by
    have h := Φ₁.analyticAt_symm' hp₀_mem (hΦ₁_an p₀) hΦ₁d'.hasFDerivAt.fderiv
    rwa [hΦ₁_p₀] at h
  have hΦ₁_chart : IsAnalyticChartAt Φ₁ p₀ :=
    ⟨hp₀_mem, hΦ₁_p₀, hΦ₁_an p₀, hΦ₁_symm_an⟩
  -- Step 2: Divided differences of `G` and explicit `K`
  have hdd := fun α : parentSlots M =>
    exists_dividedDiff (setLeakZero M (slotPoly M α.1))
  choose Q_diff hQ_diff_eq hQ_diff_diag using hdd
  let projK : (Option M.edges → ℝ) →L[ℝ] (M.edges → ℝ) :=
    ContinuousLinearMap.pi fun e => ContinuousLinearMap.proj (some e)
  let kOf : V → (M.edges → ℝ) := fun z => projK (Φ₁.symm z)
  let hOf : V → ℝ := fun z => Φ₁.symm z none
  let zeroTau : V →L[ℝ] V :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      ((0 : V →L[ℝ] ℝ).prod ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
  let kSlice : V → (M.edges → ℝ) := fun z => kOf (zeroTau z)
  let M_mat : V → Matrix (Fin r) (Fin r) ℝ := fun z a b =>
    MvPolynomial.aeval (Sum.elim (kOf z) (kSlice z)) (Q_diff (rs a) (cs b))
  have hkOf_0 : kOf 0 = k₀ := by
    funext e
    change Φ₁.symm 0 (some e) = k₀ e
    rw [hΦ₁_symm_0]
    rfl
  have hkSlice_0 : kSlice 0 = k₀ := by
    change kOf (0, 0, 0) = k₀
    exact hkOf_0
  have hM_mat_0 : M_mat 0 = (leaklessJacobianReal M k₀).submatrix rs cs := by
    ext a b
    simp only [M_mat, hkOf_0, hkSlice_0, hQ_diff_diag, Matrix.submatrix_apply,
      leaklessJacobianReal, Matrix.map_apply, leaklessJacobian]
  have hM_mat_det_0 : (M_mat 0).det ≠ 0 := by
    rw [hM_mat_0]
    exact hdet₀
  -- Analyticity of `kOf`, `kSlice`, `M_mat`, `γ ∘ kOf` at `0`
  have hkOf_an : AnalyticAt ℝ kOf 0 := (projK.analyticAt _).comp hΦ₁_symm_an
  have hkSlice_an : AnalyticAt ℝ kSlice (0 : V) :=
    (by simpa using hkOf_an : AnalyticAt ℝ kOf (zeroTau (0 : V))).comp (zeroTau.analyticAt (0 : V))
  let sumElimL : ((M.edges → ℝ) × (M.edges → ℝ)) →L[ℝ] ((M.edges ⊕ M.edges) → ℝ) :=
    (LinearEquiv.sumArrowLequivProdArrow M.edges M.edges ℝ ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hsumElimL : ∀ (k₁ k₂ : M.edges → ℝ), sumElimL (k₁, k₂) = Sum.elim k₁ k₂ := by
    intro k₁ k₂
    funext x
    cases x <;> rfl
  have hQ_an : ∀ α e, AnalyticAt ℝ
      (fun z => MvPolynomial.aeval (Sum.elim (kOf z) (kSlice z)) (Q_diff α e)) 0 := fun α e => by
    have heq : (fun z => MvPolynomial.aeval (Sum.elim (kOf z) (kSlice z)) (Q_diff α e)) =
        (fun u => MvPolynomial.aeval u (Q_diff α e)) ∘ (fun z => sumElimL (kOf z, kSlice z)) := by
      funext z
      simp [hsumElimL]
    rw [heq]
    exact (analyticAt_aeval (Q_diff α e) _).comp
      ((sumElimL.analyticAt _).comp (hkOf_an.prod hkSlice_an))
  have hM_det_an : AnalyticAt ℝ (fun z => (M_mat z).det) 0 :=
    analyticAt_matrix_det fun a b => hQ_an (rs a) (cs b)
  have hγ_an : AnalyticAt ℝ (fun z => γ (kOf z)) 0 :=
    (analyticAt_aeval γPoly _).comp hkOf_an
  have hγ_0 : γ (kOf 0) ≠ 0 := by rwa [hkOf_0]
  -- Pick a single ball `Metric.ball (0 : V) ε` where everything stays valid
  have hJG_det_cont : ContinuousAt (fun z => ((leaklessJacobianReal M (kOf z)).submatrix rs cs).det) 0 := by
    have hM_c : Continuous fun k : M.edges → ℝ => leaklessJacobianReal M k :=
      continuous_matrix fun α e => by
        simpa only [leaklessJacobianReal, Matrix.map_apply] using
          continuous_aeval (leaklessJacobian M α e)
    exact ((hM_c.matrix_submatrix rs cs).matrix_det.continuousAt).comp hkOf_an.continuousAt
  have hev_all : ∀ᶠ z in 𝓝 (0 : V),
      z ∈ Φ₁.target ∧ AnalyticAt ℝ Φ₁.symm z ∧
      γ (kOf z) ≠ 0 ∧ (M_mat z).det ≠ 0 ∧
      ((leaklessJacobianReal M (kOf z)).submatrix rs cs).det ≠ 0 :=
    (Φ₁.open_target.eventually_mem h0_tgt₁).and
      (hΦ₁_symm_an.eventually_analyticAt.and
        ((hγ_an.continuousAt.eventually_ne hγ_0).and
          ((hM_det_an.continuousAt.eventually_ne hM_mat_det_0).and
            (hJG_det_cont.eventually_ne (by rwa [hkOf_0])))))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev_all
  have hball_zeroTau : ∀ z ∈ Metric.ball (0 : V) ε, zeroTau z ∈ Metric.ball (0 : V) ε := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz ⊢
    rcases z with ⟨x, τ, w⟩
    have hnorm : ‖((x, (0 : ℝ), w) : V)‖ ≤ ‖((x, τ, w) : V)‖ := by
      simp only [Prod.norm_def, norm_zero]
      exact max_le_max_left _ (max_le (le_trans (norm_nonneg w) (le_max_right _ _)) (le_max_right _ _))
    exact lt_of_le_of_lt hnorm hz
  have hball_x00 : ∀ x ∈ Metric.ball (0 : Fin r → ℝ) ε, ((x, (0 : ℝ), (0 : Fin d → ℝ)) : V) ∈
      Metric.ball (0 : V) ε := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx ⊢
    simp only [Prod.norm_def, norm_zero, max_self, max_eq_left (norm_nonneg x)]
    exact hx
  have hball_x0w : ∀ x ∈ Metric.ball (0 : Fin r → ℝ) ε, ∀ w ∈ Metric.ball (0 : Fin d → ℝ) ε,
      ((x, (0 : ℝ), w) : V) ∈ Metric.ball (0 : V) ε := by
    intro x hx w hw
    rw [Metric.mem_ball, dist_zero_right] at hx hw ⊢
    simp only [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg w)]
    exact max_lt hx hw
  -- `Φ₁.symm z none = z.2.1 / γ (kOf z)` on `ball 0 ε`
  have hhOf_eq : ∀ z ∈ Metric.ball (0 : V) ε, Φ₁.symm z none = z.2.1 / γ (kOf z) := by
    intro z hz
    have hri := Φ₁.right_inv (hball z hz).1
    have h21 : parentMapReal M (Φ₁.symm z) α₀ = z.2.1 := congrArg (fun v : V => v.2.1) hri
    rw [parentMapReal_none_zero M h0] at h21
    have hγne := (hball z hz).2.2.1
    exact eq_div_of_mul_eq hγne h21
  have hhOf_zero : ∀ z ∈ Metric.ball (0 : V) ε, Φ₁.symm (zeroTau z) none = 0 := by
    intro z hz
    rw [hhOf_eq _ (hball_zeroTau z hz)]
    change (0 : ℝ) / _ = 0
    exact zero_div _
  -- Step 3: On `τ = 0`, `leaklessMapReal M (kOf (x, 0, w))` is independent of `w`
  have hG_const_w : ∀ x ∈ Metric.ball (0 : Fin r → ℝ) ε, ∀ w ∈ Metric.ball (0 : Fin d → ℝ) ε,
      leaklessMapReal M (kOf (x, 0, w)) = leaklessMapReal M (kOf (x, 0, 0)) := by
    intro x hx w hw
    let slice : (Fin d → ℝ) → V := fun u => (x, 0, u)
    let ι₃ : (Fin d → ℝ) →L[ℝ] V :=
      (0 : (Fin d → ℝ) →L[ℝ] (Fin r → ℝ)).prod
        ((0 : (Fin d → ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (Fin d → ℝ)))
    have hslice_d : ∀ u, HasFDerivAt slice ι₃ u := fun u =>
      (hasFDerivAt_const x u).prodMk ((hasFDerivAt_const (0 : ℝ) u).prodMk (hasFDerivAt_id u))
    have hfib : ∀ u ∈ Metric.ball (0 : Fin d → ℝ) ε,
        Pr (leaklessMapReal M (kOf (slice u))) = x + Pr y₀ := by
      intro u hu
      have hsu : slice u ∈ Metric.ball (0 : V) ε := hball_x0w x hx u hu
      have hri := congrArg Prod.fst (Φ₁.right_inv (hball _ hsu).1)
      funext a
      have ha := congrFun hri a
      change parentMapReal M (Φ₁.symm (slice u)) (rs a) - y₀ (rs a) = x a at ha
      rw [parentMapReal_eq_affine, hhOf_eq _ hsu] at ha
      change leaklessMapReal M (kOf (slice u)) (rs a) + (0 / _) * _ - y₀ (rs a) = x a at ha
      rw [zero_div, zero_mul, add_zero] at ha
      change leaklessMapReal M (kOf (slice u)) (rs a) = x a + y₀ (rs a)
      linarith
    have hderiv0 : ∀ u ∈ Metric.ball (0 : Fin d → ℝ) ε,
        HasFDerivAt (fun u => leaklessMapReal M (kOf (slice u)))
          (0 : (Fin d → ℝ) →L[ℝ] (parentSlots M → ℝ)) u := by
      intro u hu
      have hsu := hball_x0w x hx u hu
      have hsu' := hball _ hsu
      have hL : HasFDerivAt Φ₁.symm (fderiv ℝ Φ₁.symm (slice u)) (slice u) :=
        hsu'.2.1.differentiableAt.hasFDerivAt
      have hk_d : HasFDerivAt (fun u => kOf (slice u))
          (projK.comp ((fderiv ℝ Φ₁.symm (slice u)).comp ι₃)) u :=
        projK.hasFDerivAt.comp u (hL.comp u (hslice_d u))
      have hG_d : HasFDerivAt (fun u => leaklessMapReal M (kOf (slice u)))
          ((JG (kOf (slice u))).comp (projK.comp ((fderiv ℝ Φ₁.symm (slice u)).comp ι₃))) u :=
        HasFDerivAt.comp (g := leaklessMapReal M) (f := fun u => kOf (slice u)) u
          (hJGd (kOf (slice u))).hasFDerivAt hk_d
      have hPr_d : HasFDerivAt (fun u => Pr (leaklessMapReal M (kOf (slice u))))
          (Pr.comp ((JG (kOf (slice u))).comp
            (projK.comp ((fderiv ℝ Φ₁.symm (slice u)).comp ι₃)))) u :=
        Pr.hasFDerivAt.comp u hG_d
      have hPr_0 : HasFDerivAt (fun u => Pr (leaklessMapReal M (kOf (slice u))))
          (0 : (Fin d → ℝ) →L[ℝ] (Fin r → ℝ)) u := by
        refine (hasFDerivAt_const (x + Pr y₀) u).congr_of_eventuallyEq ?_
        filter_upwards [Metric.isOpen_ball.eventually_mem hu] with u' hu'
        exact hfib u' hu'
      have hD0 := hPr_d.unique hPr_0
      have hGd0 : (JG (kOf (slice u))).comp
          (projK.comp ((fderiv ℝ Φ₁.symm (slice u)).comp ι₃)) = 0 := by
        refine ContinuousLinearMap.ext fun v => ?_
        have hv : ∀ a, (leaklessJacobianReal M (kOf (slice u))).mulVec
            ((projK.comp ((fderiv ℝ Φ₁.symm (slice u)).comp ι₃)) v) (rs a) = 0 := by
          intro a
          have h := congrArg (fun T : (Fin d → ℝ) →L[ℝ] (Fin r → ℝ) => T v a) hD0
          simpa only [ContinuousLinearMap.comp_apply, Pr, ContinuousLinearMap.pi_apply,
            ContinuousLinearMap.proj_apply, JG, LinearMap.coe_toContinuousLinearMap',
            Matrix.toLin'_apply, zero_apply, Pi.zero_apply] using h
        have hmv := matrix_mulVec_eq_zero_of_rows (leaklessJacobianReal M (kOf (slice u)))
          (hrank_G_le _) rs cs hsu'.2.2.2.2 _ hv
        simpa only [ContinuousLinearMap.comp_apply, JG, LinearMap.coe_toContinuousLinearMap',
          Matrix.toLin'_apply, zero_apply] using hmv
      exact hG_d.congr_fderiv hGd0
    have hmv : ‖leaklessMapReal M (kOf (slice w)) - leaklessMapReal M (kOf (slice 0))‖ ≤
        0 * ‖w - 0‖ :=
      Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := fun u => leaklessMapReal M (kOf (slice u)))
        (f' := fun _ => (0 : (Fin d → ℝ) →L[ℝ] (parentSlots M → ℝ))) (C := 0)
        (s := Metric.ball 0 ε) (x := 0) (y := w)
        (fun u hu => (hderiv0 u hu).hasFDerivWithinAt) (fun _ _ => by simp)
        (convex_ball 0 ε) (Metric.mem_ball_self hε) hw
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hmv
    exact hmv
  -- Step 4: Explicit first target chart `Ψ₁`
  let ι₁ : (Fin r → ℝ) →L[ℝ] V :=
    (ContinuousLinearMap.id ℝ (Fin r → ℝ)).prod
      ((0 : (Fin r → ℝ) →L[ℝ] ℝ).prod (0 : (Fin r → ℝ) →L[ℝ] (Fin d → ℝ)))
  let g : (Fin r → ℝ) → (Fin d → ℝ) := fun x c => leaklessMapReal M (kOf (ι₁ x)) (β c)
  have hg_an_0 : AnalyticAt ℝ g (0 : Fin r → ℝ) := by
    have hkι : AnalyticAt ℝ (fun x => kOf (ι₁ x)) (0 : Fin r → ℝ) :=
      (by simpa using hkOf_an : AnalyticAt ℝ kOf (ι₁ (0 : Fin r → ℝ))).comp
        (ι₁.analyticAt (0 : Fin r → ℝ))
    exact AnalyticAt.pi fun c =>
      AnalyticAt.comp (f := fun x => kOf (ι₁ x))
        (analyticAt_aeval (setLeakZero M (slotPoly M (β c).1)) (kOf (ι₁ (0 : Fin r → ℝ)))) hkι
  have hg_0 : g 0 = fun c => y₀ (β c) := by
    funext c
    simp only [g, ι₁, map_zero, hkOf_0, y₀, p₀]
    rw [parentMapReal_eq_affine]
    simp
  obtain ⟨δ, hδ, hg_an_ball⟩ := Metric.eventually_nhds_iff_ball.1 hg_an_0.eventually_analyticAt
  let Ψ₁_toFun : (parentSlots M → ℝ) → V := fun y =>
    (fun a => y (rs a) - y₀ (rs a), y α₀, fun c => y (β c) - g (fun a => y (rs a) - y₀ (rs a)) c)
  let Ψ₁_invFun : V → (parentSlots M → ℝ) := fun z =>
    E_tgt.symm (fun a => y₀ (rs a) + z.1 a, z.2.1, fun c => z.2.2 c + g z.1 c)
  have hΨ₁_inv_rs : ∀ z a, Ψ₁_invFun z (rs a) = y₀ (rs a) + z.1 a := fun z a => by
    have := congrArg (fun v : V => v.1 a) (E_tgt.apply_symm_apply
      (fun a => y₀ (rs a) + z.1 a, z.2.1, fun c => z.2.2 c + g z.1 c))
    simpa only [hE_tgt_apply] using this
  have hΨ₁_inv_α₀ : ∀ z, Ψ₁_invFun z α₀ = z.2.1 := fun z => by
    have := congrArg (fun v : V => v.2.1) (E_tgt.apply_symm_apply
      (fun a => y₀ (rs a) + z.1 a, z.2.1, fun c => z.2.2 c + g z.1 c))
    simpa only [hE_tgt_apply] using this
  have hΨ₁_inv_β : ∀ z c, Ψ₁_invFun z (β c) = z.2.2 c + g z.1 c := fun z c => by
    have := congrArg (fun v : V => v.2.2 c) (E_tgt.apply_symm_apply
      (fun a => y₀ (rs a) + z.1 a, z.2.1, fun c => z.2.2 c + g z.1 c))
    simpa only [hE_tgt_apply] using this
  let Ψ₁ : OpenPartialHomeomorph (parentSlots M → ℝ) V :=
    { toFun := Ψ₁_toFun
      invFun := Ψ₁_invFun
      source := { y | (fun a => y (rs a) - y₀ (rs a)) ∈ Metric.ball 0 δ }
      target := { z : V | z.1 ∈ Metric.ball 0 δ }
      map_source' := fun y hy => hy
      map_target' := fun z hz => by
        show (fun a => Ψ₁_invFun z (rs a) - y₀ (rs a)) ∈ Metric.ball 0 δ
        have heq : (fun a => Ψ₁_invFun z (rs a) - y₀ (rs a)) = z.1 :=
          funext fun a => by rw [hΨ₁_inv_rs, add_sub_cancel_left]
        rwa [heq]
      left_inv' := fun y _ => by
        apply E_tgt.injective
        rw [hE_tgt_apply, hE_tgt_apply]
        refine Prod.ext (funext fun a => ?_) (Prod.ext ?_ (funext fun c => ?_))
        · simp [hΨ₁_inv_rs, Ψ₁_toFun]
        · simp [hΨ₁_inv_α₀, Ψ₁_toFun]
        · simp [hΨ₁_inv_β, Ψ₁_toFun]
      right_inv' := fun z _ => by
        refine Prod.ext (funext fun a => ?_) (Prod.ext ?_ (funext fun c => ?_))
        · simp [Ψ₁_toFun, hΨ₁_inv_rs]
        · simp [Ψ₁_toFun, hΨ₁_inv_α₀]
        · simp [Ψ₁_toFun, hΨ₁_inv_rs, hΨ₁_inv_β]
      open_source := Metric.isOpen_ball.preimage
        (continuous_pi fun a => (continuous_apply (rs a)).sub continuous_const)
      open_target := Metric.isOpen_ball.preimage continuous_fst
      continuousOn_toFun := by
        intro y hy
        have hxa : ContinuousAt (fun u : parentSlots M → ℝ => fun a => u (rs a) - y₀ (rs a)) y :=
          (continuous_pi fun a => (continuous_apply (rs a)).sub continuous_const).continuousAt
        have hg_c : ContinuousAt (fun u : parentSlots M → ℝ =>
            g (fun a => u (rs a) - y₀ (rs a))) y :=
          ContinuousAt.comp (g := g) (f := fun u : parentSlots M → ℝ => fun a => u (rs a) - y₀ (rs a))
            (hg_an_ball _ hy).continuousAt hxa
        exact (hxa.prodMk (((continuous_apply α₀).continuousAt).prodMk
          ((continuous_pi fun c => continuous_apply (β c)).continuousAt.sub hg_c))).continuousWithinAt
      continuousOn_invFun := by
        intro z hz
        have hg_c : ContinuousAt (fun v : V => g v.1) z :=
          ContinuousAt.comp (g := g) (f := fun v : V => v.1) (hg_an_ball _ hz).continuousAt
            continuous_fst.continuousAt
        have h1 : ContinuousAt (fun v : V => fun a => y₀ (rs a) + v.1 a) z :=
          (continuous_pi fun a => continuous_const.add
            ((continuous_apply a).comp (continuous_fst (X := Fin r → ℝ)))).continuousAt
        have h2 : ContinuousAt (fun v : V => v.2.1) z :=
          (continuous_fst.comp continuous_snd).continuousAt
        have h3 : ContinuousAt (fun v : V => fun c => v.2.2 c + g v.1 c) z :=
          (continuous_snd.comp continuous_snd).continuousAt.add hg_c
        exact (E_tgt.symm.continuous.continuousAt.comp (h1.prodMk (h2.prodMk h3))).continuousWithinAt }
  have hΨ₁_chart : IsAnalyticChartAt Ψ₁ y₀ := by
    have hy₀_mem : y₀ ∈ Ψ₁.source := by
      show (fun a => y₀ (rs a) - y₀ (rs a)) ∈ Metric.ball 0 δ
      rw [show (fun a => y₀ (rs a) - y₀ (rs a)) = (0 : Fin r → ℝ) from funext fun _ => sub_self _]
      exact Metric.mem_ball_self hδ
    have hΨ₁_y₀ : Ψ₁ y₀ = 0 := by
      refine Prod.ext (funext fun a => by simp [Ψ₁, Ψ₁_toFun])
        (Prod.ext ?_ (funext fun c => ?_))
      · show parentMapReal M p₀ α₀ = 0
        rw [parentMapReal_none_zero M h0 p₀]
        simp [p₀]
      · show y₀ (β c) - g (fun a => y₀ (rs a) - y₀ (rs a)) c = 0
        have hsub : (fun a => y₀ (rs a) - y₀ (rs a)) = 0 := funext fun _ => sub_self _
        rw [hsub, hg_0, sub_self]
    have hΨ₁_an : AnalyticAt ℝ Ψ₁ y₀ := by
      let P_rs : (parentSlots M → ℝ) →L[ℝ] (Fin r → ℝ) := Pr
      let P_β : (parentSlots M → ℝ) →L[ℝ] (Fin d → ℝ) :=
        ContinuousLinearMap.pi fun c => ContinuousLinearMap.proj (β c)
      have ha1 : AnalyticAt ℝ (fun y => P_rs y - P_rs y₀) y₀ :=
        (P_rs.analyticAt y₀).sub analyticAt_const
      have ha2 : AnalyticAt ℝ (fun y => Pα y) y₀ := Pα.analyticAt y₀
      have ha3 : AnalyticAt ℝ (fun y => P_β y - g (P_rs y - P_rs y₀)) y₀ :=
        (P_β.analyticAt y₀).sub
          (AnalyticAt.comp (g := g) (f := fun y => P_rs y - P_rs y₀)
            (by simpa [sub_self] using hg_an_0) ha1)
      exact ha1.prod (ha2.prod ha3)
    have hΨ₁_symm_an : AnalyticAt ℝ Ψ₁.symm (0 : V) := by
      let π₁ : V →L[ℝ] (Fin r → ℝ) := ContinuousLinearMap.fst ℝ (Fin r → ℝ) (ℝ × (Fin d → ℝ))
      let π₂ : V →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ (Fin d → ℝ)).comp
        (ContinuousLinearMap.snd ℝ (Fin r → ℝ) (ℝ × (Fin d → ℝ)))
      let π₃ : V →L[ℝ] (Fin d → ℝ) := (ContinuousLinearMap.snd ℝ ℝ (Fin d → ℝ)).comp
        (ContinuousLinearMap.snd ℝ (Fin r → ℝ) (ℝ × (Fin d → ℝ)))
      have ha1 : AnalyticAt ℝ (fun z : V => (fun a => y₀ (rs a)) + π₁ z) (0 : V) :=
        analyticAt_const.add (π₁.analyticAt (0 : V))
      have ha2 : AnalyticAt ℝ (fun z : V => π₂ z) (0 : V) := π₂.analyticAt (0 : V)
      have ha3 : AnalyticAt ℝ (fun z : V => π₃ z + g (π₁ z)) (0 : V) :=
        (π₃.analyticAt (0 : V)).add
          (AnalyticAt.comp (g := g) (f := fun z : V => π₁ z)
            (by simpa [π₁] using hg_an_0) (π₁.analyticAt (0 : V)))
      exact (E_tgt.symm.toContinuousLinearMap.analyticAt _).comp (ha1.prod (ha2.prod ha3))
    exact ⟨hy₀_mem, hΨ₁_y₀, hΨ₁_an, hΨ₁_symm_an⟩
  -- Step 5: Explicit analytic `K : V → (Fin d → ℝ)` and `Ψ₁ (F (Φ₁.symm z)) = (x, τ, τ • K z)`
  let rhs : V → (Fin r → ℝ) := fun z a =>
    -(MvPolynomial.aeval (kOf z) (HPoly (rs a))) / γ (kOf z)
  let Δ_cs : V → (Fin r → ℝ) := fun z =>
    ((M_mat z).det)⁻¹ • ((M_mat z).adjugate.mulVec (rhs z))
  let Δ : V → (M.edges → ℝ) := fun z e =>
    match eSrc (some e) with
    | Sum.inl b => Δ_cs z b
    | Sum.inr _ => 0
  let K : V → (Fin d → ℝ) := fun z c =>
    (∑ e : M.edges, Δ z e * MvPolynomial.aeval (Sum.elim (kOf z) (kSlice z)) (Q_diff (β c) e)) +
      MvPolynomial.aeval (kOf z) (HPoly (β c)) / γ (kOf z)
  have hK_an : AnalyticAt ℝ K 0 := by
    have hrhs_an : ∀ a, AnalyticAt ℝ (fun z => rhs z a) 0 := fun a =>
      (((analyticAt_aeval (HPoly (rs a)) _).comp hkOf_an).neg).fun_div hγ_an hγ_0
    have hΔ_cs_an : ∀ b, AnalyticAt ℝ (fun z => Δ_cs z b) 0 := fun b => by
      have heq : (fun z => Δ_cs z b) = fun z =>
          ((M_mat z).det)⁻¹ * ∑ a : Fin r, (M_mat z).adjugate b a * rhs z a := by
        funext z
        simp [Δ_cs, Matrix.mulVec, dotProduct]
      rw [heq]
      exact (hM_det_an.inv hM_mat_det_0).fun_mul
        (Finset.analyticAt_fun_sum Finset.univ fun a _ =>
          (analyticAt_matrix_adjugate (fun i j => hQ_an (rs i) (cs j)) b a).fun_mul (hrhs_an a))
    have hΔ_an : ∀ e, AnalyticAt ℝ (fun z => Δ z e) 0 := fun e => by
      dsimp only [Δ]
      cases eSrc (some e) with
      | inl b => exact hΔ_cs_an b
      | inr _ => exact analyticAt_const
    refine AnalyticAt.pi fun c => ?_
    exact (Finset.analyticAt_fun_sum Finset.univ fun e _ =>
      (hΔ_an e).fun_mul (hQ_an (β c) e)).add
      (((analyticAt_aeval (HPoly (β c)) _).comp hkOf_an).fun_div hγ_an hγ_0)
  -- Verify `Ψ₁ (parentMapReal M (Φ₁.symm z)) = (z.1, z.2.1, z.2.1 • K z)` on `ball 0 ε`
  have hnorm_form_1 : ∀ z ∈ Metric.ball (0 : V) ε,
      Ψ₁ (parentMapReal M (Φ₁.symm z)) = (z.1, z.2.1, z.2.1 • K z) := by
    intro z hz
    have hz' := hball z hz
    have hzs := hball_zeroTau z hz
    have hri := Φ₁.right_inv hz'.1
    have hri_s := Φ₁.right_inv (hball _ hzs).1
    have h1 : ∀ a, parentMapReal M (Φ₁.symm z) (rs a) - y₀ (rs a) = z.1 a := fun a =>
      congrFun (congrArg Prod.fst hri) a
    have h2 : parentMapReal M (Φ₁.symm z) α₀ = z.2.1 :=
      congrArg (fun v : V => v.2.1) hri
    have h1_s : ∀ a, leaklessMapReal M (kSlice z) (rs a) - y₀ (rs a) = z.1 a := fun a => by
      have ha := congrFun (congrArg Prod.fst hri_s) a
      change parentMapReal M (Φ₁.symm (zeroTau z)) (rs a) - y₀ (rs a) = z.1 a at ha
      rw [parentMapReal_eq_affine, hhOf_zero z hz, zero_mul, add_zero] at ha
      exact ha
    -- `kOf z` and `kSlice z` agree on `t c`
    have hkt : ∀ c, kOf z (t c) - kSlice z (t c) = 0 := fun c => by
      have h3 := congrFun (congrArg (fun v : V => v.2.2) hri) c
      have h3_s := congrFun (congrArg (fun v : V => v.2.2) hri_s) c
      change kOf z (t c) - k₀ (t c) = z.2.2 c at h3
      change kSlice z (t c) - k₀ (t c) = z.2.2 c at h3_s
      linarith
    -- Linear system `M_mat z *ᵥ (kOf z ∘ cs - kSlice z ∘ cs) = z.2.1 • rhs z`
    have hsys : (M_mat z).mulVec (fun b => kOf z (cs b) - kSlice z (cs b)) = z.2.1 • rhs z := by
      funext a
      have hsum : ∑ b : Fin r, M_mat z a b * (kOf z (cs b) - kSlice z (cs b)) =
          ∑ e : M.edges, (kOf z e - kSlice z e) *
            MvPolynomial.aeval (Sum.elim (kOf z) (kSlice z)) (Q_diff (rs a) e) :=
        Fintype.sum_of_injective cs hcs_inj _ _ (fun e he => by
          rcases hcover e with ⟨b, rfl⟩ | ⟨c, rfl⟩
          · exact absurd ⟨b, rfl⟩ he
          · rw [hkt c, zero_mul]) (fun b => mul_comm _ _)
      have hdiff : leaklessMapReal M (kOf z) (rs a) - leaklessMapReal M (kSlice z) (rs a) =
          z.2.1 * rhs z a := by
        have hF := h1 a
        rw [parentMapReal_eq_affine, hhOf_eq z hz] at hF
        change leaklessMapReal M (kOf z) (rs a) +
            z.2.1 / γ (kOf z) * MvPolynomial.aeval (kOf z) (HPoly (rs a)) - y₀ (rs a) = z.1 a at hF
        have hFs := h1_s a
        have : leaklessMapReal M (kOf z) (rs a) - leaklessMapReal M (kSlice z) (rs a) =
            -(z.2.1 / γ (kOf z) * MvPolynomial.aeval (kOf z) (HPoly (rs a))) := by linarith
        rw [this]
        dsimp only [rhs]
        ring
      change ∑ b : Fin r, M_mat z a b * (kOf z (cs b) - kSlice z (cs b)) = z.2.1 * rhs z a
      rw [hsum, ← hQ_diff_eq (rs a) (kOf z) (kSlice z)]
      exact hdiff
    have hΔ_eq : ∀ e : M.edges, kOf z e - kSlice z e = z.2.1 * Δ z e := by
      have hcs_sol : (fun b => kOf z (cs b) - kSlice z (cs b)) = z.2.1 • Δ_cs z := by
        have hmul := congrArg ((M_mat z).adjugate.mulVec) hsys
        rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
          Matrix.mulVec_smul] at hmul
        have hmul2 := congrArg (((M_mat z).det)⁻¹ • ·) hmul
        rw [smul_smul, inv_mul_cancel₀ hz'.2.2.2.1, one_smul, smul_comm] at hmul2
        exact hmul2
      intro e
      rcases hcover e with ⟨b, rfl⟩ | ⟨c, rfl⟩
      · have := congrFun hcs_sol b
        simpa only [Δ, heSrc_cs b, Pi.smul_apply, smul_eq_mul] using this
      · rw [hkt c]
        simp only [Δ, heSrc_t c, mul_zero]
    -- Constant-rank invariance on `τ = 0`
    have hx_ball : z.1 ∈ Metric.ball (0 : Fin r → ℝ) ε := by
      rw [Metric.mem_ball, dist_zero_right] at hz ⊢
      exact lt_of_le_of_lt (le_max_left _ _) hz
    have hw_ball : z.2.2 ∈ Metric.ball (0 : Fin d → ℝ) ε := by
      rw [Metric.mem_ball, dist_zero_right] at hz ⊢
      exact lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hz
    have hG_inv : leaklessMapReal M (kSlice z) = leaklessMapReal M (kOf (ι₁ z.1)) :=
      hG_const_w z.1 hx_ball z.2.2 hw_ball
    refine Prod.ext (funext h1) (Prod.ext h2 (funext fun c => ?_))
    show parentMapReal M (Φ₁.symm z) (β c) -
        g (fun a => parentMapReal M (Φ₁.symm z) (rs a) - y₀ (rs a)) c = z.2.1 * K z c
    rw [show (fun a => parentMapReal M (Φ₁.symm z) (rs a) - y₀ (rs a)) = z.1 from funext h1]
    rw [parentMapReal_eq_affine, hhOf_eq z hz]
    change leaklessMapReal M (kOf z) (β c) +
        z.2.1 / γ (kOf z) * MvPolynomial.aeval (kOf z) (HPoly (β c)) -
        leaklessMapReal M (kOf (ι₁ z.1)) (β c) = z.2.1 * K z c
    rw [← congrFun hG_inv (β c)]
    have hsub : leaklessMapReal M (kOf z) (β c) - leaklessMapReal M (kSlice z) (β c) =
        z.2.1 * ∑ e : M.edges, Δ z e *
          MvPolynomial.aeval (Sum.elim (kOf z) (kSlice z)) (Q_diff (β c) e) := by
      unfold leaklessMapReal
      rw [hQ_diff_eq (β c) (kOf z) (kSlice z), Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [hΔ_eq e]
      ring
    dsimp only [K]
    linarith [show z.2.1 / γ (kOf z) * MvPolynomial.aeval (kOf z) (HPoly (β c)) =
        z.2.1 * (MvPolynomial.aeval (kOf z) (HPoly (β c)) / γ (kOf z)) by ring]
  -- Step 6: Prove `LinearMap.det (D_w K 0) ≠ 0` by taking `τ → 0` in the determinant identity
  let ι_w : (Fin d → ℝ) →L[ℝ] V :=
    (0 : (Fin d → ℝ) →L[ℝ] (Fin r → ℝ)).prod
      ((0 : (Fin d → ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (Fin d → ℝ)))
  let D_w_K : V → ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) := fun z => (fderiv ℝ K z).comp ι_w
  let lineTau : ℝ →L[ℝ] V :=
    (0 : ℝ →L[ℝ] (Fin r → ℝ)).prod
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] (Fin d → ℝ)))
  have hlineTau_apply : ∀ τ : ℝ, lineTau τ = ((0 : Fin r → ℝ), τ, (0 : Fin d → ℝ)) := fun _ => rfl
  have hlineTau_cont : Continuous lineTau := lineTau.continuous
  have hlineTau_0 : lineTau 0 = (0 : V) := map_zero lineTau
  have hdet_DwK_ne_zero : LinearMap.det (D_w_K 0).toLinearMap ≠ 0 := by
    -- LHS: `τ ↦ det (D_w K (0, τ, 0))` is continuous at `0`
    have hLHS_cont : ContinuousAt (fun τ => LinearMap.det (D_w_K (lineTau τ)).toLinearMap) 0 := by
      have hKfd : ContinuousAt (fun z => fderiv ℝ K z) 0 := hK_an.fderiv.continuousAt
      have hDw_c : ContinuousAt D_w_K 0 :=
        ((ContinuousLinearMap.compL ℝ (Fin d → ℝ) V (Fin d → ℝ)).flip ι_w).continuous.continuousAt.comp
          hKfd
      have hdet_c := (continuous_linearMap_det_of_equiv (ContinuousLinearEquiv.refl ℝ (Fin d → ℝ))).continuousAt (x := D_w_K 0)
      exact ContinuousAt.comp
        (g := fun z : V => LinearMap.det (D_w_K z).toLinearMap) (f := lineTau)
        (by rw [hlineTau_0]; exact hdet_c.comp hDw_c)
        (hlineTau_cont.continuousAt (x := (0 : ℝ)))
    -- RHS: `τ ↦ (aeval (Φ₁.symm (0, τ, 0)) Q / γ(kOf (0, τ, 0))^d) * det (E_src ∘ DΦ₁⁻¹ (0, τ, 0))`
    let C_op : V → (V →L[ℝ] V) := fun z =>
      E_src.toContinuousLinearMap.comp (fderiv ℝ Φ₁.symm z)
    let rhsDet : ℝ → ℝ := fun τ =>
      (MvPolynomial.aeval (Φ₁.symm (lineTau τ)) Q / (γ (kOf (lineTau τ))) ^ d) *
        LinearMap.det (C_op (lineTau τ)).toLinearMap
    have hC_cont : ContinuousAt (fun z => LinearMap.det (C_op z).toLinearMap) 0 := by
      have hfd_c : ContinuousAt (fun z => fderiv ℝ Φ₁.symm z) 0 := hΦ₁_symm_an.fderiv.continuousAt
      have hCop_c : ContinuousAt C_op 0 :=
        ((ContinuousLinearMap.compL ℝ V (Option M.edges → ℝ) V) E_src.toContinuousLinearMap).continuous.continuousAt.comp
          hfd_c
      exact (continuous_linearMap_det_of_equiv (coordEquiv r d)).continuousAt.comp hCop_c
    have hRHS_cont : ContinuousAt rhsDet 0 := by
      have h1 : ContinuousAt (fun τ => MvPolynomial.aeval (Φ₁.symm (lineTau τ)) Q) 0 :=
        ContinuousAt.comp
          (g := fun z : V => MvPolynomial.aeval (Φ₁.symm z) Q) (f := lineTau)
          (by rw [hlineTau_0]; exact (continuous_aeval Q).continuousAt.comp hΦ₁_symm_an.continuousAt)
          (hlineTau_cont.continuousAt (x := (0 : ℝ)))
      have h2 : ContinuousAt (fun τ => (γ (kOf (lineTau τ))) ^ d) 0 :=
        ContinuousAt.comp
          (g := fun z : V => (γ (kOf z)) ^ d) (f := lineTau)
          (by rw [hlineTau_0]; exact hγ_an.continuousAt.pow d)
          (hlineTau_cont.continuousAt (x := (0 : ℝ)))
      have h2ne : (γ (kOf (lineTau 0))) ^ d ≠ 0 := by
        rw [hlineTau_0]; exact pow_ne_zero d hγ_0
      have h3 : ContinuousAt (fun τ => LinearMap.det (C_op (lineTau τ)).toLinearMap) 0 :=
        ContinuousAt.comp
          (g := fun z : V => LinearMap.det (C_op z).toLinearMap) (f := lineTau)
          (by rw [hlineTau_0]; exact hC_cont)
          (hlineTau_cont.continuousAt (x := (0 : ℝ)))
      exact (h1.div h2 h2ne).mul h3
    -- Value of `rhsDet 0` is nonzero
    have hC_0 : C_op 0 = (L₁e.symm.trans E_src).toContinuousLinearMap := by
      have hsymm_d : HasFDerivAt Φ₁.symm (L₁e.symm : V →L[ℝ] (Option M.edges → ℝ)) 0 := by
        have h := hΦ₁d'.to_localInverse
        change HasStrictFDerivAt Φ₁.symm (L₁e.symm : V →L[ℝ] (Option M.edges → ℝ)) (Φ₁ p₀) at h
        rw [hΦ₁_p₀] at h
        exact h.hasFDerivAt
      show E_src.toContinuousLinearMap.comp (fderiv ℝ Φ₁.symm 0) = _
      rw [hsymm_d.fderiv]
      rfl
    have hRHS_0_ne : rhsDet 0 ≠ 0 := by
      dsimp only [rhsDet]
      rw [map_zero, hΦ₁_symm_0, hkOf_0, aeval_option_elim_zero, hC_0]
      have hdetC0 : LinearMap.det (L₁e.symm.trans E_src).toContinuousLinearMap.toLinearMap ≠ 0 := by
        intro h0'
        exact (LinearMap.det_eq_zero_iff_ker_ne_bot.1 h0')
          (LinearEquiv.ker (L₁e.symm.trans E_src).toLinearEquiv)
      exact mul_ne_zero (div_ne_zero hQ₀ (pow_ne_zero d hγ₀)) hdetC0
    -- Equality of LHS and RHS for all small nonzero `τ`
    have heq_small : ∀ᶠ τ in 𝓝 (0 : ℝ),
        τ ≠ 0 → LinearMap.det (D_w_K (lineTau τ)).toLinearMap = rhsDet τ := by
      have hmem_ball : ∀ᶠ τ in 𝓝 (0 : ℝ), lineTau τ ∈ Metric.ball (0 : V) ε :=
        (hlineTau_cont.continuousAt (x := 0)).eventually
          (by rw [map_zero]; exact Metric.ball_mem_nhds 0 hε)
      have hK_an_ev : ∀ᶠ τ in 𝓝 (0 : ℝ), AnalyticAt ℝ K (lineTau τ) :=
        (hlineTau_cont.continuousAt (x := 0)).eventually
          (by rw [map_zero]; exact hK_an.eventually_analyticAt)
      have hF_in_Ψ₁ : ∀ᶠ τ in 𝓝 (0 : ℝ),
          parentMapReal M (Φ₁.symm (lineTau τ)) ∈ Ψ₁.source := by
        have hc : ContinuousAt (fun τ => parentMapReal M (Φ₁.symm (lineTau τ))) 0 :=
          ContinuousAt.comp
            (g := fun z : V => parentMapReal M (Φ₁.symm z)) (f := lineTau)
            (by
              rw [hlineTau_0]
              exact (continuous_polyMap (fun α : parentSlots M => slotPoly M α.1)).continuousAt.comp
                hΦ₁_symm_an.continuousAt)
            (hlineTau_cont.continuousAt (x := (0 : ℝ)))
        have h0in : parentMapReal M (Φ₁.symm (lineTau 0)) ∈ Ψ₁.source := by
          rw [hlineTau_0, hΦ₁_symm_0]
          exact hΨ₁_chart.1
        exact hc.eventually (Ψ₁.open_source.mem_nhds h0in)
      filter_upwards [hmem_ball, hK_an_ev, hF_in_Ψ₁] with τ hτ_ball hK_an_τ hF_src hτ_ne
      let z := lineTau τ
      let q := Φ₁.symm z
      -- Derivative of `z' ↦ (z'.1, z'.2.1, z'.2.1 • K z')` at `z`
      let π₁ : V →L[ℝ] (Fin r → ℝ) := ContinuousLinearMap.fst ℝ (Fin r → ℝ) (ℝ × (Fin d → ℝ))
      let π₂ : V →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ (Fin d → ℝ)).comp
        (ContinuousLinearMap.snd ℝ (Fin r → ℝ) (ℝ × (Fin d → ℝ)))
      let L_nf : V →L[ℝ] V :=
        π₁.prod (π₂.prod ((τ • fderiv ℝ K z) + π₂.smulRight (K z)))
      have hnf_d : HasFDerivAt (fun v : V => (v.1, v.2.1, v.2.1 • K v)) L_nf z := by
        have h1 : HasFDerivAt (fun v : V => v.1) π₁ z := π₁.hasFDerivAt
        have h2 : HasFDerivAt (fun v : V => v.2.1) π₂ z := π₂.hasFDerivAt
        have h3 : HasFDerivAt (fun v : V => v.2.1 • K v)
            ((τ • fderiv ℝ K z) + π₂.smulRight (K z)) z :=
          (h2.smul hK_an_τ.differentiableAt.hasFDerivAt).congr_fderiv (by
            have hz21 : z.2.1 = τ := rfl
            rw [hz21, add_comm])
        exact h1.prodMk (h2.prodMk h3)
      -- Derivative of `Ψ₁` at `y = parentMapReal M q`
      let y := parentMapReal M q
      have hΨ₁_y_d : HasFDerivAt Ψ₁
          (Pr.prod (Pα.prod ((ContinuousLinearMap.pi fun c => ContinuousLinearMap.proj (β c)) -
            (fderiv ℝ g (fun a => y (rs a) - y₀ (rs a))).comp Pr))) y := by
        have hg_d : HasFDerivAt g (fderiv ℝ g (fun a => y (rs a) - y₀ (rs a)))
            (fun a => y (rs a) - y₀ (rs a)) :=
          (hg_an_ball _ hF_src).differentiableAt.hasFDerivAt
        have h1 : HasFDerivAt (fun u : parentSlots M → ℝ => fun a => u (rs a) - y₀ (rs a)) Pr y :=
          Pr.hasFDerivAt.sub_const (Pr y₀)
        have h2 : HasFDerivAt (fun u : parentSlots M → ℝ => u α₀) Pα y := Pα.hasFDerivAt
        have h3 : HasFDerivAt (fun u : parentSlots M → ℝ =>
            fun c => u (β c) - g (fun a => u (rs a) - y₀ (rs a)) c)
            ((ContinuousLinearMap.pi fun c => ContinuousLinearMap.proj (β c)) -
              (fderiv ℝ g (fun a => y (rs a) - y₀ (rs a))).comp Pr) y :=
          (ContinuousLinearMap.pi fun c => ContinuousLinearMap.proj (β c)).hasFDerivAt.sub
            (hg_d.comp y h1)
        exact h1.prodMk (h2.prodMk h3)
      let DΨ₁ : (parentSlots M → ℝ) →L[ℝ] V :=
        Pr.prod (Pα.prod ((ContinuousLinearMap.pi fun c => ContinuousLinearMap.proj (β c)) -
          (fderiv ℝ g (fun a => y (rs a) - y₀ (rs a))).comp Pr))
      -- Chain rule for `Ψ₁ ∘ parentMapReal M ∘ Φ₁.symm` at `z`
      have hcomp_d : HasFDerivAt (fun v : V => Ψ₁ (parentMapReal M (Φ₁.symm v)))
          (DΨ₁.comp ((JF q).comp (fderiv ℝ Φ₁.symm z))) z :=
        HasFDerivAt.comp (g := Ψ₁) (f := fun v => parentMapReal M (Φ₁.symm v)) z hΨ₁_y_d
          (HasFDerivAt.comp (g := parentMapReal M) (f := Φ₁.symm) z (hJFd q).hasFDerivAt
            (hball z hτ_ball).2.1.differentiableAt.hasFDerivAt)
      have hcomp_eq : (fun v : V => Ψ₁ (parentMapReal M (Φ₁.symm v))) =ᶠ[𝓝 z]
          fun v : V => (v.1, v.2.1, v.2.1 • K v) := by
        filter_upwards [Metric.isOpen_ball.eventually_mem hτ_ball] with v hv
        exact hnorm_form_1 v hv
      have hL_eq : L_nf = DΨ₁.comp ((JF q).comp (fderiv ℝ Φ₁.symm z)) :=
        (hnf_d.congr_of_eventuallyEq hcomp_eq).unique hcomp_d
      -- Compute `det L_nf = τ ^ d * det (D_w_K z)`
      have hdet_nf : LinearMap.det L_nf.toLinearMap =
          τ ^ d * LinearMap.det (D_w_K z).toLinearMap := by
        have h1 := det_blockLowerTriangular L_nf.toLinearMap (τ • (D_w_K z).toLinearMap)
          (fun _ => rfl) (fun _ => rfl) (fun w => by
            show ((τ • fderiv ℝ K z) + π₂.smulRight (K z)) ((0 : Fin r → ℝ), (0 : ℝ), w) =
              τ • (fderiv ℝ K z) (ι_w w)
            simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
            have hπ₂0 : π₂ ((0 : Fin r → ℝ), (0 : ℝ), w) = 0 := rfl
            rw [hπ₂0, zero_smul, add_zero]
            rfl)
        rw [h1, LinearMap.det_smul, Module.finrank_fin_fun]
      -- Compute `det (DΨ₁ ∘ E_tgt.symm) = 1`
      have hdet_Ψ₁ : LinearMap.det (DΨ₁.comp E_tgt.symm.toContinuousLinearMap).toLinearMap = 1 := by
        have h1 := det_blockLowerTriangular
          (DΨ₁.comp E_tgt.symm.toContinuousLinearMap).toLinearMap LinearMap.id
          (fun v => by
            have hv := congrArg Prod.fst (E_tgt.apply_symm_apply v)
            rw [hE_tgt_apply] at hv
            exact hv)
          (fun v => by
            have hv := congrArg (fun u : V => u.2.1) (E_tgt.apply_symm_apply v)
            rw [hE_tgt_apply] at hv
            exact hv)
          (fun w => by
            have hv := E_tgt.apply_symm_apply ((0 : Fin r → ℝ), (0 : ℝ), w)
            rw [hE_tgt_apply] at hv
            have h1' : (fun a => E_tgt.symm (0, 0, w) (rs a)) = 0 := congrArg Prod.fst hv
            have h3' : (fun c => E_tgt.symm (0, 0, w) (β c)) = w :=
              congrArg (fun u : V => u.2.2) hv
            change (fun c => E_tgt.symm (0, 0, w) (β c)) -
                (fderiv ℝ g (fun a => y (rs a) - y₀ (rs a)))
                  (fun a => E_tgt.symm (0, 0, w) (rs a)) = w
            rw [h1', h3', map_zero, sub_zero])
        rw [h1, LinearMap.det_id]
      -- Compute `det (E_tgt ∘ JF q ∘ E_src.symm) = det ((parentJacobianReal M q).submatrix (eSrc.trans eTgt.symm) id)`
      have hdet_JF : LinearMap.det
          ((E_tgt.toContinuousLinearMap.comp (JF q)).comp E_src.symm.toContinuousLinearMap).toLinearMap =
          τ ^ d * (MvPolynomial.aeval q Q / (γ (kOf z)) ^ d) := by
        have hconj := LinearMap.det_conj
          ((E_tgt.toContinuousLinearMap.comp (JF q)).comp E_src.symm.toContinuousLinearMap).toLinearMap
          (coordEquiv r d).symm.toLinearEquiv
        have hmat : (coordEquiv r d).symm.toLinearMap.comp
            (((E_tgt.toContinuousLinearMap.comp (JF q)).comp
              E_src.symm.toContinuousLinearMap).toLinearMap.comp (coordEquiv r d).toLinearMap) =
            Matrix.toLin' ((parentJacobianReal M q).submatrix eTgt.symm eSrc.symm) := by
          apply LinearMap.ext
          intro v
          funext i
          have h1 : ∀ y : parentSlots M → ℝ,
              (coordEquiv r d).symm (E_tgt y) i = y (eTgt.symm i) := fun y => by
            change ((coordEquiv r d).symm ((coordEquiv r d)
              (LinearEquiv.piCongrLeft' ℝ (fun _ => ℝ) eTgt y))) i = _
            rw [(coordEquiv r d).symm_apply_apply]
            rfl
          have h2 : ∀ j : Option M.edges,
              E_src.symm (coordEquiv r d v) j = v (eSrc j) := fun j => by
            change (LinearEquiv.piCongrLeft' ℝ (fun _ => ℝ) eSrc).symm
              ((coordEquiv r d).symm ((coordEquiv r d) v)) j = _
            rw [(coordEquiv r d).symm_apply_apply]
            have hinv := congrFun
              ((LinearEquiv.piCongrLeft' ℝ (fun _ => ℝ) eSrc).apply_symm_apply v) (eSrc j)
            change (LinearEquiv.piCongrLeft' ℝ (fun _ => ℝ) eSrc).symm v (eSrc.symm (eSrc j)) =
              v (eSrc j) at hinv
            rwa [Equiv.symm_apply_apply] at hinv
          change (coordEquiv r d).symm (E_tgt (JF q (E_src.symm (coordEquiv r d v)))) i =
            ((parentJacobianReal M q).submatrix eTgt.symm eSrc.symm).mulVec v i
          rw [h1]
          change ∑ j : Option M.edges, parentJacobianReal M q (eTgt.symm i) j *
              E_src.symm (coordEquiv r d v) j =
            ∑ j, parentJacobianReal M q (eTgt.symm i) (eSrc.symm j) * v j
          simp_rw [h2]
          exact (eSrc.symm.sum_comp fun j =>
            parentJacobianReal M q (eTgt.symm i) j * v (eSrc j)).symm.trans
              (Finset.sum_congr rfl fun j _ => by simp)
        have hdet1 : LinearMap.det
            ((E_tgt.toContinuousLinearMap.comp (JF q)).comp E_src.symm.toContinuousLinearMap).toLinearMap =
            ((parentJacobianReal M q).submatrix eTgt.symm eSrc.symm).det := by
          rw [← hconj]
          change LinearMap.det ((coordEquiv r d).symm.toLinearMap.comp
            (((E_tgt.toContinuousLinearMap.comp (JF q)).comp
              E_src.symm.toContinuousLinearMap).toLinearMap.comp (coordEquiv r d).toLinearMap)) = _
          rw [hmat, LinearMap.det_toLin']
        have hsub : (parentJacobianReal M q).submatrix (eSrc.trans eTgt.symm) id =
            ((parentJacobianReal M q).submatrix eTgt.symm eSrc.symm).submatrix eSrc eSrc := by
          ext i j
          simp
        have hdet2 : ((parentJacobianReal M q).submatrix eTgt.symm eSrc.symm).det =
            ((parentJacobianReal M q).submatrix (eSrc.trans eTgt.symm) id).det := by
          rw [hsub, Matrix.det_submatrix_equiv_self]
        rw [hdet1, hdet2]
        have hdet_poly : ((parentJacobianReal M q).submatrix (eSrc.trans eTgt.symm) id).det =
            (q none) ^ d * MvPolynomial.aeval q Q := by
          have hmap : ((parentJacobian M).map (MvPolynomial.aeval q).toRingHom).submatrix
              (eSrc.trans eTgt.symm) id =
              (parentJacobianReal M q).submatrix (eSrc.trans eTgt.symm) id := rfl
          rw [← hmap, matrix_det_submatrix_map, hQ]
          simp [map_mul, map_pow, aeval_X, d]
        rw [hdet_poly]
        have hqn : q none = τ / γ (kOf z) := hhOf_eq z hτ_ball
        rw [hqn, div_pow]
        ring
      -- Combine via `LinearMap.det_comp`
      have hfactor : (DΨ₁.comp ((JF q).comp (fderiv ℝ Φ₁.symm z))).toLinearMap =
          (DΨ₁.comp E_tgt.symm.toContinuousLinearMap).toLinearMap.comp
            ((((E_tgt.toContinuousLinearMap.comp (JF q)).comp
              E_src.symm.toContinuousLinearMap).toLinearMap).comp (C_op z).toLinearMap) := by
        apply LinearMap.ext
        intro v
        simp [C_op]
      have hdet_eq : τ ^ d * LinearMap.det (D_w_K z).toLinearMap =
          τ ^ d * rhsDet τ := by
        rw [← hdet_nf, hL_eq, hfactor, LinearMap.det_comp, LinearMap.det_comp,
          hdet_Ψ₁, one_mul, hdet_JF]
        dsimp only [rhsDet, z, q]
        ring
      exact mul_left_cancel₀ (pow_ne_zero d hτ_ne) hdet_eq
    -- Take the limit along `τ_k = 1 / (k + 1) → 0`
    have hu : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have ht1 : Filter.Tendsto (fun k : ℕ =>
        LinearMap.det (D_w_K (lineTau ((1 : ℝ) / ((k : ℝ) + 1)))).toLinearMap)
        Filter.atTop (𝓝 (LinearMap.det (D_w_K 0).toLinearMap)) :=
      hLHS_cont.tendsto.comp hu
    have ht2 : Filter.Tendsto (fun k : ℕ => rhsDet ((1 : ℝ) / ((k : ℝ) + 1)))
        Filter.atTop (𝓝 (rhsDet 0)) :=
      hRHS_cont.tendsto.comp hu
    have ht1' : Filter.Tendsto (fun k : ℕ =>
        LinearMap.det (D_w_K (lineTau ((1 : ℝ) / ((k : ℝ) + 1)))).toLinearMap)
        Filter.atTop (𝓝 (rhsDet 0)) := by
      refine ht2.congr' ?_
      filter_upwards [hu.eventually heq_small] with k hk
      exact (hk (by positivity)).symm
    rw [tendsto_nhds_unique ht1 ht1']
    exact hRHS_0_ne
  -- Step 7: Second source chart `Φ₂ (x, τ, w) = (x, τ, K (x, τ, w) - K 0)` via IFT
  let π₁ : V →L[ℝ] (Fin r → ℝ) := ContinuousLinearMap.fst ℝ (Fin r → ℝ) (ℝ × (Fin d → ℝ))
  let π₂ : V →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ (Fin d → ℝ)).comp
    (ContinuousLinearMap.snd ℝ (Fin r → ℝ) (ℝ × (Fin d → ℝ)))
  let π₃ : V →L[ℝ] (Fin d → ℝ) := (ContinuousLinearMap.snd ℝ ℝ (Fin d → ℝ)).comp
    (ContinuousLinearMap.snd ℝ (Fin r → ℝ) (ℝ × (Fin d → ℝ)))
  let Φ₂_fn : V → V := fun z => (z.1, z.2.1, K z - K 0)
  let L₂ : V →L[ℝ] V := π₁.prod (π₂.prod (fderiv ℝ K 0))
  have hΦ₂d : HasStrictFDerivAt Φ₂_fn L₂ (0 : V) := by
    have h1 : HasStrictFDerivAt (fun z : V => z.1) π₁ (0 : V) := π₁.hasStrictFDerivAt
    have h2 : HasStrictFDerivAt (fun z : V => z.2.1) π₂ (0 : V) := π₂.hasStrictFDerivAt
    have h3 : HasStrictFDerivAt (fun z : V => K z - K 0) (fderiv ℝ K 0) (0 : V) :=
      (hK_an.hasStrictFDerivAt).sub_const (K 0)
    exact h1.prodMk (h2.prodMk h3)
  have hL₂_det : LinearMap.det L₂.toLinearMap ≠ 0 := by
    have h1 := det_blockLowerTriangular L₂.toLinearMap (D_w_K 0).toLinearMap
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    rw [h1]
    exact hdet_DwK_ne_zero
  have hL₂_ker : LinearMap.ker L₂.toLinearMap = ⊥ := by
    by_contra hne
    exact hL₂_det (LinearMap.det_eq_zero_iff_ker_ne_bot.2 hne)
  have hL₂_range : LinearMap.range L₂.toLinearMap = ⊤ :=
    (LinearMap.ker_eq_bot_iff_range_eq_top_of_finrank_eq_finrank rfl).1 hL₂_ker
  let L₂e : V ≃L[ℝ] V := ContinuousLinearEquiv.ofBijective L₂ hL₂_ker hL₂_range
  have hΦ₂d' : HasStrictFDerivAt Φ₂_fn (L₂e : V →L[ℝ] V) (0 : V) := hΦ₂d
  let Φ₂ : OpenPartialHomeomorph V V := hΦ₂d'.toOpenPartialHomeomorph Φ₂_fn
  have h0_src₂ : (0 : V) ∈ Φ₂.source := hΦ₂d'.mem_toOpenPartialHomeomorph_source
  have hΦ₂_0 : Φ₂ 0 = 0 := by
    show ((0 : Fin r → ℝ), (0 : ℝ), K 0 - K 0) = 0
    simp
  have hΦ₂_an : AnalyticAt ℝ Φ₂ (0 : V) :=
    (π₁.analyticAt (0 : V)).prod ((π₂.analyticAt (0 : V)).prod (hK_an.sub analyticAt_const))
  have hΦ₂_symm_an : AnalyticAt ℝ Φ₂.symm (0 : V) := by
    have h := Φ₂.analyticAt_symm' h0_src₂ hΦ₂_an hΦ₂d'.hasFDerivAt.fderiv
    rwa [hΦ₂_0] at h
  have hΦ₂_chart : IsAnalyticChartAt Φ₂ 0 := ⟨h0_src₂, hΦ₂_0, hΦ₂_an, hΦ₂_symm_an⟩
  -- Step 8: Global second target chart `Ψ₂ (x, τ, u) = (x, τ, u - τ • K 0)`
  let Ψ₂ : OpenPartialHomeomorph V V :=
    { toFun := fun z => (z.1, z.2.1, z.2.2 - z.2.1 • K 0)
      invFun := fun z => (z.1, z.2.1, z.2.2 + z.2.1 • K 0)
      source := Set.univ
      target := Set.univ
      map_source' := fun _ _ => Set.mem_univ _
      map_target' := fun _ _ => Set.mem_univ _
      left_inv' := fun ⟨x, τ, u⟩ _ => by simp
      right_inv' := fun ⟨x, τ, u⟩ _ => by simp
      open_source := isOpen_univ
      open_target := isOpen_univ
      continuousOn_toFun :=
        (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
          ((continuous_snd.comp continuous_snd).sub
            ((continuous_fst.comp continuous_snd).smul continuous_const)))).continuousOn
      continuousOn_invFun :=
        (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
          ((continuous_snd.comp continuous_snd).add
            ((continuous_fst.comp continuous_snd).smul continuous_const)))).continuousOn }
  have hΨ₂_chart : IsAnalyticChartAt Ψ₂ (0 : V) := by
    refine ⟨Set.mem_univ _, ?_, ?_, ?_⟩
    · show ((0 : Fin r → ℝ), (0 : ℝ), (0 : Fin d → ℝ) - (0 : ℝ) • K 0) = 0
      simp
    · exact (π₁.analyticAt (0 : V)).prod ((π₂.analyticAt (0 : V)).prod
        ((π₃.analyticAt (0 : V)).sub ((π₂.analyticAt (0 : V)).fun_smul analyticAt_const)))
    · exact (π₁.analyticAt (0 : V)).prod ((π₂.analyticAt (0 : V)).prod
        ((π₃.analyticAt (0 : V)).add ((π₂.analyticAt (0 : V)).fun_smul analyticAt_const)))
  -- Step 9: Compose `Φ = Φ₁.trans Φ₂` and `Ψ = Ψ₁.trans Ψ₂`
  let Φ := Φ₁.trans Φ₂
  let Ψ := Ψ₁.trans Ψ₂
  refine ⟨Φ, Ψ, hΦ₁_chart.trans hΦ₂_chart, hΨ₁_chart.trans hΨ₂_chart, ?_, ?_⟩
  · have h0_tgt₂ : (0 : V) ∈ Φ₂.target := hΦ₂_0 ▸ Φ₂.map_source h0_src₂
    have hΦ₂_symm_0 : Φ₂.symm 0 = 0 := by
      conv_lhs => rw [← hΦ₂_0]
      exact Φ₂.left_inv h0_src₂
    have hball_ev : ∀ᶠ z in 𝓝 (0 : V), Φ₂.symm z ∈ Metric.ball (0 : V) ε :=
      (Φ₂.continuousAt_symm h0_tgt₂).eventually
        (by rw [hΦ₂_symm_0]; exact Metric.ball_mem_nhds 0 hε)
    filter_upwards [Φ₂.open_target.eventually_mem h0_tgt₂, hball_ev] with z hz_tgt hz_ball
    let z' := Φ₂.symm z
    have hz' : (z'.1, z'.2.1, K z' - K 0) = (z.1, z.2.1, z.2.2) := Φ₂.right_inv hz_tgt
    rcases Prod.mk.inj hz' with ⟨hx', h23⟩
    rcases Prod.mk.inj h23 with ⟨hτ', hK'⟩
    have hK'' : K z' = z.2.2 + K 0 := eq_add_of_sub_eq hK'
    change Ψ₂ (Ψ₁ (parentMapReal M (Φ₁.symm z'))) = squareNormalForm r d z
    rw [hnorm_form_1 z' hz_ball, hx', hτ', hK'']
    show (z.1, z.2.1, z.2.1 • (z.2.2 + K 0) - z.2.1 • K 0) = (z.1, z.2.1, z.2.1 • z.2.2)
    rw [smul_add, add_sub_cancel_right]
  · have hγ_ev : ∀ᶠ q in 𝓝 p₀, γ (fun e => q (some e)) ≠ 0 := by
      have hc : ContinuousAt (fun q : Option M.edges → ℝ => γ (fun e => q (some e))) p₀ :=
        ((continuous_aeval γPoly).continuousAt).comp projK.continuous.continuousAt
      exact hc.eventually_ne (by show γ (fun e => p₀ (some e)) ≠ 0; exact hγ₀)
    filter_upwards [hγ_ev] with q hγq
    have h21 : (Φ q).2.1 = parentMapReal M q α₀ := rfl
    rw [h21, parentMapReal_none_zero M h0 q]
    exact mul_eq_zero.trans (or_iff_left hγq)

/-! ### Main theorem C5 -/

theorem square_local_real_analytic_normal_form {n : ℕ} (M : LCM n)
    (hvalid : IsValidLCM M) (hident : IsGenLocallyIdentifiable M)
    (hsq : excessSlots M = 0) (hnu : leakMultiplicity M = defect M) :
    ∃ U : Set (M.edges → ℝ),
      IsOpen U ∧ U ⊆ PosOrthant M.edges ∧ PosOrthant M.edges ⊆ closure U ∧
      ∀ k₀ ∈ U,
        let p₀ : Option M.edges → ℝ := Option.elim' 0 k₀
        let r := M.edges.card - defect M
        let d := defect M
        ∃ (Φ : OpenPartialHomeomorph (Option M.edges → ℝ)
              ((Fin r → ℝ) × ℝ × (Fin d → ℝ)))
          (Ψ : OpenPartialHomeomorph (parentSlots M → ℝ)
              ((Fin r → ℝ) × ℝ × (Fin d → ℝ))),
          IsAnalyticChartAt Φ p₀ ∧
          IsAnalyticChartAt Ψ (parentMapReal M p₀) ∧
          (∀ᶠ z in 𝓝 (0 : (Fin r → ℝ) × ℝ × (Fin d → ℝ)),
            Ψ (parentMapReal M (Φ.symm z)) = squareNormalForm r d z) ∧
          (∀ᶠ q in 𝓝 p₀, (Φ q).2.1 = 0 ↔ q none = 0) := by
  obtain ⟨h0, rs, cs, t, β, eSrc, eTgt, hdet_poly, heSrc_cs, heSrc_none, heSrc_t,
    heTgt_rs, heTgt_α₀, heTgt_β⟩ := exists_square_coord_partition hvalid hident hsq
  obtain ⟨Q, hQ, hQ_ne⟩ := exists_square_minor_quotient hident hnu (eSrc.trans eTgt.symm)
  let γPoly : MvPolynomial M.edges ℚ := (-leaklessMatrix M).adjugate M.leak M.leak
  have hγ_ne : γPoly ≠ 0 := adjugate_neg_leaklessMatrix_diag_ne_zero hvalid M.leak
  let P_good : MvPolynomial M.edges ℚ :=
    ((leaklessJacobian M).submatrix rs cs).det * setLeakZero M Q * γPoly
  have hP_ne : P_good ≠ 0 := mul_ne_zero (mul_ne_zero hdet_poly hQ_ne) hγ_ne
  refine ⟨{ k ∈ PosOrthant M.edges | MvPolynomial.aeval k P_good ≠ 0 },
    isOpen_posOrthant.inter (isOpen_ne.preimage (continuous_aeval P_good)),
    fun _ h => h.1,
    subset_closure_aeval_ne_zero hP_ne isOpen_posOrthant, ?_⟩
  intro k₀ hk₀
  have hmul : MvPolynomial.aeval k₀ ((leaklessJacobian M).submatrix rs cs).det *
      MvPolynomial.aeval k₀ (setLeakZero M Q) * MvPolynomial.aeval k₀ γPoly ≠ 0 := by
    simpa only [P_good, map_mul] using hk₀.2
  have hdet₀ : ((leaklessJacobianReal M k₀).submatrix rs cs).det ≠ 0 := by
    have hmap : ((leaklessJacobian M).map (MvPolynomial.aeval k₀).toRingHom).submatrix rs cs =
        (leaklessJacobianReal M k₀).submatrix rs cs := rfl
    rw [← hmap, matrix_det_submatrix_map]
    exact left_ne_zero_of_mul (left_ne_zero_of_mul hmul)
  have hQ₀ : MvPolynomial.aeval k₀ (setLeakZero M Q) ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul hmul)
  have hγ₀ : MvPolynomial.aeval k₀ γPoly ≠ 0 := right_ne_zero_of_mul hmul
  exact square_normal_form_at_point M hvalid hident hsq h0 rs cs t β eSrc eTgt
    heSrc_cs heSrc_none heSrc_t heTgt_rs heTgt_α₀ heTgt_β Q hQ k₀ hdet₀ hQ₀ hγ₀

end LeakRemovalRange
