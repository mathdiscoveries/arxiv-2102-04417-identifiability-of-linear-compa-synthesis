/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LeakRemovalRange.GenericRank
public import LeakRemovalRange.Laplacian
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Fintype.BigOperators

/-!
# Algebraic bounds: `ν ≥ d` and `d ≥ m - 1 - s`

The leak multiplicity is well defined under generic identifiability, the defect is at
most the leak multiplicity (Section 1 of the proof, multilinearity about `h = 0`), and
the defect is at least `m - 1 - s` (the `m` equal slots `N_i(0)` and the zero slot
`D(0)` at zero leak).
-/

@[expose] public section

namespace LeakRemovalRange

open MvPolynomial

variable {n : ℕ}

theorem leaklessGenericRank_le_card (M : LCM n) : leaklessGenericRank M ≤ M.edges.card := by
  rw [leaklessGenericRank_eq_genRank]
  exact (genRank_le_card_width _).trans_eq (Fintype.card_coe _)

theorem bddAbove_leakPowDividesMinors {M : LCM n} (hident : IsGenLocallyIdentifiable M) :
    BddAbove {k : ℕ | LeakPowDividesMinors M k} := by
  have hident' : parentGenericRank M = paramCount M := hident
  have hcard : genRank (parentJacobian M) = Fintype.card (Option M.edges) := by
    rw [← parentGenericRank_eq_genRank, hident', paramCount, Fintype.card_option,
      Fintype.card_coe]
  obtain ⟨rows, hrows⟩ := exists_rows_det_ne_zero _ hcard
  refine ⟨((parentJacobian M).submatrix rows id).det.totalDegree, fun k hk => ?_⟩
  have hk' : LeakPowDividesMinors M k := hk
  have h := MvPolynomial.totalDegree_le_of_dvd_of_isDomain (hk' rows) hrows
  rwa [MvPolynomial.totalDegree_X_pow] at h

theorem leakPowDividesMinors_iff_le {M : LCM n} (hident : IsGenLocallyIdentifiable M)
    (k : ℕ) :
    LeakPowDividesMinors M k ↔ k ≤ leakMultiplicity M := by
  have hbdd := bddAbove_leakPowDividesMinors hident
  have hmono : ∀ a b, a ≤ b → LeakPowDividesMinors M b → LeakPowDividesMinors M a :=
    fun a b hab hb rows => (pow_dvd_pow _ hab).trans (hb rows)
  have h0 : LeakPowDividesMinors M 0 := fun rows => by
    rw [pow_zero]
    exact one_dvd _
  constructor
  · intro hk
    exact le_csSup hbdd hk
  · intro hk
    exact hmono k _ hk (Nat.sSup_mem ⟨0, h0⟩ hbdd)

/-! ### Linear-algebra helpers for `ν ≥ d` -/

/-- Extend a vector on `σ` by zero at `none`. -/
def extendNone {σ K : Type*} [Semiring K] : (σ → K) →ₗ[K] (Option σ → K) where
  toFun w v := Option.elim v 0 w
  map_add' w w' := by
    funext v
    cases v <;> simp
  map_smul' c w := by
    funext v
    cases v <;> simp

@[simp] theorem extendNone_none {σ K : Type*} [Semiring K] (w : σ → K) :
    extendNone w none = 0 :=
  rfl

@[simp] theorem extendNone_some {σ K : Type*} [Semiring K] (w : σ → K) (e : σ) :
    extendNone w (some e) = w e :=
  rfl

theorem extendNone_injective {σ K : Type*} [Semiring K] :
    Function.Injective (extendNone : (σ → K) →ₗ[K] (Option σ → K)) := by
  intro w w' h
  funext e
  have := congrFun h (some e)
  simpa using this

theorem finrank_le_of_forall_mem {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (f : V →ₗ[K] W) (hf : Function.Injective f) (B : Submodule K W) (h : ∀ x, f x ∈ B) :
    Module.finrank K V ≤ Module.finrank K B := by
  apply LinearMap.finrank_le_finrank_of_injective (f := LinearMap.codRestrict B f h)
  intro x y hxy
  apply hf
  have := congrArg Subtype.val hxy
  simpa using this

/-- If the constant-term specialization of a square polynomial matrix has a kernel of
dimension at least `d`, then `X ^ d` divides its determinant. -/
theorem X_pow_dvd_det_of_le_finrank_ker {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι] :
    ∀ (d : ℕ) (N : Matrix ι ι (Polynomial K)),
      d ≤ Module.finrank K
        (LinearMap.ker (N.map (Polynomial.evalRingHom 0)).mulVecLin) →
      Polynomial.X ^ d ∣ N.det := by
  intro d
  induction d with
  | zero =>
    intro N _
    rw [pow_zero]
    exact one_dvd _
  | succ d ih =>
    intro N hN
    have hpos : 0 < Module.finrank K
        (LinearMap.ker (N.map (Polynomial.evalRingHom 0)).mulVecLin) := by omega
    obtain ⟨⟨v, hvker⟩, hv0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
    have hvne : v ≠ 0 := fun h => hv0 (Subtype.ext h)
    obtain ⟨j, hvj⟩ : ∃ j, v j ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hvne (funext hcon)
    have hv' : ∀ k, ∑ i, (N k i).eval 0 * v i = 0 := by
      intro k
      have h := congrFun (LinearMap.mem_ker.mp hvker) k
      simpa only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
        Polynomial.coe_evalRingHom, Pi.zero_apply] using h
    have hdiv : ∀ k, ∃ c : Polynomial K,
        ∑ i, Polynomial.C (v i) * N k i = Polynomial.X * c := by
      intro k
      have hd : (Polynomial.X : Polynomial K) ∣ ∑ i, Polynomial.C (v i) * N k i := by
        rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero,
          Polynomial.eval_finsetSum]
        refine (Finset.sum_congr rfl fun i _ => ?_).trans (hv' k)
        rw [Polynomial.eval_mul, Polynomial.eval_C, mul_comm]
      obtain ⟨c, hc⟩ := hd
      exact ⟨c, hc⟩
    choose w hw using hdiv
    have h1 : (N.updateCol j ((Polynomial.X : Polynomial K) • w)).det =
        Polynomial.C (v j) * N.det := by
      have hcol : (Polynomial.X : Polynomial K) • w =
          fun k => ∑ i, Polynomial.C (v i) • N k i := by
        funext k
        simp only [Pi.smul_apply, smul_eq_mul]
        exact (hw k).symm
      rw [hcol, Matrix.det_updateCol_sum, smul_eq_mul]
    rw [Matrix.det_updateCol_smul] at h1
    have key : ∀ y : ι → K,
        y ∈ LinearMap.ker (N.map (Polynomial.evalRingHom 0)).mulVecLin → y j = 0 →
        y ∈ LinearMap.ker ((N.updateCol j w).map (Polynomial.evalRingHom 0)).mulVecLin := by
      intro y hy hyj
      rw [LinearMap.mem_ker] at hy ⊢
      funext k
      have hk := congrFun hy k
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
        Polynomial.coe_evalRingHom, Pi.zero_apply] at hk ⊢
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hk
      by_cases hij : i = j
      · rw [hij, hyj, mul_zero, mul_zero]
      · rw [Matrix.updateCol_ne hij]
    have hdim : d ≤ Module.finrank K
        (LinearMap.ker ((N.updateCol j w).map (Polynomial.evalRingHom 0)).mulVecLin) := by
      obtain ⟨g, hg⟩ : ∃ g : LinearMap.ker (N.map (Polynomial.evalRingHom 0)).mulVecLin →ₗ[K] K,
          ∀ x, g x = x.1 j :=
        ⟨(LinearMap.proj j).comp
          (LinearMap.ker (N.map (Polynomial.evalRingHom 0)).mulVecLin).subtype, fun _ => rfl⟩
      have hrn : Module.finrank K (LinearMap.range g) + Module.finrank K (LinearMap.ker g) =
          Module.finrank K (LinearMap.ker (N.map (Polynomial.evalRingHom 0)).mulVecLin) :=
        LinearMap.finrank_range_add_finrank_ker g
      have hr : Module.finrank K (LinearMap.range g) ≤ 1 := by
        have := Submodule.finrank_le (LinearMap.range g)
        rwa [Module.finrank_self] at this
      have hmem : ∀ x : LinearMap.ker g,
          ((LinearMap.ker (N.map (Polynomial.evalRingHom 0)).mulVecLin).subtype.comp
            (LinearMap.ker g).subtype) x ∈
          LinearMap.ker ((N.updateCol j w).map (Polynomial.evalRingHom 0)).mulVecLin := by
        intro x
        have hx : x.1.1 j = 0 := by
          rw [← hg]
          exact LinearMap.mem_ker.mp x.2
        exact key x.1.1 x.1.2 hx
      have hle : Module.finrank K (LinearMap.ker g) ≤ Module.finrank K
          (LinearMap.ker ((N.updateCol j w).map (Polynomial.evalRingHom 0)).mulVecLin) := by
        refine LinearMap.finrank_le_finrank_of_injective
          (f := LinearMap.codRestrict
            (LinearMap.ker ((N.updateCol j w).map (Polynomial.evalRingHom 0)).mulVecLin)
            ((LinearMap.ker (N.map (Polynomial.evalRingHom 0)).mulVecLin).subtype.comp
              (LinearMap.ker g).subtype) hmem) ?_
        intro x y hxy
        have h' := congrArg Subtype.val hxy
        rw [LinearMap.codRestrict_apply, LinearMap.codRestrict_apply] at h'
        exact Subtype.ext (Subtype.ext h')
      omega
    have h2 : (Polynomial.X : Polynomial K) ^ (d + 1) ∣ Polynomial.C (v j) * N.det := by
      rw [← h1, pow_succ']
      exact mul_dvd_mul_left _ (ih _ hdim)
    have h3 : N.det = Polynomial.C (v j)⁻¹ * (Polynomial.C (v j) * N.det) := by
      rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hvj, Polynomial.C_1, one_mul]
    rw [h3]
    exact dvd_mul_of_dvd_right h2 _

/-! ### The leak variable as a polynomial variable over `ℚ(k)` -/

/-- `ℚ[k, h] → ℚ(k)[h]`: view the leak `h = X none` as the polynomial variable over the
field of rational functions in the edge rates. -/
noncomputable def leakPolyHom (σ : Type*) :
    MvPolynomial (Option σ) ℚ →+* Polynomial (FractionRing (MvPolynomial σ ℚ)) :=
  (Polynomial.mapRingHom
      (algebraMap (MvPolynomial σ ℚ) (FractionRing (MvPolynomial σ ℚ)))).comp
    (optionEquivLeft ℚ σ).toRingEquiv.toRingHom

theorem leakPolyHom_apply (σ : Type*) (p : MvPolynomial (Option σ) ℚ) :
    leakPolyHom σ p =
      (optionEquivLeft ℚ σ p).map (algebraMap _ (FractionRing (MvPolynomial σ ℚ))) :=
  rfl

theorem evalZero_leakPolyHom (M : LCM n) (p : MvPolynomial (Option M.edges) ℚ) :
    Polynomial.evalRingHom 0 (leakPolyHom M.edges p) =
      algebraMap (MvPolynomial M.edges ℚ) (FractionRing (MvPolynomial M.edges ℚ))
        (setLeakZero M p) := by
  have h : (Polynomial.evalRingHom 0).comp (leakPolyHom M.edges) =
      (algebraMap (MvPolynomial M.edges ℚ) (FractionRing (MvPolynomial M.edges ℚ))).comp
        (setLeakZero M) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [leakPolyHom_apply, optionEquivLeft_C, setLeakZero_C]
    · intro v
      cases v with
      | none => simp [leakPolyHom_apply, optionEquivLeft_X_none, setLeakZero_X_none]
      | some e => simp [leakPolyHom_apply, optionEquivLeft_X_some, setLeakZero_X_some]
  exact RingHom.congr_fun h p

theorem X_none_pow_dvd_of_leakPolyHom {σ : Type*} (d : ℕ) (p : MvPolynomial (Option σ) ℚ)
    (h : (Polynomial.X : Polynomial (FractionRing (MvPolynomial σ ℚ))) ^ d ∣
      leakPolyHom σ p) :
    (X none : MvPolynomial (Option σ) ℚ) ^ d ∣ p := by
  have h1 : (Polynomial.X : Polynomial (MvPolynomial σ ℚ)) ^ d ∣ optionEquivLeft ℚ σ p := by
    rw [Polynomial.X_pow_dvd_iff] at h ⊢
    intro i hi
    have := h i hi
    rw [leakPolyHom_apply, Polynomial.coeff_map] at this
    exact IsFractionRing.injective (MvPolynomial σ ℚ) (FractionRing (MvPolynomial σ ℚ))
      (this.trans (map_zero _).symm)
  have h2 := map_dvd (optionEquivLeft ℚ σ).symm h1
  rwa [map_pow, optionEquivLeft_symm_X, AlgEquiv.symm_apply_apply] at h2

theorem leakPowDividesMinors_defect (M : LCM n) : LeakPowDividesMinors M (defect M) := by
  intro rows
  apply X_none_pow_dvd_of_leakPolyHom
  rw [RingHom.map_det]
  apply X_pow_dvd_det_of_le_finrank_ker
  refine le_trans ?_ (finrank_le_of_forall_mem
    (extendNone.comp (LinearMap.ker ((leaklessJacobian M).map
      (algebraMap (MvPolynomial M.edges ℚ)
        (FractionRing (MvPolynomial M.edges ℚ)))).mulVecLin).subtype) ?_ _ ?_)
  · have hrn := LinearMap.finrank_range_add_finrank_ker
      ((leaklessJacobian M).map (algebraMap (MvPolynomial M.edges ℚ)
        (FractionRing (MvPolynomial M.edges ℚ)))).mulVecLin
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hrn
    have hrank : leaklessGenericRank M =
        Module.finrank (FractionRing (MvPolynomial M.edges ℚ))
          (LinearMap.range ((leaklessJacobian M).map (algebraMap (MvPolynomial M.edges ℚ)
            (FractionRing (MvPolynomial M.edges ℚ)))).mulVecLin) :=
      rfl
    unfold defect
    rw [hrank]
    omega
  · exact extendNone_injective.comp (Submodule.injective_subtype _)
  · intro x
    have hx := LinearMap.mem_ker.mp x.2
    rw [LinearMap.mem_ker]
    funext a
    have hxa := congrFun hx (rows a)
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.submatrix_apply, id_eq,
      RingHom.mapMatrix_apply, Pi.zero_apply, Fintype.sum_option, extendNone_none,
      extendNone_some, mul_zero, zero_add, evalZero_leakPolyHom, parentJacobian,
      leaklessJacobian, setLeakZero_pderiv_some] at hxa ⊢
    exact hxa

theorem defect_le_leakMultiplicity {M : LCM n} (hident : IsGenLocallyIdentifiable M) :
    defect M ≤ leakMultiplicity M := by
  exact (leakPowDividesMinors_iff_le hident _).mp (leakPowDividesMinors_defect M)

/-! ### Helpers for `d ≥ m - 1 - s` -/

/-- The zero-order slots: `D(0)` for the base input `i₀`, and `N_i(0)` for the others. -/
noncomputable def zeroSlotMap {M : LCM n} (hvalid : IsValidLCM M) (h0 : 0 < n) (h2 : 2 ≤ n)
    (i₀ i : M.inputs) : parentSlots M :=
  if i = i₀ then ⟨(none, ⟨0, h0⟩), none_zero_mem_parentSlots hvalid h0⟩
  else ⟨(some i, ⟨0, h0⟩), some_zero_mem_parentSlots hvalid h0 h2 i⟩

theorem zeroSlotMap_of_eq {M : LCM n} (hvalid : IsValidLCM M) (h0 : 0 < n) (h2 : 2 ≤ n)
    {i₀ i : M.inputs} (h : i = i₀) :
    zeroSlotMap hvalid h0 h2 i₀ i = ⟨(none, ⟨0, h0⟩), none_zero_mem_parentSlots hvalid h0⟩ := by
  unfold zeroSlotMap
  exact ite_eq_left h

theorem zeroSlotMap_of_ne {M : LCM n} (hvalid : IsValidLCM M) (h0 : 0 < n) (h2 : 2 ≤ n)
    {i₀ i : M.inputs} (h : i ≠ i₀) :
    zeroSlotMap hvalid h0 h2 i₀ i =
      ⟨(some i, ⟨0, h0⟩), some_zero_mem_parentSlots hvalid h0 h2 i⟩ := by
  unfold zeroSlotMap
  exact ite_eq_right h

theorem zeroSlotMap_injective {M : LCM n} (hvalid : IsValidLCM M) (h0 : 0 < n) (h2 : 2 ≤ n)
    (i₀ : M.inputs) : Function.Injective (zeroSlotMap hvalid h0 h2 i₀) := by
  intro i i' h
  by_cases hi : i = i₀ <;> by_cases hi' : i' = i₀
  · rw [hi, hi']
  · rw [zeroSlotMap_of_eq hvalid h0 h2 hi, zeroSlotMap_of_ne hvalid h0 h2 hi'] at h
    simp at h
  · rw [zeroSlotMap_of_ne hvalid h0 h2 hi, zeroSlotMap_of_eq hvalid h0 h2 hi'] at h
    simp at h
  · rw [zeroSlotMap_of_ne hvalid h0 h2 hi, zeroSlotMap_of_ne hvalid h0 h2 hi'] at h
    simpa using h

theorem leaklessJacobian_none_zero {M : LCM n} (hvalid : IsValidLCM M) (h0 : 0 < n) :
    leaklessJacobian M ⟨(none, ⟨0, h0⟩), none_zero_mem_parentSlots hvalid h0⟩ = 0 := by
  funext e
  show pderiv e (setLeakZero M (slotPoly M (none, ⟨0, h0⟩))) = 0
  rw [setLeakZero_slotPoly_none_zero M h0, map_zero]

theorem leaklessJacobian_some_zero {M : LCM n} (hvalid : IsValidLCM M) (h0 : 0 < n)
    (h2 : 2 ≤ n) (i i' : M.inputs) :
    leaklessJacobian M ⟨(some i, ⟨0, h0⟩), some_zero_mem_parentSlots hvalid h0 h2 i⟩ =
      leaklessJacobian M ⟨(some i', ⟨0, h0⟩), some_zero_mem_parentSlots hvalid h0 h2 i'⟩ := by
  funext e
  show pderiv e (setLeakZero M (slotPoly M (some i, ⟨0, h0⟩))) =
    pderiv e (setLeakZero M (slotPoly M (some i', ⟨0, h0⟩)))
  rw [setLeakZero_slotPoly_some_zero M h0 i i']

/-- A matrix each of whose rows is zero or equal to a row indexed by `T` has rank at most
`#T`. -/
theorem rank_le_card_of_rows {K ι κ : Type*} [Field K] [Fintype ι] [Fintype κ]
    (A : Matrix ι κ K) (T : Finset ι) (h : ∀ β, A β = 0 ∨ ∃ β' ∈ T, A β = A β') :
    A.rank ≤ T.card := by
  have hsub : Set.range A.row ⊆ insert 0 (Set.range (fun β : T => A β.1)) := by
    rintro _ ⟨β, rfl⟩
    rw [Set.mem_insert_iff]
    rcases h β with h' | ⟨β', hβ', h'⟩
    · exact Or.inl h'
    · exact Or.inr (Set.mem_range.mpr ⟨⟨β', hβ'⟩, h'.symm⟩)
  rw [Matrix.rank_eq_finrank_span_row]
  calc Module.finrank K (Submodule.span K (Set.range A.row))
      ≤ Module.finrank K (Submodule.span K (Set.range (fun β : T => A β.1))) :=
        Submodule.finrank_mono
          ((Submodule.span_mono hsub).trans_eq Submodule.span_insert_zero)
    _ ≤ Fintype.card T := finrank_range_le_card _
    _ = T.card := Fintype.card_coe _

theorem inputs_card_sub_le_defect {M : LCM n} (hvalid : IsValidLCM M) :
    M.inputs.card - 1 - excessSlots M ≤ defect M := by
  by_cases h2 : 2 ≤ n
  swap
  · have hm : M.inputs.card ≤ n := by
      have := Finset.card_le_univ M.inputs
      rwa [Fintype.card_fin] at this
    omega
  have h0 : 0 < n := by omega
  obtain ⟨j₀⟩ : Nonempty M.inputs := by
    obtain ⟨_, _, ⟨i₀, hi₀⟩, _⟩ := hvalid
    exact ⟨⟨i₀, hi₀⟩⟩
  obtain ⟨U, hU⟩ : ∃ U : Finset (parentSlots M),
      U = Finset.univ.image (zeroSlotMap hvalid h0 h2 j₀) :=
    ⟨_, rfl⟩
  have hUcard : U.card = M.inputs.card := by
    rw [hU, Finset.card_image_of_injective _ (zeroSlotMap_injective hvalid h0 h2 j₀),
      Finset.card_univ, Fintype.card_coe]
  have hβ₀ : (⟨(some j₀, ⟨0, h0⟩), some_zero_mem_parentSlots hvalid h0 h2 j₀⟩ :
      parentSlots M) ∉ U := by
    rw [hU, Finset.mem_image]
    rintro ⟨i, -, hi⟩
    by_cases hij : i = j₀
    · rw [zeroSlotMap_of_eq hvalid h0 h2 hij] at hi
      simp at hi
    · rw [zeroSlotMap_of_ne hvalid h0 h2 hij] at hi
      exact hij (by simpa using hi)
  have hA := rank_le_card_of_rows
    ((leaklessJacobian M).map (algebraMap (MvPolynomial M.edges ℚ)
      (FractionRing (MvPolynomial M.edges ℚ)))) (Finset.univ \ U) (fun β => by
      by_cases hβ : β ∈ U
      · rw [hU, Finset.mem_image] at hβ
        obtain ⟨i, -, rfl⟩ := hβ
        by_cases hij : i = j₀
        · left
          rw [zeroSlotMap_of_eq hvalid h0 h2 hij]
          funext e
          rw [Matrix.map_apply, leaklessJacobian_none_zero hvalid h0]
          simp
        · right
          refine ⟨⟨(some j₀, ⟨0, h0⟩), some_zero_mem_parentSlots hvalid h0 h2 j₀⟩,
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hβ₀⟩, ?_⟩
          rw [zeroSlotMap_of_ne hvalid h0 h2 hij]
          funext e
          simp only [Matrix.map_apply]
          rw [leaklessJacobian_some_zero hvalid h0 h2 i j₀]
      · right
        exact ⟨β, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hβ⟩, rfl⟩)
  have hsd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
  rw [Finset.card_univ, Fintype.card_coe] at hsd
  have hrank : leaklessGenericRank M = ((leaklessJacobian M).map
      (algebraMap (MvPolynomial M.edges ℚ) (FractionRing (MvPolynomial M.edges ℚ)))).rank :=
    rfl
  unfold excessSlots paramCount defect
  rw [hrank]
  omega

end LeakRemovalRange
