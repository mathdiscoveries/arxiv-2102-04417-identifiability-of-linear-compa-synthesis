/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LeakRemovalRange.Laplacian
public import LeakRemovalRange.WitnessGraph
public import Mathlib.Algebra.DualNumber
public import Mathlib.Tactic.Ring

/-!
# Algebraic DualNumber and column-equation engine for the witness Jacobian

Provides:
1. First-order `DualNumber ℚ` evaluation (`polyFst`, `polySnd`) and the `MvPolynomial`
   directional-derivative chain rule on `denomPoly` and `numPoly`.
2. The exact polynomial column equations of `row_O (adj (z I - A)) * (z I - A) = D(z) e_Oᵀ`
   for any loopless `LCM n`.
3. Vertex distinctness, outgoing-edge classification, and the exact `DualNumber` formula for
   `N_U(z)` on `witnessModel` at zero base cross rates.
-/

@[expose] public section

namespace LeakRemovalRange

open Classical
open MvPolynomial

/-! ### `DualNumber ℚ` polynomial algebra -/

/-- Constant part of a polynomial over `DualNumber ℚ`. -/
noncomputable def polyFst : Polynomial (DualNumber ℚ) →+* Polynomial ℚ :=
  Polynomial.mapRingHom (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toRingHom

/-- Underlying function for `polySnd`. -/
noncomputable def polySndFun (p : Polynomial (DualNumber ℚ)) : Polynomial ℚ :=
  ∑ i ∈ p.support, Polynomial.monomial i (TrivSqZeroExt.snd (p.coeff i))

theorem polySndFun_coeff (p : Polynomial (DualNumber ℚ)) (k : ℕ) :
    (polySndFun p).coeff k = TrivSqZeroExt.snd (p.coeff k) := by
  unfold polySndFun
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  by_cases hk : k ∈ p.support
  · rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik; simp [hik]
    · intro h; exact absurd hk h
  · rw [Polynomial.mem_support_iff, not_not] at hk
    rw [hk, TrivSqZeroExt.snd_zero]
    exact Finset.sum_eq_zero fun i hi => by
      rw [ite_eq_right (fun h => by subst h; exact Polynomial.mem_support_iff.1 hi hk)]

/-- First-order (`ε`) part of a polynomial over `DualNumber ℚ`. -/
noncomputable def polySnd : Polynomial (DualNumber ℚ) →+ Polynomial ℚ where
  toFun := polySndFun
  map_zero' := by simp [polySndFun]
  map_add' p q := by
    ext k
    simp only [Polynomial.coeff_add, polySndFun_coeff, TrivSqZeroExt.snd_add]

@[simp] theorem polyFst_coeff (p : Polynomial (DualNumber ℚ)) (k : ℕ) :
    (polyFst p).coeff k = TrivSqZeroExt.fst (p.coeff k) := by
  simp [polyFst]

@[simp] theorem polySnd_coeff (p : Polynomial (DualNumber ℚ)) (k : ℕ) :
    (polySnd p).coeff k = TrivSqZeroExt.snd (p.coeff k) :=
  polySndFun_coeff p k

@[simp] theorem polyFst_C (x : DualNumber ℚ) :
    polyFst (Polynomial.C x) = Polynomial.C (TrivSqZeroExt.fst x) := by
  ext k; simp [Polynomial.coeff_C]; split_ifs <;> simp

@[simp] theorem polySnd_C (x : DualNumber ℚ) :
    polySnd (Polynomial.C x) = Polynomial.C (TrivSqZeroExt.snd x) := by
  ext k; simp [Polynomial.coeff_C]; split_ifs <;> simp

@[simp] theorem polyFst_X : polyFst (Polynomial.X : Polynomial (DualNumber ℚ)) = Polynomial.X := by
  simp [polyFst]

@[simp] theorem polySnd_X : polySnd (Polynomial.X : Polynomial (DualNumber ℚ)) = 0 := by
  ext k
  simp only [polySnd_coeff, Polynomial.coeff_X, Polynomial.coeff_zero]
  split_ifs <;> simp

theorem polySnd_mul (p q : Polynomial (DualNumber ℚ)) :
    polySnd (p * q) = polyFst p * polySnd q + polySnd p * polyFst q := by
  ext k
  simp only [polySnd_coeff, Polynomial.coeff_add, Polynomial.coeff_mul, polyFst_coeff]
  rw [TrivSqZeroExt.snd_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ab _ => ?_
  rw [DualNumber.snd_mul]

theorem polySnd_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial (DualNumber ℚ)) :
    polySnd (∑ i ∈ s, f i) = ∑ i ∈ s, polySnd (f i) :=
  map_sum polySnd f s

theorem polySnd_prod {ι : Type*} (s : Finset ι) (f : ι → Polynomial (DualNumber ℚ)) :
    polySnd (∏ i ∈ s, f i) =
      ∑ i ∈ s, polySnd (f i) * ∏ j ∈ s.erase i, polyFst (f j) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    ext k
    simp only [polySnd_coeff, Polynomial.coeff_one, Polynomial.coeff_zero]
    split_ifs <;> simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, polySnd_mul, ih, map_prod, Finset.mul_sum,
      Finset.sum_insert ha, Finset.erase_insert ha]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hia : i ≠ a := fun h => ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hia.symm, Finset.prod_insert (by simp [ha])]
    ring

theorem mul_eq_zero_of_polyFst_eq_zero {p q : Polynomial (DualNumber ℚ)}
    (hp : polyFst p = 0) (hq : polyFst q = 0) : p * q = 0 := by
  apply Polynomial.ext
  intro k
  rw [Polynomial.coeff_mul, Polynomial.coeff_zero]
  refine Finset.sum_eq_zero fun ab _ => ?_
  have h1 : TrivSqZeroExt.fst (p.coeff ab.1) = 0 := by
    have := congrArg (fun r : Polynomial ℚ => r.coeff ab.1) hp
    simpa using this
  have h2 : TrivSqZeroExt.fst (q.coeff ab.2) = 0 := by
    have := congrArg (fun r : Polynomial ℚ => r.coeff ab.2) hq
    simpa using this
  exact TrivSqZeroExt.ext (by simp [h1, h2]) (by simp [h1, h2])

theorem prod_eq_zero_of_two_polyFst_eq_zero {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial (DualNumber ℚ)) {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j)
    (hfi : polyFst (f i) = 0) (hfj : polyFst (f j) = 0) :
    ∏ x ∈ s, f x = 0 := by
  have hj' : j ∈ s.erase i := Finset.mem_erase.2 ⟨hij.symm, hj⟩
  rw [← Finset.mul_prod_erase s f hi, ← Finset.mul_prod_erase (s.erase i) f hj', ← mul_assoc,
    mul_eq_zero_of_polyFst_eq_zero hfi hfj, zero_mul]

/-- Dual-number perturbation `a + ε v` of a rational parameter vector `a`. -/
def dualVec {σ : Type*} (a v : σ → ℚ) : σ → DualNumber ℚ :=
  fun x => TrivSqZeroExt.inl (a x) + TrivSqZeroExt.inr (v x)

@[simp] theorem fst_dualVec {σ : Type*} (a v : σ → ℚ) (x : σ) :
    TrivSqZeroExt.fst (dualVec a v x) = a x := by
  simp [dualVec]

@[simp] theorem snd_dualVec {σ : Type*} (a v : σ → ℚ) (x : σ) :
    TrivSqZeroExt.snd (dualVec a v x) = v x := by
  simp [dualVec]

theorem fst_eval_dualVec {σ : Type*} (a v : σ → ℚ) (P : MvPolynomial σ ℚ) :
    TrivSqZeroExt.fst (MvPolynomial.eval₂Hom (TrivSqZeroExt.inlHom ℚ ℚ) (dualVec a v) P) =
      MvPolynomial.eval a P := by
  have h : (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toRingHom.comp
      (MvPolynomial.eval₂Hom (TrivSqZeroExt.inlHom ℚ ℚ) (dualVec a v)) = MvPolynomial.eval a := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro x; simp [dualVec]
  exact RingHom.congr_fun h P

theorem snd_eval_dualVec {σ : Type*} [Fintype σ] (a v : σ → ℚ) (P : MvPolynomial σ ℚ) :
    TrivSqZeroExt.snd (MvPolynomial.eval₂Hom (TrivSqZeroExt.inlHom ℚ ℚ) (dualVec a v) P) =
      ∑ x : σ, MvPolynomial.eval a (MvPolynomial.pderiv x P) * v x := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    simp
  | add p q hp hq =>
    simp only [map_add, TrivSqZeroExt.snd_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p y hp =>
    simp only [map_mul, eval₂Hom_X', DualNumber.snd_mul, fst_dualVec, snd_dualVec, fst_eval_dualVec,
      hp, MvPolynomial.pderiv_mul, map_add, map_mul, eval_X, add_mul, Finset.sum_add_distrib,
      Finset.sum_mul]
    have h1 : (∑ x : σ, MvPolynomial.eval a p *
        MvPolynomial.eval a (MvPolynomial.pderiv x (X y : MvPolynomial σ ℚ)) * v x) =
        MvPolynomial.eval a p * v y := by
      rw [Finset.sum_eq_single y]
      · simp
      · intro x _ hxy
        rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hxy)]
        simp
      · intro h; exact absurd (Finset.mem_univ y) h
    rw [h1, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    ring

/-! ### Degree bounds and `polySnd` of `denomPoly` / `numPoly` -/

theorem denomPoly_map {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (M : LCM n) (r : Option M.edges → R) :
    (denomPoly M r).map f = denomPoly M (fun v => f (r v)) := by
  unfold denomPoly
  rw [← Polynomial.coe_mapRingHom, RingHom.map_det, RingHom.mapMatrix_apply]
  change ((compMatrix M r).charmatrix.map (Polynomial.map f)).det = _
  rw [← Matrix.charmatrix_map, compMatrix_map]

theorem numPoly_map {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (M : LCM n) (r : Option M.edges → R) (i : Fin n) :
    (numPoly M r i).map f = numPoly M (fun v => f (r v)) i := by
  unfold numPoly
  rw [← Polynomial.coe_mapRingHom, map_adjugate_apply]
  change ((compMatrix M r).charmatrix.map (Polynomial.map f)).adjugate M.output i = _
  rw [← Matrix.charmatrix_map, compMatrix_map]

theorem polyFst_denomPoly {n : ℕ} (M : LCM n) (a v : Option M.edges → ℚ) :
    polyFst (denomPoly M (dualVec a v)) = denomPoly M a := by
  change (denomPoly M (dualVec a v)).map (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toRingHom = _
  rw [denomPoly_map]
  congr 1; funext x; simp

theorem polyFst_numPoly {n : ℕ} (M : LCM n) (a v : Option M.edges → ℚ) (i : Fin n) :
    polyFst (numPoly M (dualVec a v) i) = numPoly M a i := by
  change (numPoly M (dualVec a v) i).map (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toRingHom = _
  rw [numPoly_map]
  congr 1; funext x; simp

theorem denomPoly_coeff_of_ge {n : ℕ} {R : Type*} [CommRing R] [Nontrivial R] (M : LCM n)
    (r : Option M.edges → R) {k : ℕ} (hk : n ≤ k) :
    (denomPoly M r).coeff k = if k = n then 1 else 0 := by
  have hm : (denomPoly M r).Monic := Matrix.charpoly_monic (compMatrix M r)
  have hd : (denomPoly M r).natDegree = n := by
    rw [show denomPoly M r = (compMatrix M r).charpoly from rfl, Matrix.charpoly_natDegree_eq_dim]
    simp
  by_cases hkn : k = n
  · subst hkn
    simp only [ite_true]
    have hlc := hm.leadingCoeff
    rw [Polynomial.leadingCoeff, hd] at hlc
    exact hlc
  · rw [ite_eq_right hkn]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

theorem numPoly_natDegree_lt {n : ℕ} {R : Type*} [CommRing R] (M : LCM n)
    (r : Option M.edges → R) (i : Fin n) {k : ℕ} (hk : n ≤ k) :
    (numPoly M r i).coeff k = 0 := by
  unfold numPoly
  rw [Matrix.adjugate_apply, Matrix.det_apply, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul, ← Polynomial.C_eq_intCast, Polynomial.coeff_C_mul]
  suffices h : (∏ j : Fin n, ((Matrix.charmatrix (compMatrix M r)).updateRow i
      (Pi.single M.output 1)) (σ j) j).coeff k = 0 by
    rw [h, mul_zero]
  refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
  have hdeg : ∀ j : Fin n,
      (((Matrix.charmatrix (compMatrix M r)).updateRow i (Pi.single M.output 1)) (σ j) j).natDegree ≤
        if σ j = i then 0 else 1 := by
    intro j
    by_cases hji : σ j = i
    · rw [ite_eq_left hji, hji, Matrix.updateRow_self]
      by_cases hjo : j = M.output <;> simp [hjo]
    · rw [ite_eq_right hji, Matrix.updateRow_ne hji]
      by_cases hjj : σ j = j
      · rw [hjj, Matrix.charmatrix_apply_eq]
        exact le_trans (Polynomial.natDegree_sub_le _ _)
          (max_le Polynomial.natDegree_X_le (by simp))
      · rw [Matrix.charmatrix_apply_ne _ _ _ hjj]
        simp
  have hsum_le : (∑ j : Fin n,
      (((Matrix.charmatrix (compMatrix M r)).updateRow i (Pi.single M.output 1)) (σ j) j).natDegree) ≤
      ∑ j : Fin n, (if σ j = i then 0 else 1) :=
    Finset.sum_le_sum fun j _ => hdeg j
  have hsum_ite : (∑ j : Fin n, (if σ j = i then 0 else 1 : ℕ)) = n - 1 := by
    have hcard : (Finset.univ.filter fun j : Fin n => σ j ≠ i).card = n - 1 := by
      have heq : (Finset.univ.filter fun j : Fin n => σ j ≠ i) = Finset.univ.erase (σ.symm i) := by
        ext j
        simp [Equiv.eq_symm_apply]
      rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul, mul_one]
    exact hcard
  have h1 : (∏ j : Fin n, ((Matrix.charmatrix (compMatrix M r)).updateRow i
      (Pi.single M.output 1)) (σ j) j).natDegree ≤ n - 1 :=
    (Polynomial.natDegree_prod_le _ _).trans (hsum_le.trans_eq hsum_ite)
  have hpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
  omega

theorem polySnd_denomPoly_coeff {n : ℕ} (M : LCM n) (a v : Option M.edges → ℚ) (k : Fin n) :
    (polySnd (denomPoly M (dualVec a v))).coeff k.1 =
      ∑ x : Option M.edges, MvPolynomial.eval a (MvPolynomial.pderiv x (slotPoly M (none, k))) * v x := by
  rw [polySnd_coeff]
  have hmap : (denomPoly M (dualVec a v)).coeff k.1 =
      MvPolynomial.eval₂Hom (TrivSqZeroExt.inlHom ℚ ℚ) (dualVec a v) (slotPoly M (none, k)) := by
    have := denomPoly_map (MvPolynomial.eval₂Hom (TrivSqZeroExt.inlHom ℚ ℚ) (dualVec a v))
      M MvPolynomial.X
    have hcoeff := congrArg (fun p : Polynomial (DualNumber ℚ) => p.coeff k.1) this
    simpa [slotPoly] using hcoeff.symm
  rw [hmap, snd_eval_dualVec]

theorem polySnd_numPoly_coeff {n : ℕ} (M : LCM n) (a v : Option M.edges → ℚ)
    (i : M.inputs) (k : Fin n) :
    (polySnd (numPoly M (dualVec a v) i.1)).coeff k.1 =
      ∑ x : Option M.edges,
        MvPolynomial.eval a (MvPolynomial.pderiv x (slotPoly M (some i, k))) * v x := by
  rw [polySnd_coeff]
  have hmap : (numPoly M (dualVec a v) i.1).coeff k.1 =
      MvPolynomial.eval₂Hom (TrivSqZeroExt.inlHom ℚ ℚ) (dualVec a v) (slotPoly M (some i, k)) := by
    have := numPoly_map (MvPolynomial.eval₂Hom (TrivSqZeroExt.inlHom ℚ ℚ) (dualVec a v))
      M MvPolynomial.X i.1
    have hcoeff := congrArg (fun p : Polynomial (DualNumber ℚ) => p.coeff k.1) this
    simpa [slotPoly] using hcoeff.symm
  rw [hmap, snd_eval_dualVec]

theorem pderiv_eq_zero_of_not_mem_parentSlots {n : ℕ} (M : LCM n)
    {α : Option M.inputs × Fin n} (hα : α ∉ parentSlots M) (x : Option M.edges) :
    MvPolynomial.pderiv x (slotPoly M α) = 0 := by
  have hnot : ¬ IsNonconstant (slotPoly M α) := fun h =>
    hα (Finset.mem_filter.2 ⟨Finset.mem_univ α, h⟩)
  unfold IsNonconstant at hnot
  push Not at hnot
  obtain ⟨c, hc⟩ := hnot
  rw [hc, MvPolynomial.pderiv_C]

/-! ### Column equations for any loopless `LCM n` -/

/-- Rate of directed edge `u → v` (zero if `(u, v) ∉ M.edges`). -/
noncomputable def rateOf {n : ℕ} {R : Type*} [Zero R] (M : LCM n)
    (r : Option M.edges → R) (u v : Fin n) : R :=
  if h : (u, v) ∈ M.edges then r (some ⟨(u, v), h⟩) else 0

theorem compMatrix_apply_ne {n : ℕ} {R : Type*} [CommRing R] (M : LCM n)
    (r : Option M.edges → R) {u v : Fin n} (huv : u ≠ v) :
    compMatrix M r v u = rateOf M r u v := by
  have hleak0 : ¬(v = M.leak ∧ u = M.leak) := fun ⟨h1, h2⟩ => huv (h2.trans h1.symm)
  simp only [compMatrix, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    leakElemMatrix, hleak0, ite_false, mul_zero, sub_zero]
  by_cases hmem : (u, v) ∈ M.edges
  · rw [rateOf, dite_eq_left hmem]
    rw [Finset.sum_eq_single (⟨(u, v), hmem⟩ : M.edges)]
    · simp [edgeElemMatrix, huv.symm]
    · intro e _ he
      simp only [edgeElemMatrix]
      by_cases h1 : u = e.1.1
      · by_cases h2 : v = e.1.2
        · exfalso
          apply he
          exact Subtype.ext (Prod.ext h1.symm h2.symm)
        · have hv1 : v ≠ e.1.1 := fun h => huv (h1.trans h.symm)
          simp [h1, h2, hv1]
      · simp [h1]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [rateOf, dite_eq_right hmem]
    refine Finset.sum_eq_zero fun e _ => ?_
    simp only [edgeElemMatrix]
    by_cases h1 : u = e.1.1
    · by_cases h2 : v = e.1.2
      · exfalso
        exact hmem (by rw [h1, h2]; exact e.2)
      · have hv1 : v ≠ e.1.1 := fun h => huv (h1.trans h.symm)
        simp [h1, h2, hv1]
    · simp [h1]

theorem compMatrix_apply_diag {n : ℕ} {R : Type*} [CommRing R] (M : LCM n)
    (r : Option M.edges → R) (u : Fin n) :
    compMatrix M r u u =
      -(∑ v ∈ Finset.univ.erase u, rateOf M r u v) - (if u = M.leak then r none else 0) := by
  have hcol := colSum_compMatrix M r u
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)] at hcol
  have hsum : (∑ i ∈ Finset.univ.erase u, compMatrix M r i u) =
      ∑ i ∈ Finset.univ.erase u, rateOf M r u i :=
    Finset.sum_congr rfl fun i hi => compMatrix_apply_ne M r (Finset.ne_of_mem_erase hi).symm
  rw [hsum] at hcol
  have h1 := eq_sub_of_add_eq hcol
  rw [h1]
  ring

/-- Exact column equation of `row_O (adj (z I - A)) * (z I - A) = D(z) e_Oᵀ` at vertex `v`. -/
theorem col_eq_adjugate {n : ℕ} {R : Type*} [CommRing R] (M : LCM n)
    (_hloop : ∀ e ∈ M.edges, e.1 ≠ e.2) (r : Option M.edges → R) (v : Fin n) :
    (Polynomial.X + Polynomial.C ((∑ w ∈ Finset.univ.erase v, rateOf M r v w) +
        (if v = M.leak then r none else 0))) * numPoly M r v -
      ∑ w ∈ Finset.univ.erase v, Polynomial.C (rateOf M r v w) * numPoly M r w =
      if v = M.output then denomPoly M r else 0 := by
  have hmul := congrFun (congrFun (Matrix.adjugate_mul (Matrix.charmatrix (compMatrix M r))) M.output) v
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero] at hmul
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v)] at hmul
  have hdiag : (Matrix.charmatrix (compMatrix M r)) v v =
      Polynomial.X + Polynomial.C ((∑ w ∈ Finset.univ.erase v, rateOf M r v w) +
        (if v = M.leak then r none else 0)) := by
    rw [Matrix.charmatrix_apply_eq, compMatrix_apply_diag M r v]
    simp only [map_add, map_neg, map_sub]
    ring
  have hoff : (∑ w ∈ Finset.univ.erase v,
      (Matrix.charmatrix (compMatrix M r)).adjugate M.output w *
        (Matrix.charmatrix (compMatrix M r)) w v) =
      -(∑ w ∈ Finset.univ.erase v, Polynomial.C (rateOf M r v w) * numPoly M r w) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun w hw => ?_
    have hne : w ≠ v := Finset.ne_of_mem_erase hw
    rw [Matrix.charmatrix_apply_ne _ _ _ hne, compMatrix_apply_ne M r hne.symm]
    unfold numPoly
    ring
  rw [hdiag, hoff] at hmul
  have hO : (if M.output = v then (Matrix.charmatrix (compMatrix M r)).det else 0) =
      if v = M.output then denomPoly M r else 0 := by
    unfold denomPoly
    by_cases h : v = M.output <;> simp [h, eq_comm]
  rw [← hO]
  unfold numPoly at hmul ⊢
  calc
    (Polynomial.X + Polynomial.C ((∑ w ∈ Finset.univ.erase v, rateOf M r v w) +
        (if v = M.leak then r none else 0))) * (Matrix.charmatrix (compMatrix M r)).adjugate M.output v -
        ∑ w ∈ Finset.univ.erase v, Polynomial.C (rateOf M r v w) *
          (Matrix.charmatrix (compMatrix M r)).adjugate M.output w
      = (Matrix.charmatrix (compMatrix M r)).adjugate M.output v *
          (Polynomial.X + Polynomial.C ((∑ w ∈ Finset.univ.erase v, rateOf M r v w) +
            (if v = M.leak then r none else 0))) +
        -(∑ w ∈ Finset.univ.erase v, Polynomial.C (rateOf M r v w) *
          (Matrix.charmatrix (compMatrix M r)).adjugate M.output w) := by ring
    _ = if M.output = v then (Matrix.charmatrix (compMatrix M r)).det else 0 := hmul

/-! ### Witness vertex injectivity and outgoing-edge classification -/

theorem witnessW_inj (m q : ℕ) : Function.Injective (witnessW m q) := by
  intro i j h
  have := congrArg Fin.val h
  dsimp [witnessW] at this
  exact Fin.ext (by omega)

theorem witnessV_inj (m q : ℕ) : Function.Injective (witnessV m q) := by
  intro i j h
  have := congrArg Fin.val h
  dsimp [witnessV] at this
  exact Fin.ext (by omega)

theorem witnessP_inj (m q : ℕ) : Function.Injective (witnessP m q) := by
  intro i j h
  have := congrArg Fin.val h
  dsimp [witnessP] at this
  exact Fin.ext (by omega)

/-- First vertex after `O` along branch 1 (0-based `W_0` when `q = 0`, `P_0` when `q > 0`;
these correspond to 1-based `W_1` and `P_1` in the prose). -/
def branchStart (m : ℕ) (hm : 1 ≤ m) (q : ℕ) : Fin (2 * m + 2 + q) :=
  match q with
  | 0 => witnessW m 0 ⟨0, hm⟩
  | q' + 1 => witnessP m (q' + 1) ⟨0, Nat.zero_lt_succ q'⟩

/-- Next vertex after `P_ℓ` along the subdivision chain (`P_{ℓ+1}`, or 0-based `W_0` corresponding
to 1-based `W_1` in the prose). -/
def chainNext (m : ℕ) (hm : 1 ≤ m) (q : ℕ) (ℓ : Fin q) : Fin (2 * m + 2 + q) :=
  if h : ℓ.1 + 1 < q then witnessP m q ⟨ℓ.1 + 1, h⟩ else witnessW m q ⟨0, hm⟩

theorem mem_witnessModel_edges_iff (m : ℕ) (hm : 1 ≤ m) (ver : WitnessVersion) (q : ℕ)
    (omitOpt skipCross : Finset (Fin (2 * m + 2 + q) × Fin (2 * m + 2 + q)))
    (e : Fin (2 * m + 2 + q) × Fin (2 * m + 2 + q)) :
    e ∈ (witnessModel m hm ver q omitOpt skipCross).edges ↔
      e ∈ witnessFixedEdges m hm ver q ∨
      e ∈ witnessOptEdges m ver q \ omitOpt ∨
      e ∈ witnessCrossEdges m q \ skipCross := by
  simp only [witnessModel, Finset.mem_union]
  tauto

theorem mem_witnessFixedEdges_iff (m : ℕ) (hm : 1 ≤ m) (ver : WitnessVersion) (q : ℕ)
    (e : Fin (2 * m + 2 + q) × Fin (2 * m + 2 + q)) :
    e ∈ witnessFixedEdges m hm ver q ↔
      e = (witnessU m q, witnessO m q) ∨
      e ∈ witnessChainEdges m hm q ∨
      (ver = .B ∧ e = (witnessO m q, witnessU m q)) ∨
      (∃ i : Fin m, 0 < i.1 ∧ e = (witnessO m q, witnessW m q i)) ∨
      (∃ i : Fin m, e = (witnessW m q i, witnessU m q)) ∨
      (∃ i : Fin m, e = (witnessW m q i, witnessV m q i)) ∨
      (∃ i : Fin m, e = (witnessV m q i, witnessU m q)) ∨
      (∃ i : Fin m, 0 < i.1 ∧ e = (witnessW m q ⟨0, hm⟩, witnessV m q i)) := by
  simp only [witnessFixedEdges, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and]
  cases ver <;> simp [eq_comm, or_assoc]

theorem mem_witnessChainEdges_iff (m : ℕ) (hm : 1 ≤ m) (q : ℕ)
    (e : Fin (2 * m + 2 + q) × Fin (2 * m + 2 + q)) :
    e ∈ witnessChainEdges m hm q ↔
      e = (witnessO m q, branchStart m hm q) ∨
      ∃ ℓ : Fin q, e = (witnessP m q ℓ, chainNext m hm q ℓ) := by
  cases q with
  | zero =>
    simp only [witnessChainEdges, Finset.mem_singleton, branchStart, IsEmpty.exists_iff, or_false]
  | succ q' =>
    simp only [witnessChainEdges, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
      branchStart]
    constructor
    · rintro (rfl | rfl | ⟨ℓ, rfl⟩)
      · exact Or.inl rfl
      · refine Or.inr ⟨⟨q', Nat.lt_succ_self q'⟩, ?_⟩
        simp [chainNext]
      · refine Or.inr ⟨⟨ℓ.1, Nat.lt_succ_of_lt ℓ.2⟩, ?_⟩
        simp [chainNext]
    · rintro (rfl | ⟨ℓ, rfl⟩)
      · exact Or.inl rfl
      · by_cases hlt : ℓ.1 + 1 < q' + 1
        · right; right
          refine ⟨⟨ℓ.1, by omega⟩, ?_⟩
          dsimp only [chainNext]
          rw [dite_eq_left hlt]
        · right; left
          have hℓlt := ℓ.2
          have hℓ : ℓ = ⟨q', Nat.lt_succ_self q'⟩ := Fin.ext (by show ℓ.1 = q'; omega)
          dsimp only [chainNext]
          rw [dite_eq_right hlt, hℓ]

theorem witnessModel_loopless_all (m : ℕ) (hm : 1 ≤ m) (ver : WitnessVersion) (q : ℕ)
    (omitOpt skipCross : Finset (Fin (2 * m + 2 + q) × Fin (2 * m + 2 + q))) :
    ∀ e ∈ (witnessModel m hm ver q omitOpt skipCross).edges, e.1 ≠ e.2 :=
  fun _ he => witnessModel_loopless he

theorem witness_mem_edges_U (m : ℕ) (hm : 1 ≤ m) (ver : WitnessVersion) (q : ℕ)
    (omitOpt skipCross : Finset (Fin (2 * m + 2 + q) × Fin (2 * m + 2 + q)))
    (w : Fin (2 * m + 2 + q)) :
    (witnessU m q, w) ∈ (witnessModel m hm ver q omitOpt skipCross).edges ↔ w = witnessO m q := by
  rw [mem_witnessModel_edges_iff]
  constructor
  · rintro (hfix | hopt | hcross)
    · rw [mem_witnessFixedEdges_iff] at hfix
      rcases hfix with h | hch | ⟨-, h⟩ | ⟨i, -, h⟩ | ⟨i, h⟩ | ⟨i, h⟩ | ⟨i, h⟩ | ⟨i, -, h⟩
      · exact (Prod.mk.inj h).2
      · rw [mem_witnessChainEdges_iff] at hch
        rcases hch with h | ⟨ℓ, h⟩
        · exact absurd (Prod.mk.inj h).1 (witnessU_ne_O m q)
        · exact absurd (Prod.mk.inj h).1 (witnessU_ne_P m q ℓ)
      · exact absurd (Prod.mk.inj h).1 (witnessU_ne_O m q)
      · exact absurd (Prod.mk.inj h).1 (witnessU_ne_O m q)
      · exact absurd (Prod.mk.inj h).1 (witnessU_ne_W m q i)
      · exact absurd (Prod.mk.inj h).1 (witnessU_ne_W m q i)
      · exact absurd (Prod.mk.inj h).1 (witnessU_ne_V m q i)
      · exact absurd (Prod.mk.inj h).1 (witnessU_ne_W m q _)
    · have h1 := (Finset.mem_sdiff.1 hopt).1
      cases ver <;> simp only [witnessOptEdges, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and, Prod.mk.injEq] at h1
      · rcases h1 with ⟨i, h1, -⟩; exact absurd h1.symm (witnessU_ne_V m q i)
      · rcases h1 with ⟨i, -, h1, -⟩; exact absurd h1.symm (witnessU_ne_V m q i)
    · have h1 := (Finset.mem_sdiff.1 hcross).1
      simp only [witnessCrossEdges, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_product, Finset.mem_univ, true_and, Prod.mk.injEq] at h1
      rcases h1 with ⟨⟨i, j⟩, -, h1, -⟩ | ⟨⟨i, j⟩, -, h1, -⟩
      · exact absurd h1.symm (witnessU_ne_W m q i)
      · exact absurd h1.symm (witnessU_ne_W m q i)
  · rintro rfl
    left; rw [mem_witnessFixedEdges_iff]; exact Or.inl rfl

theorem witness_mem_edges_V (m : ℕ) (hm : 1 ≤ m) (ver : WitnessVersion) (q : ℕ)
    (omitOpt skipCross : Finset (Fin (2 * m + 2 + q) × Fin (2 * m + 2 + q)))
    (i : Fin m) (w : Fin (2 * m + 2 + q)) :
    (witnessV m q i, w) ∈ (witnessModel m hm ver q omitOpt skipCross).edges ↔
      w = witnessU m q ∨
        (w = witnessO m q ∧ (witnessV m q i, witnessO m q) ∈ witnessOptEdges m ver q \ omitOpt) := by
  rw [mem_witnessModel_edges_iff]
  constructor
  · rintro (hfix | hopt | hcross)
    · rw [mem_witnessFixedEdges_iff] at hfix
      rcases hfix with h | hch | ⟨-, h⟩ | ⟨j, -, h⟩ | ⟨j, h⟩ | ⟨j, h⟩ | ⟨j, h⟩ | ⟨j, -, h⟩
      · exact absurd (Prod.mk.inj h).1.symm (witnessU_ne_V m q i)
      · rw [mem_witnessChainEdges_iff] at hch
        rcases hch with h | ⟨ℓ, h⟩
        · exact absurd (Prod.mk.inj h).1.symm (witnessO_ne_V m q i)
        · exact absurd (Prod.mk.inj h).1 (witnessV_ne_P m q i ℓ)
      · exact absurd (Prod.mk.inj h).1.symm (witnessO_ne_V m q i)
      · exact absurd (Prod.mk.inj h).1.symm (witnessO_ne_V m q i)
      · exact absurd (Prod.mk.inj h).1.symm (witnessW_ne_V m q j i)
      · exact absurd (Prod.mk.inj h).1.symm (witnessW_ne_V m q j i)
      · exact Or.inl (Prod.mk.inj h).2
      · exact absurd (Prod.mk.inj h).1.symm (witnessW_ne_V m q _ i)
    · right
      have h1 := (Finset.mem_sdiff.1 hopt).1
      have hw : w = witnessO m q := by
        cases ver <;> simp only [witnessOptEdges, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and, Prod.mk.injEq] at h1
        · rcases h1 with ⟨j, -, hj⟩; exact hj.symm
        · rcases h1 with ⟨j, -, -, hj⟩; exact hj.symm
      exact ⟨hw, hw ▸ hopt⟩
    · have h1 := (Finset.mem_sdiff.1 hcross).1
      simp only [witnessCrossEdges, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_product, Finset.mem_univ, true_and, Prod.mk.injEq] at h1
      rcases h1 with ⟨⟨a, b⟩, -, h1, -⟩ | ⟨⟨a, b⟩, -, h1, -⟩
      · exact absurd h1 (witnessW_ne_V m q a i)
      · exact absurd h1 (witnessW_ne_V m q a i)
  · rintro (rfl | ⟨rfl, hmem⟩)
    · left; rw [mem_witnessFixedEdges_iff]
      right; right; right; right; right; right; left; exact ⟨i, rfl⟩
    · exact Or.inr (Or.inl hmem)

theorem witness_mem_edges_P (m : ℕ) (hm : 1 ≤ m) (ver : WitnessVersion) (q : ℕ)
    (omitOpt skipCross : Finset (Fin (2 * m + 2 + q) × Fin (2 * m + 2 + q)))
    (ℓ : Fin q) (w : Fin (2 * m + 2 + q)) :
    (witnessP m q ℓ, w) ∈ (witnessModel m hm ver q omitOpt skipCross).edges ↔
      w = chainNext m hm q ℓ := by
  rw [mem_witnessModel_edges_iff]
  constructor
  · rintro (hfix | hopt | hcross)
    · rw [mem_witnessFixedEdges_iff] at hfix
      rcases hfix with h | hch | ⟨-, h⟩ | ⟨j, -, h⟩ | ⟨j, h⟩ | ⟨j, h⟩ | ⟨j, h⟩ | ⟨j, -, h⟩
      · exact absurd (Prod.mk.inj h).1.symm (witnessU_ne_P m q ℓ)
      · rw [mem_witnessChainEdges_iff] at hch
        rcases hch with h | ⟨ℓ', h⟩
        · exact absurd (Prod.mk.inj h).1.symm (witnessO_ne_P m q ℓ)
        · have hℓ := witnessP_inj m q (Prod.mk.inj h).1
          subst hℓ; exact (Prod.mk.inj h).2
      · exact absurd (Prod.mk.inj h).1.symm (witnessO_ne_P m q ℓ)
      · exact absurd (Prod.mk.inj h).1.symm (witnessO_ne_P m q ℓ)
      · exact absurd (Prod.mk.inj h).1.symm (witnessW_ne_P m q j ℓ)
      · exact absurd (Prod.mk.inj h).1.symm (witnessW_ne_P m q j ℓ)
      · exact absurd (Prod.mk.inj h).1.symm (witnessV_ne_P m q j ℓ)
      · exact absurd (Prod.mk.inj h).1.symm (witnessW_ne_P m q _ ℓ)
    · have h1 := (Finset.mem_sdiff.1 hopt).1
      cases ver <;> simp only [witnessOptEdges, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and, Prod.mk.injEq] at h1
      · rcases h1 with ⟨j, h1, -⟩; exact absurd h1 (witnessV_ne_P m q j ℓ)
      · rcases h1 with ⟨j, -, h1, -⟩; exact absurd h1 (witnessV_ne_P m q j ℓ)
    · have h1 := (Finset.mem_sdiff.1 hcross).1
      simp only [witnessCrossEdges, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_product, Finset.mem_univ, true_and, Prod.mk.injEq] at h1
      rcases h1 with ⟨⟨a, b⟩, -, h1, -⟩ | ⟨⟨a, b⟩, -, h1, -⟩
      · exact absurd h1 (witnessW_ne_P m q a ℓ)
      · exact absurd h1 (witnessW_ne_P m q a ℓ)
  · rintro rfl
    left; rw [mem_witnessFixedEdges_iff]; right; left
    rw [mem_witnessChainEdges_iff]; exact Or.inr ⟨ℓ, rfl⟩

theorem witness_mem_edges_W0 (m : ℕ) (hm : 1 ≤ m) (ver : WitnessVersion) (q : ℕ)
    (omitOpt skipCross : Finset (Fin (2 * m + 2 + q) × Fin (2 * m + 2 + q)))
    (w : Fin (2 * m + 2 + q)) :
    (witnessW m q ⟨0, hm⟩, w) ∈ (witnessModel m hm ver q omitOpt skipCross).edges ↔
      w = witnessU m q ∨ ∃ j : Fin m, w = witnessV m q j := by
  rw [mem_witnessModel_edges_iff]
  constructor
  · rintro (hfix | hopt | hcross)
    · rw [mem_witnessFixedEdges_iff] at hfix
      rcases hfix with h | hch | ⟨-, h⟩ | ⟨j, -, h⟩ | ⟨j, h⟩ | ⟨j, h⟩ | ⟨j, h⟩ | ⟨j, -, h⟩
      · exact absurd (Prod.mk.inj h).1.symm (witnessU_ne_W m q _)
      · rw [mem_witnessChainEdges_iff] at hch
        rcases hch with h | ⟨ℓ, h⟩
        · exact absurd (Prod.mk.inj h).1.symm (witnessO_ne_W m q _)
        · exact absurd (Prod.mk.inj h).1 (witnessW_ne_P m q _ ℓ)
      · exact absurd (Prod.mk.inj h).1.symm (witnessO_ne_W m q _)
      · exact absurd (Prod.mk.inj h).1.symm (witnessO_ne_W m q _)
      · exact Or.inl (Prod.mk.inj h).2
      · exact Or.inr ⟨j, (Prod.mk.inj h).2⟩
      · exact absurd (Prod.mk.inj h).1 (witnessW_ne_V m q _ j)
      · exact Or.inr ⟨j, (Prod.mk.inj h).2⟩
    · have h1 := (Finset.mem_sdiff.1 hopt).1
      cases ver <;> simp only [witnessOptEdges, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and, Prod.mk.injEq] at h1
      · rcases h1 with ⟨j, h1, -⟩; exact absurd h1.symm (witnessW_ne_V m q _ j)
      · rcases h1 with ⟨j, -, h1, -⟩; exact absurd h1.symm (witnessW_ne_V m q _ j)
    · have h1 := (Finset.mem_sdiff.1 hcross).1
      simp only [witnessCrossEdges, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_product, Finset.mem_univ, true_and, Prod.mk.injEq] at h1
      rcases h1 with ⟨⟨a, b⟩, ⟨ha, -⟩, h1, -⟩ | ⟨⟨a, b⟩, ⟨ha, -⟩, h1, -⟩
      · have h0 : a.1 = 0 := congrArg Fin.val (witnessW_inj m q h1)
        dsimp at ha; omega
      · have h0 : a.1 = 0 := congrArg Fin.val (witnessW_inj m q h1)
        dsimp at ha; omega
  · rintro (rfl | ⟨j, rfl⟩)
    · left; rw [mem_witnessFixedEdges_iff]
      right; right; right; right; left; exact ⟨⟨0, hm⟩, rfl⟩
    · by_cases hj : j.1 = 0
      · have hj' : j = ⟨0, hm⟩ := Fin.ext hj
        rw [hj']; left; rw [mem_witnessFixedEdges_iff]
        right; right; right; right; right; left; exact ⟨⟨0, hm⟩, rfl⟩
      · left; rw [mem_witnessFixedEdges_iff]
        right; right; right; right; right; right; right; exact ⟨j, by omega, rfl⟩

theorem witness_mem_edges_Wi (m : ℕ) (hm : 1 ≤ m) (ver : WitnessVersion) (q : ℕ)
    (omitOpt skipCross : Finset (Fin (2 * m + 2 + q) × Fin (2 * m + 2 + q)))
    (i : Fin m) (hi : 0 < i.1) (w : Fin (2 * m + 2 + q)) :
    (witnessW m q i, w) ∈ (witnessModel m hm ver q omitOpt skipCross).edges ↔
      w = witnessU m q ∨ w = witnessV m q i ∨
        (∃ j : Fin m, j ≠ i ∧ w = witnessW m q j ∧ (witnessW m q i, witnessW m q j) ∉ skipCross) ∨
        (∃ j : Fin m, j ≠ i ∧ w = witnessV m q j ∧ (witnessW m q i, witnessV m q j) ∉ skipCross) := by
  rw [mem_witnessModel_edges_iff]
  constructor
  · rintro (hfix | hopt | hcross)
    · rw [mem_witnessFixedEdges_iff] at hfix
      rcases hfix with h | hch | ⟨-, h⟩ | ⟨j, -, h⟩ | ⟨j, h⟩ | ⟨j, h⟩ | ⟨j, h⟩ | ⟨j, -, h⟩
      · exact absurd (Prod.mk.inj h).1.symm (witnessU_ne_W m q i)
      · rw [mem_witnessChainEdges_iff] at hch
        rcases hch with h | ⟨ℓ, h⟩
        · exact absurd (Prod.mk.inj h).1.symm (witnessO_ne_W m q i)
        · exact absurd (Prod.mk.inj h).1 (witnessW_ne_P m q i ℓ)
      · exact absurd (Prod.mk.inj h).1.symm (witnessO_ne_W m q i)
      · exact absurd (Prod.mk.inj h).1.symm (witnessO_ne_W m q i)
      · exact Or.inl (Prod.mk.inj h).2
      · have hij := witnessW_inj m q (Prod.mk.inj h).1
        subst hij; exact Or.inr (Or.inl (Prod.mk.inj h).2)
      · exact absurd (Prod.mk.inj h).1 (witnessW_ne_V m q i j)
      · have := congrArg Fin.val (witnessW_inj m q (Prod.mk.inj h).1); dsimp at this; omega
    · have h1 := (Finset.mem_sdiff.1 hopt).1
      cases ver <;> simp only [witnessOptEdges, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and, Prod.mk.injEq] at h1
      · rcases h1 with ⟨j, h1, -⟩; exact absurd h1.symm (witnessW_ne_V m q i j)
      · rcases h1 with ⟨j, -, h1, -⟩; exact absurd h1.symm (witnessW_ne_V m q i j)
    · obtain ⟨h1, hnot⟩ := Finset.mem_sdiff.1 hcross
      simp only [witnessCrossEdges, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_product, Finset.mem_univ, true_and, Prod.mk.injEq] at h1
      rcases h1 with ⟨⟨a, b⟩, ⟨-, hab⟩, h1, h2⟩ | ⟨⟨a, b⟩, ⟨-, hab⟩, h1, h2⟩
      · have ha := witnessW_inj m q h1; subst ha
        exact Or.inr (Or.inr (Or.inl ⟨b, hab.symm, h2.symm, h2 ▸ hnot⟩))
      · have ha := witnessW_inj m q h1; subst ha
        exact Or.inr (Or.inr (Or.inr ⟨b, hab.symm, h2.symm, h2 ▸ hnot⟩))
  · rintro (rfl | rfl | ⟨j, hji, rfl, hnot⟩ | ⟨j, hji, rfl, hnot⟩)
    · left; rw [mem_witnessFixedEdges_iff]
      right; right; right; right; left; exact ⟨i, rfl⟩
    · left; rw [mem_witnessFixedEdges_iff]
      right; right; right; right; right; left; exact ⟨i, rfl⟩
    · right; right
      refine Finset.mem_sdiff.2 ⟨?_, hnot⟩
      simp only [witnessCrossEdges, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_product, Finset.mem_univ, true_and]
      left; exact ⟨(i, j), by simp [hi, hji.symm], rfl⟩
    · right; right
      refine Finset.mem_sdiff.2 ⟨?_, hnot⟩
      simp only [witnessCrossEdges, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_product, Finset.mem_univ, true_and]
      right; exact ⟨(i, j), by simp [hi, hji.symm], rfl⟩

theorem witness_mem_edges_O (m : ℕ) (hm : 1 ≤ m) (ver : WitnessVersion) (q : ℕ)
    (omitOpt skipCross : Finset (Fin (2 * m + 2 + q) × Fin (2 * m + 2 + q)))
    (w : Fin (2 * m + 2 + q)) :
    (witnessO m q, w) ∈ (witnessModel m hm ver q omitOpt skipCross).edges ↔
      w = branchStart m hm q ∨
        (ver = .B ∧ w = witnessU m q) ∨
        (∃ i : Fin m, 0 < i.1 ∧ w = witnessW m q i) := by
  rw [mem_witnessModel_edges_iff]
  constructor
  · rintro (hfix | hopt | hcross)
    · rw [mem_witnessFixedEdges_iff] at hfix
      rcases hfix with h | hch | ⟨hB, h⟩ | ⟨i, hi, h⟩ | ⟨i, h⟩ | ⟨i, h⟩ | ⟨i, h⟩ | ⟨i, -, h⟩
      · exact absurd (Prod.mk.inj h).1.symm (witnessU_ne_O m q)
      · rw [mem_witnessChainEdges_iff] at hch
        rcases hch with h | ⟨ℓ, h⟩
        · exact Or.inl (Prod.mk.inj h).2
        · exact absurd (Prod.mk.inj h).1 (witnessO_ne_P m q ℓ)
      · exact Or.inr (Or.inl ⟨hB, (Prod.mk.inj h).2⟩)
      · exact Or.inr (Or.inr ⟨i, hi, (Prod.mk.inj h).2⟩)
      · exact absurd (Prod.mk.inj h).1 (witnessO_ne_W m q i)
      · exact absurd (Prod.mk.inj h).1 (witnessO_ne_W m q i)
      · exact absurd (Prod.mk.inj h).1 (witnessO_ne_V m q i)
      · exact absurd (Prod.mk.inj h).1 (witnessO_ne_W m q _)
    · have h1 := (Finset.mem_sdiff.1 hopt).1
      cases ver <;> simp only [witnessOptEdges, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and, Prod.mk.injEq] at h1
      · rcases h1 with ⟨i, h1, -⟩; exact absurd h1.symm (witnessO_ne_V m q i)
      · rcases h1 with ⟨i, -, h1, -⟩; exact absurd h1.symm (witnessO_ne_V m q i)
    · have h1 := (Finset.mem_sdiff.1 hcross).1
      simp only [witnessCrossEdges, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_product, Finset.mem_univ, true_and, Prod.mk.injEq] at h1
      rcases h1 with ⟨⟨a, b⟩, -, h1, -⟩ | ⟨⟨a, b⟩, -, h1, -⟩
      · exact absurd h1.symm (witnessO_ne_W m q a)
      · exact absurd h1.symm (witnessO_ne_W m q a)
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨i, hi, rfl⟩)
    · left; rw [mem_witnessFixedEdges_iff]; right; left
      rw [mem_witnessChainEdges_iff]; exact Or.inl rfl
    · left; rw [mem_witnessFixedEdges_iff]; right; right; left; exact ⟨rfl, rfl⟩
    · left; rw [mem_witnessFixedEdges_iff]; right; right; right; left; exact ⟨i, hi, rfl⟩

/-! ### Exact `DualNumber` formula for `N_U(z)` at zero base cross rates -/

/-- Exact `DualNumber` determinant formula for `N_U(z)` when every cross edge `W_i → W_j`
(`i > 0, j ≠ i`) has zero constant part (`fst = 0`). -/
theorem numPoly_witnessU_dual {m : ℕ} (hm : 1 ≤ m) (ver : WitnessVersion) (q : ℕ)
    (omitOpt skipCross : Finset (Fin (2 * m + 2 + q) × Fin (2 * m + 2 + q)))
    (r : Option (witnessModel m hm ver q omitOpt skipCross).edges → DualNumber ℚ)
    (hcross : ∀ (i j : Fin m), 0 < i.1 → j ≠ i →
      TrivSqZeroExt.fst (rateOf (witnessModel m hm ver q omitOpt skipCross) r
        (witnessW m q i) (witnessW m q j)) = 0) :
    let M := witnessModel m hm ver q omitOpt skipCross
    numPoly M r (witnessU m q) =
      Polynomial.C (rateOf M r (witnessU m q) (witnessO m q)) *
        (∏ ℓ : Fin q,
          (Polynomial.X + Polynomial.C (rateOf M r (witnessP m q ℓ) (chainNext m hm q ℓ)))) *
        (∏ i : Fin m,
          (Polynomial.X + Polynomial.C (∑ w ∈ Finset.univ.erase (witnessW m q i),
            rateOf M r (witnessW m q i) w))) *
        (∏ i : Fin m,
          (Polynomial.X + Polynomial.C (rateOf M r (witnessV m q i) (witnessU m q) +
            rateOf M r (witnessV m q i) (witnessO m q)))) := by
  intro M
  have hloop := witnessModel_loopless_all m hm ver q omitOpt skipCross
  let A := compMatrix M r
  let B := (Matrix.charmatrix A).updateRow (witnessU m q) (Pi.single (witnessO m q) 1)
  have hNU : numPoly M r (witnessU m q) = B.det := Matrix.adjugate_apply _ _ _
  -- Diagonal entries of `B` off `{U, O}`
  have hB_diag : ∀ v : Fin (2 * m + 2 + q), v ≠ witnessU m q →
      B v v = Polynomial.X + Polynomial.C (∑ w ∈ Finset.univ.erase v, rateOf M r v w) := by
    intro v hv
    dsimp only [B, A]
    rw [Matrix.updateRow_ne hv, Matrix.charmatrix_apply_eq, compMatrix_apply_diag M r v]
    have hv_leak : v ≠ M.leak := hv
    simp only [hv_leak, ite_false, sub_zero, map_neg]
    ring
  have hB_off : ∀ u v : Fin (2 * m + 2 + q), u ≠ witnessU m q → u ≠ v →
      B u v = -Polynomial.C (rateOf M r v u) := by
    intro u v hu huv
    dsimp only [B, A]
    rw [Matrix.updateRow_ne hu, Matrix.charmatrix_apply_ne _ _ _ huv,
      compMatrix_apply_ne M r huv.symm]
  -- Only `Equiv.swap (witnessU m q) (witnessO m q)` gives a nonzero term in `B.det`
  have hdet_single : B.det =
      ((Equiv.Perm.sign (Equiv.swap (witnessU m q) (witnessO m q)) : ℤ) •
        ∏ j : Fin (2 * m + 2 + q), B (Equiv.swap (witnessU m q) (witnessO m q) j) j) := by
    rw [Matrix.det_apply]
    refine Finset.sum_eq_single (Equiv.swap (witnessU m q) (witnessO m q)) ?_ (fun h =>
      absurd (Finset.mem_univ _) h)
    intro σ _ hσ
    suffices hprod : ∏ j : Fin (2 * m + 2 + q), B (σ j) j = 0 by
      rw [hprod, smul_zero]
    by_contra hne
    have hfac : ∀ j, B (σ j) j ≠ 0 := fun j h0 =>
      hne (Finset.prod_eq_zero (Finset.mem_univ j) h0)
    -- Step 1: `σ U = O`
    have hσU : σ (witnessU m q) = witnessO m q := by
      have h1 := hfac (witnessU m q)
      by_cases hU : σ (witnessU m q) = witnessU m q
      · dsimp only [B] at h1
        rw [hU, Matrix.updateRow_self, Pi.single_eq_of_ne (witnessU_ne_O m q)] at h1
        exact absurd rfl h1
      · rw [hB_off _ _ hU hU] at h1
        by_contra hO
        have hnot : (witnessU m q, σ (witnessU m q)) ∉ M.edges := by
          rw [witness_mem_edges_U]; exact hO
        simp [rateOf, hnot] at h1
    -- Step 2: `σ O = U`
    have hσO : σ (witnessO m q) = witnessU m q := by
      have h1 := hfac (σ.symm (witnessU m q))
      dsimp only [B] at h1
      rw [Equiv.apply_symm_apply, Matrix.updateRow_self] at h1
      have h2 : σ.symm (witnessU m q) = witnessO m q := by
        by_contra hne'
        rw [Pi.single_eq_of_ne hne'] at h1
        exact h1 rfl
      rw [← h2, Equiv.apply_symm_apply]
    have hσ_ne_UO : ∀ v, v ≠ witnessU m q → v ≠ witnessO m q →
        σ v ≠ witnessU m q ∧ σ v ≠ witnessO m q := fun v h1 h2 =>
      ⟨fun h => h2 (σ.injective (h.trans hσO.symm)),
       fun h => h1 (σ.injective (h.trans hσU.symm))⟩
    -- Step 3: `σ (V i) = V i`
    have hσV : ∀ i : Fin m, σ (witnessV m q i) = witnessV m q i := by
      intro i
      by_contra hne'
      have hUO := hσ_ne_UO (witnessV m q i) (witnessU_ne_V m q i).symm (witnessO_ne_V m q i).symm
      have h1 := hfac (witnessV m q i)
      rw [hB_off _ _ hUO.1 hne'] at h1
      have hmem : (witnessV m q i, σ (witnessV m q i)) ∈ M.edges := by
        by_contra hnot; simp [rateOf, hnot] at h1
      rw [witness_mem_edges_V] at hmem
      rcases hmem with hU | ⟨hO, -⟩
      · exact hUO.1 hU
      · exact hUO.2 hO
    -- Step 4: `σ (W 0) = W 0`
    have hσW0 : σ (witnessW m q ⟨0, hm⟩) = witnessW m q ⟨0, hm⟩ := by
      by_contra hne'
      have hUO := hσ_ne_UO (witnessW m q ⟨0, hm⟩) (witnessU_ne_W m q _).symm (witnessO_ne_W m q _).symm
      have h1 := hfac (witnessW m q ⟨0, hm⟩)
      rw [hB_off _ _ hUO.1 hne'] at h1
      have hmem : (witnessW m q ⟨0, hm⟩, σ (witnessW m q ⟨0, hm⟩)) ∈ M.edges := by
        by_contra hnot; simp [rateOf, hnot] at h1
      rw [witness_mem_edges_W0] at hmem
      rcases hmem with hU | ⟨j, hj⟩
      · exact hUO.1 hU
      · exact witnessW_ne_V m q ⟨0, hm⟩ j (σ.injective (hj.trans (hσV j).symm))
    -- Step 5: `σ (P ℓ) = P ℓ` by downward induction on `q - 1 - ℓ`
    have hσP : ∀ (d : ℕ) (ℓ : Fin q), q - 1 - ℓ.1 = d → σ (witnessP m q ℓ) = witnessP m q ℓ := by
      intro d
      induction d with
      | zero =>
        intro ℓ hℓ
        by_contra hne'
        have hUO := hσ_ne_UO (witnessP m q ℓ) (witnessU_ne_P m q ℓ).symm (witnessO_ne_P m q ℓ).symm
        have h1 := hfac (witnessP m q ℓ)
        rw [hB_off _ _ hUO.1 hne'] at h1
        have hmem : (witnessP m q ℓ, σ (witnessP m q ℓ)) ∈ M.edges := by
          by_contra hnot; simp [rateOf, hnot] at h1
        rw [witness_mem_edges_P, chainNext, dite_eq_right (by omega)] at hmem
        exact (witnessW_ne_P m q _ ℓ).symm (σ.injective (hmem.trans hσW0.symm))
      | succ d ih =>
        intro ℓ hℓ
        by_contra hne'
        have hUO := hσ_ne_UO (witnessP m q ℓ) (witnessU_ne_P m q ℓ).symm (witnessO_ne_P m q ℓ).symm
        have h1 := hfac (witnessP m q ℓ)
        rw [hB_off _ _ hUO.1 hne'] at h1
        have hmem : (witnessP m q ℓ, σ (witnessP m q ℓ)) ∈ M.edges := by
          by_contra hnot; simp [rateOf, hnot] at h1
        have hlt : ℓ.1 + 1 < q := by omega
        rw [witness_mem_edges_P, chainNext, dite_eq_left hlt] at hmem
        have hnext := ih ⟨ℓ.1 + 1, hlt⟩ (by dsimp; omega)
        have heq := σ.injective (hmem.trans hnext.symm)
        have := congrArg Fin.val (witnessP_inj m q heq)
        dsimp at this; omega
    -- Step 6: Any remaining non-fixed point lies in `{W i | 0 < i.1}` and has `polyFst = 0`,
    -- giving two distinct such points whose factors multiply to `0`!
    have hWi_map : ∀ i : Fin m, 0 < i.1 → σ (witnessW m q i) ≠ witnessW m q i →
        ∃ j : Fin m, j ≠ i ∧ σ (witnessW m q i) = witnessW m q j ∧
          polyFst (B (σ (witnessW m q i)) (witnessW m q i)) = 0 := by
      intro i hi hne'
      have hUO := hσ_ne_UO (witnessW m q i) (witnessU_ne_W m q i).symm (witnessO_ne_W m q i).symm
      have h1 := hfac (witnessW m q i)
      rw [hB_off _ _ hUO.1 hne'] at h1
      have hmem : (witnessW m q i, σ (witnessW m q i)) ∈ M.edges := by
        by_contra hnot; simp [rateOf, hnot] at h1
      rw [witness_mem_edges_Wi m hm ver q omitOpt skipCross i hi] at hmem
      rcases hmem with hU | hV | ⟨j, hji, hj, -⟩ | ⟨j, -, hj, -⟩
      · exact absurd hU hUO.1
      · exact absurd (σ.injective (hV.trans (hσV i).symm)) (witnessW_ne_V m q i i)
      · refine ⟨j, hji, hj, ?_⟩
        rw [hB_off _ _ hUO.1 hne', hj, map_neg, polyFst_C, hcross i j hi hji, map_zero, neg_zero]
      · exact absurd (σ.injective (hj.trans (hσV j).symm)) (witnessW_ne_V m q i j)
    have hex : ∃ i : Fin m, 0 < i.1 ∧ σ (witnessW m q i) ≠ witnessW m q i := by
      by_contra hall
      push Not at hall
      apply hσ
      refine Equiv.ext fun v => ?_
      rcases witness_vertex_cases m q v with rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨ℓ, rfl⟩
      · simp [hσU]
      · simp [hσO]
      · have hsw : Equiv.swap (witnessU m q) (witnessO m q) (witnessW m q i) = witnessW m q i :=
          Equiv.swap_apply_of_ne_of_ne (witnessU_ne_W m q i).symm (witnessO_ne_W m q i).symm
        rw [hsw]
        by_cases hi : 0 < i.1
        · exact hall i hi
        · have hi0 : i = ⟨0, hm⟩ := Fin.ext (by show i.1 = 0; omega)
          rw [hi0]; exact hσW0
      · rw [hσV i, Equiv.swap_apply_of_ne_of_ne (witnessU_ne_V m q i).symm (witnessO_ne_V m q i).symm]
      · rw [hσP (q - 1 - ℓ.1) ℓ rfl,
          Equiv.swap_apply_of_ne_of_ne (witnessU_ne_P m q ℓ).symm (witnessO_ne_P m q ℓ).symm]
    obtain ⟨i₁, hi₁, hne₁⟩ := hex
    obtain ⟨i₂, hi₂₁, hσi₁, hfst₁⟩ := hWi_map i₁ hi₁ hne₁
    have hi₂_pos : 0 < i₂.1 := by
      by_contra h0
      have hi₂0 : i₂ = ⟨0, hm⟩ := Fin.ext (by show i₂.1 = 0; omega)
      rw [hi₂0] at hσi₁
      have h1 := σ.injective (hσi₁.trans hσW0.symm)
      have h2 : i₁.1 = 0 := congrArg Fin.val (witnessW_inj m q h1)
      omega
    have hne₂ : σ (witnessW m q i₂) ≠ witnessW m q i₂ := fun h =>
      hi₂₁ (witnessW_inj m q (σ.injective (hσi₁.trans h.symm))).symm
    obtain ⟨-, -, -, hfst₂⟩ := hWi_map i₂ hi₂_pos hne₂
    exact hne (prod_eq_zero_of_two_polyFst_eq_zero Finset.univ
      (fun j => B (σ j) j) (Finset.mem_univ (witnessW m q i₁))
      (Finset.mem_univ (witnessW m q i₂)) (fun h => hi₂₁ (witnessW_inj m q h).symm)
      hfst₁ hfst₂)
  -- Evaluate the single surviving term `Equiv.swap U O`
  rw [hNU, hdet_single, Equiv.Perm.sign_swap (witnessU_ne_O m q)]
  -- Partition `Finset.univ` of `Fin (2 * m + 2 + q)` into `{U, O}`, `P`, `W`, `V`
  let sP : Finset (Fin (2 * m + 2 + q)) := Finset.univ.image (witnessP m q)
  let sW : Finset (Fin (2 * m + 2 + q)) := Finset.univ.image (witnessW m q)
  let sV : Finset (Fin (2 * m + 2 + q)) := Finset.univ.image (witnessV m q)
  have huniv : (Finset.univ : Finset (Fin (2 * m + 2 + q))) =
      insert (witnessU m q) (insert (witnessO m q) (sP ∪ sW ∪ sV)) := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      true_and, true_iff, sP, sW, sV]
    rcases witness_vertex_cases m q v with rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨ℓ, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl (Or.inr ⟨i, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr ⟨i, rfl⟩))
    · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨ℓ, rfl⟩)))
  have hnotU : witnessU m q ∉ insert (witnessO m q) (sP ∪ sW ∪ sV) := by
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      sP, sW, sV]
    rintro (h | ((⟨ℓ, h⟩ | ⟨i, h⟩) | ⟨i, h⟩))
    · exact witnessU_ne_O m q h
    · exact witnessU_ne_P m q ℓ h.symm
    · exact witnessU_ne_W m q i h.symm
    · exact witnessU_ne_V m q i h.symm
  have hnotO : witnessO m q ∉ sP ∪ sW ∪ sV := by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, sP, sW, sV]
    rintro ((⟨ℓ, h⟩ | ⟨i, h⟩) | ⟨i, h⟩)
    · exact witnessO_ne_P m q ℓ h.symm
    · exact witnessO_ne_W m q i h.symm
    · exact witnessO_ne_V m q i h.symm
  have hdisjPW : Disjoint sP sW := Finset.disjoint_left.2 fun v h1 h2 => by
    simp only [sP, sW, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
    obtain ⟨ℓ, rfl⟩ := h1; obtain ⟨i, hi⟩ := h2
    exact witnessW_ne_P m q i ℓ hi
  have hdisjPWV : Disjoint (sP ∪ sW) sV := Finset.disjoint_left.2 fun v h1 h2 => by
    simp only [sP, sW, sV, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
    obtain ⟨j, rfl⟩ := h2
    rcases h1 with ⟨ℓ, hℓ⟩ | ⟨i, hi⟩
    · exact witnessV_ne_P m q j ℓ hℓ.symm
    · exact witnessW_ne_V m q i j hi
  conv_lhs =>
    rw [huniv, Finset.prod_insert hnotU, Finset.prod_insert hnotO, Finset.prod_union hdisjPWV,
      Finset.prod_union hdisjPW]
  rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
  have hBOU : B (witnessO m q) (witnessU m q) =
      -Polynomial.C (rateOf M r (witnessU m q) (witnessO m q)) :=
    hB_off (witnessO m q) (witnessU m q) (witnessU_ne_O m q).symm (witnessU_ne_O m q).symm
  have hBUO : B (witnessU m q) (witnessO m q) = 1 := by
    simp [B, Matrix.updateRow_self]
  have hprodP : (∏ x ∈ sP, B (Equiv.swap (witnessU m q) (witnessO m q) x) x) =
      ∏ ℓ : Fin q,
        (Polynomial.X + Polynomial.C (rateOf M r (witnessP m q ℓ) (chainNext m hm q ℓ))) := by
    rw [Finset.prod_image (fun a _ b _ h => witnessP_inj m q h)]
    refine Finset.prod_congr rfl fun ℓ _ => ?_
    rw [Equiv.swap_apply_of_ne_of_ne (witnessU_ne_P m q ℓ).symm (witnessO_ne_P m q ℓ).symm,
      hB_diag _ (witnessU_ne_P m q ℓ).symm]
    congr 2
    rw [Finset.sum_eq_single (chainNext m hm q ℓ)]
    · intro w hw hne
      have hnot : (witnessP m q ℓ, w) ∉ M.edges := by
        rw [witness_mem_edges_P]; exact hne
      simp [rateOf, hnot]
    · intro hnot
      exfalso; apply hnot
      refine Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩
      intro heq
      have hmem : (witnessP m q ℓ, chainNext m hm q ℓ) ∈ M.edges :=
        (witness_mem_edges_P m hm ver q omitOpt skipCross ℓ _).2 rfl
      exact hloop _ hmem heq.symm
  have hprodW : (∏ x ∈ sW, B (Equiv.swap (witnessU m q) (witnessO m q) x) x) =
      ∏ i : Fin m, (Polynomial.X +
        Polynomial.C (∑ w ∈ Finset.univ.erase (witnessW m q i), rateOf M r (witnessW m q i) w)) := by
    rw [Finset.prod_image (fun a _ b _ h => witnessW_inj m q h)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Equiv.swap_apply_of_ne_of_ne (witnessU_ne_W m q i).symm (witnessO_ne_W m q i).symm,
      hB_diag _ (witnessU_ne_W m q i).symm]
  have hprodV : (∏ x ∈ sV, B (Equiv.swap (witnessU m q) (witnessO m q) x) x) =
      ∏ i : Fin m, (Polynomial.X +
        Polynomial.C (rateOf M r (witnessV m q i) (witnessU m q) +
          rateOf M r (witnessV m q i) (witnessO m q))) := by
    rw [Finset.prod_image (fun a _ b _ h => witnessV_inj m q h)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Equiv.swap_apply_of_ne_of_ne (witnessU_ne_V m q i).symm (witnessO_ne_V m q i).symm,
      hB_diag _ (witnessU_ne_V m q i).symm]
    congr 2
    have hU_mem : witnessU m q ∈ Finset.univ.erase (witnessV m q i) :=
      Finset.mem_erase.2 ⟨witnessU_ne_V m q i, Finset.mem_univ _⟩
    have hO_mem : witnessO m q ∈ (Finset.univ.erase (witnessV m q i)).erase (witnessU m q) :=
      Finset.mem_erase.2 ⟨(witnessU_ne_O m q).symm,
        Finset.mem_erase.2 ⟨witnessO_ne_V m q i, Finset.mem_univ _⟩⟩
    rw [← Finset.add_sum_erase _ _ hU_mem, ← Finset.add_sum_erase _ _ hO_mem]
    have hrest : ∑ w ∈ ((Finset.univ.erase (witnessV m q i)).erase (witnessU m q)).erase
        (witnessO m q), rateOf M r (witnessV m q i) w = 0 := by
      refine Finset.sum_eq_zero fun w hw => ?_
      have h1 := Finset.ne_of_mem_erase hw
      have h2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw)
      have hnot : (witnessV m q i, w) ∉ M.edges := by
        rw [witness_mem_edges_V]; rintro (rfl | ⟨rfl, -⟩)
        · exact h2 rfl
        · exact h1 rfl
      simp [rateOf, hnot]
    rw [hrest, add_zero]
  rw [hBOU, hBUO, hprodP, hprodW, hprodV, Units.val_neg, Units.val_one, neg_one_zsmul]
  ring

end LeakRemovalRange
