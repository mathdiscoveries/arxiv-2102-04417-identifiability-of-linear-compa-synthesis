/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LeakRemovalRange.WitnessGraph
public import LeakRemovalRange.Laplacian
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Ring

/-!
# The witness family: nonconstant coefficient slots

On `n = 2m + 2 + q` compartments, every coefficient of `D` below the monic `z^n` term (`deg < n`,
so `n` slots) is nonconstant, `N_U` has nonconstant coefficients in degrees `0, …, n - 2` (the
`z^{n-1}` coefficient of an off-diagonal adjugate entry vanishes), and each `N_{W_i}` with `i ≥ 2`
has nonconstant coefficients in degrees `0, …, n - 3` (its `z^{n-2}` coefficient is the absent rate
`W_i → O`). Nonconstancy of all positive-degree `D` slots and all allowed `N_U, N_{W_i}` slots is
witnessed at the in-arborescence `P_1 → ⋯ → P_q → W_1 → U → O`, `W_i → U`, `V_i → U` with unit
rates, where `D = z (z + 1)^{n-1}` and the row-`O` adjugate entries are powers of `z + 1`; the
constant denominator slot `[z^0] D` is supplied separately by `D(0) = h adj(-B)_{UU}` from
`Laplacian.lean`. Hence `#F = n + (n - 1) + (m - 1)(n - 2) = 2m² + 2m + 3 + (m + 1) q`.
-/

@[expose] public section

namespace LeakRemovalRange

open Classical

/-! ### High-degree vanishing of off-diagonal adjugate entries of `charmatrix` -/

private theorem natDegree_charmatrix_updateRow_le {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (O i k j : Fin n) :
    ((Matrix.charmatrix A).updateRow i (Pi.single O 1) k j).natDegree ≤ 1 := by
  by_cases hki : k = i
  · subst hki
    rw [Matrix.updateRow_self]
    by_cases hj : j = O
    · subst hj; simp
    · simp [Pi.single_apply, hj]
  · rw [Matrix.updateRow_ne hki]
    by_cases hkj : k = j
    · subst hkj
      rw [Matrix.charmatrix_apply_eq]
      exact le_trans (Polynomial.natDegree_sub_le _ _)
        (max_le Polynomial.natDegree_X_le (by simp))
    · rw [Matrix.charmatrix_apply_ne _ _ _ hkj]
      simp

private theorem natDegree_charmatrix_updateRow_eq_zero {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (O i k j : Fin n) (h : k = i ∨ k ≠ j) :
    ((Matrix.charmatrix A).updateRow i (Pi.single O 1) k j).natDegree = 0 := by
  by_cases hki : k = i
  · subst hki
    rw [Matrix.updateRow_self]
    by_cases hj : j = O
    · subst hj; simp
    · simp [Pi.single_apply, hj]
  · rw [Matrix.updateRow_ne hki]
    have hkj : k ≠ j := h.resolve_left hki
    rw [Matrix.charmatrix_apply_ne _ _ _ hkj]
    simp

private theorem prod_charmatrix_updateRow_eq_zero_of_ne {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (O i : Fin n) (σ : Equiv.Perm (Fin n)) (hσ : σ O ≠ i) :
    ∏ k : Fin n, (Matrix.charmatrix A).updateRow i (Pi.single O 1) (σ k) k = 0 := by
  refine Finset.prod_eq_zero (Finset.mem_univ (σ.symm i)) ?_
  rw [Equiv.apply_symm_apply, Matrix.updateRow_self]
  have hne : σ.symm i ≠ O := fun h => hσ (by rw [← h, Equiv.apply_symm_apply])
  simp [Pi.single_apply, hne]

private theorem natDegree_prod_charmatrix_le_sub {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (O i : Fin n) (σ : Equiv.Perm (Fin n))
    (S : Finset (Fin n))
    (hS : ∀ k ∈ S, ((Matrix.charmatrix A).updateRow i (Pi.single O 1) (σ k) k).natDegree = 0) :
    (∏ k : Fin n, (Matrix.charmatrix A).updateRow i (Pi.single O 1) (σ k) k).natDegree ≤
      n - S.card := by
  refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
  calc ∑ k : Fin n, ((Matrix.charmatrix A).updateRow i (Pi.single O 1) (σ k) k).natDegree
      ≤ ∑ k : Fin n, if k ∈ S then 0 else 1 := by
        refine Finset.sum_le_sum fun k _ => ?_
        by_cases hk : k ∈ S
        · rw [if_pos hk, hS k hk]
        · rw [if_neg hk]; exact natDegree_charmatrix_updateRow_le A O i (σ k) k
    _ = (Finset.univ \ S).card := by
        have h : (∑ k : Fin n, if k ∈ S then (0 : ℕ) else 1) =
            ∑ k : Fin n, if k ∉ S then (1 : ℕ) else 0 :=
          Finset.sum_congr rfl fun k _ => by by_cases hk : k ∈ S <;> simp [hk]
        rw [h, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        congr 1; ext k; simp
    _ = n - S.card := by
        have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
        rw [Finset.card_univ, Fintype.card_fin] at h
        omega

private theorem coeff_units_smul_eq_zero {R : Type*} [CommRing R] (u : ℤˣ)
    {p : Polynomial R} {d : ℕ} (hp : p.coeff d = 0) : (u • p).coeff d = 0 := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using hp
  · simp [hp]

theorem charmatrix_adjugate_coeff_sub_one {n : ℕ} {R : Type*} [CommRing R]
    (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) R) {O i : Fin n} (hOi : O ≠ i) :
    ((Matrix.charmatrix A).adjugate O i).coeff (n - 1) = 0 := by
  rw [Matrix.adjugate_apply, Matrix.det_apply, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun σ _ => coeff_units_smul_eq_zero _ ?_
  by_cases hσ : σ O = i
  · refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
    have hdeg := natDegree_prod_charmatrix_le_sub A O i σ {O, i} (fun k hk => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with hkO | hki
      · rw [hkO]
        exact natDegree_charmatrix_updateRow_eq_zero A O i (σ O) O (Or.inl hσ)
      · rw [hki]
        exact natDegree_charmatrix_updateRow_eq_zero A O i (σ i) i
          (Or.inr fun h => hOi (σ.injective (hσ.trans h.symm))))
    rw [Finset.card_pair hOi] at hdeg
    omega
  · rw [prod_charmatrix_updateRow_eq_zero_of_ne A O i σ hσ, Polynomial.coeff_zero]

theorem charmatrix_adjugate_coeff_sub_two_of_eq_zero {n : ℕ} {R : Type*} [CommRing R]
    (hn : 3 ≤ n) (A : Matrix (Fin n) (Fin n) R) {O i : Fin n} (hOi : O ≠ i) (hA : A O i = 0) :
    ((Matrix.charmatrix A).adjugate O i).coeff (n - 2) = 0 := by
  rw [Matrix.adjugate_apply, Matrix.det_apply, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun σ _ => coeff_units_smul_eq_zero _ ?_
  by_cases hσ : σ O = i
  · by_cases hσi : σ i = O
    · have hprod : ∏ k : Fin n,
          (Matrix.charmatrix A).updateRow i (Pi.single O 1) (σ k) k = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        rw [hσi, Matrix.updateRow_ne hOi, Matrix.charmatrix_apply_ne _ _ _ hOi, hA]
        simp
      rw [hprod, Polynomial.coeff_zero]
    · let u := σ.symm O
      have huO : u ≠ O := fun h => hOi (by
        have := congrArg σ h
        simpa [u, hσ] using this)
      have hui : u ≠ i := fun h => hσi (by
        have := congrArg σ h
        simpa [u] using this.symm)
      have hcard : ({O, i, u} : Finset (Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hOi, huO.symm]),
          Finset.card_pair hui.symm]
      refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
      have hdeg := natDegree_prod_charmatrix_le_sub A O i σ {O, i, u} (fun k hk => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with hkO | hki | hku
        · rw [hkO]
          exact natDegree_charmatrix_updateRow_eq_zero A O i (σ O) O (Or.inl hσ)
        · rw [hki]
          exact natDegree_charmatrix_updateRow_eq_zero A O i (σ i) i
            (Or.inr fun h => hOi (σ.injective (hσ.trans h.symm)))
        · rw [hku]
          exact natDegree_charmatrix_updateRow_eq_zero A O i (σ u) u
            (Or.inr (by simp [u, huO.symm])))
      rw [hcard] at hdeg
      omega
  · rw [prod_charmatrix_updateRow_eq_zero_of_ne A O i σ hσ, Polynomial.coeff_zero]

/-! ### Evaluation of `denomPoly`, `numPoly` and `slotPoly` -/

theorem map_denomPoly {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (M : LCM n) (r : Option M.edges → R) :
    (denomPoly M r).map f = denomPoly M (fun v => f (r v)) := by
  rw [denomPoly, denomPoly, ← Polynomial.coe_mapRingHom, RingHom.map_det,
    RingHom.mapMatrix_apply, ← compMatrix_map f M r, Matrix.charmatrix_map,
    Polynomial.coe_mapRingHom]

theorem map_numPoly {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (M : LCM n) (r : Option M.edges → R) (i : Fin n) :
    (numPoly M r i).map f = numPoly M (fun v => f (r v)) i := by
  rw [numPoly, numPoly, ← Polynomial.coe_mapRingHom, map_adjugate_apply,
    ← compMatrix_map f M r, Matrix.charmatrix_map, Polynomial.coe_mapRingHom]

theorem eval_slotPoly_none {n : ℕ} (M : LCM n) (r : Option M.edges → ℚ) (k : Fin n) :
    MvPolynomial.eval r (slotPoly M (none, k)) = (denomPoly M r).coeff k.1 := by
  show (MvPolynomial.eval r) ((denomPoly M MvPolynomial.X).coeff k.1) = _
  rw [← Polynomial.coeff_map, map_denomPoly]
  have hX : (fun v => (MvPolynomial.eval r) (MvPolynomial.X v)) = r := funext fun v => by simp
  rw [hX]

theorem eval_slotPoly_some {n : ℕ} (M : LCM n) (r : Option M.edges → ℚ)
    (i : M.inputs) (k : Fin n) :
    MvPolynomial.eval r (slotPoly M (some i, k)) = (numPoly M r i.1).coeff k.1 := by
  show (MvPolynomial.eval r) ((numPoly M MvPolynomial.X i.1).coeff k.1) = _
  rw [← Polynomial.coeff_map, map_numPoly]
  have hX : (fun v => (MvPolynomial.eval r) (MvPolynomial.X v)) = r := funext fun v => by simp
  rw [hX]

theorem eval_zero_slotPoly {n : ℕ} (M : LCM n) (hO : M.output ∉ M.inputs)
    (α : Option M.inputs × Fin n) :
    MvPolynomial.eval (0 : Option M.edges → ℚ) (slotPoly M α) = 0 := by
  have hcomp0 : compMatrix M (0 : Option M.edges → ℚ) = 0 := by
    ext a b; simp [compMatrix]
  have hchar0 : Matrix.charmatrix (0 : Matrix (Fin n) (Fin n) ℚ) =
      Matrix.diagonal (fun _ : Fin n => (Polynomial.X : Polynomial ℚ)) := by
    ext a b
    by_cases h : a = b
    · subst h; simp
    · simp [Matrix.charmatrix_apply_ne _ _ _ h, Matrix.diagonal_apply_ne _ h]
  rcases α with ⟨o, k⟩
  cases o with
  | none =>
    rw [eval_slotPoly_none, denomPoly, hcomp0, hchar0, Matrix.det_diagonal]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [Polynomial.coeff_X_pow, if_neg (Nat.ne_of_lt k.2)]
  | some i =>
    have hOi : M.output ≠ i.1 := fun h => hO (h ▸ i.2)
    rw [eval_slotPoly_some, numPoly, hcomp0, Matrix.adjugate_apply]
    have hdet0 : ((Matrix.charmatrix (0 : Matrix (Fin n) (Fin n) ℚ)).updateRow i.1
        (Pi.single M.output 1)).det = 0 := by
      refine Matrix.det_eq_zero_of_column_eq_zero i.1 fun a => ?_
      by_cases ha : a = i.1
      · subst ha
        rw [Matrix.updateRow_self]
        simp [Pi.single_apply, hOi.symm]
      · rw [Matrix.updateRow_ne ha, Matrix.charmatrix_apply_ne _ _ _ ha]
        simp
    rw [hdet0, Polynomial.coeff_zero]

theorem isNonconstant_of_eval_ne_zero {n : ℕ} (M : LCM n) (hO : M.output ∉ M.inputs)
    (α : Option M.inputs × Fin n) (r₀ : Option M.edges → ℚ)
    (hr : MvPolynomial.eval r₀ (slotPoly M α) ≠ 0) :
    IsNonconstant (slotPoly M α) := by
  intro c hc
  have h0 := eval_zero_slotPoly M hO α
  rw [hc, MvPolynomial.eval_C] at h0
  rw [hc, h0, MvPolynomial.eval_C] at hr
  exact hr rfl

/-! ### Determinant and adjugate of a rooted in-arborescence -/

private noncomputable def arborescenceMatrix {n : ℕ} (O : Fin n) (parent : Fin n → Fin n) :
    Matrix (Fin n) (Fin n) (Polynomial ℚ) :=
  fun i j =>
    if j = O then (if i = O then Polynomial.X else 0)
    else if i = j then Polynomial.X + 1
    else if i = parent j then -1
    else 0

private theorem arborescence_det {n : ℕ} (O : Fin n) (parent : Fin n → Fin n)
    (depth : Fin n → ℕ) (hstep : ∀ j, j ≠ O → depth j = depth (parent j) + 1) :
    (arborescenceMatrix O parent).det = Polynomial.X * (Polynomial.X + 1) ^ (n - 1) := by
  let Q := arborescenceMatrix O parent
  have hdet_diag : Q.det = ∏ j : Fin n, Q j j := by
    rw [Matrix.det_apply]
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
    · simp
    · intro σ _ hσ
      suffices hprod : ∏ j : Fin n, Q (σ j) j = 0 by rw [hprod, smul_zero]
      by_contra hprod
      have hne : ∀ j : Fin n, Q (σ j) j ≠ 0 :=
        fun j hj => hprod (Finset.prod_eq_zero (Finset.mem_univ j) hj)
      have hle : ∀ j : Fin n, depth (σ j) ≤ depth j := by
        intro j
        have hj := hne j
        dsimp only [Q, arborescenceMatrix] at hj
        by_cases hjO : j = O
        · rw [if_pos hjO] at hj
          by_cases hσj : σ j = O
          · rw [hσj, hjO]
          · exact absurd (if_neg hσj) hj
        · rw [if_neg hjO] at hj
          by_cases h1 : σ j = j
          · rw [h1]
          · rw [if_neg h1] at hj
            by_cases h2 : σ j = parent j
            · rw [h2]; have := hstep j hjO; omega
            · exact absurd (if_neg h2) hj
      obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, σ j₀ ≠ j₀ := by
        by_contra h
        push_neg at h
        exact hσ (Equiv.ext h)
      have hlt0 : depth (σ j₀) < depth j₀ := by
        have hj := hne j₀
        dsimp only [Q, arborescenceMatrix] at hj
        by_cases hjO : j₀ = O
        · rw [if_pos hjO] at hj
          by_cases hσj : σ j₀ = O
          · exact absurd (hσj.trans hjO.symm) hj₀
          · exact absurd (if_neg hσj) hj
        · rw [if_neg hjO, if_neg hj₀] at hj
          by_cases h2 : σ j₀ = parent j₀
          · rw [h2]; have := hstep j₀ hjO; omega
          · exact absurd (if_neg h2) hj
      have hlt := Finset.sum_lt_sum (fun j _ => hle j) ⟨j₀, Finset.mem_univ j₀, hlt0⟩
      have heq : ∑ j : Fin n, depth (σ j) = ∑ j : Fin n, depth j := Equiv.sum_comp σ depth
      omega
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hdet_diag, ← Finset.mul_prod_erase Finset.univ (fun j => Q j j) (Finset.mem_univ O)]
  have hQOO : Q O O = Polynomial.X := by simp [Q, arborescenceMatrix]
  have hQjj : ∀ j ∈ Finset.univ.erase O, Q j j = Polynomial.X + 1 := by
    intro j hj
    have hjO : j ≠ O := Finset.ne_of_mem_erase hj
    simp [Q, arborescenceMatrix, hjO]
  rw [hQOO, Finset.prod_congr rfl hQjj, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ O), Finset.card_univ, Fintype.card_fin]

private theorem arborescence_adjugate_row {n : ℕ} (O : Fin n) (parent : Fin n → Fin n)
    (depth : Fin n → ℕ) (hroot : depth O = 0)
    (hstep : ∀ j, j ≠ O → depth j = depth (parent j) + 1)
    (hbound : ∀ j, depth j ≤ n - 1) (j : Fin n) :
    (arborescenceMatrix O parent).adjugate O j = (Polynomial.X + 1) ^ (n - 1 - depth j) := by
  let Q := arborescenceMatrix O parent
  let w : Fin n → Polynomial ℚ := fun k => (Polynomial.X + 1) ^ (n - 1 - depth k)
  have hdet : Q.det = Polynomial.X * (Polynomial.X + 1) ^ (n - 1) :=
    arborescence_det O parent depth hstep
  have hdet_ne : Q.det ≠ 0 := by
    rw [hdet]
    refine mul_ne_zero Polynomial.X_ne_zero (pow_ne_zero _ fun h => ?_)
    have := congrArg (Polynomial.eval 0) h
    simp at this
  have hvec : Matrix.vecMul w Q = Q.det • Pi.single O 1 := by
    funext k
    simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases hkO : k = O
    · rw [hkO, if_pos rfl, mul_one, Finset.sum_eq_single O]
      · simp [w, hroot, Q, arborescenceMatrix, hdet]; ring
      · intro i _ hiO
        simp [Q, arborescenceMatrix, hiO]
      · intro h; exact absurd (Finset.mem_univ O) h
    · rw [if_neg hkO, mul_zero]
      have hpk : parent k ≠ k := fun h => by
        have := hstep k hkO; rw [h] at this; omega
      have hQsplit : ∀ i : Fin n, Q i k =
          (if i = k then Polynomial.X + 1 else 0) + (if i = parent k then -1 else 0) := by
        intro i
        dsimp only [Q, arborescenceMatrix]
        rw [if_neg hkO]
        by_cases hik : i = k
        · subst hik; simp [hpk.symm]
        · by_cases hip : i = parent k
          · subst hip; simp [hik]
          · simp [hik, hip]
      calc ∑ i : Fin n, w i * Q i k
          = ∑ i : Fin n, (w i * (if i = k then Polynomial.X + 1 else 0) +
              w i * (if i = parent k then -1 else 0)) := by
            refine Finset.sum_congr rfl fun i _ => by rw [hQsplit i, mul_add]
        _ = (∑ i : Fin n, w i * (if i = k then Polynomial.X + 1 else 0)) +
              ∑ i : Fin n, w i * (if i = parent k then -1 else 0) :=
            Finset.sum_add_distrib
        _ = w k * (Polynomial.X + 1) - w (parent k) := by
            simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
            ring
        _ = 0 := by
            dsimp only [w]
            have h1 : n - 1 - depth (parent k) = (n - 1 - depth k) + 1 := by
              have := hstep k hkO
              have := hbound k
              omega
            rw [h1, pow_succ]
            ring
  have hmul : Matrix.vecMul (Matrix.vecMul w Q) Q.adjugate =
      Matrix.vecMul (Q.det • Pi.single O 1) Q.adjugate := congrArg (fun v => Matrix.vecMul v Q.adjugate) hvec
  rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate] at hmul
  have h1 := congrFun hmul j
  have hL : Matrix.vecMul w (Q.det • (1 : Matrix (Fin n) (Fin n) (Polynomial ℚ))) j =
      Q.det * w j := by
    simp only [Matrix.vecMul, dotProduct]
    rw [Finset.sum_eq_single j]
    · simp [mul_comm]
    · intro i _ hij; simp [hij]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hR : Matrix.vecMul (Q.det • Pi.single O 1) Q.adjugate j = Q.det * Q.adjugate O j := by
    simp only [Matrix.vecMul, dotProduct]
    rw [Finset.sum_eq_single O]
    · simp
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_univ O) h
  rw [hL, hR] at h1
  exact (mul_left_cancel₀ hdet_ne h1).symm

/-! ### Witness in-arborescence instantiation -/

private def treeParent (m : ℕ) (hm : 1 ≤ m) (q : ℕ) (x : Fin (2 * m + 2 + q)) :
    Fin (2 * m + 2 + q) :=
  if x.1 = 1 then witnessO m q
  else if x.1 = 0 then witnessO m q
  else if x.1 < 2 * m + 2 then witnessU m q
  else if h : x.1 + 1 < 2 * m + 2 + q then ⟨x.1 + 1, h⟩
  else witnessW m q ⟨0, hm⟩

private def treeDepth (m q : ℕ) (x : Fin (2 * m + 2 + q)) : ℕ :=
  if x.1 = 1 then 0
  else if x.1 = 0 then 1
  else if x.1 < 2 * m + 2 then 2
  else 2 + (2 * m + 2 + q - x.1)

private theorem treeDepth_O (m q : ℕ) : treeDepth m q (witnessO m q) = 0 := by
  simp [treeDepth]

private theorem treeDepth_U (m q : ℕ) : treeDepth m q (witnessU m q) = 1 := by
  simp [treeDepth]

private theorem treeDepth_W (m q : ℕ) (i : Fin m) : treeDepth m q (witnessW m q i) = 2 := by
  have hi := i.2
  dsimp only [treeDepth]
  split_ifs <;> simp_all <;> omega

private theorem treeDepth_step (m : ℕ) (hm : 1 ≤ m) (q : ℕ) (j : Fin (2 * m + 2 + q))
    (hj : j ≠ witnessO m q) :
    treeDepth m q j = treeDepth m q (treeParent m hm q j) + 1 := by
  have hj1 : j.1 ≠ 1 := fun h => hj (Fin.ext h)
  have hjlt := j.2
  dsimp only [treeDepth, treeParent]
  split_ifs <;> simp_all <;> omega

private theorem treeDepth_bound (m : ℕ) (hm : 1 ≤ m) (q : ℕ) (j : Fin (2 * m + 2 + q)) :
    treeDepth m q j ≤ 2 * m + 2 + q - 1 := by
  dsimp only [treeDepth]
  split_ifs <;> omega

private theorem treeParent_mem_edges (m : ℕ) (hm : 1 ≤ m) (ver : WitnessVersion) (q : ℕ)
    (omitOpt skipCross : Finset (Fin (2 * m + 2 + q) × Fin (2 * m + 2 + q)))
    (j : Fin (2 * m + 2 + q)) (hj : j ≠ witnessO m q) :
    (j, treeParent m hm q j) ∈ (witnessModel m hm ver q omitOpt skipCross).edges := by
  refine mem_witnessModel_edges_of_fixed ?_
  rcases witness_vertex_cases m q j with rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨ℓ, rfl⟩
  · have hp : treeParent m hm q (witnessU m q) = witnessO m q := by simp [treeParent]
    rw [hp]; exact mem_witnessFixedEdges_UO m hm ver q
  · exact absurd rfl hj
  · have hi := i.2
    have hp : treeParent m hm q (witnessW m q i) = witnessU m q := by
      dsimp only [treeParent]
      split_ifs <;> simp_all <;> omega
    rw [hp]; exact mem_witnessFixedEdges_WU m hm ver q i
  · have hi := i.2
    have hp : treeParent m hm q (witnessV m q i) = witnessU m q := by
      dsimp only [treeParent]
      split_ifs <;> simp_all <;> omega
    rw [hp]; exact mem_witnessFixedEdges_VU m hm ver q i
  · cases q with
    | zero => exact ℓ.elim0
    | succ q' =>
      refine mem_witnessFixedEdges_chain ?_
      have hℓ := ℓ.2
      by_cases hlt : ℓ.1 < q'
      · have hp : treeParent m hm (q' + 1) (witnessP m (q' + 1) ℓ) =
            witnessP m (q' + 1) ⟨ℓ.1 + 1, Nat.succ_lt_succ hlt⟩ := by
          apply Fin.ext
          dsimp only [treeParent]
          split_ifs <;> simp_all <;> omega
        rw [hp]
        simp only [witnessChainEdges, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
          true_and]
        exact Or.inr (Or.inr ⟨⟨ℓ.1, hlt⟩, rfl⟩)
      · have hℓq : ℓ = ⟨q', Nat.lt_succ_self q'⟩ := Fin.ext (by dsimp; omega)
        subst hℓq
        have hp : treeParent m hm (q' + 1) (witnessP m (q' + 1) ⟨q', Nat.lt_succ_self q'⟩) =
            witnessW m (q' + 1) ⟨0, hm⟩ := by
          dsimp only [treeParent]
          split_ifs with h1 h2 h3 h4
          · simp only [witnessP_val] at h1; omega
          · simp only [witnessP_val] at h2; omega
          · simp only [witnessP_val] at h3; omega
          · simp only [witnessP_val] at h4; omega
          · rfl
        rw [hp]
        simp [witnessChainEdges]

private theorem charmatrix_arborescence_eq (m : ℕ) (hm : 1 ≤ m) (ver : WitnessVersion) (q : ℕ)
    (omitOpt skipCross : Finset (Fin (2 * m + 2 + q) × Fin (2 * m + 2 + q))) :
    let M := witnessModel m hm ver q omitOpt skipCross
    let r₀ : Option M.edges → ℚ := fun v => match v with
      | none => 0
      | some e => if e.1.1 ≠ witnessO m q ∧ e.1.2 = treeParent m hm q e.1.1 then 1 else 0
    Matrix.charmatrix (compMatrix M r₀) =
      arborescenceMatrix (witnessO m q) (treeParent m hm q) := by
  intro M r₀
  have hcomp : ∀ i j, compMatrix M r₀ i j =
      if j = witnessO m q then 0
      else (if i = treeParent m hm q j then 1 else 0) - (if i = j then 1 else 0) := by
    intro i j
    simp only [compMatrix, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have hrnone : r₀ none = 0 := rfl
    rw [hrnone, zero_mul, sub_zero]
    by_cases hjO : j = witnessO m q
    · rw [if_pos hjO]
      refine Finset.sum_eq_zero fun e _ => ?_
      by_cases he1 : e.1.1 = witnessO m q
      · simp [r₀, he1]
      · simp [edgeElemMatrix, hjO, Ne.symm he1]
    · rw [if_neg hjO]
      let ej : M.edges := ⟨(j, treeParent m hm q j), treeParent_mem_edges m hm ver q omitOpt skipCross j hjO⟩
      rw [Finset.sum_eq_single ej]
      · simp [r₀, ej, hjO, edgeElemMatrix]
      · intro e _ hene
        by_cases h1 : j = e.1.1
        · have h2 : e.1.2 ≠ treeParent m hm q j := fun h => hene (Subtype.ext (Prod.ext h1.symm h))
          simp [r₀, ← h1, hjO, h2]
        · simp [edgeElemMatrix, h1]
      · intro h; exact absurd (Finset.mem_univ ej) h
  ext i j
  by_cases hjO : j = witnessO m q
  · subst hjO
    by_cases hiO : i = witnessO m q
    · subst hiO
      rw [Matrix.charmatrix_apply_eq, hcomp]
      simp [arborescenceMatrix]
    · rw [Matrix.charmatrix_apply_ne _ _ _ hiO, hcomp]
      simp [arborescenceMatrix, hiO]
  · have hpne : treeParent m hm q j ≠ j := fun h => by
      have := treeDepth_step m hm q j hjO
      rw [h] at this; omega
    by_cases hij : i = j
    · subst hij
      rw [Matrix.charmatrix_apply_eq, hcomp]
      simp [arborescenceMatrix, hjO, hpne.symm, sub_neg_eq_add]
    · rw [Matrix.charmatrix_apply_ne _ _ _ hij, hcomp]
      by_cases hip : i = treeParent m hm q j
      · subst hip
        simp [arborescenceMatrix, hjO, hij]
      · simp [arborescenceMatrix, hjO, hij, hip]

/-! ### Exact characterization and count of `parentSlots` -/

private theorem card_fin_lt (n k : ℕ) (hk : k ≤ n) :
    ((Finset.univ : Finset (Fin n)).filter fun r => r.1 < k).card = k := by
  have heq : (Finset.univ : Finset (Fin n)).filter (fun r => r.1 < k) =
      (Finset.univ : Finset (Fin k)).image fun i => ⟨i.1, lt_of_lt_of_le i.2 hk⟩ := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hr; exact ⟨⟨r.1, hr⟩, rfl⟩
    · rintro ⟨i, rfl⟩; exact i.2
  have hinj : Function.Injective (fun i : Fin k => (⟨i.1, lt_of_lt_of_le i.2 hk⟩ : Fin n)) :=
    fun a b h => Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
  rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

private theorem witnessSlots_arith (m q : ℕ) (hm : 1 ≤ m) :
    1 * (2 * m + 2 + q) + 1 * (2 * m + 2 + q - 1) +
      (m - 1) * (2 * m + 2 + q - 2) =
    2 * m ^ 2 + 2 * m + 3 + (m + 1) * q := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have h1 : 2 * (m' + 1) + 2 + q - 1 = 2 * m' + 3 + q := by omega
  have h2 : 2 * (m' + 1) + 2 + q - 2 = 2 * m' + 2 + q := by omega
  rw [Nat.add_sub_cancel, h1, h2]
  ring

theorem witnessModel_parentSlots_card (m : ℕ) (hm : 1 ≤ m) (ver : WitnessVersion) (q : ℕ)
    (omitOpt skipCross : Finset (Fin (2 * m + 2 + q) × Fin (2 * m + 2 + q))) :
    (parentSlots (witnessModel m hm ver q omitOpt skipCross)).card =
      2 * m ^ 2 + 2 * m + 3 + (m + 1) * q := by
  let n := 2 * m + 2 + q
  let M := witnessModel m hm ver q omitOpt skipCross
  have hvalid : IsValidLCM M := witnessModel_isValidLCM m hm ver q omitOpt skipCross
  have hO : M.output ∉ M.inputs := witnessModel_output_not_mem_inputs m hm ver q omitOpt skipCross
  have hUmem : witnessU m q ∈ M.inputs := Finset.mem_insert_self _ _
  have hWmem : ∀ i : Fin m, 0 < i.1 → witnessW m q i ∈ M.inputs := fun i hi => by
    simp only [M, witnessModel, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact Or.inr ⟨i, hi, rfl⟩
  let r₀ : Option M.edges → ℚ := fun v => match v with
    | none => 0
    | some e => if e.1.1 ≠ witnessO m q ∧ e.1.2 = treeParent m hm q e.1.1 then 1 else 0
  have hchar : Matrix.charmatrix (compMatrix M r₀) =
      arborescenceMatrix (witnessO m q) (treeParent m hm q) :=
    charmatrix_arborescence_eq m hm ver q omitOpt skipCross
  have hdenom : denomPoly M r₀ = Polynomial.X * (Polynomial.X + 1) ^ (n - 1) := by
    rw [denomPoly, hchar]
    exact arborescence_det (witnessO m q) (treeParent m hm q) (treeDepth m q)
      (treeDepth_step m hm q)
  have hnum : ∀ j : Fin n, numPoly M r₀ j = (Polynomial.X + 1) ^ (n - 1 - treeDepth m q j) := by
    intro j
    rw [numPoly, hchar]
    exact arborescence_adjugate_row (witnessO m q) (treeParent m hm q) (treeDepth m q)
      (treeDepth_O m q) (treeDepth_step m hm q) (treeDepth_bound m hm q) j
  let A0 : Finset (Option M.inputs × Fin n) :=
    ({none} : Finset (Option M.inputs)) ×ˢ (Finset.univ : Finset (Fin n))
  let A1 : Finset (Option M.inputs × Fin n) :=
    ({some ⟨witnessU m q, hUmem⟩} : Finset (Option M.inputs)) ×ˢ
      ((Finset.univ : Finset (Fin n)).filter fun r => r.1 < n - 1)
  let Widx : Finset (Fin m) := (Finset.univ : Finset (Fin m)).filter fun i => 0 < i.1
  let fW : {x // x ∈ Widx} → Option M.inputs :=
    fun a => some ⟨witnessW m q a.1, hWmem a.1 ((Finset.mem_filter (p := fun j : Fin m => 0 < j.1)).mp a.2).2⟩
  let Wpos : Finset (Option M.inputs) := Widx.attach.image fW
  let A2 : Finset (Option M.inputs × Fin n) :=
    Wpos ×ˢ ((Finset.univ : Finset (Fin n)).filter fun r => r.1 < n - 2)
  have hslots : parentSlots M = A0 ∪ A1 ∪ A2 := by
    ext ⟨o, r⟩
    have hrlt_n : r.1 < n := r.2
    simp only [Finset.mem_union, A0, A1, A2, Wpos, Finset.mem_product, Finset.mem_singleton,
      Finset.mem_univ, and_true, Finset.mem_filter, Finset.mem_image, Finset.mem_attach,
      true_and]
    cases o with
    | none =>
      have hmem : ((none, r) : Option M.inputs × Fin n) ∈ parentSlots M := by
        by_cases hr0 : r.1 = 0
        · have hr : r = ⟨0, by omega⟩ := Fin.ext hr0
          rw [hr]
          exact none_zero_mem_parentSlots hvalid (by omega)
        · simp only [parentSlots, Finset.mem_filter, Finset.mem_univ, true_and]
          refine isNonconstant_of_eval_ne_zero M hO (none, r) r₀ ?_
          rw [eval_slotPoly_none, hdenom]
          have hr1 : r.1 = (r.1 - 1) + 1 := by omega
          rw [hr1, Polynomial.coeff_X_mul, Polynomial.coeff_X_add_one_pow]
          exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
      simp [hmem]
    | some u =>
      have hu : u.1 = witnessU m q ∨ ∃ i : Fin m, 0 < i.1 ∧ u.1 = witnessW m q i := by
        have hmem := u.2
        simp only [M, witnessModel, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and] at hmem
        rcases hmem with h | ⟨i, hi, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨i, hi, h.symm⟩
      rcases hu with huU | ⟨i, hi, huW⟩
      · have hu_eq : u = ⟨witnessU m q, hUmem⟩ := Subtype.ext huU
        subst hu_eq
        have hnotW : ¬ ∃ a : {x // x ∈ Widx}, fW a = some ⟨witnessU m q, hUmem⟩ := by
          rintro ⟨a, ha⟩
          exact witnessU_ne_W m q a.1 (congrArg Subtype.val (Option.some.inj ha)).symm
        simp only [reduceCtorEq, false_or, true_and, hnotW, false_and, or_false]
        simp only [parentSlots, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hnc
          by_contra hge
          have hr_eq : r.1 = n - 1 := by omega
          have h0 : slotPoly M (some ⟨witnessU m q, hUmem⟩, r) = MvPolynomial.C 0 := by
            rw [map_zero]
            show (numPoly M MvPolynomial.X (witnessU m q)).coeff r.1 = 0
            rw [hr_eq, numPoly]
            exact charmatrix_adjugate_coeff_sub_one (by omega) _ (witnessU_ne_O m q).symm
          exact hnc 0 h0
        · intro hrlt
          refine isNonconstant_of_eval_ne_zero M hO (some ⟨witnessU m q, hUmem⟩, r) r₀ ?_
          rw [eval_slotPoly_some, hnum, treeDepth_U, Polynomial.coeff_X_add_one_pow]
          exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
      · have hu_eq : u = ⟨witnessW m q i, hWmem i hi⟩ := Subtype.ext huW
        subst hu_eq
        have hnotU : (some ⟨witnessW m q i, hWmem i hi⟩ : Option M.inputs) ≠
            some ⟨witnessU m q, hUmem⟩ := fun h =>
          witnessU_ne_W m q i (congrArg Subtype.val (Option.some.inj h)).symm
        have hinW : ∃ a : {x // x ∈ Widx}, fW a = some ⟨witnessW m q i, hWmem i hi⟩ :=
          ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩, rfl⟩
        simp only [reduceCtorEq, false_or, hnotU, false_and, hinW, true_and]
        simp only [parentSlots, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hnc
          by_contra hge
          have hcases : r.1 = n - 1 ∨ r.1 = n - 2 := by omega
          rcases hcases with hr1 | hr2
          · have h0 : slotPoly M (some ⟨witnessW m q i, hWmem i hi⟩, r) = MvPolynomial.C 0 := by
              rw [map_zero]
              show (numPoly M MvPolynomial.X (witnessW m q i)).coeff r.1 = 0
              rw [hr1, numPoly]
              exact charmatrix_adjugate_coeff_sub_one (by omega) _ (witnessO_ne_W m q i)
            exact hnc 0 h0
          · have hAO : compMatrix M (MvPolynomial.X : Option M.edges → MvPolynomial (Option M.edges) ℚ)
                (witnessO m q) (witnessW m q i) = 0 := by
              simp only [compMatrix, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply,
                smul_eq_mul]
              have hleak : leakElemMatrix M.leak (witnessO m q) (witnessW m q i) =
                  (0 : MvPolynomial (Option M.edges) ℚ) := by
                change leakElemMatrix (witnessU m q) (witnessO m q) (witnessW m q i) = 0
                simp [leakElemMatrix, (witnessU_ne_O m q).symm]
              rw [hleak, mul_zero, sub_zero]
              refine Finset.sum_eq_zero fun e _ => ?_
              have hnot : e.1 ≠ (witnessW m q i, witnessO m q) := fun h =>
                witnessModel_not_mem_WO m hm ver q omitOpt skipCross i (h ▸ e.2)
              have hedge : edgeElemMatrix e.1 (witnessO m q) (witnessW m q i) =
                  (0 : MvPolynomial (Option M.edges) ℚ) := by
                simp only [edgeElemMatrix]
                by_cases h1 : witnessW m q i = e.1.1
                · have h2 : witnessO m q ≠ e.1.2 := fun h => hnot (Prod.ext h1.symm h.symm)
                  rw [if_pos h1, if_neg h2, ← h1, if_neg (witnessO_ne_W m q i), sub_self]
                · rw [if_neg h1]
              rw [hedge, mul_zero]
            have h0 : slotPoly M (some ⟨witnessW m q i, hWmem i hi⟩, r) = MvPolynomial.C 0 := by
              rw [map_zero]
              show (numPoly M MvPolynomial.X (witnessW m q i)).coeff r.1 = 0
              rw [hr2, numPoly]
              exact charmatrix_adjugate_coeff_sub_two_of_eq_zero (by omega) _
                (witnessO_ne_W m q i) hAO
            exact hnc 0 h0
        · intro hrlt
          refine isNonconstant_of_eval_ne_zero M hO (some ⟨witnessW m q i, hWmem i hi⟩, r) r₀ ?_
          rw [eval_slotPoly_some, hnum, treeDepth_W, Polynomial.coeff_X_add_one_pow]
          exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
  have hd01 : Disjoint A0 A1 := by
    rw [Finset.disjoint_left]
    intro α h0 h1
    simp only [A0, A1, Finset.mem_product, Finset.mem_singleton] at h0 h1
    rw [h0.1] at h1
    exact Option.some_ne_none _ h1.1.symm
  have hd012 : Disjoint (A0 ∪ A1) A2 := by
    rw [Finset.disjoint_right]
    intro α h2 h01
    simp only [A2, Wpos, Finset.mem_product, Finset.mem_image, Finset.mem_attach, true_and] at h2
    rcases h2.1 with ⟨a, ha⟩
    dsimp only [fW] at ha
    simp only [Finset.mem_union, A0, A1, Finset.mem_product, Finset.mem_singleton] at h01
    rcases h01 with h0 | h1
    · rw [← ha] at h0; exact Option.some_ne_none _ h0.1
    · rw [← ha] at h1
      exact witnessU_ne_W m q a.1 (congrArg Subtype.val (Option.some.inj h1.1)).symm
  have hfW_inj : Function.Injective fW := fun a b h =>
    Subtype.ext (witnessW_injective m q (congrArg Subtype.val (Option.some.inj h)))
  have hWpos_card : Wpos.card = m - 1 := by
    dsimp only [Wpos]
    rw [Finset.card_image_of_injective _ hfW_inj, Finset.card_attach]
    exact card_fin_pos m
  change (parentSlots M).card = _
  rw [hslots, Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01]
  dsimp only [A0, A1, A2]
  rw [Finset.card_product, Finset.card_product, Finset.card_product,
    Finset.card_singleton, Finset.card_singleton, Finset.card_univ, Fintype.card_fin,
    card_fin_lt n (n - 1) (by omega), card_fin_lt n (n - 2) (by omega), hWpos_card]
  exact witnessSlots_arith m q hm

end LeakRemovalRange
