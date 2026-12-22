/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LeakRemovalRange.Defs
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Algebra of compartmental matrices

Column sums, the leak decomposition, constancy of adjugate rows for column-sum-zero
matrices, the constant coefficients `D(0) = h · adj(-B)_{ℓℓ}` and `N_i(0) = adj(-A)_{O,i}`,
affineness of every coefficient slot in the leak rate `h`, and the nonconstant slots
`(none, 0)` and `(some i, 0)`.
-/

@[expose] public section

namespace LeakRemovalRange

open MvPolynomial

variable {n : ℕ}

/-- Rates with the leak rate replaced by zero. -/
def zeroLeak {σ R : Type*} [Zero R] (r : Option σ → R) : Option σ → R :=
  Option.elim' 0 (fun e => r (some e))

/-- Symbolic leakless compartmental matrix `B(k)` over `ℚ[k]`. -/
noncomputable def leaklessMatrix (M : LCM n) :
    Matrix (Fin n) (Fin n) (MvPolynomial M.edges ℚ) :=
  compMatrix M (Option.elim' 0 X)

/-! ### Basic simp lemmas -/

@[simp] theorem zeroLeak_none {σ R : Type*} [Zero R] (r : Option σ → R) :
    zeroLeak r none = 0 := rfl

@[simp] theorem zeroLeak_some {σ R : Type*} [Zero R] (r : Option σ → R) (e : σ) :
    zeroLeak r (some e) = r (some e) := rfl

@[simp] theorem setLeakZero_X_none (M : LCM n) : setLeakZero M (X none) = 0 := by
  simp [setLeakZero]

@[simp] theorem setLeakZero_X_some (M : LCM n) (e : M.edges) :
    setLeakZero M (X (some e)) = X e := by
  simp [setLeakZero]

@[simp] theorem setLeakZero_C (M : LCM n) (c : ℚ) : setLeakZero M (C c) = C c := by
  simp [setLeakZero]

/-- The inclusion `ℚ[k] → ℚ[h, k]`. -/
noncomputable def liftEdge (M : LCM n) :
    MvPolynomial M.edges ℚ →+* MvPolynomial (Option M.edges) ℚ :=
  (rename some).toRingHom

@[simp] theorem liftEdge_apply (M : LCM n) (p : MvPolynomial M.edges ℚ) :
    liftEdge M p = rename some p := rfl

/-! ### Elementary matrices -/

theorem map_edgeElemMatrix {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (e : Fin n × Fin n) (i j : Fin n) :
    f (edgeElemMatrix e i j) = edgeElemMatrix e i j := by
  simp only [edgeElemMatrix]
  split_ifs <;> simp

theorem map_leakElemMatrix {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (ℓ i j : Fin n) :
    f (leakElemMatrix ℓ i j) = leakElemMatrix ℓ i j := by
  simp only [leakElemMatrix]
  split_ifs <;> simp

theorem sum_edgeElemMatrix_col {R : Type*} [Ring R] (e : Fin n × Fin n) (j : Fin n) :
    ∑ i, (edgeElemMatrix e i j : R) = 0 := by
  by_cases h : j = e.1
  · simp [edgeElemMatrix, h, Finset.sum_sub_distrib]
  · simp [edgeElemMatrix, h]

theorem sum_leakElemMatrix_col {R : Type*} [Ring R] (ℓ j : Fin n) :
    ∑ i, (leakElemMatrix ℓ i j : R) = if j = ℓ then 1 else 0 := by
  by_cases h : j = ℓ
  · simp [leakElemMatrix, h]
  · simp [leakElemMatrix, h]

theorem compMatrix_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (M : LCM n)
    (r : Option M.edges → R) :
    (compMatrix M r).map f = compMatrix M (fun v => f (r v)) := by
  ext i j
  simp only [compMatrix, Matrix.map_apply, Matrix.sub_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, map_sub, map_sum, map_mul, map_edgeElemMatrix,
    map_leakElemMatrix]

theorem colSum_compMatrix {R : Type*} [CommRing R] (M : LCM n) (r : Option M.edges → R)
    (j : Fin n) :
    ∑ i, compMatrix M r i j = -(if j = M.leak then r none else 0) := by
  simp only [compMatrix, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, sum_edgeElemMatrix_col, mul_zero, Finset.sum_const_zero,
    sum_leakElemMatrix_col, zero_sub]
  split_ifs <;> simp

theorem compMatrix_eq_zeroLeak_sub {R : Type*} [CommRing R] (M : LCM n)
    (r : Option M.edges → R) :
    compMatrix M r = compMatrix M (zeroLeak r) - r none • leakElemMatrix M.leak := by
  simp only [compMatrix, zeroLeak_none, zeroLeak_some, zero_smul, sub_zero]

theorem compMatrix_map_setLeakZero (M : LCM n) :
    (compMatrix M X).map (setLeakZero M) = leaklessMatrix M := by
  rw [compMatrix_map, leaklessMatrix]
  congr 1
  funext v
  cases v <;> simp

/-- Adjugate rows of a matrix with zero column sums are constant. -/
theorem adjugate_apply_eq_of_colSum_zero {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (hA : ∀ j, ∑ i, A i j = 0) (a i i' : Fin n) :
    A.adjugate a i = A.adjugate a i' := by
  by_cases h : i = i'
  · rw [h]
  rw [Matrix.adjugate_apply, Matrix.adjugate_apply]
  obtain ⟨C, hC⟩ : ∃ C : Matrix (Fin n) (Fin n) R, C = A.updateRow i' (Pi.single a 1) :=
    ⟨_, rfl⟩
  have h1 : ∑ k, A k = 0 := by
    funext j
    refine (Finset.sum_apply (M := fun _ => R) j Finset.univ (fun k => A k)).trans ?_
    exact hA j
  have hsum : ∑ k, C k = Pi.single a 1 + (-1 : R) • A i' := by
    have h4 : ∑ k ∈ Finset.univ.erase i', C k = ∑ k ∈ Finset.univ.erase i', A k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hC, Matrix.updateRow_ne (Finset.ne_of_mem_erase hk)]
    have h6 : ∑ k ∈ Finset.univ.erase i', A k = -A i' := by
      rw [eq_neg_iff_add_eq_zero, add_comm, Finset.add_sum_erase Finset.univ A
        (Finset.mem_univ i')]
      exact h1
    rw [← Finset.add_sum_erase Finset.univ C (Finset.mem_univ i'), h4, h6, hC,
      Matrix.updateRow_self, neg_one_smul]
  have hz : (C.updateRow i (Pi.single a 1)).det = 0 := by
    refine Matrix.det_zero_of_row_eq h ?_
    rw [Matrix.updateRow_self, Matrix.updateRow_ne (Ne.symm h), hC, Matrix.updateRow_self]
  have hperm : C.updateRow i (A i') =
      (A.updateRow i (Pi.single a 1)).submatrix (Equiv.swap i i') id := by
    rw [hC]
    ext k j
    simp only [Matrix.submatrix_apply, id_eq]
    by_cases hki : k = i
    · rw [hki, Matrix.updateRow_self, Equiv.swap_apply_left, Matrix.updateRow_ne (Ne.symm h)]
    · by_cases hki' : k = i'
      · rw [hki', Matrix.updateRow_ne (Ne.symm h), Matrix.updateRow_self,
          Equiv.swap_apply_right, Matrix.updateRow_self]
      · rw [Matrix.updateRow_ne hki, Matrix.updateRow_ne hki',
          Equiv.swap_apply_of_ne_of_ne hki hki', Matrix.updateRow_ne hki]
  have key := Matrix.det_updateRow_sum C i (fun _ => (1 : R))
  simp only [one_smul] at key
  rw [hsum, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, hz, hperm,
    Matrix.det_permute, Equiv.Perm.sign_swap h] at key
  rw [← hC, ← key]
  simp

/-! ### Constant coefficients -/

theorem map_adjugate_apply {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    f (A.adjugate i j) = (A.map f).adjugate i j := by
  exact congrFun (congrFun (f.map_adjugate A) i) j

theorem charmatrix_map_evalRingHom_zero {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) :
    (Matrix.charmatrix A).map (Polynomial.evalRingHom 0) = -A := by
  ext i j
  by_cases h : i = j
  · subst h
    simp
  · simp [Matrix.charmatrix_apply_ne A i j h]

theorem denomPoly_coeff_zero {R : Type*} [CommRing R] (M : LCM n) (r : Option M.edges → R) :
    (denomPoly M r).coeff 0 = (-compMatrix M r).det := by
  rw [Polynomial.coeff_zero_eq_eval_zero, denomPoly, ← Polynomial.coe_evalRingHom,
    RingHom.map_det, RingHom.mapMatrix_apply, charmatrix_map_evalRingHom_zero]

theorem numPoly_coeff_zero {R : Type*} [CommRing R] (M : LCM n) (r : Option M.edges → R)
    (i : Fin n) :
    (numPoly M r i).coeff 0 = (-compMatrix M r).adjugate M.output i := by
  rw [Polynomial.coeff_zero_eq_eval_zero, numPoly, ← Polynomial.coe_evalRingHom,
    map_adjugate_apply, charmatrix_map_evalRingHom_zero]

theorem det_eq_zero_of_colSum_zero {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R)
    (hA : ∀ j, ∑ i, A i j = 0) (i₀ : Fin n) : A.det = 0 := by
  have h1 : ∑ k, A k = 0 := by
    funext j
    refine (Finset.sum_apply (M := fun _ => R) j Finset.univ (fun k => A k)).trans ?_
    exact hA j
  have := Matrix.det_updateRow_sum A i₀ (fun _ => (1 : R))
  simp only [one_smul] at this
  rw [← this, h1]
  exact Matrix.det_eq_zero_of_row_eq_zero i₀ (fun j => by simp)

theorem leakElem_add_eq_updateRow {R : Type*} [CommRing R] (Q : Matrix (Fin n) (Fin n) R)
    (ℓ : Fin n) (c : R) :
    Q + c • leakElemMatrix ℓ = Q.updateRow ℓ (Q ℓ + c • Pi.single ℓ 1) := by
  ext i j
  by_cases hi : i = ℓ
  · rw [hi, Matrix.updateRow_self]
    by_cases hj : j = ℓ
    · rw [hj]
      simp [leakElemMatrix]
    · simp [leakElemMatrix, hj]
  · rw [Matrix.updateRow_ne hi]
    simp [leakElemMatrix, hi]

theorem det_add_smul_leakElemMatrix {R : Type*} [CommRing R] (Q : Matrix (Fin n) (Fin n) R)
    (ℓ : Fin n) (c : R) :
    (Q + c • leakElemMatrix ℓ).det = Q.det + c * (Q.updateRow ℓ (Pi.single ℓ 1)).det := by
  rw [leakElem_add_eq_updateRow, Matrix.det_updateRow_add, Matrix.updateRow_eq_self,
    Matrix.det_updateRow_smul]

/-- Equation (1): `D(0) = h · adj(-B)_{ℓℓ}`. -/
theorem denomPoly_coeff_zero_eq_mul {R : Type*} [CommRing R] (M : LCM n)
    (r : Option M.edges → R) :
    (denomPoly M r).coeff 0 =
      r none * (-compMatrix M (zeroLeak r)).adjugate M.leak M.leak := by
  have hsplit : -compMatrix M r =
      -compMatrix M (zeroLeak r) + r none • leakElemMatrix M.leak := by
    rw [compMatrix_eq_zeroLeak_sub M r]
    abel
  have hB : ∀ j, ∑ i, (-compMatrix M (zeroLeak r)) i j = 0 := by
    intro j
    simp only [Matrix.neg_apply, Finset.sum_neg_distrib, colSum_compMatrix, zeroLeak_none,
      ite_self, neg_zero]
  rw [denomPoly_coeff_zero, hsplit, det_add_smul_leakElemMatrix,
    det_eq_zero_of_colSum_zero _ hB M.leak, zero_add, Matrix.adjugate_apply]

theorem setLeakZero_pderiv_some (M : LCM n) (P : MvPolynomial (Option M.edges) ℚ)
    (e : M.edges) :
    setLeakZero M (pderiv (some e) P) = pderiv e (setLeakZero M P) := by
  have hX : ∀ v : Option M.edges,
      setLeakZero M (pderiv (some e) (X v)) = pderiv e (setLeakZero M (X v)) := by
    intro v
    cases v with
    | none =>
      rw [pderiv_X_of_ne (Option.some_ne_none e).symm, map_zero, setLeakZero_X_none, map_zero]
    | some f =>
      by_cases hf : f = e
      · subst hf
        rw [pderiv_X_self, map_one, setLeakZero_X_some, pderiv_X_self]
      · have hf' : some f ≠ some e := fun h => hf (Option.some_injective _ h)
        rw [pderiv_X_of_ne hf', map_zero, setLeakZero_X_some, pderiv_X_of_ne hf]
  induction P using MvPolynomial.induction_on with
  | C a => rw [pderiv_C, map_zero, setLeakZero_C, pderiv_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v h => simp only [pderiv_mul, map_add, map_mul, h, hX]

/-! ### Affineness in the leak rate -/

theorem setLeakZero_rename_some (M : LCM n) (p : MvPolynomial M.edges ℚ) :
    setLeakZero M (rename some p) = p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [rename_C, setLeakZero_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p e h => simp only [map_mul, h, rename_X, setLeakZero_X_some]

theorem pderiv_none_rename_some {σ : Type*} (q : MvPolynomial σ ℚ) :
    pderiv none (rename some q) = 0 := by
  induction q using MvPolynomial.induction_on with
  | C a => rw [rename_C, pderiv_C]
  | add p q hp hq => simp only [map_add, hp, hq, add_zero]
  | mul_X p e h =>
    rw [map_mul, rename_X, pderiv_mul, h, pderiv_X_of_ne (Option.some_ne_none e), zero_mul,
      mul_zero, add_zero]

theorem charmatrix_sub_smul_leakElemMatrix {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (c : R) (ℓ : Fin n) :
    Matrix.charmatrix (A - c • leakElemMatrix ℓ) =
      Matrix.charmatrix A + Polynomial.C c • leakElemMatrix ℓ := by
  have hL : (Polynomial.C : R →+* Polynomial R).mapMatrix (c • leakElemMatrix ℓ) =
      Polynomial.C c • leakElemMatrix ℓ := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
      map_mul, leakElemMatrix]
    split_ifs <;> simp
  rw [Matrix.charmatrix, Matrix.charmatrix, map_sub, hL]
  abel

theorem comp_single_one {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (O : Fin n) :
    (f ∘ Pi.single O (1 : R)) = Pi.single O 1 := by
  funext k
  by_cases h : k = O
  · subst h
    simp
  · simp [h]

theorem det_map_add_smul_leakElemMatrix {K K' : Type*} [CommRing K] [CommRing K']
    (f : K →+* K') (N : Matrix (Fin n) (Fin n) K) (c : K') (ℓ : Fin n) :
    (N.map f + c • leakElemMatrix ℓ).det =
      f N.det + c * f (N.updateRow ℓ (Pi.single ℓ 1)).det := by
  rw [det_add_smul_leakElemMatrix, RingHom.map_det, RingHom.map_det]
  simp only [RingHom.mapMatrix_apply, Matrix.map_updateRow, comp_single_one]

theorem updateRow_add_smul_leakElemMatrix_self {R : Type*} [CommRing R]
    (Q : Matrix (Fin n) (Fin n) R) (c : R) (ℓ : Fin n) (v : Fin n → R) :
    (Q + c • leakElemMatrix ℓ).updateRow ℓ v = Q.updateRow ℓ v := by
  ext i j
  by_cases hi : i = ℓ
  · rw [hi, Matrix.updateRow_self, Matrix.updateRow_self]
  · rw [Matrix.updateRow_ne hi, Matrix.updateRow_ne hi]
    simp [leakElemMatrix, hi]

theorem updateRow_add_smul_leakElemMatrix_ne {R : Type*} [CommRing R]
    (Q : Matrix (Fin n) (Fin n) R) (c : R) (ℓ i : Fin n) (hi : i ≠ ℓ) (v : Fin n → R) :
    (Q + c • leakElemMatrix ℓ).updateRow i v = Q.updateRow i v + c • leakElemMatrix ℓ := by
  ext k j
  by_cases hk : k = i
  · rw [hk]
    simp [Matrix.updateRow_self, leakElemMatrix, hi]
  · simp [Matrix.updateRow_ne hk]

theorem adjugate_map_add_smul_leakElemMatrix {K K' : Type*} [CommRing K] [CommRing K']
    (f : K →+* K') (N : Matrix (Fin n) (Fin n) K) (c : K') (ℓ O i : Fin n) :
    ∃ a b : K, (N.map f + c • leakElemMatrix ℓ).adjugate O i = f a + c * f b := by
  rw [Matrix.adjugate_apply]
  by_cases hi : i = ℓ
  · rw [hi, updateRow_add_smul_leakElemMatrix_self]
    refine ⟨(N.updateRow ℓ (Pi.single O 1)).det, 0, ?_⟩
    rw [map_zero, mul_zero, add_zero, RingHom.map_det, RingHom.mapMatrix_apply,
      Matrix.map_updateRow, comp_single_one]
  · rw [updateRow_add_smul_leakElemMatrix_ne _ _ _ _ hi]
    refine ⟨(N.updateRow i (Pi.single O 1)).det,
      ((N.updateRow i (Pi.single O 1)).updateRow ℓ (Pi.single ℓ 1)).det, ?_⟩
    rw [← comp_single_one f O, ← Matrix.map_updateRow, det_map_add_smul_leakElemMatrix]

theorem zeroLeak_X_eq (M : LCM n) :
    zeroLeak (X : Option M.edges → MvPolynomial (Option M.edges) ℚ) =
      fun v => liftEdge M (Option.elim' 0 X v) := by
  funext v
  cases v <;> simp [zeroLeak]

theorem compMatrix_zeroLeak_X (M : LCM n) :
    compMatrix M (zeroLeak (X : Option M.edges → MvPolynomial (Option M.edges) ℚ)) =
      (leaklessMatrix M).map (liftEdge M) := by
  rw [zeroLeak_X_eq, leaklessMatrix, compMatrix_map]

theorem compMatrix_X_eq (M : LCM n) :
    compMatrix M (X : Option M.edges → MvPolynomial (Option M.edges) ℚ) =
      (leaklessMatrix M).map (liftEdge M) -
        (X none : MvPolynomial (Option M.edges) ℚ) • leakElemMatrix M.leak := by
  rw [← compMatrix_zeroLeak_X]
  exact compMatrix_eq_zeroLeak_sub M X

theorem charmatrix_compMatrix_X (M : LCM n) :
    Matrix.charmatrix (compMatrix M (X : Option M.edges → MvPolynomial (Option M.edges) ℚ)) =
      (Matrix.charmatrix (leaklessMatrix M)).map (Polynomial.mapRingHom (liftEdge M)) +
        Polynomial.C (X none : MvPolynomial (Option M.edges) ℚ) • leakElemMatrix M.leak := by
  rw [compMatrix_X_eq, charmatrix_sub_smul_leakElemMatrix, Matrix.charmatrix_map,
    Polynomial.coe_mapRingHom]

theorem eq_affine_of_eq (M : LCM n) (P : MvPolynomial (Option M.edges) ℚ)
    (a b : MvPolynomial M.edges ℚ) (h : P = rename some a + X none * rename some b) :
    P = rename some (setLeakZero M P) +
      X none * rename some (setLeakZero M (pderiv none P)) := by
  have h1 : setLeakZero M P = a := by
    rw [h, map_add, map_mul, setLeakZero_rename_some, setLeakZero_X_none, zero_mul, add_zero]
  have h2 : pderiv none P = rename some b := by
    rw [h, map_add, pderiv_none_rename_some, zero_add, pderiv_mul, pderiv_X_self,
      pderiv_none_rename_some, mul_zero, add_zero, one_mul]
  rw [h1, h2, setLeakZero_rename_some]
  exact h

theorem slotPoly_exists_affine (M : LCM n) (α : Option M.inputs × Fin n) :
    ∃ a b : MvPolynomial M.edges ℚ,
      slotPoly M α = rename some a + X none * rename some b := by
  have key : ∀ p : Polynomial (MvPolynomial (Option M.edges) ℚ),
      (∃ a b : Polynomial (MvPolynomial M.edges ℚ),
        p = Polynomial.mapRingHom (liftEdge M) a +
          Polynomial.C (X none) * Polynomial.mapRingHom (liftEdge M) b) →
      ∀ r : ℕ, ∃ a b : MvPolynomial M.edges ℚ,
        p.coeff r = rename some a + X none * rename some b := by
    rintro p ⟨a, b, rfl⟩ r
    refine ⟨a.coeff r, b.coeff r, ?_⟩
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coe_mapRingHom,
      Polynomial.coeff_map, liftEdge_apply]
  obtain ⟨o, r⟩ := α
  cases o with
  | none =>
    have h := det_map_add_smul_leakElemMatrix (Polynomial.mapRingHom (liftEdge M))
      (Matrix.charmatrix (leaklessMatrix M))
      (Polynomial.C (X none : MvPolynomial (Option M.edges) ℚ)) M.leak
    rw [← charmatrix_compMatrix_X] at h
    exact key _ ⟨_, _, h⟩ r.1
  | some i =>
    obtain ⟨a, b, h⟩ := adjugate_map_add_smul_leakElemMatrix
      (Polynomial.mapRingHom (liftEdge M)) (Matrix.charmatrix (leaklessMatrix M))
      (Polynomial.C (X none : MvPolynomial (Option M.edges) ℚ)) M.leak M.output i.1
    rw [← charmatrix_compMatrix_X] at h
    exact key _ ⟨a, b, h⟩ r.1

/-- Every coefficient slot is affine in the leak rate `h`. -/
theorem slotPoly_eq_affine (M : LCM n) (α : Option M.inputs × Fin n) :
    slotPoly M α =
      rename some (setLeakZero M (slotPoly M α)) +
        X none * rename some (setLeakZero M (pderiv none (slotPoly M α))) := by
  obtain ⟨a, b, h⟩ := slotPoly_exists_affine M α
  exact eq_affine_of_eq M _ a b h

/-! ### Principal minors of the leakless Laplacian -/

theorem edgeElemMatrix_nonneg_of_ne (e : Fin n × Fin n) {i j : Fin n} (hij : i ≠ j) :
    (0 : ℚ) ≤ edgeElemMatrix e i j := by
  simp only [edgeElemMatrix]
  by_cases hj : j = e.1
  · have hi : ¬ i = e.1 := fun h => hij (h.trans hj.symm)
    rw [ite_eq_left hj, ite_eq_right hi, sub_zero]
    split_ifs <;> norm_num
  · simp [hj]

theorem sum_sub_mul_eq (L : Matrix (Fin n) (Fin n) ℚ) (hcol : ∀ j, ∑ i, L i j = 0)
    (w : Fin n → ℚ) (j : Fin n) :
    ∑ i, (w i - w j) * L i j = ∑ i, w i * L i j := by
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hcol, mul_zero, sub_zero]

/-- Maximum principle: a function harmonic off `a` for a column-sum-zero Metzler-negated
matrix, vanishing at `a`, with every vertex reaching `a`, is nonpositive. -/
theorem le_zero_of_harmonic (L : Matrix (Fin n) (Fin n) ℚ) (hoff : ∀ i j, i ≠ j → L i j ≤ 0)
    (a : Fin n) (hconn : ∀ u, Relation.ReflTransGen (fun x y => x = y ∨ L y x < 0) u a)
    (w : Fin n → ℚ) (ha : w a = 0) (hw : ∀ j, j ≠ a → ∑ i, (w i - w j) * L i j = 0)
    (k : Fin n) : w k ≤ 0 := by
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_max_image Finset.univ w ⟨a, Finset.mem_univ a⟩
  by_contra hk
  push Not at hk
  have hpos : 0 < w j₀ := lt_of_lt_of_le hk (hj₀ k (Finset.mem_univ k))
  have hprop : ∀ x, Relation.ReflTransGen (fun x y => x = y ∨ L y x < 0) j₀ x →
      w x = w j₀ := by
    intro x hx
    induction hx with
    | refl => rfl
    | @tail x' y' _ hxy ih =>
      rcases hxy with rfl | hlt
      · exact ih
      · have hxa : x' ≠ a := by
          intro h
          rw [h, ha] at ih
          linarith
        have hnn : ∀ i ∈ Finset.univ, 0 ≤ (w i - w x') * L i x' := by
          intro i _
          by_cases hix : i = x'
          · rw [hix, sub_self, zero_mul]
          · exact mul_nonneg_of_nonpos_of_nonpos
              (by linarith [hj₀ i (Finset.mem_univ i)]) (hoff i x' hix)
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp (hw x' hxa) y'
          (Finset.mem_univ y')
        rcases mul_eq_zero.mp h0 with h | h
        · linarith
        · exact absurd h (ne_of_lt hlt)
  have := hprop a (hconn j₀)
  rw [ha] at this
  linarith

theorem det_updateRow_single_ne_zero (L : Matrix (Fin n) (Fin n) ℚ)
    (hcol : ∀ j, ∑ i, L i j = 0) (hoff : ∀ i j, i ≠ j → L i j ≤ 0) (a : Fin n)
    (hconn : ∀ u, Relation.ReflTransGen (fun x y => x = y ∨ L y x < 0) u a) :
    (L.updateRow a (Pi.single a 1)).det ≠ 0 := by
  intro hdet
  obtain ⟨y, hy0, hy⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  have hcolj : ∀ j, ∑ i, y i * (L.updateRow a (Pi.single a 1)) i j = 0 := by
    intro j
    exact congrFun hy j
  obtain ⟨z, hz⟩ : ∃ z : Fin n → ℚ, z = fun i => if i = a then 0 else y i := ⟨_, rfl⟩
  have hzj : ∀ j, j ≠ a → ∑ i, (z i - z j) * L i j = 0 := by
    intro j hj
    rw [sum_sub_mul_eq L hcol]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (hcolj j)
    by_cases hi : i = a
    · rw [hi]
      simp [hz, hj]
    · simp [hz, hi]
  have hle := le_zero_of_harmonic L hoff a hconn z (by simp [hz]) hzj
  have hge := le_zero_of_harmonic L hoff a hconn (fun i => -z i) (by simp [hz])
    (fun j hj => by
      have h := hzj j hj
      calc ∑ i, (-z i - -z j) * L i j = -∑ i, (z i - z j) * L i j := by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := by rw [h, neg_zero])
  have hz0 : ∀ i, i ≠ a → y i = 0 := by
    intro i hi
    have h1 := hle i
    have h2 := hge i
    simp [hz, hi] at h1 h2
    linarith
  have hya : y a = 0 := by
    have h := hcolj a
    rw [Finset.sum_eq_single a] at h
    · simpa using h
    · intro i _ hi
      rw [hz0 i hi, zero_mul]
    · intro h'
      exact absurd (Finset.mem_univ a) h'
  apply hy0
  funext i
  by_cases hi : i = a
  · simp [hi, hya]
  · simp [hz0 i hi]

theorem adjugate_neg_compMatrix_ones_ne_zero (M : LCM n) (hconn : IsStronglyConnected M)
    (r : Option M.edges → ℚ) (h0 : r none = 0) (h1 : ∀ e, r (some e) = 1) (a : Fin n) :
    (-compMatrix M r).adjugate a a ≠ 0 := by
  rw [Matrix.adjugate_apply]
  have hentry : ∀ i j, compMatrix M r i j = ∑ e : M.edges, edgeElemMatrix e.1 i j := by
    intro i j
    simp only [compMatrix, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      h0, h1, one_mul, zero_mul, sub_zero]
  refine det_updateRow_single_ne_zero _ ?_ ?_ a ?_
  · intro j
    simp only [Matrix.neg_apply, Finset.sum_neg_distrib, colSum_compMatrix, h0, ite_self,
      neg_zero]
  · intro i j hij
    rw [Matrix.neg_apply, hentry, neg_nonpos]
    exact Finset.sum_nonneg fun e _ => edgeElemMatrix_nonneg_of_ne e.1 hij
  · intro u
    have hle : ∀ x y : Fin n, (x, y) ∈ M.edges → x = y ∨ (-compMatrix M r) y x < 0 := by
      intro x y hxy
      by_cases hxy' : x = y
      · exact Or.inl hxy'
      · right
        rw [Matrix.neg_apply, hentry, neg_lt_zero]
        refine Finset.sum_pos' (fun e _ => edgeElemMatrix_nonneg_of_ne e.1 (Ne.symm hxy'))
          ⟨⟨(x, y), hxy⟩, Finset.mem_univ _, ?_⟩
        simp [edgeElemMatrix, Ne.symm hxy']
    exact Relation.ReflTransGen.mono (r := fun x y : Fin n => (x, y) ∈ M.edges)
      (p := fun x y => x = y ∨ (-compMatrix M r) y x < 0) hle u a (hconn u a)

theorem map_neg_leaklessMatrix {S : Type*} [CommRing S] (M : LCM n)
    (f : MvPolynomial M.edges ℚ →+* S) :
    (-leaklessMatrix M).map f = -compMatrix M (fun v => f (Option.elim' 0 X v)) := by
  rw [← compMatrix_map f M (Option.elim' 0 X), leaklessMatrix]
  ext i j
  simp

/-- Diagonal adjugate entries (principal `(n - 1) × (n - 1)` cofactors) of the leakless Laplacian
of a valid model are nonzero polynomials. -/
theorem adjugate_neg_leaklessMatrix_diag_ne_zero {M : LCM n} (hvalid : IsValidLCM M)
    (a : Fin n) :
    (-leaklessMatrix M).adjugate a a ≠ 0 := by
  obtain ⟨-, -, -, hconn⟩ := hvalid
  intro h
  have h' := congrArg (MvPolynomial.eval (fun _ : M.edges => (1 : ℚ))) h
  rw [map_adjugate_apply, map_zero, map_neg_leaklessMatrix] at h'
  exact adjugate_neg_compMatrix_ones_ne_zero M hconn _ (by simp) (fun e => by simp) a h'

/-! ### The slots at coefficient `0` -/

theorem colSum_neg_leaklessMatrix (M : LCM n) (j : Fin n) :
    ∑ i, (-leaklessMatrix M) i j = 0 := by
  simp only [leaklessMatrix, Matrix.neg_apply, Finset.sum_neg_distrib, colSum_compMatrix,
    Option.elim'_none, ite_self, neg_zero]

theorem setLeakZero_adjugate_compMatrix (M : LCM n) (O i : Fin n) :
    setLeakZero M
        ((-compMatrix M (X : Option M.edges → MvPolynomial (Option M.edges) ℚ)).adjugate O i) =
      (-leaklessMatrix M).adjugate O i := by
  have hm : (-compMatrix M (X : Option M.edges → MvPolynomial (Option M.edges) ℚ)).map
      (setLeakZero M) = -leaklessMatrix M := by
    rw [← compMatrix_map_setLeakZero]
    ext a b
    simp
  rw [map_adjugate_apply, hm]

theorem adjugate_neg_compMatrix_zeroLeak_X (M : LCM n) (a b : Fin n) :
    (-compMatrix M (zeroLeak (X : Option M.edges → MvPolynomial (Option M.edges) ℚ))).adjugate
        a b =
      rename some ((-leaklessMatrix M).adjugate a b) := by
  have hm : (-leaklessMatrix M).map (liftEdge M) =
      -compMatrix M (zeroLeak (X : Option M.edges → MvPolynomial (Option M.edges) ℚ)) := by
    rw [compMatrix_zeroLeak_X]
    ext i j
    simp
  rw [← liftEdge_apply M, map_adjugate_apply, hm]

theorem slotPoly_none_zero_eq (M : LCM n) (h0 : 0 < n) :
    slotPoly M (none, ⟨0, h0⟩) =
      X none * rename some ((-leaklessMatrix M).adjugate M.leak M.leak) := by
  show (denomPoly M (X : Option M.edges → MvPolynomial (Option M.edges) ℚ)).coeff 0 = _
  rw [denomPoly_coeff_zero_eq_mul, adjugate_neg_compMatrix_zeroLeak_X]

theorem setLeakZero_slotPoly_some_zero_eq (M : LCM n) (h0 : 0 < n) (i : M.inputs) :
    setLeakZero M (slotPoly M (some i, ⟨0, h0⟩)) =
      (-leaklessMatrix M).adjugate M.output M.output := by
  show setLeakZero M
    ((numPoly M (X : Option M.edges → MvPolynomial (Option M.edges) ℚ) i.1).coeff 0) = _
  rw [numPoly_coeff_zero, setLeakZero_adjugate_compMatrix]
  exact adjugate_apply_eq_of_colSum_zero _ (colSum_neg_leaklessMatrix M) _ _ _

theorem setLeakZero_slotPoly_none_zero (M : LCM n) (h0 : 0 < n) :
    setLeakZero M (slotPoly M (none, ⟨0, h0⟩)) = 0 := by
  rw [slotPoly_none_zero_eq, map_mul, setLeakZero_X_none, zero_mul]

theorem setLeakZero_slotPoly_some_zero (M : LCM n) (h0 : 0 < n) (i i' : M.inputs) :
    setLeakZero M (slotPoly M (some i, ⟨0, h0⟩)) =
      setLeakZero M (slotPoly M (some i', ⟨0, h0⟩)) := by
  rw [setLeakZero_slotPoly_some_zero_eq, setLeakZero_slotPoly_some_zero_eq]

theorem none_zero_mem_parentSlots {M : LCM n} (hvalid : IsValidLCM M) (h0 : 0 < n) :
    ((none, ⟨0, h0⟩) : Option M.inputs × Fin n) ∈ parentSlots M := by
  simp only [parentSlots, Finset.mem_filter, Finset.mem_univ, true_and]
  intro c hc
  rw [slotPoly_none_zero_eq] at hc
  have hq := adjugate_neg_leaklessMatrix_diag_ne_zero hvalid M.leak
  have h1 := congrArg (setLeakZero M) hc
  rw [map_mul, setLeakZero_X_none, zero_mul, setLeakZero_C] at h1
  have hc0 : c = 0 := C_eq_zero.mp h1.symm
  rw [hc0, map_zero] at hc
  rcases mul_eq_zero.mp hc with h | h
  · exact X_ne_zero _ h
  · exact hq (rename_injective _ (Option.some_injective _) (by rw [h, map_zero]))

theorem some_zero_mem_parentSlots {M : LCM n} (hvalid : IsValidLCM M) (h0 : 0 < n)
    (h2 : 2 ≤ n) (i : M.inputs) :
    ((some i, ⟨0, h0⟩) : Option M.inputs × Fin n) ∈ parentSlots M := by
  simp only [parentSlots, Finset.mem_filter, Finset.mem_univ, true_and]
  intro c hc
  have h1 := congrArg (setLeakZero M) hc
  rw [setLeakZero_C, setLeakZero_slotPoly_some_zero_eq] at h1
  have hev := congrArg (MvPolynomial.eval (fun _ : M.edges => (0 : ℚ))) h1
  have hz : (-leaklessMatrix M).map (MvPolynomial.eval (fun _ : M.edges => (0 : ℚ))) = 0 := by
    rw [map_neg_leaklessMatrix]
    ext a b
    simp [compMatrix]
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr h2
  rw [map_adjugate_apply, eval_C, hz, Matrix.adjugate_zero] at hev
  have hc0' : c = 0 := by simpa using hev.symm
  rw [hc0', map_zero] at h1
  exact adjugate_neg_leaklessMatrix_diag_ne_zero hvalid M.output h1

end LeakRemovalRange
