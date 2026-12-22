/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LeakRemovalRange.WitnessGraph
public import LeakRemovalRange.GenericRank
import LeakRemovalRange.Laplacian
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The witness family: hidden symmetries of the leakless model

For each present edge `V_i → O`, conjugation by `T_i(s) = I + (s - 1) (e_{V_i} - e_U) e_{V_i}ᵀ`
fixes `e_Oᵀ` and every input column, and sends the leakless compartmental matrix `B(k)` to
`B(Φ_i(k, s))` on the same graph. Differentiating `G(Φ_i(k, s)) = G(k)` at `s = 1` yields a
kernel vector `ξ_i(k)` of `J_G(k)` satisfying `ξ_i(k)(W_j → V_j) = δ_{ij} k_{W_i → V_i}`.
At a positive generic-rank point `k₀`, these vectors are linearly independent in `ker J_G(k₀)`,
bounding the defect from below by the number of present optional `V_i → O` edges.
-/

@[expose] public section

open scoped Topology

namespace LeakRemovalRange

open Classical

/-! ### Conjugation invariance of `charmatrix` determinant and adjugate -/

private theorem map_C_mul {n : ℕ} {R : Type*} [CommRing R]
    (A B : Matrix (Fin n) (Fin n) R) :
    (A * B).map Polynomial.C = A.map Polynomial.C * B.map Polynomial.C := by
  ext i j
  simp [Matrix.mul_apply, map_sum, map_mul]

private theorem map_C_one {n : ℕ} {R : Type*} [CommRing R] :
    (1 : Matrix (Fin n) (Fin n) R).map Polynomial.C = 1 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

private theorem charmatrix_conj {n : ℕ} {R : Type*} [CommRing R]
    (A T Tinv : Matrix (Fin n) (Fin n) R) (h1 : T * Tinv = 1) :
    Matrix.charmatrix (T * A * Tinv) =
      T.map Polynomial.C * Matrix.charmatrix A * Tinv.map Polynomial.C := by
  have h1C : T.map Polynomial.C * Tinv.map Polynomial.C = 1 := by
    rw [← map_C_mul, h1, map_C_one]
  have hX : T.map Polynomial.C * Matrix.scalar (Fin n) (Polynomial.X : Polynomial R) *
      Tinv.map Polynomial.C = Matrix.scalar (Fin n) Polynomial.X := by
    have hsc : Matrix.scalar (Fin n) (Polynomial.X : Polynomial R) =
        (Polynomial.X : Polynomial R) • (1 : Matrix (Fin n) (Fin n) (Polynomial R)) := by
      ext a b; by_cases h : a = b <;> simp [Matrix.scalar_apply, Matrix.one_apply, h]
    rw [hsc, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, h1C]
  rw [Matrix.charmatrix, Matrix.charmatrix, mul_sub, sub_mul, hX, RingHom.mapMatrix_apply,
    RingHom.mapMatrix_apply, ← map_C_mul, ← map_C_mul]

private theorem det_charmatrix_conj {n : ℕ} {R : Type*} [CommRing R]
    (A T Tinv : Matrix (Fin n) (Fin n) R) (h1 : T * Tinv = 1) :
    (Matrix.charmatrix (T * A * Tinv)).det = (Matrix.charmatrix A).det := by
  have h1C : T.map Polynomial.C * Tinv.map Polynomial.C = 1 := by
    rw [← map_C_mul, h1, map_C_one]
  rw [charmatrix_conj A T Tinv h1, Matrix.det_mul, Matrix.det_mul, mul_right_comm,
    ← Matrix.det_mul, h1C, Matrix.det_one, one_mul]

private theorem adjugate_conj {n : ℕ} {S : Type*} [CommRing S]
    (Q P Pinv : Matrix (Fin n) (Fin n) S) (h1 : P * Pinv = 1) (h2 : Pinv * P = 1) :
    (P * Q * Pinv).adjugate = P * Q.adjugate * Pinv := by
  have hP : P.adjugate = P.det • Pinv := by
    calc P.adjugate = 1 * P.adjugate := (Matrix.one_mul _).symm
      _ = (Pinv * P) * P.adjugate := by rw [h2]
      _ = Pinv * (P * P.adjugate) := Matrix.mul_assoc _ _ _
      _ = Pinv * (P.det • 1) := by rw [Matrix.mul_adjugate]
      _ = P.det • Pinv := by rw [Matrix.mul_smul, Matrix.mul_one]
  have hPinv : Pinv.adjugate = Pinv.det • P := by
    calc Pinv.adjugate = 1 * Pinv.adjugate := (Matrix.one_mul _).symm
      _ = (P * Pinv) * Pinv.adjugate := by rw [h1]
      _ = P * (Pinv * Pinv.adjugate) := Matrix.mul_assoc _ _ _
      _ = P * (Pinv.det • 1) := by rw [Matrix.mul_adjugate]
      _ = Pinv.det • P := by rw [Matrix.mul_smul, Matrix.mul_one]
  have hdet : P.det * Pinv.det = 1 := by
    rw [← Matrix.det_mul, h1, Matrix.det_one]
  rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, hPinv, hP,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hdet, one_smul,
    Matrix.mul_assoc]

private theorem conj_entry_eq {n : ℕ} {S : Type*} [CommRing S]
    (P Q Pinv : Matrix (Fin n) (Fin n) S) (O w : Fin n)
    (hrow : ∀ a, P O a = if a = O then 1 else 0)
    (hcol : ∀ b, Pinv b w = if b = w then 1 else 0) :
    (P * Q * Pinv) O w = Q O w := by
  simp only [Matrix.mul_apply, hrow, hcol]
  rw [Finset.sum_eq_single w]
  · simp only [if_pos rfl, mul_one]
    rw [Finset.sum_eq_single O]
    · simp
    · intro a _ ha; simp [ha]
    · intro h; exact absurd (Finset.mem_univ O) h
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ w) h

/-! ### The rank-1 idempotent symmetry `T_i(s)` -/

private def symProj {n : ℕ} (U V : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  fun a b => if b = V then (if a = V then 1 else 0) - (if a = U then 1 else 0) else 0

private def symT {n : ℕ} (U V : Fin n) (s : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 : Matrix (Fin n) (Fin n) ℝ) + (s - 1) • symProj U V

private noncomputable def symTinv {n : ℕ} (U V : Fin n) (s : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 : Matrix (Fin n) (Fin n) ℝ) + (s⁻¹ - 1) • symProj U V

private theorem symProj_mul_self {n : ℕ} {U V : Fin n} (hUV : U ≠ V) :
    symProj U V * symProj U V = symProj U V := by
  ext a b
  simp only [Matrix.mul_apply]
  rw [Finset.sum_eq_single V]
  · simp [symProj, hUV.symm]
  · intro k _ hk; simp [symProj, hk]
  · intro h; exact absurd (Finset.mem_univ V) h

private theorem symT_mul_symTinv {n : ℕ} {U V : Fin n} (hUV : U ≠ V) {s : ℝ} (hs : s ≠ 0) :
    symT U V s * symTinv U V s = 1 := by
  have hc : (s⁻¹ - 1) + ((s - 1) + (s - 1) * (s⁻¹ - 1)) = 0 := by field_simp; ring
  dsimp only [symT, symTinv]
  rw [add_mul, mul_add, mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, smul_smul, symProj_mul_self hUV]
  rw [add_assoc, ← add_smul, ← add_smul, hc, zero_smul, add_zero]

private theorem symTinv_mul_symT {n : ℕ} {U V : Fin n} (hUV : U ≠ V) {s : ℝ} (hs : s ≠ 0) :
    symTinv U V s * symT U V s = 1 := by
  have hc : (s - 1) + ((s⁻¹ - 1) + (s⁻¹ - 1) * (s - 1)) = 0 := by field_simp; ring
  dsimp only [symT, symTinv]
  rw [add_mul, mul_add, mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, smul_smul, symProj_mul_self hUV]
  rw [add_assoc, ← add_smul, ← add_smul, hc, zero_smul, add_zero]

private theorem symT_row_of_ne {n : ℕ} {U V O : Fin n} (hOU : O ≠ U) (hOV : O ≠ V) (s : ℝ)
    (a : Fin n) : symT U V s O a = if a = O then 1 else 0 := by
  by_cases ha : a = O
  · subst ha; simp [symT, symProj, hOU, hOV]
  · simp [symT, symProj, ha, Ne.symm ha, hOU, hOV]

private theorem symTinv_col_of_ne {n : ℕ} {U V w : Fin n} (hwV : w ≠ V) (s : ℝ) (b : Fin n) :
    symTinv U V s b w = if b = w then 1 else 0 := by
  simp [symTinv, symProj, Matrix.one_apply, hwV]

private theorem conj_edgeElemMatrix_apply {n : ℕ} (T Tinv : Matrix (Fin n) (Fin n) ℝ)
    (x y a b : Fin n) :
    (T * (edgeElemMatrix (R := ℝ) (x, y)) * Tinv) a b = (T a y - T a x) * Tinv x b := by
  simp only [Matrix.mul_apply]
  rw [Finset.sum_eq_single x]
  · congr 1
    have h1 : ∀ k : Fin n, T a k * (edgeElemMatrix (R := ℝ) (x, y)) k x =
        (if k = y then T a k else 0) - (if k = x then T a k else 0) := by
      intro k
      simp only [edgeElemMatrix, if_pos rfl, mul_sub]
      split_ifs <;> ring
    simp only [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  · intro c _ hc
    have h0 : ∑ k : Fin n, T a k * (edgeElemMatrix (R := ℝ) (x, y)) k c = 0 :=
      Finset.sum_eq_zero fun k _ => by simp [edgeElemMatrix, hc]
    rw [h0, zero_mul]
  · intro h; exact absurd (Finset.mem_univ x) h

/-! ### The five conjugation identities on `edgeElemMatrix` -/

private theorem conj_edge_UO {n : ℕ} {U V O : Fin n} (hUV : U ≠ V) (hOV : O ≠ V)
    {s : ℝ} (hs : s ≠ 0) :
    symT U V s * (edgeElemMatrix (R := ℝ) (U, O)) * symTinv U V s - edgeElemMatrix (U, O) =
      (1 - s⁻¹) • (edgeElemMatrix (V, O) - edgeElemMatrix (V, U)) := by
  ext a b
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, conj_edgeElemMatrix_apply,
    symT, symTinv, symProj, edgeElemMatrix, Matrix.add_apply, Matrix.one_apply]
  by_cases hbU : b = U
  · rw [hbU]; simp [hUV, hOV]
  · by_cases hbV : b = V
    · rw [hbV]; simp [hbU, hUV, hUV.symm, hOV]; ring
    · simp [hbU, hbV, Ne.symm hbU, hOV, hUV]

private theorem conj_edge_VO {n : ℕ} {U V O : Fin n} (hUV : U ≠ V) (hOV : O ≠ V)
    {s : ℝ} (hs : s ≠ 0) :
    symT U V s * (edgeElemMatrix (R := ℝ) (V, O)) * symTinv U V s - edgeElemMatrix (V, O) =
      (1 - s⁻¹) • (edgeElemMatrix (V, U) - edgeElemMatrix (V, O)) := by
  ext a b
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, conj_edgeElemMatrix_apply,
    symT, symTinv, symProj, edgeElemMatrix, Matrix.add_apply, Matrix.one_apply]
  by_cases hbV : b = V
  · rw [hbV]
    simp only [hOV, hUV.symm, ite_true, ite_false, mul_zero, add_zero, sub_zero, mul_one]
    by_cases haO : a = O <;> by_cases haV : a = V <;> by_cases haU : a = U <;>
      simp only [haO, haV, haU, ite_true, ite_false] <;> (field_simp; ring)
  · simp [hbV, Ne.symm hbV]

private theorem conj_edge_VU {n : ℕ} {U V : Fin n} (hUV : U ≠ V) {s : ℝ} (hs : s ≠ 0) :
    symT U V s * (edgeElemMatrix (R := ℝ) (V, U)) * symTinv U V s - edgeElemMatrix (V, U) = 0 := by
  ext a b
  simp only [Matrix.sub_apply, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul,
    conj_edgeElemMatrix_apply, symT, symTinv, symProj, edgeElemMatrix, Matrix.add_apply,
    Matrix.one_apply]
  by_cases hbV : b = V
  · rw [hbV]
    simp only [hUV, hUV.symm, ite_true, ite_false, mul_zero, add_zero, sub_zero, mul_one]
    by_cases haU : a = U <;> by_cases haV : a = V <;>
      simp only [haU, haV, ite_true, ite_false] <;> (field_simp; ring)
  · simp [hbV, Ne.symm hbV]

private theorem conj_edge_xV {n : ℕ} {U V x : Fin n} (hxU : x ≠ U) (hxV : x ≠ V) (s : ℝ) :
    symT U V s * (edgeElemMatrix (R := ℝ) (x, V)) * symTinv U V s - edgeElemMatrix (x, V) =
      (s - 1) • (edgeElemMatrix (x, V) - edgeElemMatrix (x, U)) := by
  ext a b
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, conj_edgeElemMatrix_apply,
    symT, symTinv, symProj, edgeElemMatrix, Matrix.add_apply, Matrix.one_apply]
  by_cases hbx : b = x
  · rw [hbx]
    simp only [hxU, hxV, ite_true, ite_false, sub_self, mul_zero, add_zero]
    by_cases haV : a = V <;> by_cases haU : a = U <;> by_cases hax : a = x <;>
      simp only [haV, haU, hax, ite_true, ite_false] <;> ring
  · simp [hbx, Ne.symm hbx, hxU, hxV]

private theorem conj_edge_other {n : ℕ} {U V x y : Fin n}
    (hxU : x ≠ U) (hxV : x ≠ V) (hyV : y ≠ V) (s : ℝ) :
    symT U V s * (edgeElemMatrix (R := ℝ) (x, y)) * symTinv U V s - edgeElemMatrix (x, y) = 0 := by
  ext a b
  simp only [Matrix.sub_apply, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul,
    conj_edgeElemMatrix_apply, symT, symTinv, symProj, edgeElemMatrix, Matrix.add_apply,
    Matrix.one_apply]
  by_cases hbx : b = x
  · rw [hbx]; simp [hxU, hxV, hyV]
  · simp [hbx, Ne.symm hbx, hxU, hxV]

/-! ### The symmetry curve `Φ_i(k, s)` and its derivative `ξ_i(k)` -/

section WitnessSym

variable (m : ℕ) (hm : 1 ≤ m) (ver : WitnessVersion) (q : ℕ)
variable (omitOpt skipCross : Finset (Fin (2 * m + 2 + q) × Fin (2 * m + 2 + q)))

private noncomputable def symCurve (i : Fin m)
    (hi : (witnessV m q i, witnessO m q) ∈ (witnessModel m hm ver q omitOpt skipCross).edges)
    (k : (witnessModel m hm ver q omitOpt skipCross).edges → ℝ) (s : ℝ) :
    (witnessModel m hm ver q omitOpt skipCross).edges → ℝ :=
  let M := witnessModel m hm ver q omitOpt skipCross
  let eUO : M.edges := ⟨(witnessU m q, witnessO m q),
    mem_witnessModel_edges_of_fixed (mem_witnessFixedEdges_UO m hm ver q)⟩
  let eVO : M.edges := ⟨(witnessV m q i, witnessO m q), hi⟩
  fun e =>
    if e.1 = (witnessV m q i, witnessO m q) then
      s⁻¹ * k e + (1 - s⁻¹) * k eUO
    else if e.1 = (witnessV m q i, witnessU m q) then
      k e + (1 - s⁻¹) * (k eVO - k eUO)
    else if e.1.2 = witnessV m q i then
      s * k e
    else if h : e.1.2 = witnessU m q ∧ (e.1.1, witnessV m q i) ∈ M.edges then
      k e - (s - 1) * k ⟨(e.1.1, witnessV m q i), h.2⟩
    else
      k e

private def symDeriv (i : Fin m)
    (hi : (witnessV m q i, witnessO m q) ∈ (witnessModel m hm ver q omitOpt skipCross).edges)
    (k : (witnessModel m hm ver q omitOpt skipCross).edges → ℝ) :
    (witnessModel m hm ver q omitOpt skipCross).edges → ℝ :=
  let M := witnessModel m hm ver q omitOpt skipCross
  let eUO : M.edges := ⟨(witnessU m q, witnessO m q),
    mem_witnessModel_edges_of_fixed (mem_witnessFixedEdges_UO m hm ver q)⟩
  let eVO : M.edges := ⟨(witnessV m q i, witnessO m q), hi⟩
  fun e =>
    if e.1 = (witnessV m q i, witnessO m q) then
      k eUO - k e
    else if e.1 = (witnessV m q i, witnessU m q) then
      k eVO - k eUO
    else if e.1.2 = witnessV m q i then
      k e
    else if h : e.1.2 = witnessU m q ∧ (e.1.1, witnessV m q i) ∈ M.edges then
      -k ⟨(e.1.1, witnessV m q i), h.2⟩
    else
      0

private theorem symCurve_one (i : Fin m)
    (hi : (witnessV m q i, witnessO m q) ∈ (witnessModel m hm ver q omitOpt skipCross).edges)
    (k : (witnessModel m hm ver q omitOpt skipCross).edges → ℝ) :
    symCurve m hm ver q omitOpt skipCross i hi k 1 = k := by
  funext e
  dsimp only [symCurve]
  split_ifs <;> simp

private theorem hasDerivAt_symCurve (i : Fin m)
    (hi : (witnessV m q i, witnessO m q) ∈ (witnessModel m hm ver q omitOpt skipCross).edges)
    (k : (witnessModel m hm ver q omitOpt skipCross).edges → ℝ) :
    HasDerivAt (symCurve m hm ver q omitOpt skipCross i hi k)
      (symDeriv m hm ver q omitOpt skipCross i hi k) 1 := by
  rw [hasDerivAt_pi]
  intro e
  dsimp only [symCurve, symDeriv]
  have hinv : HasDerivAt (fun s : ℝ => s⁻¹) (-1 : ℝ) 1 := by
    simpa using hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)
  split_ifs with h1 h2 h3 h4
  · have h := HasDerivAt.add (HasDerivAt.mul_const hinv (k e))
      (HasDerivAt.mul_const (HasDerivAt.sub (hasDerivAt_const (1 : ℝ) (1 : ℝ)) hinv)
        (k ⟨(witnessU m q, witnessO m q),
          mem_witnessModel_edges_of_fixed (mem_witnessFixedEdges_UO m hm ver q)⟩))
    convert h using 1
    ring
  · have h := HasDerivAt.add (hasDerivAt_const (1 : ℝ) (k e))
      (HasDerivAt.mul_const (HasDerivAt.sub (hasDerivAt_const (1 : ℝ) (1 : ℝ)) hinv)
        (k ⟨(witnessV m q i, witnessO m q), hi⟩ -
         k ⟨(witnessU m q, witnessO m q),
           mem_witnessModel_edges_of_fixed (mem_witnessFixedEdges_UO m hm ver q)⟩))
    convert h using 1
    ring
  · have h := HasDerivAt.mul_const (hasDerivAt_id (1 : ℝ)) (k e)
    convert h using 1
    · funext s
      simp only [id_eq]
    · ring
  · have h := HasDerivAt.sub (hasDerivAt_const (1 : ℝ) (k e))
      (HasDerivAt.mul_const (HasDerivAt.sub (hasDerivAt_id (1 : ℝ)) (hasDerivAt_const (1 : ℝ) (1 : ℝ)))
        (k ⟨(e.1.1, witnessV m q i), h4.2⟩))
    convert h using 1
    · funext s
      simp only [Pi.sub_apply, id_eq]
    · ring
  · exact hasDerivAt_const (1 : ℝ) (k e)

private theorem compMatrix_symCurve_eq_conj (i : Fin m)
    (hi : (witnessV m q i, witnessO m q) ∈ (witnessModel m hm ver q omitOpt skipCross).edges)
    (k : (witnessModel m hm ver q omitOpt skipCross).edges → ℝ) {s : ℝ} (hs : s ≠ 0) :
    let M := witnessModel m hm ver q omitOpt skipCross
    compMatrix M (Option.elim' 0 (symCurve m hm ver q omitOpt skipCross i hi k s)) =
      symT (witnessU m q) (witnessV m q i) s *
        compMatrix M (Option.elim' 0 k) *
        symTinv (witnessU m q) (witnessV m q i) s := by
  intro M
  let U := witnessU m q
  let O := witnessO m q
  let V := witnessV m q i
  let T := symT U V s
  let Tinv := symTinv U V s
  have hUV : U ≠ V := witnessU_ne_V m q i
  have hOV : O ≠ V := witnessO_ne_V m q i
  have hUO : U ≠ O := witnessU_ne_O m q
  let eUO : M.edges := ⟨(U, O),
    mem_witnessModel_edges_of_fixed (mem_witnessFixedEdges_UO m hm ver q)⟩
  let eVO : M.edges := ⟨(V, O), hi⟩
  let eVU : M.edges := ⟨(V, U),
    mem_witnessModel_edges_of_fixed (mem_witnessFixedEdges_VU m hm ver q i)⟩
  have hcomp_eq : ∀ r : M.edges → ℝ,
      compMatrix M (Option.elim' 0 r) = ∑ e : M.edges, r e • edgeElemMatrix e.1 := fun r => by
    change (∑ e : M.edges, r e • edgeElemMatrix e.1) - (0 : ℝ) • leakElemMatrix M.leak = _
    rw [zero_smul, sub_zero]
  change compMatrix M (Option.elim' 0 (symCurve m hm ver q omitOpt skipCross i hi k s)) =
    T * compMatrix M (Option.elim' 0 k) * Tinv
  rw [hcomp_eq, hcomp_eq, Matrix.mul_sum, Matrix.sum_mul]
  have hterm_conj : ∀ e : M.edges,
      T * (k e • edgeElemMatrix e.1) * Tinv = k e • (T * edgeElemMatrix e.1 * Tinv) := fun e => by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  simp_rw [hterm_conj]
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  have hsub_eq :
      (∑ e : M.edges, (symCurve m hm ver q omitOpt skipCross i hi k s e • edgeElemMatrix e.1 -
          k e • (T * edgeElemMatrix e.1 * Tinv))) =
      (∑ e : M.edges, (symCurve m hm ver q omitOpt skipCross i hi k s e - k e) •
          edgeElemMatrix e.1) -
      (∑ e : M.edges, k e • (T * edgeElemMatrix e.1 * Tinv - edgeElemMatrix e.1)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [sub_smul, smul_sub]
    abel
  rw [hsub_eq, sub_eq_zero]
  let A : Finset M.edges := Finset.univ.filter fun e => e.1.2 = V
  let B : Finset M.edges := Finset.univ.filter fun e => e.1.2 = U ∧ (e.1.1, V) ∈ M.edges
  -- Compute LHS: ∑ e, (symCurve e - k e) • E_e
  have hLHS : (∑ e : M.edges, (symCurve m hm ver q omitOpt skipCross i hi k s e - k e) •
        edgeElemMatrix (R := ℝ) e.1) =
      ((1 - s⁻¹) * (k eUO - k eVO)) • edgeElemMatrix (R := ℝ) (V, O) +
      ((1 - s⁻¹) * (k eVO - k eUO)) • edgeElemMatrix (R := ℝ) (V, U) +
      ∑ e ∈ A, ((s - 1) * k e) • (edgeElemMatrix (R := ℝ) e.1 - edgeElemMatrix (R := ℝ) (e.1.1, U)) := by
    let g : M.edges → Matrix (Fin (2 * m + 2 + q)) (Fin (2 * m + 2 + q)) ℝ :=
      fun e => (symCurve m hm ver q omitOpt skipCross i hi k s e - k e) • edgeElemMatrix e.1
    have hVO_notA : eVO ∉ A := by simp [A, eVO, hOV]
    have hVU_notA : eVU ∉ A := by simp [A, eVU, hUV]
    have hVO_notB : eVO ∉ B := by simp [B, eVO, hUO.symm]
    have hVU_notB : eVU ∉ B := by
      simp only [B, eVU, Finset.mem_filter, Finset.mem_univ, true_and]
      intro hVV
      exact witnessModel_loopless hVV rfl
    have hAB : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro e heA heB
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at heA heB
      exact hUV (heB.1.symm.trans heA)
    have hVO_ne_VU : eVO ≠ eVU := fun h => hUO (Prod.mk.inj (congrArg Subtype.val h)).2.symm
    let S : Finset M.edges := insert eVO (insert eVU (A ∪ B))
    have hsupp : ∀ e : M.edges, e ∉ S → g e = 0 := by
      intro e he
      have h1' : e.1 ≠ (V, O) := fun h => he (by
        have : e = eVO := Subtype.ext h
        rw [this]; exact Finset.mem_insert_self _ _)
      have h2' : e.1 ≠ (V, U) := fun h => he (by
        have : e = eVU := Subtype.ext h
        rw [this]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      have h3' : e.1.2 ≠ V := fun h => he (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_union_left _ (by simp [A, h]))))
      have h4' : ¬ (e.1.2 = U ∧ (e.1.1, V) ∈ M.edges) := fun h => he (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_union_right _ (by simp [B, h]))))
      dsimp only [g, symCurve]
      rw [if_neg h1', if_neg h2', if_neg h3', dif_neg h4', sub_self, zero_smul]
    have hsumS : ∑ e : M.edges, g e = ∑ e ∈ S, g e := by
      symm
      exact Finset.sum_subset (Finset.subset_univ S) fun e _ he => hsupp e he
    have heVO_not : eVO ∉ insert eVU (A ∪ B) := by
      simp [hVO_ne_VU, hVO_notA, hVO_notB]
    have heVU_not : eVU ∉ A ∪ B := by
      simp [hVU_notA, hVU_notB]
    have hgVO : g eVO = ((1 - s⁻¹) * (k eUO - k eVO)) • edgeElemMatrix (V, O) := by
      dsimp only [g, symCurve]
      rw [if_pos rfl]
      congr 1; ring
    have hgVU : g eVU = ((1 - s⁻¹) * (k eVO - k eUO)) • edgeElemMatrix (V, U) := by
      dsimp only [g, symCurve]
      have hne : eVU.1 ≠ (V, O) := fun h => hUO (Prod.mk.inj h).2
      rw [if_neg hne, if_pos rfl]
      congr 1; ring
    have hgA : ∀ e ∈ A, g e = ((s - 1) * k e) • edgeElemMatrix e.1 := by
      intro e he
      have h2 : e.1.2 = V := (Finset.mem_filter.mp he).2
      have hne1 : e.1 ≠ (V, O) := fun h => hOV ((Prod.mk.inj h).2.symm.trans h2)
      have hne2 : e.1 ≠ (V, U) := fun h => hUV ((Prod.mk.inj h).2.symm.trans h2)
      dsimp only [g, symCurve]
      rw [if_neg hne1, if_neg hne2, if_pos h2]
      congr 1; ring
    have hgB : ∑ e ∈ B, g e = ∑ e ∈ A, (-((s - 1) * k e)) • edgeElemMatrix (e.1.1, U) := by
      refine (Finset.sum_bij
        (fun (e : M.edges) (he : e ∈ A) =>
          (⟨(e.1.1, U), by
            obtain ⟨c, hc⟩ := witnessModel_in_V_src_W i e.2 (Finset.mem_filter.mp he).2
            rw [hc]
            exact mem_witnessModel_edges_of_fixed (mem_witnessFixedEdges_WU m hm ver q c)⟩ :
            M.edges))
        ?_ ?_ ?_ ?_).symm
      · intro e he
        have h2 : e.1.2 = V := (Finset.mem_filter.mp he).2
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← h2]; exact e.2
      · intro e₁ he₁ e₂ he₂ heq
        have h1 : e₁.1.1 = e₂.1.1 := (Prod.mk.inj (congrArg Subtype.val heq)).1
        have h2 : e₁.1.2 = e₂.1.2 :=
          (Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm
        exact Subtype.ext (Prod.ext h1 h2)
      · intro e he
        have hB := (Finset.mem_filter.mp he).2
        refine ⟨⟨(e.1.1, V), hB.2⟩, by simp [A], Subtype.ext (Prod.ext rfl hB.1.symm)⟩
      · intro e he
        have h2 : e.1.2 = V := (Finset.mem_filter.mp he).2
        have hmem : (e.1.1, V) ∈ M.edges := by rw [← h2]; exact e.2
        have hxneV : e.1.1 ≠ V := fun h => witnessModel_loopless e.2 (h.trans h2.symm)
        have hne1 : (e.1.1, U) ≠ (V, O) := fun h => hUO (Prod.mk.inj h).2
        have hne2 : (e.1.1, U) ≠ (V, U) := fun h => hxneV (Prod.mk.inj h).1
        dsimp only [g, symCurve]
        rw [if_neg hne1, if_neg hne2, if_neg hUV, dif_pos ⟨rfl, hmem⟩]
        have heq : (⟨(e.1.1, V), hmem⟩ : M.edges) = e := Subtype.ext (Prod.ext rfl h2.symm)
        rw [heq]
        congr 1; ring
    rw [hsumS]
    dsimp only [S]
    rw [Finset.sum_insert heVO_not, Finset.sum_insert heVU_not,
      Finset.sum_union hAB, hgVO, hgVU, Finset.sum_congr rfl hgA, hgB,
      ← Finset.sum_add_distrib,
      ← add_assoc (((1 - s⁻¹) * (k eUO - k eVO)) • edgeElemMatrix (R := ℝ) (V, O))]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [smul_sub, neg_smul]
    abel
  -- Compute RHS: ∑ e, k e • (T * E_e * Tinv - E_e)
  have hRHS : (∑ e : M.edges, k e • (T * edgeElemMatrix (R := ℝ) e.1 * Tinv - edgeElemMatrix (R := ℝ) e.1)) =
      ((1 - s⁻¹) * (k eUO - k eVO)) • edgeElemMatrix (R := ℝ) (V, O) +
      ((1 - s⁻¹) * (k eVO - k eUO)) • edgeElemMatrix (R := ℝ) (V, U) +
      ∑ e ∈ A, ((s - 1) * k e) • (edgeElemMatrix (R := ℝ) e.1 - edgeElemMatrix (R := ℝ) (e.1.1, U)) := by
    let f : M.edges → Matrix (Fin (2 * m + 2 + q)) (Fin (2 * m + 2 + q)) ℝ :=
      fun e => k e • (T * edgeElemMatrix e.1 * Tinv - edgeElemMatrix e.1)
    have hUO_notA : eUO ∉ A := by simp [A, eUO, hOV]
    have hVO_notA : eVO ∉ A := by simp [A, eVO, hOV]
    have hUO_ne_VO : eUO ≠ eVO := fun h => hUV (Prod.mk.inj (congrArg Subtype.val h)).1
    let S' : Finset M.edges := insert eUO (insert eVO A)
    have hsupp : ∀ e : M.edges, e ∉ S' → f e = 0 := by
      intro e he
      have hneUO : e ≠ eUO := fun h => he (h ▸ Finset.mem_insert_self _ _)
      have hneVO : e ≠ eVO := fun h => he (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      have hnotA : e.1.2 ≠ V := fun h => he (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (by simp [A, h])))
      dsimp only [f]
      by_cases hxU : e.1.1 = U
      · have hyO := witnessModel_out_U e.2 hxU
        exact absurd (Subtype.ext (Prod.ext hxU hyO)) hneUO
      · by_cases hxV : e.1.1 = V
        · rcases witnessModel_out_V i e.2 hxV with hyO | hyU
          · exact absurd (Subtype.ext (Prod.ext hxV hyO)) hneVO
          · have heq : e.1 = (V, U) := Prod.ext hxV hyU
            rw [heq, conj_edge_VU hUV hs, smul_zero]
        · rw [conj_edge_other hxU hxV hnotA s, smul_zero]
    have hsumS' : ∑ e : M.edges, f e = ∑ e ∈ S', f e := by
      symm
      exact Finset.sum_subset (Finset.subset_univ S') fun e _ he => hsupp e he
    have heUO_not : eUO ∉ insert eVO A := by simp [hUO_ne_VO, hUO_notA]
    have hfUO : f eUO = k eUO • ((1 - s⁻¹) • (edgeElemMatrix (V, O) - edgeElemMatrix (V, U))) := by
      dsimp only [f, eUO]
      rw [conj_edge_UO hUV hOV hs]
    have hfVO : f eVO = k eVO • ((1 - s⁻¹) • (edgeElemMatrix (V, U) - edgeElemMatrix (V, O))) := by
      dsimp only [f, eVO]
      rw [conj_edge_VO hUV hOV hs]
    have hfA : ∀ e ∈ A, f e = ((s - 1) * k e) • (edgeElemMatrix e.1 - edgeElemMatrix (e.1.1, U)) := by
      intro e he
      have h2 : e.1.2 = V := (Finset.mem_filter.mp he).2
      obtain ⟨c, hc⟩ := witnessModel_in_V_src_W i e.2 h2
      have hxU : e.1.1 ≠ U := by rw [hc]; exact (witnessU_ne_W m q c).symm
      have hxV : e.1.1 ≠ V := by rw [hc]; exact witnessW_ne_V m q c i
      have heq : e.1 = (e.1.1, V) := Prod.ext rfl h2
      dsimp only [f]
      rw [heq, conj_edge_xV hxU hxV s, smul_smul, mul_comm (k e) (s - 1)]
    rw [hsumS']
    dsimp only [S']
    rw [Finset.sum_insert heUO_not, Finset.sum_insert hVO_notA, hfUO, hfVO,
      Finset.sum_congr rfl hfA,
      ← add_assoc (k eUO • ((1 - s⁻¹) • (edgeElemMatrix (R := ℝ) (V, O) - edgeElemMatrix (R := ℝ) (V, U))))]
    congr 1
    ext a b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hLHS, hRHS]

private theorem leaklessMapReal_symCurve_eq (i : Fin m)
    (hi : (witnessV m q i, witnessO m q) ∈ (witnessModel m hm ver q omitOpt skipCross).edges)
    (k : (witnessModel m hm ver q omitOpt skipCross).edges → ℝ) {s : ℝ} (hs : s ≠ 0) :
    leaklessMapReal (witnessModel m hm ver q omitOpt skipCross)
        (symCurve m hm ver q omitOpt skipCross i hi k s) =
      leaklessMapReal (witnessModel m hm ver q omitOpt skipCross) k := by
  let M := witnessModel m hm ver q omitOpt skipCross
  let U := witnessU m q
  let O := witnessO m q
  let V := witnessV m q i
  have hUV : U ≠ V := witnessU_ne_V m q i
  have hOU : O ≠ U := (witnessU_ne_O m q).symm
  have hOV : O ≠ V := witnessO_ne_V m q i
  have hconj := compMatrix_symCurve_eq_conj m hm ver q omitOpt skipCross i hi k hs
  have h1 : symT U V s * symTinv U V s = 1 := symT_mul_symTinv hUV hs
  have h2 : symTinv U V s * symT U V s = 1 := symTinv_mul_symT hUV hs
  have heval_none : ∀ (r : M.edges → ℝ) (d : Fin (2 * m + 2 + q)),
      MvPolynomial.aeval r (setLeakZero M (slotPoly M (none, d))) =
        (denomPoly M (Option.elim' 0 r)).coeff d.1 := by
    intro r d
    let φ : MvPolynomial (Option M.edges) ℚ →+* ℝ :=
      (MvPolynomial.aeval r).toRingHom.comp (setLeakZero M)
    have hφX : ∀ v : Option M.edges, φ (MvPolynomial.X v) = Option.elim' 0 r v := fun v => by
      cases v <;> simp [φ]
    change φ ((denomPoly M MvPolynomial.X).coeff d.1) = _
    rw [← Polynomial.coeff_map, denomPoly, denomPoly, ← Polynomial.coe_mapRingHom,
      RingHom.map_det, RingHom.mapMatrix_apply, Polynomial.coe_mapRingHom,
      ← Matrix.charmatrix_map, compMatrix_map]
    simp_rw [hφX]
  have heval_some : ∀ (r : M.edges → ℝ) (w : M.inputs) (d : Fin (2 * m + 2 + q)),
      MvPolynomial.aeval r (setLeakZero M (slotPoly M (some w, d))) =
        (numPoly M (Option.elim' 0 r) w.1).coeff d.1 := by
    intro r w d
    let φ : MvPolynomial (Option M.edges) ℚ →+* ℝ :=
      (MvPolynomial.aeval r).toRingHom.comp (setLeakZero M)
    have hφX : ∀ v : Option M.edges, φ (MvPolynomial.X v) = Option.elim' 0 r v := fun v => by
      cases v <;> simp [φ]
    change φ ((numPoly M MvPolynomial.X w.1).coeff d.1) = _
    rw [← Polynomial.coeff_map, numPoly, numPoly, ← Polynomial.coe_mapRingHom,
      map_adjugate_apply, Polynomial.coe_mapRingHom, ← Matrix.charmatrix_map, compMatrix_map]
    simp_rw [hφX]
  funext ⟨α, hα⟩
  rcases α with ⟨o, d⟩
  cases o with
  | none =>
    simp only [leaklessMapReal]
    rw [heval_none, heval_none, denomPoly, denomPoly, hconj, det_charmatrix_conj _ _ _ h1]
  | some w =>
    have hwV : w.1 ≠ V := fun h =>
      witnessModel_V_not_mem_inputs m hm ver q omitOpt skipCross i
        (by change V ∈ M.inputs; rw [← h]; exact w.2)
    have h1C : (symT U V s).map Polynomial.C * (symTinv U V s).map Polynomial.C = 1 := by
      rw [← map_C_mul, h1, map_C_one]
    have h2C : (symTinv U V s).map Polynomial.C * (symT U V s).map Polynomial.C = 1 := by
      rw [← map_C_mul, h2, map_C_one]
    simp only [leaklessMapReal]
    rw [heval_some, heval_some, numPoly, numPoly, hconj, charmatrix_conj _ _ _ h1,
      adjugate_conj _ _ _ h1C h2C]
    have hrow : ∀ a, (symT U V s).map Polynomial.C O a = if a = O then 1 else 0 := fun a => by
      rw [Matrix.map_apply, symT_row_of_ne hOU hOV]
      split_ifs <;> simp
    have hcol : ∀ b, (symTinv U V s).map Polynomial.C b w.1 = if b = w.1 then 1 else 0 := fun b => by
      rw [Matrix.map_apply, symTinv_col_of_ne hwV]
      split_ifs <;> simp
    have hMout : M.output = O := rfl
    rw [hMout, conj_entry_eq _ _ _ O w.1 hrow hcol]

private theorem symDeriv_mem_ker (i : Fin m)
    (hi : (witnessV m q i, witnessO m q) ∈ (witnessModel m hm ver q omitOpt skipCross).edges)
    (k : (witnessModel m hm ver q omitOpt skipCross).edges → ℝ) :
    symDeriv m hm ver q omitOpt skipCross i hi k ∈
      LinearMap.ker (((leaklessJacobian (witnessModel m hm ver q omitOpt skipCross)).map
        (MvPolynomial.aeval k)).mulVecLin) := by
  let M := witnessModel m hm ver q omitOpt skipCross
  have hF : HasFDerivAt (leaklessMapReal M)
      (LinearMap.toContinuousLinearMap
        (Matrix.toLin' ((leaklessJacobian M).map (MvPolynomial.aeval k)))) k := by
    rw [leaklessMapReal_eq_polyMap, leaklessJacobian_eq_polyJac]
    exact (hasStrictFDerivAt_polyMap _ k).hasFDerivAt
  have hcomp : HasDerivAt (leaklessMapReal M ∘ symCurve m hm ver q omitOpt skipCross i hi k)
      ((LinearMap.toContinuousLinearMap
        (Matrix.toLin' ((leaklessJacobian M).map (MvPolynomial.aeval k))))
        (symDeriv m hm ver q omitOpt skipCross i hi k)) 1 :=
    hF.comp_hasDerivAt_of_eq 1
      (hasDerivAt_symCurve m hm ver q omitOpt skipCross i hi k)
      (symCurve_one m hm ver q omitOpt skipCross i hi k).symm
  have hev : (leaklessMapReal M ∘ symCurve m hm ver q omitOpt skipCross i hi k) =ᶠ[𝓝 (1 : ℝ)]
      fun _ => leaklessMapReal M k := by
    filter_upwards [isOpen_ne.mem_nhds (one_ne_zero : (1 : ℝ) ≠ 0)] with s hs
    exact leaklessMapReal_symCurve_eq m hm ver q omitOpt skipCross i hi k hs
  have hzero : HasDerivAt (leaklessMapReal M ∘ symCurve m hm ver q omitOpt skipCross i hi k)
      0 1 :=
    (hasDerivAt_const (1 : ℝ) (leaklessMapReal M k)).congr_of_eventuallyEq hev
  have heq := hcomp.unique hzero
  rw [LinearMap.mem_ker]
  simpa using heq

private theorem symDeriv_WV (i j : Fin m)
    (hi : (witnessV m q i, witnessO m q) ∈ (witnessModel m hm ver q omitOpt skipCross).edges)
    (k : (witnessModel m hm ver q omitOpt skipCross).edges → ℝ) :
    symDeriv m hm ver q omitOpt skipCross i hi k
      ⟨(witnessW m q j, witnessV m q j),
        mem_witnessModel_edges_of_fixed (mem_witnessFixedEdges_WV m hm ver q j)⟩ =
    if j = i then
      k ⟨(witnessW m q j, witnessV m q j),
        mem_witnessModel_edges_of_fixed (mem_witnessFixedEdges_WV m hm ver q j)⟩
    else 0 := by
  dsimp only [symDeriv]
  have h1 : (witnessW m q j, witnessV m q j) ≠ (witnessV m q i, witnessO m q) :=
    fun h => witnessW_ne_V m q j i (Prod.mk.inj h).1
  have h2 : (witnessW m q j, witnessV m q j) ≠ (witnessV m q i, witnessU m q) :=
    fun h => witnessW_ne_V m q j i (Prod.mk.inj h).1
  rw [if_neg h1, if_neg h2]
  by_cases hji : j = i
  · subst hji; simp
  · have h3 : witnessV m q j ≠ witnessV m q i := fun h => hji (witnessV_injective m q h)
    have h4 : ¬ (witnessV m q j = witnessU m q ∧
        (witnessW m q j, witnessV m q i) ∈ (witnessModel m hm ver q omitOpt skipCross).edges) :=
      fun h => witnessU_ne_V m q j h.1.symm
    rw [if_neg h3, dif_neg h4, if_neg hji]

end WitnessSym

theorem witnessOptEdges_sdiff_card_le_defect (m : ℕ) (hm : 1 ≤ m) (ver : WitnessVersion)
    (q : ℕ) (omitOpt skipCross : Finset (Fin (2 * m + 2 + q) × Fin (2 * m + 2 + q))) :
    (witnessOptEdges m ver q \ omitOpt).card ≤
      defect (witnessModel m hm ver q omitOpt skipCross) := by
  let M := witnessModel m hm ver q omitOpt skipCross
  have hcl := posOrthant_subset_closure_rank_eq_genRank (leaklessJacobian M)
  have h1 : (fun _ : M.edges => (1 : ℝ)) ∈ PosOrthant M.edges := fun _ => zero_lt_one
  have hne : ({x ∈ PosOrthant M.edges |
      ((leaklessJacobian M).map (MvPolynomial.aeval x)).rank =
        genRank (leaklessJacobian M)}).Nonempty :=
    closure_nonempty_iff.mp ⟨_, hcl h1⟩
  obtain ⟨k₀, hk₀_pos, hk₀_rank⟩ := hne
  let S : Finset (Fin m) :=
    Finset.univ.filter fun i => (witnessV m q i, witnessO m q) ∈ witnessOptEdges m ver q \ omitOpt
  have hS_img : witnessOptEdges m ver q \ omitOpt =
      S.image fun i => (witnessV m q i, witnessO m q) := by
    ext e
    simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro he
      obtain ⟨i, rfl⟩ := witnessOptEdges_cases (Finset.mem_sdiff.mp he).1
      exact ⟨i, he, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact hi
  have hScard : S.card = (witnessOptEdges m ver q \ omitOpt).card := by
    rw [hS_img, Finset.card_image_of_injective _ (fun a b h =>
      witnessV_injective m q (Prod.mk.inj h).1)]
  have hS_mem : ∀ i : S, (witnessV m q i.1, witnessO m q) ∈ M.edges := fun i =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mp i.2).2)
  let A := (leaklessJacobian M).map (MvPolynomial.aeval k₀)
  let v : S → LinearMap.ker A.mulVecLin := fun i =>
    ⟨symDeriv m hm ver q omitOpt skipCross i.1 (hS_mem i) k₀,
     symDeriv_mem_ker m hm ver q omitOpt skipCross i.1 (hS_mem i) k₀⟩
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have heval := congrFun (congrArg Subtype.val hc)
      ⟨(witnessW m q j.1, witnessV m q j.1),
        mem_witnessModel_edges_of_fixed (mem_witnessFixedEdges_WV m hm ver q j.1)⟩
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Submodule.coe_zero, Pi.zero_apply, v] at heval
    simp_rw [symDeriv_WV] at heval
    rw [Finset.sum_eq_single j] at heval
    · simp only [if_pos rfl] at heval
      rcases mul_eq_zero.mp heval with hcj | hk0
      · exact hcj
      · exact absurd hk0 (ne_of_gt (hk₀_pos _))
    · intro i _ hij
      have hne : j.1 ≠ i.1 := fun h => hij (Subtype.ext h.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hle : Fintype.card S ≤ Module.finrank ℝ (LinearMap.ker A.mulVecLin) :=
    hli.fintype_card_le_finrank
  have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hrn
  have hrank : Module.finrank ℝ (LinearMap.range A.mulVecLin) = leaklessGenericRank M := by
    rw [leaklessGenericRank_eq_genRank]
    exact hk₀_rank
  rw [Fintype.card_coe, hScard] at hle
  change (witnessOptEdges m ver q \ omitOpt).card ≤ M.edges.card - leaklessGenericRank M
  omega

end LeakRemovalRange
