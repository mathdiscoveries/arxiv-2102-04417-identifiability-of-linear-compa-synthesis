/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LeakRemovalRange.ConstantRank
public import LeakRemovalRange.GenericRank
public import LeakRemovalRange.Laplacian
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The upper bound `d ≤ m - 1_{O ∈ I}`

Section 1 of the proof. At a positive edge point with zero leak, zero is a simple
eigenvalue of the leakless matrix `B` with left eigenvector `𝟙`. It continues to a
differentiable eigenpair `(λ, v)`, `vᵀ (A - λ) = 0`, `v_O = 1`, nearby (inverse function
theorem). With `T = diag v`, `B' = T A T⁻¹ - λ` is a leakless matrix on the same graph, and
`D_A(z) = D_{B'}(z - λ)`, `N_{i,A}(z) = (v_i / v_O) N_{i,B'}(z - λ)`. So the parent map
factors locally through the leakless map, the shift `λ` and the scalars `v_i`, `i ∈ I \ {O}`.
The chain rule at a nearby point of full parent rank gives `p ≤ (p - 1 - d) + 1 + m - 1_{O ∈ I}`.
-/

@[expose] public section

open scoped Topology

namespace LeakRemovalRange

variable {n : ℕ}

/-! ### Real leakless compartmental matrices and maximum principles -/

private theorem edgeElemMatrix_real_nonneg_of_ne (e : Fin n × Fin n) {i j : Fin n} (hij : i ≠ j) :
    (0 : ℝ) ≤ edgeElemMatrix e i j := by
  simp only [edgeElemMatrix]
  by_cases hj : j = e.1
  · have hi : ¬ i = e.1 := fun h => hij (h.trans hj.symm)
    simp only [hj, hi, ↓reduceIte, sub_zero]
    split_ifs <;> norm_num
  · simp [hj]

private theorem leakless_colSum_zero (M : LCM n) (k : M.edges → ℝ) (j : Fin n) :
    ∑ i, compMatrix M (Option.elim' 0 k) i j = 0 := by
  simp [colSum_compMatrix]

private theorem leakless_apply_eq_sum (M : LCM n) (k : M.edges → ℝ) (i j : Fin n) :
    compMatrix M (Option.elim' 0 k) i j =
      ∑ e : M.edges, k e * edgeElemMatrix e.1 i j := by
  simp [compMatrix, Matrix.sum_apply]

private theorem leakless_nonneg_of_ne (M : LCM n) {k : M.edges → ℝ} (hk : k ∈ PosOrthant M.edges)
    {i j : Fin n} (hij : i ≠ j) :
    0 ≤ compMatrix M (Option.elim' 0 k) i j := by
  rw [leakless_apply_eq_sum]
  exact Finset.sum_nonneg fun e _ =>
    mul_nonneg (le_of_lt (hk e)) (edgeElemMatrix_real_nonneg_of_ne e.1 hij)

private theorem leakless_pos_of_mem_edges {M : LCM n} (hvalid : IsValidLCM M)
    {k : M.edges → ℝ} (hk : k ∈ PosOrthant M.edges) {x y : Fin n} (hxy : (x, y) ∈ M.edges) :
    0 < compMatrix M (Option.elim' 0 k) y x := by
  have hne : y ≠ x := Ne.symm (hvalid.2.1 (x, y) hxy)
  rw [leakless_apply_eq_sum]
  refine Finset.sum_pos'
    (fun e _ => mul_nonneg (le_of_lt (hk e)) (edgeElemMatrix_real_nonneg_of_ne e.1 hne))
    ⟨⟨(x, y), hxy⟩, Finset.mem_univ _, ?_⟩
  have h1 : (edgeElemMatrix (x, y) y x : ℝ) = 1 := by
    simp [edgeElemMatrix, hne]
  rw [h1, mul_one]
  exact hk ⟨(x, y), hxy⟩

private theorem leakless_diag_nonpos (M : LCM n) {k : M.edges → ℝ} (hk : k ∈ PosOrthant M.edges)
    (i : Fin n) :
    compMatrix M (Option.elim' 0 k) i i ≤ 0 := by
  have hsum := leakless_colSum_zero M k i
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hsum
  have hoff : 0 ≤ ∑ a ∈ Finset.univ.erase i, compMatrix M (Option.elim' 0 k) a i :=
    Finset.sum_nonneg fun a ha => leakless_nonneg_of_ne M hk (Finset.ne_of_mem_erase ha)
  linarith

/-- Left maximum principle: at positive edge rates the left kernel of the leakless matrix
consists of constant vectors. -/
theorem vecMul_leakless_eq_zero_const {M : LCM n} (hvalid : IsValidLCM M)
    {k : M.edges → ℝ} (hk : k ∈ PosOrthant M.edges) {x : Fin n → ℝ}
    (hx : Matrix.vecMul x (compMatrix M (Option.elim' 0 k)) = 0) (i j : Fin n) :
    x i = x j := by
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_max_image Finset.univ x ⟨i, Finset.mem_univ i⟩
  have hcol : ∀ u : Fin n,
      ∑ a : Fin n, (x u - x a) * compMatrix M (Option.elim' 0 k) a u = 0 := by
    intro u
    have hu : ∑ a : Fin n, x a * compMatrix M (Option.elim' 0 k) a u = 0 := by
      simpa only [Matrix.vecMul, dotProduct, Pi.zero_apply] using congrFun hx u
    calc ∑ a : Fin n, (x u - x a) * compMatrix M (Option.elim' 0 k) a u
        = x u * (∑ a : Fin n, compMatrix M (Option.elim' 0 k) a u) -
            ∑ a : Fin n, x a * compMatrix M (Option.elim' 0 k) a u := by
          simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = 0 := by rw [leakless_colSum_zero, mul_zero, hu, sub_self]
  have hprop : ∀ v : Fin n,
      Relation.ReflTransGen (fun a b => (a, b) ∈ M.edges) j₀ v → x v = x j₀ := by
    intro v hv
    induction hv with
    | refl => rfl
    | @tail u w _ huw ih =>
      have hnn : ∀ a ∈ Finset.univ,
          0 ≤ (x u - x a) * compMatrix M (Option.elim' 0 k) a u := by
        intro a _
        by_cases hau : a = u
        · rw [hau, sub_self, zero_mul]
        · exact mul_nonneg (by linarith [hj₀ a (Finset.mem_univ a)])
            (leakless_nonneg_of_ne M hk hau)
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp (hcol u) w (Finset.mem_univ w)
      rcases mul_eq_zero.mp h0 with h | h
      · linarith
      · exact absurd h (ne_of_gt (leakless_pos_of_mem_edges hvalid hk huw))
  exact (hprop i (hvalid.2.2.2 j₀ i)).trans (hprop j (hvalid.2.2.2 j₀ j)).symm

/-- A nonzero right kernel vector of the leakless matrix at positive edge rates has
nonzero coordinate sum (it has one strict sign). -/
theorem sum_ne_zero_of_mulVec_leakless_eq_zero {M : LCM n} (hvalid : IsValidLCM M)
    {k : M.edges → ℝ} (hk : k ∈ PosOrthant M.edges) {π : Fin n → ℝ}
    (hπ : (compMatrix M (Option.elim' 0 k)).mulVec π = 0) (hne : π ≠ 0) :
    ∑ i, π i ≠ 0 := by
  let B := compMatrix M (Option.elim' 0 k)
  have habs_nonneg : ∀ i : Fin n, 0 ≤ B.mulVec (fun j => |π j|) i := by
    intro i
    have hi : ∑ j : Fin n, B i j * π j = 0 := by
      simpa only [Matrix.mulVec, dotProduct, Pi.zero_apply] using congrFun hπ i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hi
    have hdiag : 0 ≤ -B i i := neg_nonneg.mpr (leakless_diag_nonpos M hk i)
    have h1 : (-B i i) * π i = ∑ j ∈ Finset.univ.erase i, B i j * π j := by linarith
    have hle : (-B i i) * |π i| ≤ ∑ j ∈ Finset.univ.erase i, B i j * |π j| := by
      calc (-B i i) * |π i|
          = |(-B i i) * π i| := by rw [abs_mul, abs_of_nonneg hdiag]
        _ = |∑ j ∈ Finset.univ.erase i, B i j * π j| := by rw [h1]
        _ ≤ ∑ j ∈ Finset.univ.erase i, |B i j * π j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ Finset.univ.erase i, B i j * |π j| := by
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [abs_mul, abs_of_nonneg (leakless_nonneg_of_ne M hk (Ne.symm (Finset.ne_of_mem_erase hj)))]
    show 0 ≤ ∑ j : Fin n, B i j * |π j|
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    linarith
  have habs_sum : ∑ i : Fin n, B.mulVec (fun j => |π j|) i = 0 := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.sum_mul, leakless_colSum_zero, zero_mul]
  have habs : B.mulVec (fun j => |π j|) = 0 := by
    funext i
    exact (Finset.sum_eq_zero_iff_of_nonneg fun a _ => habs_nonneg a).mp habs_sum i (Finset.mem_univ i)
  have hzero_prop : ∀ u : Fin n → ℝ, (∀ i, 0 ≤ u i) → B.mulVec u = 0 →
      ∀ a, u a = 0 → ∀ v, u v = 0 := by
    intro u hunn hu a ha v
    refine Relation.ReflTransGen.head_induction_on (hvalid.2.2.2 v a) ha ?_
    intro x y hxy _ hy
    have hrow : ∑ j : Fin n, B y j * u j = 0 := by
      simpa only [Matrix.mulVec, dotProduct, Pi.zero_apply] using congrFun hu y
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y), hy, mul_zero, zero_add] at hrow
    have hnn : ∀ j ∈ Finset.univ.erase y, 0 ≤ B y j * u j := fun j hj =>
      mul_nonneg (leakless_nonneg_of_ne M hk (Ne.symm (Finset.ne_of_mem_erase hj))) (hunn j)
    have hxmem : x ∈ Finset.univ.erase y :=
      Finset.mem_erase.mpr ⟨hvalid.2.1 (x, y) hxy, Finset.mem_univ x⟩
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hrow x hxmem
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h (ne_of_gt (leakless_pos_of_mem_edges hvalid hk hxy))
    · exact h
  have hne_coord : ∃ j : Fin n, π j ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨j₁, hj₁⟩ := hne_coord
  let i₀ : Fin n := ⟨0, hvalid.1⟩
  by_cases hsign : 0 ≤ π i₀
  · let q : Fin n → ℝ := fun i => |π i| - π i
    have hq_nn : ∀ i, 0 ≤ q i := fun i => sub_nonneg.mpr (le_abs_self _)
    have hq_mv : B.mulVec q = 0 := by
      change B.mulVec ((fun i => |π i|) - π) = 0
      rw [Matrix.mulVec_sub, habs, hπ, sub_self]
    have hq0 : ∀ i, q i = 0 := hzero_prop q hq_nn hq_mv i₀ (by simp [q, abs_of_nonneg hsign])
    have hπ_nn : ∀ i, 0 ≤ π i := fun i => by
      have := hq0 i
      have ha : 0 ≤ |π i| := abs_nonneg _
      dsimp [q] at this
      linarith
    have hpos : 0 < ∑ i : Fin n, π i :=
      Finset.sum_pos' (fun i _ => hπ_nn i)
        ⟨j₁, Finset.mem_univ j₁, lt_of_le_of_ne (hπ_nn j₁) hj₁.symm⟩
    exact ne_of_gt hpos
  · let p : Fin n → ℝ := fun i => |π i| + π i
    have hp_nn : ∀ i, 0 ≤ p i := fun i => by
      have := neg_le_abs (π i)
      dsimp [p]
      linarith
    have hp_mv : B.mulVec p = 0 := by
      change B.mulVec ((fun i => |π i|) + π) = 0
      rw [Matrix.mulVec_add, habs, hπ, add_zero]
    have hp0 : ∀ i, p i = 0 := hzero_prop p hp_nn hp_mv i₀
      (by simp [p, abs_of_nonpos (le_of_not_ge hsign)])
    have hπ_np : ∀ i, 0 ≤ -π i := fun i => by
      have := hp0 i
      have ha : 0 ≤ |π i| := abs_nonneg _
      dsimp [p] at this
      linarith
    have hpos : 0 < ∑ i : Fin n, (-π i) :=
      Finset.sum_pos' (fun i _ => hπ_np i)
        ⟨j₁, Finset.mem_univ j₁, lt_of_le_of_ne (hπ_np j₁) (neg_ne_zero.mpr hj₁).symm⟩
    rw [Finset.sum_neg_distrib] at hpos
    linarith

/-! ### Similarity transformation and polynomial shift/scaling identities -/

private theorem compMatrix_conjugate_sub_smul (M : LCM n) (r : Option M.edges → ℝ) (l : ℝ)
    (v : Fin n → ℝ) (hv : ∀ i, v i ≠ 0)
    (heig : Matrix.vecMul v (compMatrix M r) = l • v) :
    Matrix.diagonal v * compMatrix M r * Matrix.diagonal (fun i => (v i)⁻¹) -
        l • (1 : Matrix (Fin n) (Fin n) ℝ) =
      compMatrix M (Option.elim' 0 fun e : M.edges => v e.1.2 * (v e.1.1)⁻¹ * r (some e)) := by
  let k' : M.edges → ℝ := fun e => v e.1.2 * (v e.1.1)⁻¹ * r (some e)
  let C : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.diagonal v * compMatrix M r * Matrix.diagonal (fun i => (v i)⁻¹) - l • 1
  have hC_apply : ∀ i j, C i j =
      v i * compMatrix M r i j * (v j)⁻¹ - (if i = j then l else 0) := by
    intro i j
    simp [C, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.one_apply]
  have hoff : ∀ i j, i ≠ j → C i j = compMatrix M (Option.elim' 0 k') i j := by
    intro i j hij
    rw [hC_apply, ite_eq_right_iff.mpr (fun h => (hij h).elim), sub_zero, leakless_apply_eq_sum]
    have hleak : (leakElemMatrix M.leak i j : ℝ) = 0 := by
      simp only [leakElemMatrix]
      exact ite_eq_right_iff.mpr fun ⟨hi, hj⟩ => (hij (hi.trans hj.symm)).elim
    have hA : compMatrix M r i j = ∑ e : M.edges, r (some e) * edgeElemMatrix e.1 i j := by
      simp [compMatrix, Matrix.sum_apply, hleak]
    rw [hA, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hj : j = e.1.1
    · by_cases hi : i = e.1.2
      · rw [hi, hj]
        dsimp [k']
        ring
      · have hi' : i ≠ e.1.1 := fun h => hij (h.trans hj.symm)
        simp [edgeElemMatrix, hj, hi, hi']
    · simp [edgeElemMatrix, hj]
  have hcolC : ∀ j, ∑ i, C i j = 0 := by
    intro j
    calc ∑ i, C i j
        = ∑ i, (v i * compMatrix M r i j * (v j)⁻¹ - (if i = j then l else 0)) :=
          Finset.sum_congr rfl fun i _ => hC_apply i j
      _ = (∑ i, v i * compMatrix M r i j) * (v j)⁻¹ - l := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_ite_eq' Finset.univ j]
          simp
      _ = (Matrix.vecMul v (compMatrix M r) j) * (v j)⁻¹ - l := rfl
      _ = (l * v j) * (v j)⁻¹ - l := by rw [heig]; rfl
      _ = 0 := by rw [mul_assoc, mul_inv_cancel₀ (hv j), mul_one, sub_self]
  ext i j
  by_cases hij : i = j
  · subst hij
    have h1 := hcolC i
    have h2 := leakless_colSum_zero M k' i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h1 h2
    have hrest : ∑ a ∈ Finset.univ.erase i, C a i =
        ∑ a ∈ Finset.univ.erase i, compMatrix M (Option.elim' 0 k') a i :=
      Finset.sum_congr rfl fun a ha => hoff a i (Finset.ne_of_mem_erase ha)
    linarith
  · exact hoff i j hij

private theorem adjugate_diagonal_mul_mul_diagonal {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (u uinv : Fin n → R) (hu : ∀ i, u i * uinv i = 1) :
    (Matrix.diagonal u * A * Matrix.diagonal uinv).adjugate =
      Matrix.diagonal u * A.adjugate * Matrix.diagonal uinv := by
  have h1 : Matrix.diagonal u * Matrix.diagonal uinv = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [hu i]
    · simp [hij]
  have h2 : Matrix.diagonal uinv * Matrix.diagonal u = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [mul_comm, hu i]
    · simp [hij]
  have hadj_inv : (Matrix.diagonal uinv).adjugate =
      (Matrix.diagonal uinv).det • Matrix.diagonal u := by
    calc (Matrix.diagonal uinv).adjugate
        = 1 * (Matrix.diagonal uinv).adjugate := (Matrix.one_mul _).symm
      _ = (Matrix.diagonal u * Matrix.diagonal uinv) * (Matrix.diagonal uinv).adjugate := by
          rw [h1]
      _ = Matrix.diagonal u * (Matrix.diagonal uinv * (Matrix.diagonal uinv).adjugate) :=
          Matrix.mul_assoc _ _ _
      _ = Matrix.diagonal u * ((Matrix.diagonal uinv).det • (1 : Matrix (Fin n) (Fin n) R)) := by
          rw [Matrix.mul_adjugate]
      _ = (Matrix.diagonal uinv).det • Matrix.diagonal u := by
          rw [Matrix.mul_smul, Matrix.mul_one]
  have hadj : (Matrix.diagonal u).adjugate =
      (Matrix.diagonal u).det • Matrix.diagonal uinv := by
    calc (Matrix.diagonal u).adjugate
        = 1 * (Matrix.diagonal u).adjugate := (Matrix.one_mul _).symm
      _ = (Matrix.diagonal uinv * Matrix.diagonal u) * (Matrix.diagonal u).adjugate := by
          rw [h2]
      _ = Matrix.diagonal uinv * (Matrix.diagonal u * (Matrix.diagonal u).adjugate) :=
          Matrix.mul_assoc _ _ _
      _ = Matrix.diagonal uinv * ((Matrix.diagonal u).det • (1 : Matrix (Fin n) (Fin n) R)) := by
          rw [Matrix.mul_adjugate]
      _ = (Matrix.diagonal u).det • Matrix.diagonal uinv := by
          rw [Matrix.mul_smul, Matrix.mul_one]
  have hdet : (Matrix.diagonal u).det * (Matrix.diagonal uinv).det = 1 := by
    rw [← Matrix.det_mul, h1, Matrix.det_one]
  rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, hadj_inv, hadj,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, smul_smul, mul_comm, hdet, one_smul,
    Matrix.mul_assoc]

private theorem charmatrix_conjugate_eq_map_taylor (A B' : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) (hv : ∀ i, v i ≠ 0) (l : ℝ)
    (hB' : Matrix.diagonal v * A * Matrix.diagonal (fun i => (v i)⁻¹) -
      l • (1 : Matrix (Fin n) (Fin n) ℝ) = B') :
    Matrix.diagonal (fun i => Polynomial.C (v i)) * Matrix.charmatrix A *
        Matrix.diagonal (fun i => Polynomial.C (v i)⁻¹) =
      (Matrix.charmatrix B').map (Polynomial.taylorAlgHom (-l)).toRingHom := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply]
  change Polynomial.C (v i) * Matrix.charmatrix A i j * Polynomial.C (v j)⁻¹ =
    Polynomial.taylor (-l) (Matrix.charmatrix B' i j)
  have hBij : B' i j = v i * A i j * (v j)⁻¹ - (if i = j then l else 0) := by
    have := congrFun (congrFun hB' i) j
    simpa [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.one_apply] using this.symm
  by_cases hij : i = j
  · subst hij
    rw [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_eq, hBij]
    simp only [↓reduceIte, map_sub, Polynomial.taylor_X, Polynomial.taylor_C, map_neg, mul_sub,
      sub_mul]
    rw [mul_comm (Polynomial.C (v i)) Polynomial.X, mul_assoc, ← Polynomial.C_mul,
      mul_inv_cancel₀ (hv i), Polynomial.C_1, mul_one, ← Polynomial.C_mul, ← Polynomial.C_mul]
    ring
  · rw [Matrix.charmatrix_apply_ne _ _ _ hij, Matrix.charmatrix_apply_ne _ _ _ hij, hBij]
    simp only [hij, ↓reduceIte, sub_zero, map_neg, Polynomial.taylor_C, mul_neg, neg_mul,
      ← Polynomial.C_mul]

private theorem denomPoly_eq_taylor (M : LCM n) (r : Option M.edges → ℝ) (l : ℝ)
    (v : Fin n → ℝ) (hv : ∀ i, v i ≠ 0)
    (heig : Matrix.vecMul v (compMatrix M r) = l • v) :
    denomPoly M r = Polynomial.taylor (-l)
      (denomPoly M (Option.elim' 0 fun e : M.edges => v e.1.2 * (v e.1.1)⁻¹ * r (some e))) := by
  let k' : M.edges → ℝ := fun e => v e.1.2 * (v e.1.1)⁻¹ * r (some e)
  have hB' := compMatrix_conjugate_sub_smul M r l v hv heig
  have hch := charmatrix_conjugate_eq_map_taylor (compMatrix M r)
    (compMatrix M (Option.elim' 0 k')) v hv l hB'
  have hdet_diag :
      (Matrix.diagonal fun i => Polynomial.C (v i)).det *
        (Matrix.diagonal fun i => Polynomial.C (v i)⁻¹).det = 1 := by
    rw [← Matrix.det_mul]
    have h1 : Matrix.diagonal (fun i => Polynomial.C (v i)) *
        Matrix.diagonal (fun i => Polynomial.C (v i)⁻¹) = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [← Polynomial.C_mul, mul_inv_cancel₀ (hv i)]
      · simp [hij]
    rw [h1, Matrix.det_one]
  unfold denomPoly
  calc (Matrix.charmatrix (compMatrix M r)).det
      = (Matrix.diagonal (fun i => Polynomial.C (v i)) *
          Matrix.charmatrix (compMatrix M r) *
          Matrix.diagonal (fun i => Polynomial.C (v i)⁻¹)).det := by
        rw [Matrix.det_mul, Matrix.det_mul]
        calc (Matrix.charmatrix (compMatrix M r)).det
            = ((Matrix.diagonal fun i => Polynomial.C (v i)).det *
                (Matrix.diagonal fun i => Polynomial.C (v i)⁻¹).det) *
                (Matrix.charmatrix (compMatrix M r)).det := by rw [hdet_diag, one_mul]
          _ = _ := by ring
    _ = ((Matrix.charmatrix (compMatrix M (Option.elim' 0 k'))).map
          (Polynomial.taylorAlgHom (-l)).toRingHom).det := by rw [hch]
    _ = Polynomial.taylor (-l)
          (Matrix.charmatrix (compMatrix M (Option.elim' 0 k'))).det := by
        rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
        rfl

private theorem numPoly_eq_mul_taylor (M : LCM n) (r : Option M.edges → ℝ) (l : ℝ)
    (v : Fin n → ℝ) (hv : ∀ i, v i ≠ 0) (hvO : v M.output = 1)
    (heig : Matrix.vecMul v (compMatrix M r) = l • v) (i : Fin n) :
    numPoly M r i = Polynomial.C (v i) * Polynomial.taylor (-l)
      (numPoly M (Option.elim' 0 fun e : M.edges => v e.1.2 * (v e.1.1)⁻¹ * r (some e)) i) := by
  let k' : M.edges → ℝ := fun e => v e.1.2 * (v e.1.1)⁻¹ * r (some e)
  have hB' := compMatrix_conjugate_sub_smul M r l v hv heig
  have hch := charmatrix_conjugate_eq_map_taylor (compMatrix M r)
    (compMatrix M (Option.elim' 0 k')) v hv l hB'
  have hu : ∀ j, Polynomial.C (v j) * Polynomial.C (v j)⁻¹ = 1 := fun j => by
    rw [← Polynomial.C_mul, mul_inv_cancel₀ (hv j), Polynomial.C_1]
  have hadj := adjugate_diagonal_mul_mul_diagonal (Matrix.charmatrix (compMatrix M r))
    (fun j => Polynomial.C (v j)) (fun j => Polynomial.C (v j)⁻¹) hu
  rw [hch] at hadj
  have hentry := congrFun (congrFun hadj M.output) i
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, hvO, map_one, one_mul] at hentry
  rw [← map_adjugate_apply] at hentry
  unfold numPoly
  calc (Matrix.charmatrix (compMatrix M r)).adjugate M.output i
      = Polynomial.C (v i) *
          ((Matrix.charmatrix (compMatrix M r)).adjugate M.output i * Polynomial.C (v i)⁻¹) := by
        rw [mul_comm (Polynomial.C (v i)), mul_assoc, mul_comm (Polynomial.C (v i)⁻¹), hu i,
          mul_one]
    _ = Polynomial.C (v i) *
          Polynomial.taylor (-l)
            ((Matrix.charmatrix (compMatrix M (Option.elim' 0 k'))).adjugate M.output i) := by
        rw [← hentry]
        rfl

/-! ### Degree bounds and explicit Taylor coefficient formulas -/

private theorem charmatrix_adjugate_coeff_eq_zero (A : Matrix (Fin n) (Fin n) ℝ)
    (hn : 1 ≤ n) (O i : Fin n) {k : ℕ} (hk : n ≤ k) :
    ((Matrix.charmatrix A).adjugate O i).coeff k = 0 := by
  rw [Matrix.adjugate_apply]
  let B := (Matrix.charmatrix A).updateRow i (Pi.single O (1 : Polynomial ℝ))
  have hdeg_entry : ∀ a b : Fin n, (B a b).natDegree ≤ if a = i then 0 else 1 := by
    intro a b
    by_cases ha : a = i
    · subst ha
      simp only [B, Matrix.updateRow_self, ↓reduceIte]
      by_cases hb : b = O
      · subst hb; simp
      · simp [Pi.single_eq_of_ne hb]
    · simp only [B, Matrix.updateRow_ne ha, ha, ↓reduceIte]
      by_cases hab : a = b
      · subst hab
        rw [Matrix.charmatrix_apply_eq]
        exact Polynomial.natDegree_X_sub_C_le _
      · rw [Matrix.charmatrix_apply_ne _ _ _ hab]
        simp
  have hdet_deg : B.det.natDegree ≤ n - 1 := by
    rw [Matrix.det_apply]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    refine Finset.sup_le fun σ _ => ?_
    have hz : (Equiv.Perm.sign σ • ∏ a : Fin n, B (σ a) a).natDegree ≤
        (∏ a : Fin n, B (σ a) a).natDegree := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    refine hz.trans ((Polynomial.natDegree_prod_le Finset.univ fun a => B (σ a) a).trans ?_)
    let a₀ := σ.symm i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
    have h0 : (B (σ a₀) a₀).natDegree = 0 :=
      Nat.eq_zero_of_le_zero (by simpa [a₀] using hdeg_entry (σ a₀) a₀)
    have hrest : ∑ a ∈ Finset.univ.erase a₀, (B (σ a) a).natDegree ≤
        ∑ _a ∈ Finset.univ.erase a₀, 1 :=
      Finset.sum_le_sum fun a ha => by
        have hne : σ a ≠ i := fun h =>
          Finset.ne_of_mem_erase ha (by rw [← σ.symm_apply_apply a, h])
        simpa [hne] using hdeg_entry (σ a) a
    rw [h0, zero_add]
    refine hrest.trans ?_
    simp [Finset.card_erase_of_mem]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdet_deg (by omega))

private theorem polynomial_eq_sum_monomial_of_coeff_zero {p : Polynomial ℝ} {m : ℕ}
    (hp : ∀ k, m ≤ k → p.coeff k = 0) :
    p = ∑ j ∈ Finset.range m, Polynomial.monomial j (p.coeff j) := by
  ext k
  rw [Polynomial.finsetSum_coeff]
  by_cases hk : k < m
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk; simp [Polynomial.coeff_monomial, hbk]
    · intro hk'; exact absurd (Finset.mem_range.mpr hk) hk'
  · rw [hp k (not_lt.mp hk), Finset.sum_eq_zero]
    intro b hb
    have hbk : b ≠ k := ne_of_lt ((Finset.mem_range.mp hb).trans_le (not_lt.mp hk))
    simp [Polynomial.coeff_monomial, hbk]

private theorem taylor_coeff_eq_sum {p : Polynomial ℝ} {m : ℕ}
    (hp : ∀ k, m ≤ k → p.coeff k = 0) (l : ℝ) (r : ℕ) :
    (Polynomial.taylor (-l) p).coeff r =
      ∑ j ∈ Finset.range m, p.coeff j * (j.choose r : ℝ) * (-l) ^ (j - r) := by
  conv_lhs => rw [polynomial_eq_sum_monomial_of_coeff_zero hp]
  rw [map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.taylor_coeff, Polynomial.hasseDeriv_monomial, Polynomial.eval_monomial]
  ring

private theorem denomPoly_taylor_coeff (M : LCM n) (r : Option M.edges → ℝ) (l : ℝ) (t : ℕ) :
    (Polynomial.taylor (-l) (denomPoly M r)).coeff t =
      (n.choose t : ℝ) * (-l) ^ (n - t) +
        ∑ j : Fin n, (denomPoly M r).coeff j.1 * (j.1.choose t : ℝ) * (-l) ^ (j.1 - t) := by
  have hdeg : (denomPoly M r).natDegree = n := by
    change (compMatrix M r).charpoly.natDegree = n
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hmon : (denomPoly M r).coeff n = 1 := by
    have h1 := (Matrix.charpoly_monic (compMatrix M r)).coeff_natDegree
    have h2 : (compMatrix M r).charpoly.natDegree = n := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    exact (congrArg (compMatrix M r).charpoly.coeff h2).symm.trans h1
  have hzero : ∀ k, n + 1 ≤ k → (denomPoly M r).coeff k = 0 := fun k hk =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw [taylor_coeff_eq_sum hzero, Finset.sum_range_succ, hmon, one_mul, add_comm,
    ← Fin.sum_univ_eq_sum_range]

private theorem numPoly_taylor_coeff (M : LCM n) (hn : 1 ≤ n) (r : Option M.edges → ℝ) (l : ℝ)
    (i : Fin n) (t : ℕ) :
    (Polynomial.taylor (-l) (numPoly M r i)).coeff t =
      ∑ j : Fin n, (numPoly M r i).coeff j.1 * (j.1.choose t : ℝ) * (-l) ^ (j.1 - t) := by
  have hzero : ∀ k, n ≤ k → (numPoly M r i).coeff k = 0 := fun k hk =>
    charmatrix_adjugate_coeff_eq_zero (compMatrix M r) hn M.output i hk
  rw [taylor_coeff_eq_sum hzero, ← Fin.sum_univ_eq_sum_range]

/-! ### Bridging `aeval` on `slotPoly` with `denomPoly`/`numPoly` -/

private theorem aeval_denomPoly_coeff (M : LCM n) (r : Option M.edges → ℝ) (j : ℕ) :
    MvPolynomial.aeval r
        ((denomPoly M (MvPolynomial.X : Option M.edges → MvPolynomial (Option M.edges) ℚ)).coeff j) =
      (denomPoly M r).coeff j := by
  let φ : MvPolynomial (Option M.edges) ℚ →+* ℝ := (MvPolynomial.aeval r).toRingHom
  have hM : (compMatrix M
      (MvPolynomial.X : Option M.edges → MvPolynomial (Option M.edges) ℚ)).map φ =
      compMatrix M r := by
    rw [compMatrix_map]
    congr 1
    funext v
    simp [φ]
  change φ ((denomPoly M MvPolynomial.X).coeff j) = _
  rw [← Polynomial.coeff_map]
  refine congrArg (fun p : Polynomial ℝ => p.coeff j) ?_
  unfold denomPoly
  rw [← Polynomial.coe_mapRingHom, RingHom.map_det, RingHom.mapMatrix_apply,
    Polynomial.coe_mapRingHom, ← Matrix.charmatrix_map, hM]

private theorem aeval_numPoly_coeff (M : LCM n) (r : Option M.edges → ℝ) (i : Fin n) (j : ℕ) :
    MvPolynomial.aeval r
        ((numPoly M (MvPolynomial.X : Option M.edges → MvPolynomial (Option M.edges) ℚ) i).coeff j) =
      (numPoly M r i).coeff j := by
  let φ : MvPolynomial (Option M.edges) ℚ →+* ℝ := (MvPolynomial.aeval r).toRingHom
  have hM : (compMatrix M
      (MvPolynomial.X : Option M.edges → MvPolynomial (Option M.edges) ℚ)).map φ =
      compMatrix M r := by
    rw [compMatrix_map]
    congr 1
    funext v
    simp [φ]
  change φ ((numPoly M MvPolynomial.X i).coeff j) = _
  rw [← Polynomial.coeff_map]
  refine congrArg (fun p : Polynomial ℝ => p.coeff j) ?_
  unfold numPoly
  rw [← Polynomial.coe_mapRingHom, map_adjugate_apply, Polynomial.coe_mapRingHom,
    ← Matrix.charmatrix_map, hM]

private theorem aeval_setLeakZero (M : LCM n) (k : M.edges → ℝ)
    (P : MvPolynomial (Option M.edges) ℚ) :
    MvPolynomial.aeval k (setLeakZero M P) = MvPolynomial.aeval (Option.elim' 0 k) P := by
  have h : (MvPolynomial.aeval k).toRingHom.comp (setLeakZero M) =
      (MvPolynomial.aeval (Option.elim' 0 k)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro q; simp [setLeakZero]
    · intro v; cases v <;> simp [setLeakZero]
  exact RingHom.congr_fun h P

/-! ### Local factorization map `Φ` -/

private noncomputable def slotCoeffOrConst (M : LCM n) (y : parentSlots M → ℝ)
    (α : Option M.inputs × Fin n) : ℝ :=
  if h : α ∈ parentSlots M then y ⟨α, h⟩
  else MvPolynomial.aeval (0 : Option M.edges → ℝ) (slotPoly M α)

private theorem slotCoeffOrConst_leaklessMapReal (M : LCM n) (k : M.edges → ℝ)
    (α : Option M.inputs × Fin n) :
    slotCoeffOrConst M (leaklessMapReal M k) α =
      MvPolynomial.aeval (Option.elim' 0 k) (slotPoly M α) := by
  classical
  unfold slotCoeffOrConst
  split_ifs with h
  · exact aeval_setLeakZero M k (slotPoly M α)
  · have hnc : ¬ IsNonconstant (slotPoly M α) := fun hnc =>
      h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnc⟩)
    unfold IsNonconstant at hnc
    push Not at hnc
    obtain ⟨c, hc⟩ := hnc
    rw [hc, MvPolynomial.aeval_C, MvPolynomial.aeval_C]

private noncomputable def factorMap (M : LCM n)
    (z : (parentSlots M → ℝ) × ℝ × (↥(M.inputs.erase M.output) → ℝ))
    (α : parentSlots M) : ℝ :=
  match α.1 with
  | (none, r) =>
      (n.choose r.1 : ℝ) * (-z.2.1) ^ (n - r.1) +
        ∑ j : Fin n, slotCoeffOrConst M z.1 (none, j) * (j.1.choose r.1 : ℝ) *
          (-z.2.1) ^ (j.1 - r.1)
  | (some i, r) =>
      (if h : i.1 = M.output then (1 : ℝ)
       else z.2.2 ⟨i.1, Finset.mem_erase.mpr ⟨h, i.2⟩⟩) *
        ∑ j : Fin n, slotCoeffOrConst M z.1 (some i, j) * (j.1.choose r.1 : ℝ) *
          (-z.2.1) ^ (j.1 - r.1)

private theorem parentMapReal_eq_factorMap {M : LCM n} (hn : 1 ≤ n)
    (r : Option M.edges → ℝ) (l : ℝ) (v : Fin n → ℝ)
    (hv : ∀ i, v i ≠ 0) (hvO : v M.output = 1)
    (heig : Matrix.vecMul v (compMatrix M r) = l • v) :
    parentMapReal M r =
      factorMap M
        (leaklessMapReal M (fun e : M.edges => v e.1.2 * (v e.1.1)⁻¹ * r (some e)),
          l, fun w : ↥(M.inputs.erase M.output) => v w.1) := by
  funext α
  obtain ⟨⟨o, t⟩, hα⟩ := α
  cases o with
  | none =>
    show MvPolynomial.aeval r ((denomPoly M MvPolynomial.X).coeff t.1) = _
    rw [aeval_denomPoly_coeff, denomPoly_eq_taylor M r l v hv heig, denomPoly_taylor_coeff]
    dsimp only [factorMap]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [slotCoeffOrConst_leaklessMapReal, show slotPoly M (none, j) =
      (denomPoly M MvPolynomial.X).coeff j.1 from rfl, aeval_denomPoly_coeff]
  | some i =>
    show MvPolynomial.aeval r ((numPoly M MvPolynomial.X i.1).coeff t.1) = _
    rw [aeval_numPoly_coeff, numPoly_eq_mul_taylor M r l v hv hvO heig i.1,
      Polynomial.coeff_C_mul, numPoly_taylor_coeff M hn]
    dsimp only [factorMap]
    refine congrArg₂ (· * ·) ?_ (Finset.sum_congr rfl fun j _ => ?_)
    · split_ifs with h
      · rw [h, hvO]
      · rfl
    · rw [slotCoeffOrConst_leaklessMapReal, show slotPoly M (some i, j) =
        (numPoly M MvPolynomial.X i.1).coeff j.1 from rfl, aeval_numPoly_coeff]

private theorem differentiableAt_factorMap (M : LCM n)
    (z : (parentSlots M → ℝ) × ℝ × (↥(M.inputs.erase M.output) → ℝ)) :
    DifferentiableAt ℝ (factorMap M) z := by
  let Z := (parentSlots M → ℝ) × ℝ × (↥(M.inputs.erase M.output) → ℝ)
  have hfst : DifferentiableAt ℝ (fun w : Z => w.1) z := differentiableAt_id.fst
  have hsnd1 : DifferentiableAt ℝ (fun w : Z => w.2.1) z := differentiableAt_id.snd.fst
  have hsnd2 : DifferentiableAt ℝ (fun w : Z => w.2.2) z := differentiableAt_id.snd.snd
  have hslot : ∀ β : Option M.inputs × Fin n,
      DifferentiableAt ℝ (fun w : Z => slotCoeffOrConst M w.1 β) z := by
    intro β
    unfold slotCoeffOrConst
    split_ifs with h
    · exact differentiableAt_pi.mp hfst ⟨β, h⟩
    · exact differentiableAt_const _
  have hl : DifferentiableAt ℝ (fun w : Z => -w.2.1) z := hsnd1.fun_neg
  refine differentiableAt_pi.mpr fun α => ?_
  obtain ⟨⟨o, t⟩, hα⟩ := α
  cases o with
  | none =>
    dsimp only [factorMap]
    refine ((differentiableAt_const _).mul (hl.pow _)).add ?_
    exact DifferentiableAt.fun_sum fun j _ =>
      ((hslot (none, j)).mul (differentiableAt_const _)).mul (hl.pow _)
  | some i =>
    dsimp only [factorMap]
    have hsc : DifferentiableAt ℝ
        (fun w : Z =>
          if h : i.1 = M.output then (1 : ℝ)
          else w.2.2 ⟨i.1, Finset.mem_erase.mpr ⟨h, i.2⟩⟩) z := by
      by_cases hi : i.1 = M.output
      · simp only [hi, ↓reduceDIte]; exact differentiableAt_const _
      · simp only [hi, ↓reduceDIte]
        exact differentiableAt_pi.mp hsnd2 ⟨i.1, Finset.mem_erase.mpr ⟨hi, i.2⟩⟩
    refine hsc.mul ?_
    exact DifferentiableAt.fun_sum fun j _ =>
      ((hslot (some i, j)).mul (differentiableAt_const _)).mul (hl.pow _)

/-! ### Local eigenpair continuation via the inverse function theorem -/

private noncomputable def compMatrixEntryLM (M : LCM n) (i j : Fin n) :
    (Option M.edges → ℝ) →ₗ[ℝ] ℝ where
  toFun r := compMatrix M r i j
  map_add' r₁ r₂ := by
    simp only [compMatrix, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply,
      Pi.add_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' c r := by
    simp only [compMatrix, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply,
      Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum, mul_sub]

private theorem analyticAt_finset_sum {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → E → ℝ) (x : E) (hf : ∀ i ∈ s, AnalyticAt ℝ (f i) x) :
    AnalyticAt ℝ (fun y => ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact analyticAt_const
  | @insert a t ha ih =>
    have hfn : (fun y => ∑ i ∈ insert a t, f i y) =
        (fun y => f a y + ∑ i ∈ t, f i y) :=
      funext fun y => Finset.sum_insert ha
    rw [hfn]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem exists_eigenpair_continuation {M : LCM n} (hvalid : IsValidLCM M) :
    ∃ (U : Set (Option M.edges → ℝ)) (l : (Option M.edges → ℝ) → ℝ)
      (v : (Option M.edges → ℝ) → (Fin n → ℝ)),
      IsOpen U ∧ U.Nonempty ∧
      ∀ r ∈ U,
        v r M.output = 1 ∧
        (∀ i, 0 < v r i) ∧
        Matrix.vecMul (v r) (compMatrix M r) = l r • v r ∧
        DifferentiableAt ℝ l r ∧
        DifferentiableAt ℝ v r := by
  classical
  let k₀ : M.edges → ℝ := fun _ => 1
  have hk₀ : k₀ ∈ PosOrthant M.edges := fun _ => zero_lt_one
  let r₀ : Option M.edges → ℝ := Option.elim' 0 k₀
  let B₀ : Matrix (Fin n) (Fin n) ℝ := compMatrix M r₀
  let E := (Option M.edges → ℝ) × ℝ × (Fin n → ℝ)
  let x₀ : E := (r₀, 0, fun _ => 1)
  let y₀ : E := (r₀, 0, 0)
  let H : E → E := fun x =>
    (x.1, x.2.2 M.output - 1, Matrix.vecMul x.2.2 (compMatrix M x.1) - x.2.1 • x.2.2)
  have hHx₀ : H x₀ = y₀ := by
    refine Prod.ext rfl (Prod.ext (by simp [H, x₀, y₀]) ?_)
    funext j
    simp [H, x₀, y₀, Matrix.vecMul, dotProduct, leakless_colSum_zero, r₀]
  -- Coordinate projections on `E`
  let prR : E →L[ℝ] (Option M.edges → ℝ) := ContinuousLinearMap.fst ℝ _ _
  let prL : E →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let prV : E →L[ℝ] (Fin n → ℝ) :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let prVi : Fin n → E →L[ℝ] ℝ := fun i => (ContinuousLinearMap.proj (R := ℝ) i).comp prV
  let prA : Fin n → Fin n → E →L[ℝ] ℝ := fun i j =>
    (compMatrixEntryLM M i j).toContinuousLinearMap.comp prR
  -- Analyticity of `H` at `x₀`
  have hHan : AnalyticAt ℝ H x₀ := by
    have h1 : AnalyticAt ℝ (fun x : E => x.1) x₀ := prR.analyticAt x₀
    have h2 : AnalyticAt ℝ (fun x : E => x.2.2 M.output - 1) x₀ :=
      (prVi M.output).analyticAt x₀ |>.sub analyticAt_const
    have h3 : AnalyticAt ℝ
        (fun x : E => Matrix.vecMul x.2.2 (compMatrix M x.1) - x.2.1 • x.2.2) x₀ := by
      refine AnalyticAt.pi (f := fun j (x : E) =>
        (Matrix.vecMul x.2.2 (compMatrix M x.1) - x.2.1 • x.2.2) j) fun j => ?_
      have hsum : AnalyticAt ℝ (fun x : E => ∑ i : Fin n, x.2.2 i * compMatrix M x.1 i j) x₀ :=
        analyticAt_finset_sum Finset.univ _ x₀ fun i _ =>
          ((prVi i).analyticAt x₀).mul ((prA i j).analyticAt x₀)
      have hterm : AnalyticAt ℝ (fun x : E => x.2.1 * x.2.2 j) x₀ :=
        (prL.analyticAt x₀).mul ((prVi j).analyticAt x₀)
      exact hsum.sub hterm
    exact h1.prod (h2.prod h3)
  -- Derivative of `H` at `x₀`
  let DH3 : E →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.pi fun j =>
      (∑ i : Fin n, (prA i j + B₀ i j • prVi i)) - prL
  let DH : E →L[ℝ] E := prR.prod ((prVi M.output).prod DH3)
  have hDH_apply : ∀ dx : E, DH dx =
      (dx.1, dx.2.2 M.output,
        Matrix.vecMul dx.2.2 B₀ + Matrix.vecMul (fun _ => 1) (compMatrix M dx.1) -
          dx.2.1 • (fun _ => 1)) := by
    intro dx
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext j
    change ((∑ i : Fin n, (prA i j + B₀ i j • prVi i)) - prL) dx = _
    simp only [sub_apply, sum_apply, add_apply, smul_apply, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct, one_mul, mul_one,
      Finset.sum_add_distrib]
    have hA_dx : ∀ i : Fin n, prA i j dx = compMatrix M dx.1 i j := fun _ => rfl
    have hV_dx : ∀ i : Fin n, prVi i dx = dx.2.2 i := fun _ => rfl
    have hL_dx : prL dx = dx.2.1 := rfl
    simp only [hA_dx, hV_dx, hL_dx]
    rw [add_comm (∑ i : Fin n, compMatrix M dx.1 i j)]
    congr 2
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hHd : HasStrictFDerivAt H DH x₀ := by
    have h1 : HasStrictFDerivAt (fun x : E => x.1) prR x₀ := prR.hasStrictFDerivAt
    have h2 : HasStrictFDerivAt (fun x : E => x.2.2 M.output - 1) (prVi M.output) x₀ :=
      (prVi M.output).hasStrictFDerivAt.sub_const 1
    have h3 : HasStrictFDerivAt
        (fun x : E => Matrix.vecMul x.2.2 (compMatrix M x.1) - x.2.1 • x.2.2) DH3 x₀ := by
      refine hasStrictFDerivAt_pi'.2 fun j => ?_
      have hproj : (ContinuousLinearMap.proj (R := ℝ) j).comp DH3 =
          (∑ i : Fin n, (prA i j + B₀ i j • prVi i)) - prL :=
        ContinuousLinearMap.ext fun _ => rfl
      rw [hproj]
      have hsum : HasStrictFDerivAt
          (fun x : E => ∑ i : Fin n, x.2.2 i * compMatrix M x.1 i j)
          (∑ i : Fin n, (prA i j + B₀ i j • prVi i)) x₀ := by
        refine HasStrictFDerivAt.fun_sum fun i _ => ?_
        have hmul := ((prVi i).hasStrictFDerivAt (x := x₀)).fun_mul
          ((prA i j).hasStrictFDerivAt (x := x₀))
        have hEq : prVi i x₀ • prA i j + prA i j x₀ • prVi i = prA i j + B₀ i j • prVi i := by
          have hv1 : prVi i x₀ = 1 := rfl
          have ha : prA i j x₀ = B₀ i j := rfl
          rw [hv1, one_smul, ha]
        rw [hEq] at hmul
        exact hmul
      have hterm : HasStrictFDerivAt (fun x : E => x.2.1 * x.2.2 j) prL x₀ := by
        have hmul := (prL.hasStrictFDerivAt (x := x₀)).fun_mul
          ((prVi j).hasStrictFDerivAt (x := x₀))
        have hEq : prL x₀ • prVi j + prVi j x₀ • prL = prL := by
          have hl0 : prL x₀ = 0 := rfl
          have hv1 : prVi j x₀ = 1 := rfl
          rw [hl0, zero_smul, zero_add, hv1, one_smul]
        rw [hEq] at hmul
        exact hmul
      exact hsum.sub hterm
    exact h1.prodMk (h2.prodMk h3)
  -- Injectivity and bijectivity of `DH` using Theorems 1 and 2
  have hB₀_det : B₀.det = 0 := by
    refine Matrix.exists_vecMul_eq_zero_iff.mp ⟨fun _ => 1, ?_, ?_⟩
    · intro h
      have := congrFun h ⟨0, hvalid.1⟩
      norm_num at this
    · funext j
      simp [B₀, r₀, Matrix.vecMul, dotProduct, leakless_colSum_zero]
  obtain ⟨π, hπ_ne, hπ_mv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hB₀_det
  have hπ_sum : ∑ i, π i ≠ 0 := sum_ne_zero_of_mulVec_leakless_eq_zero hvalid hk₀ hπ_mv hπ_ne
  have hker : ∀ dx : E, DH dx = 0 → dx = 0 := by
    intro ⟨dr, dl, dv⟩ hdx
    rw [hDH_apply] at hdx
    have hdr : dr = 0 := congrArg Prod.fst hdx
    have hdvO : dv M.output = 0 := congrArg (fun z : E => z.2.1) hdx
    have h3 : Matrix.vecMul dv B₀ + Matrix.vecMul (fun _ => 1) (compMatrix M dr) -
        dl • (fun _ => 1) = 0 := congrArg (fun z : E => z.2.2) hdx
    have hAdr : compMatrix M dr = 0 := by rw [hdr]; simp [compMatrix]
    rw [hAdr, Matrix.vecMul_zero, add_zero, sub_eq_zero] at h3
    have hdl : dl = 0 := by
      have hdot := congrArg (fun w => dotProduct w π) h3
      have hassoc : dotProduct (Matrix.vecMul dv B₀) π = dotProduct dv (B₀.mulVec π) := by
        simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum,
          mul_assoc]
        exact Finset.sum_comm
      rw [hassoc, hπ_mv, dotProduct_zero] at hdot
      have hrhs : dotProduct (dl • fun _ : Fin n => (1 : ℝ)) π = dl * ∑ i, π i := by
        simp [dotProduct, Finset.mul_sum]
      rw [hrhs] at hdot
      exact (mul_eq_zero.mp hdot.symm).resolve_right hπ_sum
    rw [hdl, zero_smul] at h3
    have hdv : dv = 0 := by
      funext i
      simp [vecMul_leakless_eq_zero_const hvalid hk₀ h3 i M.output, hdvO]
    exact Prod.ext hdr (Prod.ext hdl hdv)
  have hkerbot : LinearMap.ker DH.toLinearMap = ⊥ := LinearMap.ker_eq_bot'.mpr hker
  have hrangetop : LinearMap.range DH.toLinearMap = ⊤ :=
    (LinearMap.ker_eq_bot_iff_range_eq_top_of_finrank_eq_finrank rfl).1 hkerbot
  let DHequiv : E ≃L[ℝ] E := ContinuousLinearEquiv.ofBijective DH hkerbot hrangetop
  have hH' : HasStrictFDerivAt H (DHequiv : E →L[ℝ] E) x₀ := hHd
  -- Inverse function theorem + analyticity of the inverse
  let Φ : OpenPartialHomeomorph E E := HasStrictFDerivAt.toOpenPartialHomeomorph H hH'
  have hx₀s : x₀ ∈ Φ.source := HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source hH'
  have hΦH : ∀ x, Φ x = H x := fun _ => rfl
  have hΦx₀ : Φ x₀ = y₀ := hHx₀
  have hy₀t : y₀ ∈ Φ.target := hΦx₀ ▸ Φ.map_source hx₀s
  have hsymmy₀ : Φ.symm y₀ = x₀ := hΦx₀ ▸ Φ.left_inv hx₀s
  have hfd : fderiv ℝ Φ x₀ = (DHequiv : E →L[ℝ] E) :=
    (HasStrictFDerivAt.hasFDerivAt hH').fderiv
  have hsymman : AnalyticAt ℝ Φ.symm y₀ := by
    have := OpenPartialHomeomorph.analyticAt_symm' Φ hx₀s hHan hfd
    rwa [hΦx₀] at this
  have hpos_ev : ∀ᶠ y in 𝓝 y₀, ∀ i : Fin n, 0 < (Φ.symm y).2.2 i := by
    rw [Filter.eventually_all]
    intro i
    have hc : ContinuousAt (fun y : E => (Φ.symm y).2.2 i) y₀ :=
      ((continuous_apply i).comp (continuous_snd.comp continuous_snd)).continuousAt.comp
        (Φ.continuousAt_symm hy₀t)
    have hgt : (0 : ℝ) < (Φ.symm y₀).2.2 i := by rw [hsymmy₀]; exact zero_lt_one
    exact hc.eventually (isOpen_lt continuous_const continuous_id |>.mem_nhds hgt)
  have hev : ∀ᶠ y in 𝓝 y₀, y ∈ Φ.target ∧ AnalyticAt ℝ Φ.symm y ∧
      ∀ i : Fin n, 0 < (Φ.symm y).2.2 i :=
    (Φ.open_target.eventually_mem hy₀t).and ((AnalyticAt.eventually_analyticAt hsymman).and hpos_ev)
  let emb : (Option M.edges → ℝ) → E := fun r => (r, 0, 0)
  have hemb_cont : Continuous emb := continuous_id.prodMk continuous_const
  have hemb_diff : ∀ r, DifferentiableAt ℝ emb r := fun r =>
    (differentiableAt_id).prodMk (differentiableAt_const _)
  have hev_r : ∀ᶠ r in 𝓝 r₀, emb r ∈ Φ.target ∧ AnalyticAt ℝ Φ.symm (emb r) ∧
      ∀ i : Fin n, 0 < (Φ.symm (emb r)).2.2 i :=
    (hemb_cont.tendsto' r₀ y₀ rfl).eventually hev
  obtain ⟨U, hUsub, hUopen, hr₀U⟩ := eventually_nhds_iff.mp hev_r
  refine ⟨U, fun r => (Φ.symm (emb r)).2.1, fun r => (Φ.symm (emb r)).2.2,
    hUopen, ⟨r₀, hr₀U⟩, ?_⟩
  intro r hr
  obtain ⟨htgt, han, hpos⟩ := hUsub r hr
  have hinv : H (Φ.symm (emb r)) = emb r := by
    simpa only [hΦH] using Φ.right_inv htgt
  have hr_eq : (Φ.symm (emb r)).1 = r := congrArg Prod.fst hinv
  have hvO : (Φ.symm (emb r)).2.2 M.output = 1 :=
    sub_eq_zero.mp (congrArg (fun z : E => z.2.1) hinv)
  have heig : Matrix.vecMul (Φ.symm (emb r)).2.2 (compMatrix M r) =
      (Φ.symm (emb r)).2.1 • (Φ.symm (emb r)).2.2 := by
    have h3 : Matrix.vecMul (Φ.symm (emb r)).2.2 (compMatrix M (Φ.symm (emb r)).1) -
        (Φ.symm (emb r)).2.1 • (Φ.symm (emb r)).2.2 = 0 :=
      congrArg (fun z : E => z.2.2) hinv
    rw [hr_eq] at h3
    exact sub_eq_zero.mp h3
  have hcomp_diff : DifferentiableAt ℝ (fun r' => Φ.symm (emb r')) r :=
    han.differentiableAt.comp r (hemb_diff r)
  exact ⟨hvO, hpos, heig,
    (prL.differentiableAt).comp r hcomp_diff,
    (prV.differentiableAt).comp r hcomp_diff⟩

/-! ### Rank bounds for compositions and products of linear maps -/

private theorem finrank_range_comp_le {E F G : Type*}
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    [AddCommGroup G] [Module ℝ G] [FiniteDimensional ℝ G]
    (g : F →ₗ[ℝ] G) (f : E →ₗ[ℝ] F) :
    Module.finrank ℝ (LinearMap.range (g.comp f)) ≤ Module.finrank ℝ (LinearMap.range f) := by
  rw [LinearMap.range_comp]
  exact Submodule.finrank_map_le g (LinearMap.range f)

private theorem finrank_range_comp_le_left {E F G : Type*}
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    [AddCommGroup G] [Module ℝ G] [FiniteDimensional ℝ G]
    (g : F →ₗ[ℝ] G) (f : E →ₗ[ℝ] F) :
    Module.finrank ℝ (LinearMap.range (g.comp f)) ≤ Module.finrank ℝ (LinearMap.range g) :=
  Submodule.finrank_mono (LinearMap.range_comp_le_range f g)

private theorem finrank_range_prod_le {E F₁ F₂ : Type*}
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup F₁] [Module ℝ F₁] [FiniteDimensional ℝ F₁]
    [AddCommGroup F₂] [Module ℝ F₂] [FiniteDimensional ℝ F₂]
    (f : E →ₗ[ℝ] F₁) (g : E →ₗ[ℝ] F₂) :
    Module.finrank ℝ (LinearMap.range (f.prod g)) ≤
      Module.finrank ℝ (LinearMap.range f) + Module.finrank ℝ (LinearMap.range g) := by
  have hle : LinearMap.range (f.prod g) ≤ (LinearMap.range f).prod (LinearMap.range g) := by
    rintro _ ⟨x, rfl⟩
    exact Submodule.mem_prod.mpr ⟨⟨x, rfl⟩, ⟨x, rfl⟩⟩
  calc Module.finrank ℝ (LinearMap.range (f.prod g))
      ≤ Module.finrank ℝ ((LinearMap.range f).prod (LinearMap.range g)) :=
        Submodule.finrank_mono hle
    _ = Module.finrank ℝ (LinearMap.range f × LinearMap.range g) :=
        (Submodule.prodEquiv _ _).finrank_eq
    _ = Module.finrank ℝ (LinearMap.range f) + Module.finrank ℝ (LinearMap.range g) :=
        Module.finrank_prod

/-- The upper bound `d ≤ m - 1_{O ∈ I}`. -/
theorem defect_le_inputs_card_sub {M : LCM n} (hvalid : IsValidLCM M)
    (hident : IsGenLocallyIdentifiable M) :
    defect M ≤ M.inputs.card - (if M.output ∈ M.inputs then 1 else 0) := by
  classical
  -- Step 1: obtain local differentiable eigenpair continuation on a nonempty open set `U`
  obtain ⟨U, l, v, hUopen, hUne, hU⟩ := exists_eigenpair_continuation hvalid
  -- Step 2: find a point `r₁ ∈ U` where `parentJacobianReal M r₁` attains full generic rank
  have hcard : genRank (parentJacobian M) = Fintype.card (Option M.edges) := by
    rw [← parentGenericRank_eq_genRank, hident, paramCount, Fintype.card_option, Fintype.card_coe]
  obtain ⟨rows, hrows⟩ := exists_rows_det_ne_zero (parentJacobian M) hcard
  obtain ⟨r₁, hr₁U, hr₁det⟩ := exists_aeval_ne_zero_of_isOpen hrows hUopen hUne
  have hr₁_rank : M.edges.card + 1 ≤ (parentJacobianReal M r₁).rank := by
    have hle := matrix_card_le_rank_of_det_ne_zero (parentJacobianReal M r₁) rows id (by
      show (((parentJacobian M).map (MvPolynomial.aeval r₁).toRingHom).submatrix rows id).det ≠ 0
      rw [matrix_det_submatrix_map]
      exact hr₁det)
    simpa only [Fintype.card_option, Fintype.card_coe] using hle
  -- Step 3: define the smooth factorization `Ψ` and verify differentiability at `r₁`
  let k' : (Option M.edges → ℝ) → (M.edges → ℝ) :=
    fun r e => v r e.1.2 * (v r e.1.1)⁻¹ * r (some e)
  let sMap : (Option M.edges → ℝ) → (↥(M.inputs.erase M.output) → ℝ) :=
    fun r w => v r w.1
  let Ψ : (Option M.edges → ℝ) →
      (parentSlots M → ℝ) × ℝ × (↥(M.inputs.erase M.output) → ℝ) :=
    fun r => (leaklessMapReal M (k' r), l r, sMap r)
  obtain ⟨hv₁O, hv₁pos, heig₁, hl₁diff, hv₁diff⟩ := hU r₁ hr₁U
  have hk'₁diff : DifferentiableAt ℝ k' r₁ := by
    refine differentiableAt_pi.mpr fun e => ?_
    have hv2 : DifferentiableAt ℝ (fun r => v r e.1.2) r₁ :=
      differentiableAt_pi.mp hv₁diff e.1.2
    have hv1 : DifferentiableAt ℝ (fun r => v r e.1.1) r₁ :=
      differentiableAt_pi.mp hv₁diff e.1.1
    have hr_e : DifferentiableAt ℝ (fun r : Option M.edges → ℝ => r (some e)) r₁ :=
      differentiableAt_pi.mp differentiableAt_id (some e)
    exact (hv2.mul (hv1.inv (ne_of_gt (hv₁pos e.1.1)))).mul hr_e
  have hG₁diff : DifferentiableAt ℝ (leaklessMapReal M) (k' r₁) :=
    (hasStrictFDerivAt_polyMap (fun α : parentSlots M => setLeakZero M (slotPoly M α.1))
      (k' r₁)).hasFDerivAt.differentiableAt
  have hGk'₁diff : DifferentiableAt ℝ (fun r => leaklessMapReal M (k' r)) r₁ :=
    hG₁diff.comp r₁ hk'₁diff
  have hs₁diff : DifferentiableAt ℝ sMap r₁ :=
    differentiableAt_pi.mpr fun w => differentiableAt_pi.mp hv₁diff w.1
  have hΨ₁diff : DifferentiableAt ℝ Ψ r₁ := hGk'₁diff.prodMk (hl₁diff.prodMk hs₁diff)
  have hΦ₁diff : DifferentiableAt ℝ (factorMap M) (Ψ r₁) := differentiableAt_factorMap M (Ψ r₁)
  -- Step 4: local equality `parentMapReal M =ᶠ[𝓝 r₁] factorMap M ∘ Ψ` and chain rule
  have hev_eq : parentMapReal M =ᶠ[𝓝 r₁] factorMap M ∘ Ψ := by
    filter_upwards [hUopen.mem_nhds hr₁U] with r hr
    obtain ⟨hvO, hvpos, heig, -, -⟩ := hU r hr
    exact parentMapReal_eq_factorMap hvalid.1 r (l r) (v r)
      (fun i => ne_of_gt (hvpos i)) hvO heig
  have hfderiv_eq : fderiv ℝ (parentMapReal M) r₁ =
      (fderiv ℝ (factorMap M) (Ψ r₁)).comp (fderiv ℝ Ψ r₁) := by
    rw [hev_eq.fderiv_eq, fderiv_comp r₁ hΦ₁diff hΨ₁diff]
  have hfderiv_F : fderiv ℝ (parentMapReal M) r₁ =
      LinearMap.toContinuousLinearMap (Matrix.toLin' (parentJacobianReal M r₁)) :=
    (hasStrictFDerivAt_polyMap (fun α : parentSlots M => slotPoly M α.1) r₁).hasFDerivAt.fderiv
  have hfderiv_G : fderiv ℝ (leaklessMapReal M) (k' r₁) =
      LinearMap.toContinuousLinearMap (Matrix.toLin' (leaklessJacobianReal M (k' r₁))) :=
    (hasStrictFDerivAt_polyMap
      (fun α : parentSlots M => setLeakZero M (slotPoly M α.1)) (k' r₁)).hasFDerivAt.fderiv
  have hfderiv_Ψ : fderiv ℝ Ψ r₁ =
      ((fderiv ℝ (leaklessMapReal M) (k' r₁)).comp (fderiv ℝ k' r₁)).prod
        ((fderiv ℝ l r₁).prod (fderiv ℝ sMap r₁)) := by
    have h1 : fderiv ℝ (fun r => leaklessMapReal M (k' r)) r₁ =
        (fderiv ℝ (leaklessMapReal M) (k' r₁)).comp (fderiv ℝ k' r₁) :=
      fderiv_comp r₁ hG₁diff hk'₁diff
    dsimp only [Ψ]
    rw [DifferentiableAt.fderiv_prodMk hGk'₁diff (hl₁diff.prodMk hs₁diff),
      DifferentiableAt.fderiv_prodMk hl₁diff hs₁diff, h1]
  -- Step 5: rank inequality from chain rule
  have hrank_F : (parentJacobianReal M r₁).rank =
      Module.finrank ℝ (LinearMap.range (fderiv ℝ (parentMapReal M) r₁).toLinearMap) := by
    rw [hfderiv_F]
    rfl
  have hrank_G : Module.finrank ℝ
      (LinearMap.range (fderiv ℝ (leaklessMapReal M) (k' r₁)).toLinearMap) =
      (leaklessJacobianReal M (k' r₁)).rank := by
    rw [hfderiv_G]
    rfl
  have hrank_le : (parentJacobianReal M r₁).rank ≤
      (leaklessJacobianReal M (k' r₁)).rank + 1 +
        (M.inputs.erase M.output).card := by
    calc (parentJacobianReal M r₁).rank
        = Module.finrank ℝ (LinearMap.range (fderiv ℝ (parentMapReal M) r₁).toLinearMap) := hrank_F
      _ = Module.finrank ℝ (LinearMap.range
            ((fderiv ℝ (factorMap M) (Ψ r₁)).toLinearMap.comp (fderiv ℝ Ψ r₁).toLinearMap)) := by
          rw [hfderiv_eq]; rfl
      _ ≤ Module.finrank ℝ (LinearMap.range (fderiv ℝ Ψ r₁).toLinearMap) :=
          finrank_range_comp_le _ _
      _ = Module.finrank ℝ (LinearMap.range
            (((fderiv ℝ (leaklessMapReal M) (k' r₁)).toLinearMap.comp (fderiv ℝ k' r₁).toLinearMap).prod
              ((fderiv ℝ l r₁).toLinearMap.prod (fderiv ℝ sMap r₁).toLinearMap))) := by
          rw [hfderiv_Ψ]; rfl
      _ ≤ Module.finrank ℝ (LinearMap.range
            ((fderiv ℝ (leaklessMapReal M) (k' r₁)).toLinearMap.comp (fderiv ℝ k' r₁).toLinearMap)) +
          Module.finrank ℝ (LinearMap.range
            ((fderiv ℝ l r₁).toLinearMap.prod (fderiv ℝ sMap r₁).toLinearMap)) :=
          finrank_range_prod_le _ _
      _ ≤ Module.finrank ℝ (LinearMap.range (fderiv ℝ (leaklessMapReal M) (k' r₁)).toLinearMap) +
          (Module.finrank ℝ (LinearMap.range (fderiv ℝ l r₁).toLinearMap) +
            Module.finrank ℝ (LinearMap.range (fderiv ℝ sMap r₁).toLinearMap)) :=
          Nat.add_le_add (finrank_range_comp_le_left _ _) (finrank_range_prod_le _ _)
      _ ≤ (leaklessJacobianReal M (k' r₁)).rank + (1 + (M.inputs.erase M.output).card) := by
          rw [hrank_G]
          refine Nat.add_le_add le_rfl (Nat.add_le_add ?_ ?_)
          · have := Submodule.finrank_le (LinearMap.range (fderiv ℝ l r₁).toLinearMap)
            rwa [Module.finrank_self] at this
          · have := Submodule.finrank_le (LinearMap.range (fderiv ℝ sMap r₁).toLinearMap)
            rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at this
      _ = (leaklessJacobianReal M (k' r₁)).rank + 1 + (M.inputs.erase M.output).card := by omega
  have hG_gen : (leaklessJacobianReal M (k' r₁)).rank ≤ leaklessGenericRank M :=
    rank_map_aeval_le_genRank (leaklessJacobian M) (k' r₁)
  have hcard_erase : (M.inputs.erase M.output).card =
      M.inputs.card - (if M.output ∈ M.inputs then 1 else 0) := by
    by_cases hO : M.output ∈ M.inputs
    · simp [hO, Finset.card_erase_of_mem]
    · simp [hO, Finset.erase_eq_of_notMem]
  unfold defect
  omega

end LeakRemovalRange
