/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LeakRemovalRange.WitnessSlots
public import LeakRemovalRange.WitnessSymmetry
public import LeakRemovalRange.WitJacEngine
public import Mathlib.Tactic.Linarith

/-!
# The witness family: a full minor with leak order exactly `k`

At the explicit rational base point `k₀` (zero cross rates, `a = 1`, `f_i = 2`, `g = 1` in B,
`b_i = 1`, `r_i = 2i + 2`, `e_i = 1/2` when present, `u_i = 2i + 7/2` or `2i + 4`,
`ρ_ℓ = 2m + 3 + ℓ`), the roots `{B_i, C_i, ρ_ℓ} = {3, 4, …, 2m + 2 + q}` are pairwise distinct.
Replacing the `r_i` columns of `J_F(k₀, h) = J₀ + h J₁` for present `V_i → O` edges by the
symmetry vectors `ξ_i` kills those selected columns in `J₀` and factors out `h^k` from the
`h`-dependent reduced matrix `J_F(k₀, h) C`, leaving its `h = 0` evaluation `K₀` (`witK0`) whose
right kernel is shown to be trivial by polynomial evaluation at `-B_j, -C_j, -ρ_ℓ` and degree
comparison on branch 1. Hence some `p × p` minor of `J_F` is not divisible by `h^{k+1}`.
-/

@[expose] public section

namespace LeakRemovalRange

open Classical
open MvPolynomial

/-! ### Base point, root polynomials, and symmetry vectors -/

section WitnessJac

variable (m : ℕ) (hm : 1 ≤ m) (ver : WitnessVersion) (q : ℕ)
variable (omitOpt skipCross : Finset (Fin (2 * m + 2 + q) × Fin (2 * m + 2 + q)))

/-- Indices `i : Fin m` for which the optional edge `V_i → O` is present. -/
noncomputable def witOptSet : Finset (Fin m) :=
  Finset.univ.filter fun i =>
    (witnessV m q i, witnessO m q) ∈ (witnessModel m hm ver q omitOpt skipCross).edges

theorem witOptSet_card :
    (witOptSet m hm ver q omitOpt skipCross).card = (witnessOptEdges m ver q \ omitOpt).card := by
  have himg : (witOptSet m hm ver q omitOpt skipCross).image
      (fun i : Fin m => (witnessV m q i, witnessO m q)) = witnessOptEdges m ver q \ omitOpt := by
    ext ⟨u, v⟩
    simp only [witOptSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Prod.mk.injEq]
    constructor
    · rintro ⟨i, hi, rfl, rfl⟩
      have := (witness_mem_edges_V m hm ver q omitOpt skipCross i (witnessO m q)).1 hi
      rcases this with hUO | ⟨-, hmem⟩
      · exact absurd hUO.symm (witnessU_ne_O m q)
      · exact hmem
    · intro hmem
      have hopt : (u, v) ∈ witnessOptEdges m ver q := (Finset.mem_sdiff.1 hmem).1
      cases ver <;> simp only [witnessOptEdges, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and, Prod.mk.injEq] at hopt
      · rcases hopt with ⟨i, rfl, rfl⟩
        exact ⟨i, (witness_mem_edges_V m hm .A q omitOpt skipCross i (witnessO m q)).2
          (Or.inr ⟨rfl, hmem⟩), rfl, rfl⟩
      · rcases hopt with ⟨i, -, rfl, rfl⟩
        exact ⟨i, (witness_mem_edges_V m hm .B q omitOpt skipCross i (witnessO m q)).2
          (Or.inr ⟨rfl, hmem⟩), rfl, rfl⟩
  rw [← himg, Finset.card_image_of_injective]
  intro i j hij
  exact witnessV_inj m q (congrArg Prod.fst hij)

/-- Rational base rate on pair `(u, v)` (zero on all cross edges). -/
noncomputable def witBasePair (u v : Fin (2 * m + 2 + q)) : ℚ :=
  if u = witnessU m q ∧ v = witnessO m q then 1
  else if u = witnessO m q ∧ v = witnessU m q then 1
  else if u = witnessO m q then 2
  else if 2 * m + 2 ≤ u.1 then (u.1 + 1 : ℚ)
  else if 2 ≤ u.1 ∧ u.1 % 2 = 0 ∧ v = witnessU m q then 1
  else if 2 ≤ u.1 ∧ u.1 % 2 = 0 ∧ v.1 = u.1 + 1 then (u.1 : ℚ)
  else if 3 ≤ u.1 ∧ u.1 % 2 = 1 ∧ v = witnessO m q then (1 / 2 : ℚ)
  else if 3 ≤ u.1 ∧ u.1 % 2 = 1 ∧ v = witnessU m q then
    if (u, witnessO m q) ∈ (witnessModel m hm ver q omitOpt skipCross).edges then
      (u.1 : ℚ) + 1 / 2
    else (u.1 : ℚ) + 1
  else 0

/-- Base parameter vector `(k₀, h)` on `Option M.edges`. -/
noncomputable def witBase (h : ℚ) :
    Option (witnessModel m hm ver q omitOpt skipCross).edges → ℚ
  | none => h
  | some e => witBasePair m hm ver q omitOpt skipCross e.1.1 e.1.2

/-- Symmetry direction `ξ_i` on branch `i` (4 nonzero entries at zero cross rates when the optional
edge `(V_i, O)` is present in `M.edges`, and 3 nonzero entries when `(V_i, O)` is omitted). -/
noncomputable def witXi (i : Fin m) :
    Option (witnessModel m hm ver q omitOpt skipCross).edges → ℚ
  | none => 0
  | some e =>
    if e.1 = (witnessW m q i, witnessV m q i) then (2 * i.1 + 2 : ℚ)
    else if e.1 = (witnessW m q i, witnessU m q) then -(2 * i.1 + 2 : ℚ)
    else if e.1 = (witnessV m q i, witnessO m q) then (1 / 2 : ℚ)
    else if e.1 = (witnessV m q i, witnessU m q) then -(1 / 2 : ℚ)
    else 0

/-- Chain polynomial `P₀(z) = ∏_ℓ (z + 2m + 3 + ℓ)`. -/
noncomputable def witP0 : Polynomial ℚ :=
  ∏ ℓ : Fin q, (Polynomial.X + Polynomial.C ((2 * m + 3 + ℓ.1 : ℕ) : ℚ))

/-- Branch-`B` polynomial `QB(z) = ∏_i (z + 2i + 3)`. -/
noncomputable def witQB : Polynomial ℚ :=
  ∏ i : Fin m, (Polynomial.X + Polynomial.C ((2 * i.1 + 3 : ℕ) : ℚ))

/-- Branch-`C` polynomial `QC(z) = ∏_i (z + 2i + 4)`. -/
noncomputable def witQC : Polynomial ℚ :=
  ∏ i : Fin m, (Polynomial.X + Polynomial.C ((2 * i.1 + 4 : ℕ) : ℚ))

/-- Full denominator-factor polynomial `Q₀(z) = P₀ * QB * QC`. -/
noncomputable def witQ0 : Polynomial ℚ :=
  witP0 m q * witQB m * witQC m

noncomputable def witP0Ex (ℓ : Fin q) : Polynomial ℚ :=
  ∏ ℓ' ∈ Finset.univ.erase ℓ, (Polynomial.X + Polynomial.C ((2 * m + 3 + ℓ'.1 : ℕ) : ℚ))

noncomputable def witQBEx (i : Fin m) : Polynomial ℚ :=
  ∏ j ∈ Finset.univ.erase i, (Polynomial.X + Polynomial.C ((2 * j.1 + 3 : ℕ) : ℚ))

noncomputable def witQCEx (i : Fin m) : Polynomial ℚ :=
  ∏ j ∈ Finset.univ.erase i, (Polynomial.X + Polynomial.C ((2 * j.1 + 4 : ℕ) : ℚ))

noncomputable def witQ0ExB (i : Fin m) : Polynomial ℚ :=
  witP0 m q * witQBEx m i * witQC m

noncomputable def witQ0ExC (i : Fin m) : Polynomial ℚ :=
  witP0 m q * witQB m * witQCEx m i

noncomputable def witQ0ExBC (i : Fin m) : Polynomial ℚ :=
  witP0 m q * witQBEx m i * witQCEx m i

/-- Base numerator linear factor `L_i(z; h)` on branch `i`. -/
noncomputable def witL0 (i : Fin m) (h : ℚ) : Polynomial ℚ :=
  Polynomial.C (if i ∈ witOptSet m hm ver q omitOpt skipCross then (i.1 : ℚ) + 2 else 1) *
      Polynomial.X +
    Polynomial.C (((2 * i.1 + 3 : ℕ) : ℚ) * ((2 * i.1 + 4 : ℕ) : ℚ) +
      if i ∈ witOptSet m hm ver q omitOpt skipCross then h * ((i.1 : ℚ) + 1) else 0)

/-! ### Elementary factor and nonvanishing lemmas for `P₀, QB, QC, Q₀` -/

theorem witP0_eq_mul_ex (ℓ : Fin q) :
    witP0 m q = (Polynomial.X + Polynomial.C ((2 * m + 3 + ℓ.1 : ℕ) : ℚ)) * witP0Ex m q ℓ := by
  unfold witP0 witP0Ex
  exact (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ℓ)).symm

theorem witQB_eq_mul_ex (i : Fin m) :
    witQB m = (Polynomial.X + Polynomial.C ((2 * i.1 + 3 : ℕ) : ℚ)) * witQBEx m i := by
  unfold witQB witQBEx
  exact (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm

theorem witQC_eq_mul_ex (i : Fin m) :
    witQC m = (Polynomial.X + Polynomial.C ((2 * i.1 + 4 : ℕ) : ℚ)) * witQCEx m i := by
  unfold witQC witQCEx
  exact (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm

theorem witQ0_eq_mul_exB (i : Fin m) :
    witQ0 m q = (Polynomial.X + Polynomial.C ((2 * i.1 + 3 : ℕ) : ℚ)) * witQ0ExB m q i := by
  unfold witQ0 witQ0ExB
  rw [witQB_eq_mul_ex m i]; ring

theorem witQ0_eq_mul_exC (i : Fin m) :
    witQ0 m q = (Polynomial.X + Polynomial.C ((2 * i.1 + 4 : ℕ) : ℚ)) * witQ0ExC m q i := by
  unfold witQ0 witQ0ExC
  rw [witQC_eq_mul_ex m i]; ring

theorem witQ0ExC_eq_mul_exBC (i : Fin m) :
    witQ0ExC m q i = (Polynomial.X + Polynomial.C ((2 * i.1 + 3 : ℕ) : ℚ)) * witQ0ExBC m q i := by
  unfold witQ0ExC witQ0ExBC
  rw [witQB_eq_mul_ex m i]; ring

theorem eval_neg_nat_X_add_C (a b : ℕ) :
    Polynomial.eval (-(a : ℚ)) (Polynomial.X + Polynomial.C (b : ℚ)) ≠ 0 ↔ a ≠ b := by
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, ne_eq]
  constructor
  · intro h hab; apply h; subst hab; ring
  · intro hab h0
    apply hab
    have : (a : ℚ) = (b : ℚ) := by linarith
    exact Nat.cast_injective this

theorem eval_prod_X_add_C_ne_zero {ι : Type*} (s : Finset ι) (f : ι → ℕ) (a : ℕ)
    (h : ∀ x ∈ s, a ≠ f x) :
    Polynomial.eval (-(a : ℚ)) (∏ x ∈ s, (Polynomial.X + Polynomial.C (f x : ℚ))) ≠ 0 := by
  rw [Polynomial.eval_prod]
  exact Finset.prod_ne_zero_iff.2 fun x hx => (eval_neg_nat_X_add_C a (f x)).2 (h x hx)

theorem witP0_eval_zero_ne_zero : (witP0 m q).eval 0 ≠ 0 := by
  have := eval_prod_X_add_C_ne_zero Finset.univ (fun ℓ : Fin q => 2 * m + 3 + ℓ.1) 0
    (fun ℓ _ => by omega)
  rw [Nat.cast_zero, neg_zero] at this
  exact this

theorem witQ0_exP_eval_ne_zero (ℓ : Fin q) :
    Polynomial.eval (-((2 * m + 3 + ℓ.1 : ℕ) : ℚ)) (witP0Ex m q ℓ * witQB m * witQC m) ≠ 0 := by
  simp only [Polynomial.eval_mul]
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
  · exact eval_prod_X_add_C_ne_zero _ _ _ fun ℓ' hℓ' => by
      have hne := Finset.ne_of_mem_erase hℓ'
      intro heq; exact hne (Fin.ext (by omega))
  · exact eval_prod_X_add_C_ne_zero _ _ _ fun i _ => by have := i.2; omega
  · exact eval_prod_X_add_C_ne_zero _ _ _ fun i _ => by have := i.2; omega

theorem witQ0ExB_eval_ne_zero (i : Fin m) :
    Polynomial.eval (-((2 * i.1 + 3 : ℕ) : ℚ)) (witQ0ExB m q i) ≠ 0 := by
  simp only [witQ0ExB, Polynomial.eval_mul]
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
  · exact eval_prod_X_add_C_ne_zero _ _ _ fun ℓ _ => by have := i.2; omega
  · exact eval_prod_X_add_C_ne_zero _ _ _ fun j hj => by
      have hne := Finset.ne_of_mem_erase hj
      intro heq; exact hne (Fin.ext (by omega))
  · exact eval_prod_X_add_C_ne_zero _ _ _ fun j _ => by omega

theorem witQ0ExC_eval_ne_zero (i : Fin m) :
    Polynomial.eval (-((2 * i.1 + 4 : ℕ) : ℚ)) (witQ0ExC m q i) ≠ 0 := by
  simp only [witQ0ExC, Polynomial.eval_mul]
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
  · exact eval_prod_X_add_C_ne_zero _ _ _ fun ℓ _ => by have := i.2; omega
  · exact eval_prod_X_add_C_ne_zero _ _ _ fun j _ => by omega
  · exact eval_prod_X_add_C_ne_zero _ _ _ fun j hj => by
      have hne := Finset.ne_of_mem_erase hj
      intro heq; exact hne (Fin.ext (by omega))

theorem witQ0ExBC_eval_negB_ne_zero (i : Fin m) :
    Polynomial.eval (-((2 * i.1 + 3 : ℕ) : ℚ)) (witQ0ExBC m q i) ≠ 0 := by
  have h := witQ0ExB_eval_ne_zero m q i
  have heq : witQ0ExB m q i = (Polynomial.X + Polynomial.C ((2 * i.1 + 4 : ℕ) : ℚ)) *
      witQ0ExBC m q i := by
    unfold witQ0ExB witQ0ExBC; rw [witQC_eq_mul_ex m i]; ring
  rw [heq, Polynomial.eval_mul] at h
  exact right_ne_zero_of_mul h

theorem witQ0ExC_ne_zero (i : Fin m) : witQ0ExC m q i ≠ 0 := fun h =>
  witQ0ExC_eval_ne_zero m q i (by rw [h, Polynomial.eval_zero])

theorem witQ0_monic : (witQ0 m q).Monic := by
  unfold witQ0 witP0 witQB witQC
  exact ((Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_add_C _).mul
    (Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_add_C _)).mul
    (Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_add_C _)

theorem witQ0_natDegree : (witQ0 m q).natDegree = 2 * m + q := by
  have h1 : (witP0 m q).natDegree = q := by
    unfold witP0
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_add_C _]
    simp only [Polynomial.natDegree_X_add_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  have h2 : (witQB m).natDegree = m := by
    unfold witQB
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_add_C _]
    simp only [Polynomial.natDegree_X_add_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  have h3 : (witQC m).natDegree = m := by
    unfold witQC
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_add_C _]
    simp only [Polynomial.natDegree_X_add_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  have hm1 : (witP0 m q).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_add_C _
  have hm2 : (witQB m).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_add_C _
  have hm3 : (witQC m).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_add_C _
  unfold witQ0
  rw [Polynomial.Monic.natDegree_mul' (hm1.mul hm2) hm3.ne_zero,
    Polynomial.Monic.natDegree_mul' hm1 hm2.ne_zero, h1, h2, h3]
  omega

theorem witL0_eval_negB_ne_zero (i : Fin m) :
    Polynomial.eval (-((2 * i.1 + 3 : ℕ) : ℚ)) (witL0 m hm ver q omitOpt skipCross i 0) ≠ 0 := by
  unfold witL0
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    zero_mul, ite_self, add_zero]
  split_ifs
  · push_cast
    have : (0 : ℚ) ≤ (i.1 : ℚ) := Nat.cast_nonneg _
    nlinarith
  · push_cast
    have : (0 : ℚ) ≤ (i.1 : ℚ) := Nat.cast_nonneg _
    nlinarith

/-! ### Evaluation of `rateOf` at `witBase h` -/

theorem rateOf_witBase_UO (h : ℚ) :
    rateOf (witnessModel m hm ver q omitOpt skipCross) (witBase m hm ver q omitOpt skipCross h)
      (witnessU m q) (witnessO m q) = 1 := by
  rw [rateOf, dif_pos ((witness_mem_edges_U m hm ver q omitOpt skipCross _).2 rfl)]
  simp [witBase, witBasePair]

theorem rateOf_witBase_OU (h : ℚ) :
    rateOf (witnessModel m hm ver q omitOpt skipCross) (witBase m hm ver q omitOpt skipCross h)
      (witnessO m q) (witnessU m q) = match ver with | .A => 0 | .B => 1 := by
  cases ver with
  | A =>
    have hnot : (witnessO m q, witnessU m q) ∉
        (witnessModel m hm .A q omitOpt skipCross).edges := by
      rw [witness_mem_edges_O]
      rintro (h1 | ⟨h2, -⟩ | ⟨i, -, h3⟩)
      · cases q with
        | zero => exact (witnessU_ne_W m 0 _).symm h1.symm
        | succ q' => exact (witnessU_ne_P m _ _).symm h1.symm
      · cases h2
      · exact (witnessU_ne_W m q i) h3
    rw [rateOf, dif_neg hnot]
  | B =>
    rw [rateOf, dif_pos ((witness_mem_edges_O m hm .B q omitOpt skipCross _).2
      (Or.inr (Or.inl ⟨rfl, rfl⟩)))]
    simp [witBase, witBasePair, (witnessU_ne_O m q).symm]

theorem rateOf_witBase_O_branchStart (h : ℚ) :
    rateOf (witnessModel m hm ver q omitOpt skipCross) (witBase m hm ver q omitOpt skipCross h)
      (witnessO m q) (branchStart m hm q) = 2 := by
  rw [rateOf, dif_pos ((witness_mem_edges_O m hm ver q omitOpt skipCross _).2 (Or.inl rfl))]
  have hneU : branchStart m hm q ≠ witnessU m q := by
    cases q with
    | zero => exact (witnessU_ne_W m 0 _).symm
    | succ q' => exact (witnessU_ne_P m _ _).symm
  simp [witBase, witBasePair, (witnessU_ne_O m q).symm, hneU]

theorem rateOf_witBase_O_Wi (h : ℚ) (i : Fin m) (hi : 0 < i.1) :
    rateOf (witnessModel m hm ver q omitOpt skipCross) (witBase m hm ver q omitOpt skipCross h)
      (witnessO m q) (witnessW m q i) = 2 := by
  rw [rateOf, dif_pos ((witness_mem_edges_O m hm ver q omitOpt skipCross _).2
    (Or.inr (Or.inr ⟨i, hi, rfl⟩)))]
  simp [witBase, witBasePair, (witnessU_ne_O m q).symm, (witnessU_ne_W m q i).symm]

theorem rateOf_witBase_P (h : ℚ) (ℓ : Fin q) :
    rateOf (witnessModel m hm ver q omitOpt skipCross) (witBase m hm ver q omitOpt skipCross h)
      (witnessP m q ℓ) (chainNext m hm q ℓ) = ((2 * m + 3 + ℓ.1 : ℕ) : ℚ) := by
  rw [rateOf, dif_pos ((witness_mem_edges_P m hm ver q omitOpt skipCross ℓ _).2 rfl)]
  simp only [witBase, witBasePair, (witnessU_ne_P m q ℓ).symm, (witnessO_ne_P m q ℓ).symm,
    false_and, ite_false]
  rw [if_pos (by dsimp [witnessP]; omega)]
  dsimp [witnessP]
  push_cast
  ring

theorem rateOf_witBase_W_U (h : ℚ) (i : Fin m) :
    rateOf (witnessModel m hm ver q omitOpt skipCross) (witBase m hm ver q omitOpt skipCross h)
      (witnessW m q i) (witnessU m q) = 1 := by
  have hmem : (witnessW m q i, witnessU m q) ∈
      (witnessModel m hm ver q omitOpt skipCross).edges := by
    by_cases hi : 0 < i.1
    · exact (witness_mem_edges_Wi m hm ver q omitOpt skipCross i hi _).2 (Or.inl rfl)
    · have hi0 : i = ⟨0, hm⟩ := Fin.ext (by show i.1 = 0; omega)
      rw [hi0]; exact (witness_mem_edges_W0 m hm ver q omitOpt skipCross _).2 (Or.inl rfl)
  rw [rateOf, dite_eq_left hmem]
  simp only [witBase, witBasePair, (witnessU_ne_W m q i).symm, (witnessO_ne_W m q i).symm,
    false_and, ite_false]
  rw [ite_eq_right (by dsimp [witnessW]; have := i.2; omega),
    ite_eq_left ⟨by dsimp [witnessW]; omega, by dsimp [witnessW]; omega, trivial⟩]

theorem rateOf_witBase_W_Vi (h : ℚ) (i : Fin m) :
    rateOf (witnessModel m hm ver q omitOpt skipCross) (witBase m hm ver q omitOpt skipCross h)
      (witnessW m q i) (witnessV m q i) = ((2 * i.1 + 2 : ℕ) : ℚ) := by
  have hmem : (witnessW m q i, witnessV m q i) ∈
      (witnessModel m hm ver q omitOpt skipCross).edges := by
    by_cases hi : 0 < i.1
    · exact (witness_mem_edges_Wi m hm ver q omitOpt skipCross i hi _).2 (Or.inr (Or.inl rfl))
    · have hi0 : i = ⟨0, hm⟩ := Fin.ext (by show i.1 = 0; omega)
      rw [hi0]; exact (witness_mem_edges_W0 m hm ver q omitOpt skipCross _).2 (Or.inr ⟨_, rfl⟩)
  rw [rateOf, dite_eq_left hmem]
  simp only [witBase, witBasePair, (witnessU_ne_W m q i).symm, (witnessO_ne_W m q i).symm,
    (witnessU_ne_V m q i).symm, false_and, and_false, ite_false]
  rw [ite_eq_right (by dsimp [witnessW]; have := i.2; omega),
    ite_eq_left (by dsimp [witnessW, witnessV]; omega)]
  rfl

theorem rateOf_witBase_W_other (h : ℚ) (i : Fin m) (w : Fin (2 * m + 2 + q))
    (hwU : w ≠ witnessU m q) (hwV : w ≠ witnessV m q i) :
    rateOf (witnessModel m hm ver q omitOpt skipCross) (witBase m hm ver q omitOpt skipCross h)
      (witnessW m q i) w = 0 := by
  by_cases hmem : (witnessW m q i, w) ∈ (witnessModel m hm ver q omitOpt skipCross).edges
  · rw [rateOf, dite_eq_left hmem]
    simp only [witBase, witBasePair, (witnessU_ne_W m q i).symm, (witnessO_ne_W m q i).symm,
      hwU, false_and, and_false, ite_false]
    have hvne : w.1 ≠ (witnessW m q i).1 + 1 := by
      intro heq
      apply hwV
      exact Fin.ext (by dsimp [witnessW, witnessV] at heq ⊢; omega)
    rw [ite_eq_right (by dsimp [witnessW]; have := i.2; omega),
      ite_eq_right (by intro hc; exact hvne hc.2.2),
      ite_eq_right (by dsimp [witnessW]; omega)]
  · rw [rateOf, dite_eq_right hmem]

theorem rateOf_witBase_V_O (h : ℚ) (i : Fin m) :
    rateOf (witnessModel m hm ver q omitOpt skipCross) (witBase m hm ver q omitOpt skipCross h)
      (witnessV m q i) (witnessO m q) =
      if i ∈ witOptSet m hm ver q omitOpt skipCross then (1 / 2 : ℚ) else 0 := by
  by_cases hi : i ∈ witOptSet m hm ver q omitOpt skipCross
  · rw [ite_eq_left hi]
    have hmem : (witnessV m q i, witnessO m q) ∈
        (witnessModel m hm ver q omitOpt skipCross).edges := (Finset.mem_filter.1 hi).2
    rw [rateOf, dite_eq_left hmem]
    simp only [witBase, witBasePair, (witnessU_ne_V m q i).symm, (witnessO_ne_V m q i).symm,
      false_and, ite_false]
    rw [ite_eq_right (by dsimp [witnessV]; have := i.2; omega),
      ite_eq_right (by dsimp [witnessV]; omega),
      ite_eq_right (by dsimp [witnessV]; omega),
      ite_eq_left ⟨by dsimp [witnessV]; omega, by dsimp [witnessV]; omega, trivial⟩]
  · rw [ite_eq_right hi]
    have hnot : (witnessV m q i, witnessO m q) ∉
        (witnessModel m hm ver q omitOpt skipCross).edges := fun hm' =>
      hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, hm'⟩)
    rw [rateOf, dite_eq_right hnot]

theorem rateOf_witBase_V_U (h : ℚ) (i : Fin m) :
    rateOf (witnessModel m hm ver q omitOpt skipCross) (witBase m hm ver q omitOpt skipCross h)
      (witnessV m q i) (witnessU m q) =
      if i ∈ witOptSet m hm ver q omitOpt skipCross then ((2 * i.1 + 3 : ℕ) : ℚ) + 1 / 2
      else ((2 * i.1 + 4 : ℕ) : ℚ) := by
  have hmem : (witnessV m q i, witnessU m q) ∈
      (witnessModel m hm ver q omitOpt skipCross).edges :=
    (witness_mem_edges_V m hm ver q omitOpt skipCross i _).2 (Or.inl rfl)
  rw [rateOf, dite_eq_left hmem]
  simp only [witBase, witBasePair, (witnessU_ne_V m q i).symm, (witnessO_ne_V m q i).symm,
    witnessU_ne_O m q, false_and, and_false, ite_false]
  rw [ite_eq_right (by dsimp [witnessV]; have := i.2; omega),
    ite_eq_right (by dsimp [witnessV]; omega),
    ite_eq_right (by dsimp [witnessV]; omega),
    ite_eq_left ⟨by dsimp [witnessV]; omega, by dsimp [witnessV]; omega, trivial⟩]
  by_cases hi : i ∈ witOptSet m hm ver q omitOpt skipCross
  · have hmem' : (witnessV m q i, witnessO m q) ∈
        (witnessModel m hm ver q omitOpt skipCross).edges := (Finset.mem_filter.1 hi).2
    rw [if_pos hi, if_pos hmem']
    rfl
  · have hnot : (witnessV m q i, witnessO m q) ∉
        (witnessModel m hm ver q omitOpt skipCross).edges := fun hm' =>
      hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, hm'⟩)
    rw [if_neg hi, if_neg hnot]
    dsimp [witnessV]
    push_cast
    ring

theorem rateOf_witBase_V_sum (h : ℚ) (i : Fin m) :
    rateOf (witnessModel m hm ver q omitOpt skipCross) (witBase m hm ver q omitOpt skipCross h)
        (witnessV m q i) (witnessU m q) +
      rateOf (witnessModel m hm ver q omitOpt skipCross) (witBase m hm ver q omitOpt skipCross h)
        (witnessV m q i) (witnessO m q) = ((2 * i.1 + 4 : ℕ) : ℚ) := by
  rw [rateOf_witBase_V_U, rateOf_witBase_V_O]
  split_ifs <;> push_cast <;> ring

theorem rateOf_witBase_W_sum (h : ℚ) (i : Fin m) :
    (∑ w ∈ Finset.univ.erase (witnessW m q i),
      rateOf (witnessModel m hm ver q omitOpt skipCross) (witBase m hm ver q omitOpt skipCross h)
        (witnessW m q i) w) = ((2 * i.1 + 3 : ℕ) : ℚ) := by
  have hU : witnessU m q ∈ Finset.univ.erase (witnessW m q i) :=
    Finset.mem_erase.2 ⟨witnessU_ne_W m q i, Finset.mem_univ _⟩
  have hV : witnessV m q i ∈ (Finset.univ.erase (witnessW m q i)).erase (witnessU m q) :=
    Finset.mem_erase.2 ⟨(witnessU_ne_V m q i).symm,
      Finset.mem_erase.2 ⟨(witnessW_ne_V m q i i).symm, Finset.mem_univ _⟩⟩
  rw [← Finset.add_sum_erase _ _ hU, ← Finset.add_sum_erase _ _ hV]
  have hrest : ∑ w ∈ ((Finset.univ.erase (witnessW m q i)).erase (witnessU m q)).erase
      (witnessV m q i), rateOf (witnessModel m hm ver q omitOpt skipCross)
        (witBase m hm ver q omitOpt skipCross h) (witnessW m q i) w = 0 :=
    Finset.sum_eq_zero fun w hw => rateOf_witBase_W_other m hm ver q omitOpt skipCross h i w
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw)) (Finset.ne_of_mem_erase hw)
  rw [hrest, add_zero, rateOf_witBase_W_U, rateOf_witBase_W_Vi]
  push_cast; ring

/-! ### Base values of `numPoly` at `witBase h` -/

theorem numPoly_witBase_U (h : ℚ) :
    numPoly (witnessModel m hm ver q omitOpt skipCross)
      (witBase m hm ver q omitOpt skipCross h) (witnessU m q) = witQ0 m q := by
  have hdual := numPoly_witnessU_dual hm ver q omitOpt skipCross
    (dualVec (witBase m hm ver q omitOpt skipCross h) 0)
    (fun i j hi hji => by
      have hrate := rateOf_witBase_W_other m hm ver q omitOpt skipCross h i (witnessW m q j)
        (witnessU_ne_W m q j).symm (witnessW_ne_V m q j i)
      by_cases hmem : (witnessW m q i, witnessW m q j) ∈
          (witnessModel m hm ver q omitOpt skipCross).edges
      · simp only [rateOf, dif_pos hmem, fst_dualVec] at hrate ⊢
        exact hrate
      · simp [rateOf, dif_neg hmem])
  have hfst := congrArg polyFst hdual
  rw [polyFst_numPoly] at hfst
  simp only [map_mul, map_prod, map_add, polyFst_C, polyFst_X] at hfst
  rw [hfst]
  have hr : ∀ u v, TrivSqZeroExt.fst (rateOf (witnessModel m hm ver q omitOpt skipCross)
      (dualVec (witBase m hm ver q omitOpt skipCross h) 0) u v) =
      rateOf (witnessModel m hm ver q omitOpt skipCross)
        (witBase m hm ver q omitOpt skipCross h) u v := fun u v => by
    by_cases hmem : (u, v) ∈ (witnessModel m hm ver q omitOpt skipCross).edges <;>
      simp [rateOf, hmem]
  rw [hr, rateOf_witBase_UO, map_one, one_mul]
  unfold witQ0 witP0 witQB witQC
  congr 1
  · congr 1
    · exact Finset.prod_congr rfl fun ℓ _ => by rw [hr, rateOf_witBase_P]
    · exact Finset.prod_congr rfl fun i _ => by
        rw [TrivSqZeroExt.fst_sum]; simp_rw [hr]; rw [rateOf_witBase_W_sum]
  · exact Finset.prod_congr rfl fun i _ => by
      rw [hr, hr, ← map_add, rateOf_witBase_V_sum]

theorem numPoly_witBase_O (h : ℚ) :
    numPoly (witnessModel m hm ver q omitOpt skipCross)
      (witBase m hm ver q omitOpt skipCross h) (witnessO m q) =
      (Polynomial.X + Polynomial.C (1 + h)) * witQ0 m q := by
  let M := witnessModel m hm ver q omitOpt skipCross
  let r := witBase m hm ver q omitOpt skipCross h
  have hcol := col_eq_adjugate M (witnessModel_loopless_all m hm ver q omitOpt skipCross) r (witnessU m q)
  rw [show M.output = witnessO m q from rfl, ite_eq_right (witnessU_ne_O m q)] at hcol
  have hsum : ∑ w ∈ Finset.univ.erase (witnessU m q), rateOf M r (witnessU m q) w = 1 := by
    rw [Finset.sum_eq_single (witnessO m q)]
    · exact rateOf_witBase_UO m hm ver q omitOpt skipCross h
    · intro w _ hne
      have hnot : (witnessU m q, w) ∉ M.edges := by rw [witness_mem_edges_U]; exact hne
      simp [rateOf, hnot]
    · intro hnot; exact absurd (Finset.mem_erase.2 ⟨(witnessU_ne_O m q).symm, Finset.mem_univ _⟩) hnot
  have hsumN : ∑ w ∈ Finset.univ.erase (witnessU m q),
      Polynomial.C (rateOf M r (witnessU m q) w) * numPoly M r w = numPoly M r (witnessO m q) := by
    rw [Finset.sum_eq_single (witnessO m q)]
    · rw [rateOf_witBase_UO m hm ver q omitOpt skipCross h, map_one, one_mul]
    · intro w _ hne
      have hnot : (witnessU m q, w) ∉ M.edges := by rw [witness_mem_edges_U]; exact hne
      simp [rateOf, hnot]
    · intro hnot; exact absurd (Finset.mem_erase.2 ⟨(witnessU_ne_O m q).symm, Finset.mem_univ _⟩) hnot
  have hleak : (if witnessU m q = M.leak then r none else 0) = h := by simp [M, witnessModel, r, witBase]
  rw [hsum, hsumN, hleak, numPoly_witBase_U] at hcol
  exact (sub_eq_zero.1 hcol).symm

theorem numPoly_witBase_V (h : ℚ) (i : Fin m) :
    numPoly (witnessModel m hm ver q omitOpt skipCross)
      (witBase m hm ver q omitOpt skipCross h) (witnessV m q i) =
      (Polynomial.C (if i ∈ witOptSet m hm ver q omitOpt skipCross then (1 / 2 : ℚ) else 0) *
        (Polynomial.X + Polynomial.C h) + Polynomial.C ((2 * i.1 + 4 : ℕ) : ℚ)) *
        witQ0ExC m q i := by
  let M := witnessModel m hm ver q omitOpt skipCross
  let r := witBase m hm ver q omitOpt skipCross h
  have hcol := col_eq_adjugate M (witnessModel_loopless_all m hm ver q omitOpt skipCross) r (witnessV m q i)
  rw [show M.output = witnessO m q from rfl, ite_eq_right (witnessO_ne_V m q i).symm] at hcol
  have hU_mem : witnessU m q ∈ Finset.univ.erase (witnessV m q i) :=
    Finset.mem_erase.2 ⟨witnessU_ne_V m q i, Finset.mem_univ _⟩
  have hO_mem : witnessO m q ∈ (Finset.univ.erase (witnessV m q i)).erase (witnessU m q) :=
    Finset.mem_erase.2 ⟨(witnessU_ne_O m q).symm,
      Finset.mem_erase.2 ⟨witnessO_ne_V m q i, Finset.mem_univ _⟩⟩
  have hrest : ∀ (f : Fin (2 * m + 2 + q) → Polynomial ℚ),
      (∀ w, rateOf M r (witnessV m q i) w = 0 → f w = 0) →
      ∑ w ∈ Finset.univ.erase (witnessV m q i), f w = f (witnessU m q) + f (witnessO m q) := by
    intro f hf
    rw [← Finset.add_sum_erase _ _ hU_mem, ← Finset.add_sum_erase _ _ hO_mem]
    have h0 : ∑ w ∈ ((Finset.univ.erase (witnessV m q i)).erase (witnessU m q)).erase (witnessO m q),
        f w = 0 := Finset.sum_eq_zero fun w hw => hf w (by
      have hnot : (witnessV m q i, w) ∉ M.edges := by
        rw [witness_mem_edges_V]
        rintro (rfl | ⟨rfl, -⟩)
        · exact Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw) rfl
        · exact Finset.ne_of_mem_erase hw rfl
      simp [rateOf, hnot])
    rw [h0, add_zero]
  have hsum : ∑ w ∈ Finset.univ.erase (witnessV m q i), rateOf M r (witnessV m q i) w =
      ((2 * i.1 + 4 : ℕ) : ℚ) := by
    have h1 := hrest (fun w => Polynomial.C (rateOf M r (witnessV m q i) w))
      (fun w hw => by rw [hw, map_zero])
    rw [← map_sum, ← map_add] at h1
    have h2 := Polynomial.C_injective h1
    rw [h2]
    exact rateOf_witBase_V_sum m hm ver q omitOpt skipCross h i
  have hsumN : ∑ w ∈ Finset.univ.erase (witnessV m q i),
      Polynomial.C (rateOf M r (witnessV m q i) w) * numPoly M r w =
      Polynomial.C (rateOf M r (witnessV m q i) (witnessU m q)) * numPoly M r (witnessU m q) +
      Polynomial.C (rateOf M r (witnessV m q i) (witnessO m q)) * numPoly M r (witnessO m q) :=
    hrest _ (fun w hw => by rw [hw, map_zero, zero_mul])
  have hleak : (if witnessV m q i = M.leak then r none else 0) = 0 :=
    if_neg (witnessU_ne_V m q i).symm
  rw [hsum, hsumN, hleak, add_zero, numPoly_witBase_U, numPoly_witBase_O,
    rateOf_witBase_V_U, rateOf_witBase_V_O, witQ0_eq_mul_exC m q i] at hcol
  have hfac : Polynomial.X + Polynomial.C ((2 * i.1 + 4 : ℕ) : ℚ) ≠ 0 :=
    (Polynomial.monic_X_add_C _).ne_zero
  apply mul_left_cancel₀ hfac
  have hcol' := sub_eq_zero.1 hcol
  rw [hcol']
  by_cases hi : i ∈ witOptSet m hm ver q omitOpt skipCross
  · simp only [hi, ↓reduceIte]
    have hcoeff : Polynomial.C (((2 * i.1 + 3 : ℕ) : ℚ) + 1 / 2) +
        Polynomial.C (1 / 2 : ℚ) * (Polynomial.X + Polynomial.C (1 + h)) =
        Polynomial.C (1 / 2 : ℚ) * (Polynomial.X + Polynomial.C h) +
          Polynomial.C ((2 * i.1 + 4 : ℕ) : ℚ) := by
      have hc : (((2 * i.1 + 3 : ℕ) : ℚ) + 1 / 2) + (1 / 2 : ℚ) * (1 + h) =
          (1 / 2 : ℚ) * h + ((2 * i.1 + 4 : ℕ) : ℚ) := by push_cast; ring
      calc Polynomial.C (((2 * i.1 + 3 : ℕ) : ℚ) + 1 / 2) +
            Polynomial.C (1 / 2 : ℚ) * (Polynomial.X + Polynomial.C (1 + h))
          = Polynomial.C (1 / 2 : ℚ) * Polynomial.X +
            Polynomial.C ((((2 * i.1 + 3 : ℕ) : ℚ) + 1 / 2) + (1 / 2 : ℚ) * (1 + h)) := by
              simp only [map_add, map_mul]; ring
        _ = Polynomial.C (1 / 2 : ℚ) * Polynomial.X +
            Polynomial.C ((1 / 2 : ℚ) * h + ((2 * i.1 + 4 : ℕ) : ℚ)) := by rw [hc]
        _ = _ := by simp only [map_add, map_mul]; ring
    calc _ = (Polynomial.C (((2 * i.1 + 3 : ℕ) : ℚ) + 1 / 2) +
            Polynomial.C (1 / 2 : ℚ) * (Polynomial.X + Polynomial.C (1 + h))) *
          ((Polynomial.X + Polynomial.C ((2 * i.1 + 4 : ℕ) : ℚ)) * witQ0ExC m q i) := by ring
      _ = _ := by rw [hcoeff]; ring
  · simp only [hi, ↓reduceIte, map_zero, zero_mul, add_zero, zero_add]
    ring

theorem numPoly_witBase_W (h : ℚ) (i : Fin m) :
    numPoly (witnessModel m hm ver q omitOpt skipCross)
      (witBase m hm ver q omitOpt skipCross h) (witnessW m q i) =
      witL0 m hm ver q omitOpt skipCross i h * witQ0ExBC m q i := by
  let M := witnessModel m hm ver q omitOpt skipCross
  let r := witBase m hm ver q omitOpt skipCross h
  have hcol := col_eq_adjugate M (witnessModel_loopless_all m hm ver q omitOpt skipCross) r (witnessW m q i)
  rw [show M.output = witnessO m q from rfl, ite_eq_right (witnessO_ne_W m q i).symm] at hcol
  have hU : witnessU m q ∈ Finset.univ.erase (witnessW m q i) :=
    Finset.mem_erase.2 ⟨witnessU_ne_W m q i, Finset.mem_univ _⟩
  have hV : witnessV m q i ∈ (Finset.univ.erase (witnessW m q i)).erase (witnessU m q) :=
    Finset.mem_erase.2 ⟨(witnessU_ne_V m q i).symm,
      Finset.mem_erase.2 ⟨(witnessW_ne_V m q i i).symm, Finset.mem_univ _⟩⟩
  have hsumN : ∑ w ∈ Finset.univ.erase (witnessW m q i),
      Polynomial.C (rateOf M r (witnessW m q i) w) * numPoly M r w =
      numPoly M r (witnessU m q) +
      Polynomial.C ((2 * i.1 + 2 : ℕ) : ℚ) * numPoly M r (witnessV m q i) := by
    rw [← Finset.add_sum_erase _ _ hU, ← Finset.add_sum_erase _ _ hV]
    have hrest : ∑ w ∈ ((Finset.univ.erase (witnessW m q i)).erase (witnessU m q)).erase
        (witnessV m q i), Polynomial.C (rateOf M r (witnessW m q i) w) * numPoly M r w = 0 :=
      Finset.sum_eq_zero fun w hw => by
        rw [rateOf_witBase_W_other m hm ver q omitOpt skipCross h i w
          (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw)) (Finset.ne_of_mem_erase hw),
          map_zero, zero_mul]
    rw [hrest, add_zero, rateOf_witBase_W_U, rateOf_witBase_W_Vi, map_one, one_mul]
  have hleak : (if witnessW m q i = M.leak then r none else 0) = 0 :=
    if_neg (witnessU_ne_W m q i).symm
  rw [rateOf_witBase_W_sum, hsumN, hleak, add_zero, numPoly_witBase_U, numPoly_witBase_V,
    witQ0_eq_mul_exC m q i, witQ0ExC_eq_mul_exBC m q i] at hcol
  have hfac : Polynomial.X + Polynomial.C ((2 * i.1 + 3 : ℕ) : ℚ) ≠ 0 :=
    (Polynomial.monic_X_add_C _).ne_zero
  apply mul_left_cancel₀ hfac
  have hcol' := sub_eq_zero.1 hcol
  rw [hcol']
  unfold witL0
  by_cases hi : i ∈ witOptSet m hm ver q omitOpt skipCross
  · simp only [hi, ↓reduceIte]
    have h1 : (1 : ℚ) + ((2 * i.1 + 2 : ℕ) : ℚ) * (1 / 2 : ℚ) = (i.1 : ℚ) + 2 := by
      push_cast; ring
    have h2 : ((2 * i.1 + 4 : ℕ) : ℚ) + ((2 * i.1 + 2 : ℕ) : ℚ) * ((1 / 2 : ℚ) * h) +
        ((2 * i.1 + 2 : ℕ) : ℚ) * ((2 * i.1 + 4 : ℕ) : ℚ) =
        ((2 * i.1 + 3 : ℕ) : ℚ) * ((2 * i.1 + 4 : ℕ) : ℚ) + h * ((i.1 : ℚ) + 1) := by
      push_cast; ring
    have hlin : Polynomial.X + Polynomial.C ((2 * i.1 + 4 : ℕ) : ℚ) +
        Polynomial.C ((2 * i.1 + 2 : ℕ) : ℚ) *
          (Polynomial.C (1 / 2 : ℚ) * (Polynomial.X + Polynomial.C h) +
            Polynomial.C ((2 * i.1 + 4 : ℕ) : ℚ)) =
        Polynomial.C ((i.1 : ℚ) + 2) * Polynomial.X +
          Polynomial.C (((2 * i.1 + 3 : ℕ) : ℚ) * ((2 * i.1 + 4 : ℕ) : ℚ) +
            h * ((i.1 : ℚ) + 1)) := by
      calc _ = Polynomial.C ((1 : ℚ) + ((2 * i.1 + 2 : ℕ) : ℚ) * (1 / 2 : ℚ)) * Polynomial.X +
            Polynomial.C (((2 * i.1 + 4 : ℕ) : ℚ) + ((2 * i.1 + 2 : ℕ) : ℚ) * ((1 / 2 : ℚ) * h) +
              ((2 * i.1 + 2 : ℕ) : ℚ) * ((2 * i.1 + 4 : ℕ) : ℚ)) := by
              simp only [map_add, map_mul, map_one]; ring
        _ = _ := by rw [h1, h2]
    calc _ = (Polynomial.X + Polynomial.C ((2 * i.1 + 3 : ℕ) : ℚ)) *
          (Polynomial.X + Polynomial.C ((2 * i.1 + 4 : ℕ) : ℚ) +
            Polynomial.C ((2 * i.1 + 2 : ℕ) : ℚ) *
              (Polynomial.C (1 / 2 : ℚ) * (Polynomial.X + Polynomial.C h) +
                Polynomial.C ((2 * i.1 + 4 : ℕ) : ℚ))) * witQ0ExBC m q i := by ring
      _ = _ := by rw [hlin]; ring
  · simp only [hi, ↓reduceIte, map_zero, zero_mul, zero_add]
    have h2 : ((2 * i.1 + 4 : ℕ) : ℚ) + ((2 * i.1 + 2 : ℕ) : ℚ) * ((2 * i.1 + 4 : ℕ) : ℚ) =
        ((2 * i.1 + 3 : ℕ) : ℚ) * ((2 * i.1 + 4 : ℕ) : ℚ) := by push_cast; ring
    have hlin : Polynomial.X + Polynomial.C ((2 * i.1 + 4 : ℕ) : ℚ) +
        Polynomial.C ((2 * i.1 + 2 : ℕ) : ℚ) * Polynomial.C ((2 * i.1 + 4 : ℕ) : ℚ) =
        Polynomial.C 1 * Polynomial.X +
          Polynomial.C (((2 * i.1 + 3 : ℕ) : ℚ) * ((2 * i.1 + 4 : ℕ) : ℚ) + 0) := by
      rw [add_zero, ← h2, map_add, map_mul, map_one, one_mul]; ring
    calc _ = (Polynomial.X + Polynomial.C ((2 * i.1 + 3 : ℕ) : ℚ)) *
          (Polynomial.X + Polynomial.C ((2 * i.1 + 4 : ℕ) : ℚ) +
            Polynomial.C ((2 * i.1 + 2 : ℕ) : ℚ) * Polynomial.C ((2 * i.1 + 4 : ℕ) : ℚ)) *
          witQ0ExBC m q i := by ring
      _ = _ := by rw [hlin]; ring

/-- Exact chain propagation identity `∏_{ℓ≥k} (z + ρ_ℓ) * N_{P_k} = ∏_{ℓ≥k} ρ_ℓ * N_{W_0}`
for any rate vector `r` over any commutative ring `R`. -/
theorem chain_prop_any {R : Type*} [CommRing R]
    (r : Option (witnessModel m hm ver q omitOpt skipCross).edges → R) :
    let M := witnessModel m hm ver q omitOpt skipCross
    (∏ ℓ : Fin q, (Polynomial.X + Polynomial.C (rateOf M r (witnessP m q ℓ) (chainNext m hm q ℓ)))) *
        numPoly M r (branchStart m hm q) =
      Polynomial.C (∏ ℓ : Fin q, rateOf M r (witnessP m q ℓ) (chainNext m hm q ℓ)) *
        numPoly M r (witnessW m q ⟨0, hm⟩) := by
  intro M
  cases q with
  | zero =>
    simp [branchStart]
  | succ q' =>
    have hstep : ∀ ℓ : Fin (q' + 1),
        (Polynomial.X + Polynomial.C (rateOf M r (witnessP m (q' + 1) ℓ)
          (chainNext m hm (q' + 1) ℓ))) * numPoly M r (witnessP m (q' + 1) ℓ) =
        Polynomial.C (rateOf M r (witnessP m (q' + 1) ℓ) (chainNext m hm (q' + 1) ℓ)) *
          numPoly M r (chainNext m hm (q' + 1) ℓ) := by
      intro ℓ
      have hcol := col_eq_adjugate M (witnessModel_loopless_all m hm ver (q' + 1) omitOpt skipCross) r
        (witnessP m (q' + 1) ℓ)
      rw [show M.output = witnessO m (q' + 1) from rfl,
        ite_eq_right (witnessO_ne_P m (q' + 1) ℓ).symm] at hcol
      have hnext_mem : chainNext m hm (q' + 1) ℓ ∈ Finset.univ.erase (witnessP m (q' + 1) ℓ) := by
        refine Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩
        intro heq
        exact witnessModel_loopless_all m hm ver (q' + 1) omitOpt skipCross _
          ((witness_mem_edges_P m hm ver (q' + 1) omitOpt skipCross ℓ _).2 rfl) heq.symm
      have hsum : ∑ w ∈ Finset.univ.erase (witnessP m (q' + 1) ℓ),
          rateOf M r (witnessP m (q' + 1) ℓ) w =
          rateOf M r (witnessP m (q' + 1) ℓ) (chainNext m hm (q' + 1) ℓ) := by
        rw [Finset.sum_eq_single (chainNext m hm (q' + 1) ℓ)]
        · intro w _ hne
          have hnot : (witnessP m (q' + 1) ℓ, w) ∉ M.edges := by
            rw [witness_mem_edges_P]; exact hne
          simp [rateOf, hnot]
        · intro hnot; exact absurd hnext_mem hnot
      have hsumN : ∑ w ∈ Finset.univ.erase (witnessP m (q' + 1) ℓ),
          Polynomial.C (rateOf M r (witnessP m (q' + 1) ℓ) w) * numPoly M r w =
          Polynomial.C (rateOf M r (witnessP m (q' + 1) ℓ) (chainNext m hm (q' + 1) ℓ)) *
            numPoly M r (chainNext m hm (q' + 1) ℓ) := by
        rw [Finset.sum_eq_single (chainNext m hm (q' + 1) ℓ)]
        · intro w _ hne
          have hnot : (witnessP m (q' + 1) ℓ, w) ∉ M.edges := by
            rw [witness_mem_edges_P]; exact hne
          simp [rateOf, hnot]
        · intro hnot; exact absurd hnext_mem hnot
      have hleak : (if witnessP m (q' + 1) ℓ = M.leak then r none else 0) = 0 :=
        if_neg (witnessU_ne_P m (q' + 1) ℓ).symm
      rw [hsum, hsumN, hleak, add_zero] at hcol
      exact sub_eq_zero.1 hcol
    -- Downward induction on `d = q' - k` for `k ≤ q'`
    have hind : ∀ (d : ℕ) (k : Fin (q' + 1)), q' - k.1 = d →
        (∏ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (q' + 1) => k.1 ≤ ℓ.1),
            (Polynomial.X + Polynomial.C (rateOf M r (witnessP m (q' + 1) ℓ)
              (chainNext m hm (q' + 1) ℓ)))) * numPoly M r (witnessP m (q' + 1) k) =
          Polynomial.C (∏ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (q' + 1) => k.1 ≤ ℓ.1),
            rateOf M r (witnessP m (q' + 1) ℓ) (chainNext m hm (q' + 1) ℓ)) *
            numPoly M r (witnessW m (q' + 1) ⟨0, hm⟩) := by
      intro d
      induction d with
      | zero =>
        intro k hk
        have hflt : Finset.univ.filter (fun ℓ : Fin (q' + 1) => k.1 ≤ ℓ.1) = {k} := by
          ext ℓ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hle; exact Fin.ext (by have := ℓ.2; omega)
          · rintro rfl; exact le_rfl
        rw [hflt, Finset.prod_singleton, Finset.prod_singleton]
        have hcn : chainNext m hm (q' + 1) k = witnessW m (q' + 1) ⟨0, hm⟩ := by
          dsimp only [chainNext]; rw [dite_eq_right (by omega)]
        conv_rhs => rw [← hcn]
        exact hstep k
      | succ d ih =>
        intro k hk
        have hlt : k.1 + 1 < q' + 1 := by omega
        let k' : Fin (q' + 1) := ⟨k.1 + 1, hlt⟩
        have hflt : Finset.univ.filter (fun ℓ : Fin (q' + 1) => k.1 ≤ ℓ.1) =
            insert k (Finset.univ.filter (fun ℓ : Fin (q' + 1) => k'.1 ≤ ℓ.1)) := by
          ext ℓ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, k']
          constructor
          · intro hle
            by_cases heq : ℓ = k
            · exact Or.inl heq
            · right; have : ℓ.1 ≠ k.1 := fun h => heq (Fin.ext h); omega
          · rintro (rfl | hle)
            · exact le_rfl
            · omega
        have hnot : k ∉ Finset.univ.filter (fun ℓ : Fin (q' + 1) => k'.1 ≤ ℓ.1) := by
          simp [k']
        rw [hflt, Finset.prod_insert hnot, Finset.prod_insert hnot, map_mul]
        have hcn : chainNext m hm (q' + 1) k = witnessP m (q' + 1) k' := by
          dsimp only [chainNext, k']; rw [dite_eq_left hlt]
        have hs : (Polynomial.X + Polynomial.C (rateOf M r (witnessP m (q' + 1) k)
              (chainNext m hm (q' + 1) k))) * numPoly M r (witnessP m (q' + 1) k) =
            Polynomial.C (rateOf M r (witnessP m (q' + 1) k) (chainNext m hm (q' + 1) k)) *
              numPoly M r (witnessP m (q' + 1) k') := by
          conv_rhs => rw [← hcn]
          exact hstep k
        have hih := ih k' (by dsimp [k']; omega)
        calc
          ((Polynomial.X + Polynomial.C (rateOf M r (witnessP m (q' + 1) k)
              (chainNext m hm (q' + 1) k))) *
            ∏ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (q' + 1) => k'.1 ≤ ℓ.1),
              (Polynomial.X + Polynomial.C (rateOf M r (witnessP m (q' + 1) ℓ)
                (chainNext m hm (q' + 1) ℓ)))) * numPoly M r (witnessP m (q' + 1) k)
            = (∏ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (q' + 1) => k'.1 ≤ ℓ.1),
                (Polynomial.X + Polynomial.C (rateOf M r (witnessP m (q' + 1) ℓ)
                  (chainNext m hm (q' + 1) ℓ)))) *
              ((Polynomial.X + Polynomial.C (rateOf M r (witnessP m (q' + 1) k)
                (chainNext m hm (q' + 1) k))) * numPoly M r (witnessP m (q' + 1) k)) := by ring
          _ = (∏ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (q' + 1) => k'.1 ≤ ℓ.1),
                (Polynomial.X + Polynomial.C (rateOf M r (witnessP m (q' + 1) ℓ)
                  (chainNext m hm (q' + 1) ℓ)))) *
              (Polynomial.C (rateOf M r (witnessP m (q' + 1) k) (chainNext m hm (q' + 1) k)) *
                numPoly M r (witnessP m (q' + 1) k')) := by rw [hs]
          _ = Polynomial.C (rateOf M r (witnessP m (q' + 1) k) (chainNext m hm (q' + 1) k)) *
              ((∏ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (q' + 1) => k'.1 ≤ ℓ.1),
                  (Polynomial.X + Polynomial.C (rateOf M r (witnessP m (q' + 1) ℓ)
                    (chainNext m hm (q' + 1) ℓ)))) * numPoly M r (witnessP m (q' + 1) k')) := by ring
          _ = _ := by rw [hih]; ring
    have h0 := hind q' ⟨0, Nat.zero_lt_succ q'⟩ rfl
    have hall : Finset.univ.filter (fun ℓ : Fin (q' + 1) => 0 ≤ ℓ.1) = Finset.univ := by
      ext ℓ; simp
    rw [hall] at h0
    exact h0

theorem numPoly_witBase_branchStart (h : ℚ) :
    witP0 m q * numPoly (witnessModel m hm ver q omitOpt skipCross)
        (witBase m hm ver q omitOpt skipCross h) (branchStart m hm q) =
      Polynomial.C ((witP0 m q).eval 0) *
        (witL0 m hm ver q omitOpt skipCross ⟨0, hm⟩ h * witQ0ExBC m q ⟨0, hm⟩) := by
  have hcp := chain_prop_any m hm ver q omitOpt skipCross
    (witBase m hm ver q omitOpt skipCross h)
  simp only [rateOf_witBase_P, numPoly_witBase_W] at hcp
  have hp0 : (witP0 m q).eval 0 = ∏ ℓ : Fin q, ((2 * m + 3 + ℓ.1 : ℕ) : ℚ) := by
    unfold witP0; rw [Polynomial.eval_prod]
    exact Finset.prod_congr rfl fun ℓ _ => by simp
  rw [hp0]
  exact hcp

/-! ### Action of the symmetry vectors `witXi i` at `witBase h` -/

theorem rateOf_witXi_eq (i : Fin m) (hi : i ∈ witOptSet m hm ver q omitOpt skipCross)
    (u v : Fin (2 * m + 2 + q)) :
    rateOf (witnessModel m hm ver q omitOpt skipCross)
      (witXi m hm ver q omitOpt skipCross i) u v =
      if u = witnessW m q i ∧ v = witnessV m q i then ((2 * i.1 + 2 : ℕ) : ℚ)
      else if u = witnessW m q i ∧ v = witnessU m q then -((2 * i.1 + 2 : ℕ) : ℚ)
      else if u = witnessV m q i ∧ v = witnessO m q then (1 / 2 : ℚ)
      else if u = witnessV m q i ∧ v = witnessU m q then -(1 / 2 : ℚ)
      else 0 := by
  let M := witnessModel m hm ver q omitOpt skipCross
  by_cases h1 : u = witnessW m q i ∧ v = witnessV m q i
  · rcases h1 with ⟨rfl, rfl⟩
    have hmem : (witnessW m q i, witnessV m q i) ∈ M.edges := by
      by_cases hpos : 0 < i.1
      · exact (witness_mem_edges_Wi m hm ver q omitOpt skipCross i hpos _).2 (Or.inr (Or.inl rfl))
      · have hi0 : i = ⟨0, hm⟩ := Fin.ext (by show i.1 = 0; omega)
        rw [hi0]; exact (witness_mem_edges_W0 m hm ver q omitOpt skipCross _).2 (Or.inr ⟨_, rfl⟩)
    rw [ite_eq_left ⟨rfl, rfl⟩, rateOf, dite_eq_left hmem]
    simp [witXi]
  · rw [ite_eq_right h1]
    by_cases h2 : u = witnessW m q i ∧ v = witnessU m q
    · rcases h2 with ⟨rfl, rfl⟩
      have hmem : (witnessW m q i, witnessU m q) ∈ M.edges := by
        by_cases hpos : 0 < i.1
        · exact (witness_mem_edges_Wi m hm ver q omitOpt skipCross i hpos _).2 (Or.inl rfl)
        · have hi0 : i = ⟨0, hm⟩ := Fin.ext (by show i.1 = 0; omega)
          rw [hi0]; exact (witness_mem_edges_W0 m hm ver q omitOpt skipCross _).2 (Or.inl rfl)
      rw [if_pos ⟨rfl, rfl⟩, rateOf, dif_pos hmem]
      simp [witXi, (witnessU_ne_V m q i)]
    · rw [if_neg h2]
      by_cases h3 : u = witnessV m q i ∧ v = witnessO m q
      · rcases h3 with ⟨rfl, rfl⟩
        have hmem : (witnessV m q i, witnessO m q) ∈ M.edges := (Finset.mem_filter.1 hi).2
        rw [if_pos ⟨rfl, rfl⟩, rateOf, dif_pos hmem]
        simp [witXi, (witnessW_ne_V m q i i).symm]
      · rw [if_neg h3]
        by_cases h4 : u = witnessV m q i ∧ v = witnessU m q
        · rcases h4 with ⟨rfl, rfl⟩
          have hmem : (witnessV m q i, witnessU m q) ∈ M.edges :=
            (witness_mem_edges_V m hm ver q omitOpt skipCross i _).2 (Or.inl rfl)
          rw [if_pos ⟨rfl, rfl⟩, rateOf, dif_pos hmem]
          simp [witXi, (witnessW_ne_V m q i i).symm, witnessU_ne_O m q]
        · rw [if_neg h4]
          by_cases hmem : (u, v) ∈ M.edges
          · rw [rateOf, dif_pos hmem]
            simp [witXi, Prod.mk.injEq, h1, h2, h3, h4]
          · rw [rateOf, dif_neg hmem]

theorem polySnd_witXi (i : Fin m) (hi : i ∈ witOptSet m hm ver q omitOpt skipCross) (h : ℚ) :
    let M := witnessModel m hm ver q omitOpt skipCross
    let r := dualVec (witBase m hm ver q omitOpt skipCross h) (witXi m hm ver q omitOpt skipCross i)
    polySnd (numPoly M r (witnessU m q)) = 0 ∧
    (∀ j : Fin m, polySnd (numPoly M r (witnessW m q j)) =
      if j = i then Polynomial.C (h * ((2 * i.1 + 2 : ℕ) : ℚ)) * witQ0ExBC m q i else 0) ∧
    polySnd (denomPoly M r) =
      if i.1 = 0 then
        -Polynomial.C (2 * (witP0 m q).eval 0 * h * ((2 * i.1 + 2 : ℕ) : ℚ)) *
          (witQBEx m ⟨0, hm⟩ * witQCEx m ⟨0, hm⟩)
      else
        -Polynomial.C (2 * h * ((2 * i.1 + 2 : ℕ) : ℚ)) * witQ0ExBC m q i := by
  intro M r
  have hloop := witnessModel_loopless_all m hm ver q omitOpt skipCross
  have hrfst : ∀ u v, TrivSqZeroExt.fst (rateOf M r u v) =
      rateOf M (witBase m hm ver q omitOpt skipCross h) u v := fun u v => by
    by_cases hmem : (u, v) ∈ M.edges <;> simp [rateOf, hmem, r]
  have hrsnd : ∀ u v, TrivSqZeroExt.snd (rateOf M r u v) =
      rateOf M (witXi m hm ver q omitOpt skipCross i) u v := fun u v => by
    by_cases hmem : (u, v) ∈ M.edges <;> simp [rateOf, hmem, r]
  -- 1. `polySnd (numPoly M r U) = 0`
  have hNU : polySnd (numPoly M r (witnessU m q)) = 0 := by
    have hdual := numPoly_witnessU_dual hm ver q omitOpt skipCross r (fun a b ha hab => by
      rw [hrfst]
      exact rateOf_witBase_W_other m hm ver q omitOpt skipCross h a (witnessW m q b)
        (witnessU_ne_W m q b).symm (witnessW_ne_V m q b a))
    rw [hdual]
    have h1 : polySnd (Polynomial.C (rateOf M r (witnessU m q) (witnessO m q))) = 0 := by
      rw [polySnd_C, hrsnd, rateOf_witXi_eq m hm ver q omitOpt skipCross i hi]
      simp [witnessU_ne_W m q i, witnessU_ne_V m q i]
    have h2 : polySnd (∏ ℓ : Fin q, (Polynomial.X +
        Polynomial.C (rateOf M r (witnessP m q ℓ) (chainNext m hm q ℓ)))) = 0 := by
      rw [polySnd_prod]
      refine Finset.sum_eq_zero fun ℓ _ => ?_
      rw [map_add, polySnd_X, zero_add, polySnd_C, hrsnd,
        rateOf_witXi_eq m hm ver q omitOpt skipCross i hi]
      simp [(witnessW_ne_P m q i ℓ).symm, (witnessV_ne_P m q i ℓ).symm]
    have h3 : polySnd (∏ j : Fin m, (Polynomial.X + Polynomial.C
        (∑ w ∈ Finset.univ.erase (witnessW m q j), rateOf M r (witnessW m q j) w))) = 0 := by
      rw [polySnd_prod]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [map_add, polySnd_X, zero_add, polySnd_C, TrivSqZeroExt.snd_sum]
      have hsum0 : ∑ w ∈ Finset.univ.erase (witnessW m q j),
          TrivSqZeroExt.snd (rateOf M r (witnessW m q j) w) = 0 := by
        by_cases hji : j = i
        · subst hji
          have hU : witnessU m q ∈ Finset.univ.erase (witnessW m q j) :=
            Finset.mem_erase.2 ⟨witnessU_ne_W m q j, Finset.mem_univ _⟩
          have hV : witnessV m q j ∈ (Finset.univ.erase (witnessW m q j)).erase (witnessU m q) :=
            Finset.mem_erase.2 ⟨(witnessU_ne_V m q j).symm,
              Finset.mem_erase.2 ⟨(witnessW_ne_V m q j j).symm, Finset.mem_univ _⟩⟩
          rw [← Finset.add_sum_erase _ _ hU, ← Finset.add_sum_erase _ _ hV]
          have hrest : ∑ w ∈ ((Finset.univ.erase (witnessW m q j)).erase (witnessU m q)).erase
              (witnessV m q j), TrivSqZeroExt.snd (rateOf M r (witnessW m q j) w) = 0 :=
            Finset.sum_eq_zero fun w hw => by
              rw [hrsnd, rateOf_witXi_eq m hm ver q omitOpt skipCross j hi]
              simp [Finset.ne_of_mem_erase hw,
                Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw), witnessW_ne_V m q j j]
          rw [hrest, add_zero, hrsnd, hrsnd, rateOf_witXi_eq m hm ver q omitOpt skipCross j hi,
            rateOf_witXi_eq m hm ver q omitOpt skipCross j hi]
          simp [witnessU_ne_V m q j, witnessW_ne_V m q j j]
        · refine Finset.sum_eq_zero fun w _ => ?_
          rw [hrsnd, rateOf_witXi_eq m hm ver q omitOpt skipCross i hi]
          have hne : witnessW m q j ≠ witnessW m q i := fun heq => hji (witnessW_inj m q heq)
          simp [hne, witnessW_ne_V m q j i]
      rw [hsum0, map_zero, zero_mul]
    have h4 : polySnd (∏ j : Fin m, (Polynomial.X + Polynomial.C
        (rateOf M r (witnessV m q j) (witnessU m q) +
          rateOf M r (witnessV m q j) (witnessO m q)))) = 0 := by
      rw [polySnd_prod]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [map_add, polySnd_X, zero_add, polySnd_C, TrivSqZeroExt.snd_add, hrsnd, hrsnd,
        rateOf_witXi_eq m hm ver q omitOpt skipCross i hi,
        rateOf_witXi_eq m hm ver q omitOpt skipCross i hi]
      by_cases hji : j = i
      · subst hji
        simp only [(witnessW_ne_V m q j j).symm, witnessU_ne_O m q, false_and, and_false,
          ite_false, ite_true, true_and]
        rw [show (-(1 / 2 : ℚ) + 1 / 2) = 0 by norm_num, map_zero, zero_mul]
      · have hne : witnessV m q j ≠ witnessV m q i := fun heq => hji (witnessV_inj m q heq)
        simp [(witnessW_ne_V m q i j).symm, hne]
    rw [polySnd_mul, polySnd_mul, polySnd_mul, h1, h2, h3, h4]
    ring
  -- 2. `polySnd (numPoly M r O) = 0`
  have hNO : polySnd (numPoly M r (witnessO m q)) = 0 := by
    have hcol := congrArg polySnd (col_eq_adjugate M hloop r (witnessU m q))
    rw [show M.output = witnessO m q from rfl, ite_eq_right (witnessU_ne_O m q),
      map_zero, map_sub, polySnd_mul, polySnd_finset_sum] at hcol
    have hsum : ∑ w ∈ Finset.univ.erase (witnessU m q), rateOf M r (witnessU m q) w =
        rateOf M r (witnessU m q) (witnessO m q) := by
      rw [Finset.sum_eq_single (witnessO m q)]
      · intro w _ hne
        have hnot : (witnessU m q, w) ∉ M.edges := by rw [witness_mem_edges_U]; exact hne
        simp [rateOf, hnot]
      · intro hnot; exact absurd (Finset.mem_erase.2 ⟨(witnessU_ne_O m q).symm, Finset.mem_univ _⟩) hnot
    have hsumN : ∑ w ∈ Finset.univ.erase (witnessU m q),
        polySnd (Polynomial.C (rateOf M r (witnessU m q) w) * numPoly M r w) =
        polySnd (numPoly M r (witnessO m q)) := by
      rw [Finset.sum_eq_single (witnessO m q)]
      · rw [polySnd_mul, polyFst_C, polySnd_C, hrfst, hrsnd, rateOf_witBase_UO,
          rateOf_witXi_eq m hm ver q omitOpt skipCross i hi]
        simp [witnessU_ne_W m q i, witnessU_ne_V m q i]
      · intro w _ hne
        have hnot : (witnessU m q, w) ∉ M.edges := by rw [witness_mem_edges_U]; exact hne
        simp [rateOf, hnot]
      · intro hnot; exact absurd (Finset.mem_erase.2 ⟨(witnessU_ne_O m q).symm, Finset.mem_univ _⟩) hnot
    have hleak : (if witnessU m q = M.leak then r none else 0) = TrivSqZeroExt.inl h := by
      simp [M, witnessModel, r, dualVec, witBase, witXi]
    have hfstU : polySnd (Polynomial.X + Polynomial.C
        ((∑ w ∈ Finset.univ.erase (witnessU m q), rateOf M r (witnessU m q) w) +
          if witnessU m q = M.leak then r none else 0)) = 0 := by
      rw [hsum, hleak, map_add, polySnd_X, zero_add, polySnd_C, TrivSqZeroExt.snd_add, hrsnd,
        rateOf_witXi_eq m hm ver q omitOpt skipCross i hi]
      simp [witnessU_ne_W m q i, witnessU_ne_V m q i]
    rw [hNU, hfstU, hsumN, mul_zero, zero_mul, add_zero, zero_sub, neg_eq_zero] at hcol
    exact hcol
  -- 3. `polySnd (numPoly M r (V j))`
  have hNV : ∀ j : Fin m, polySnd (numPoly M r (witnessV m q j)) =
      if j = i then Polynomial.C (1 / 2 : ℚ) * (Polynomial.X + Polynomial.C h) * witQ0ExC m q i
      else 0 := by
    intro j
    have hcol := congrArg polySnd (col_eq_adjugate M hloop r (witnessV m q j))
    rw [show M.output = witnessO m q from rfl, ite_eq_right (witnessO_ne_V m q j).symm,
      map_zero, map_sub, polySnd_mul, polySnd_finset_sum] at hcol
    have hU_mem : witnessU m q ∈ Finset.univ.erase (witnessV m q j) :=
      Finset.mem_erase.2 ⟨witnessU_ne_V m q j, Finset.mem_univ _⟩
    have hO_mem : witnessO m q ∈ (Finset.univ.erase (witnessV m q j)).erase (witnessU m q) :=
      Finset.mem_erase.2 ⟨(witnessU_ne_O m q).symm,
        Finset.mem_erase.2 ⟨witnessO_ne_V m q j, Finset.mem_univ _⟩⟩
    have hsum_r : ∑ w ∈ Finset.univ.erase (witnessV m q j), rateOf M r (witnessV m q j) w =
        rateOf M r (witnessV m q j) (witnessU m q) + rateOf M r (witnessV m q j) (witnessO m q) := by
      rw [← Finset.add_sum_erase _ _ hU_mem, ← Finset.add_sum_erase _ _ hO_mem]
      have h0 : ∑ w ∈ ((Finset.univ.erase (witnessV m q j)).erase (witnessU m q)).erase
          (witnessO m q), rateOf M r (witnessV m q j) w = 0 := Finset.sum_eq_zero fun w hw => by
        have hnot : (witnessV m q j, w) ∉ M.edges := by
          rw [witness_mem_edges_V]; rintro (rfl | ⟨rfl, -⟩)
          · exact Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw) rfl
          · exact Finset.ne_of_mem_erase hw rfl
        simp [rateOf, hnot]
      rw [h0, add_zero]
    have hsumN : ∑ w ∈ Finset.univ.erase (witnessV m q j),
        polySnd (Polynomial.C (rateOf M r (witnessV m q j) w) * numPoly M r w) =
        Polynomial.C (rateOf M (witXi m hm ver q omitOpt skipCross i) (witnessV m q j) (witnessU m q)) *
          witQ0 m q +
        Polynomial.C (rateOf M (witXi m hm ver q omitOpt skipCross i) (witnessV m q j) (witnessO m q)) *
          ((Polynomial.X + Polynomial.C (1 + h)) * witQ0 m q) := by
      rw [← Finset.add_sum_erase _ _ hU_mem, ← Finset.add_sum_erase _ _ hO_mem]
      have h0 : ∑ w ∈ ((Finset.univ.erase (witnessV m q j)).erase (witnessU m q)).erase
          (witnessO m q), polySnd (Polynomial.C (rateOf M r (witnessV m q j) w) * numPoly M r w) = 0 :=
        Finset.sum_eq_zero fun w hw => by
          have hnot : (witnessV m q j, w) ∉ M.edges := by
            rw [witness_mem_edges_V]; rintro (rfl | ⟨rfl, -⟩)
            · exact Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw) rfl
            · exact Finset.ne_of_mem_erase hw rfl
          simp [rateOf, hnot]
      rw [h0, add_zero, polySnd_mul, polySnd_mul, hNU, hNO, mul_zero, mul_zero, zero_add, zero_add,
        polySnd_C, polySnd_C, hrsnd, hrsnd, polyFst_numPoly, polyFst_numPoly, numPoly_witBase_U,
        numPoly_witBase_O]
    have hleak : (if witnessV m q j = M.leak then r none else 0) = 0 :=
      if_neg (witnessU_ne_V m q j).symm
    have hfstC : polyFst (Polynomial.X + Polynomial.C
        ((∑ w ∈ Finset.univ.erase (witnessV m q j), rateOf M r (witnessV m q j) w) +
          if witnessV m q j = M.leak then r none else 0)) =
        Polynomial.X + Polynomial.C ((2 * j.1 + 4 : ℕ) : ℚ) := by
      rw [hsum_r, hleak, add_zero, map_add, polyFst_X, polyFst_C, TrivSqZeroExt.fst_add, hrfst,
        hrfst, rateOf_witBase_V_sum]
    have hsndC : polySnd (Polynomial.X + Polynomial.C
        ((∑ w ∈ Finset.univ.erase (witnessV m q j), rateOf M r (witnessV m q j) w) +
          if witnessV m q j = M.leak then r none else 0)) = 0 := by
      rw [hsum_r, hleak, add_zero, map_add, polySnd_X, zero_add, polySnd_C, TrivSqZeroExt.snd_add,
        hrsnd, hrsnd, rateOf_witXi_eq m hm ver q omitOpt skipCross i hi,
        rateOf_witXi_eq m hm ver q omitOpt skipCross i hi]
      by_cases hji : j = i
      · subst hji; simp [(witnessW_ne_V m q j j).symm, witnessU_ne_O m q]
      · have hne : witnessV m q j ≠ witnessV m q i := fun heq => hji (witnessV_inj m q heq)
        simp [(witnessW_ne_V m q i j).symm, hne]
    rw [hfstC, hsndC, zero_mul, add_zero, hsumN] at hcol
    have hfac : Polynomial.X + Polynomial.C ((2 * j.1 + 4 : ℕ) : ℚ) ≠ 0 :=
      (Polynomial.monic_X_add_C _).ne_zero
    apply mul_left_cancel₀ hfac
    rw [sub_eq_zero.1 hcol, rateOf_witXi_eq m hm ver q omitOpt skipCross i hi,
      rateOf_witXi_eq m hm ver q omitOpt skipCross i hi, witQ0_eq_mul_exC m q j]
    by_cases hji : j = i
    · subst hji
      simp only [if_pos rfl, (witnessW_ne_V m q j j).symm, witnessU_ne_O m q, false_and,
        and_false, ite_false, ite_true, true_and, map_add, map_one, map_neg, map_div₀, map_ofNat]
      ring
    · have hne : witnessV m q j ≠ witnessV m q i := fun heq => hji (witnessV_inj m q heq)
      simp [hji, hne, (witnessW_ne_V m q i j).symm]
  -- 4. `polySnd (numPoly M r (W j))`
  have hNW : ∀ j : Fin m, polySnd (numPoly M r (witnessW m q j)) =
      if j = i then Polynomial.C (h * ((2 * i.1 + 2 : ℕ) : ℚ)) * witQ0ExBC m q i else 0 := by
    intro j
    have hcol := congrArg polySnd (col_eq_adjugate M hloop r (witnessW m q j))
    rw [show M.output = witnessO m q from rfl, ite_eq_right (witnessO_ne_W m q j).symm,
      map_zero, map_sub, polySnd_mul, polySnd_finset_sum] at hcol
    have hU : witnessU m q ∈ Finset.univ.erase (witnessW m q j) :=
      Finset.mem_erase.2 ⟨witnessU_ne_W m q j, Finset.mem_univ _⟩
    have hV : witnessV m q j ∈ (Finset.univ.erase (witnessW m q j)).erase (witnessU m q) :=
      Finset.mem_erase.2 ⟨(witnessU_ne_V m q j).symm,
        Finset.mem_erase.2 ⟨(witnessW_ne_V m q j j).symm, Finset.mem_univ _⟩⟩
    have hleak : (if witnessW m q j = M.leak then r none else 0) = 0 :=
      if_neg (witnessU_ne_W m q j).symm
    have hfstB : polyFst (Polynomial.X + Polynomial.C
        ((∑ w ∈ Finset.univ.erase (witnessW m q j), rateOf M r (witnessW m q j) w) +
          if witnessW m q j = M.leak then r none else 0)) =
        Polynomial.X + Polynomial.C ((2 * j.1 + 3 : ℕ) : ℚ) := by
      rw [hleak, add_zero, map_add, polyFst_X, polyFst_C, TrivSqZeroExt.fst_sum]
      simp_rw [hrfst]
      rw [rateOf_witBase_W_sum]
    have hsndB : polySnd (Polynomial.X + Polynomial.C
        ((∑ w ∈ Finset.univ.erase (witnessW m q j), rateOf M r (witnessW m q j) w) +
          if witnessW m q j = M.leak then r none else 0)) = 0 := by
      rw [hleak, add_zero, map_add, polySnd_X, zero_add, polySnd_C, TrivSqZeroExt.snd_sum]
      have h0 : ∑ w ∈ Finset.univ.erase (witnessW m q j),
          TrivSqZeroExt.snd (rateOf M r (witnessW m q j) w) = 0 := by
        by_cases hji : j = i
        · subst hji
          rw [← Finset.add_sum_erase _ _ hU, ← Finset.add_sum_erase _ _ hV]
          have hrest : ∑ w ∈ ((Finset.univ.erase (witnessW m q j)).erase (witnessU m q)).erase
              (witnessV m q j), TrivSqZeroExt.snd (rateOf M r (witnessW m q j) w) = 0 :=
            Finset.sum_eq_zero fun w hw => by
              rw [hrsnd, rateOf_witXi_eq m hm ver q omitOpt skipCross j hi]
              simp [Finset.ne_of_mem_erase hw,
                Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw), witnessW_ne_V m q j j]
          rw [hrest, add_zero, hrsnd, hrsnd, rateOf_witXi_eq m hm ver q omitOpt skipCross j hi,
            rateOf_witXi_eq m hm ver q omitOpt skipCross j hi]
          simp [witnessU_ne_V m q j, witnessW_ne_V m q j j]
        · refine Finset.sum_eq_zero fun w _ => ?_
          rw [hrsnd, rateOf_witXi_eq m hm ver q omitOpt skipCross i hi]
          have hne : witnessW m q j ≠ witnessW m q i := fun heq => hji (witnessW_inj m q heq)
          simp [hne, witnessW_ne_V m q j i]
      rw [h0, map_zero]
    have hsumN : ∑ w ∈ Finset.univ.erase (witnessW m q j),
        polySnd (Polynomial.C (rateOf M r (witnessW m q j) w) * numPoly M r w) =
        Polynomial.C (rateOf M (witXi m hm ver q omitOpt skipCross i) (witnessW m q j) (witnessU m q)) *
          witQ0 m q +
        Polynomial.C ((2 * j.1 + 2 : ℕ) : ℚ) * polySnd (numPoly M r (witnessV m q j)) +
        Polynomial.C (rateOf M (witXi m hm ver q omitOpt skipCross i) (witnessW m q j) (witnessV m q j)) *
          numPoly M (witBase m hm ver q omitOpt skipCross h) (witnessV m q j) := by
      rw [← Finset.add_sum_erase _ _ hU, ← Finset.add_sum_erase _ _ hV]
      have hrest : ∑ w ∈ ((Finset.univ.erase (witnessW m q j)).erase (witnessU m q)).erase
          (witnessV m q j),
          polySnd (Polynomial.C (rateOf M r (witnessW m q j) w) * numPoly M r w) = 0 :=
        Finset.sum_eq_zero fun w hw => by
          rw [polySnd_mul, polyFst_C, polySnd_C, hrfst, hrsnd,
            rateOf_witBase_W_other m hm ver q omitOpt skipCross h j w
              (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw)) (Finset.ne_of_mem_erase hw),
            rateOf_witXi_eq m hm ver q omitOpt skipCross i hi]
          by_cases hji : j = i
          · subst hji
            simp [Finset.ne_of_mem_erase hw,
              Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw), witnessW_ne_V m q j j]
          · have hne : witnessW m q j ≠ witnessW m q i := fun heq => hji (witnessW_inj m q heq)
            simp [hne, witnessW_ne_V m q j i]
      rw [hrest, add_zero, polySnd_mul, polySnd_mul, hNU, mul_zero, zero_add,
        polyFst_C, polySnd_C, polySnd_C, hrfst, hrsnd, hrsnd, rateOf_witBase_W_Vi,
        polyFst_numPoly, polyFst_numPoly, numPoly_witBase_U]
      ring
    rw [hfstB, hsndB, zero_mul, add_zero, hsumN] at hcol
    have hfac : Polynomial.X + Polynomial.C ((2 * j.1 + 3 : ℕ) : ℚ) ≠ 0 :=
      (Polynomial.monic_X_add_C _).ne_zero
    apply mul_left_cancel₀ hfac
    rw [sub_eq_zero.1 hcol, hNV j, numPoly_witBase_V, rateOf_witXi_eq m hm ver q omitOpt skipCross i hi,
      rateOf_witXi_eq m hm ver q omitOpt skipCross i hi, witQ0_eq_mul_exC m q j,
      witQ0ExC_eq_mul_exBC m q j]
    by_cases hji : j = i
    · subst hji
      rw [witQ0ExC_eq_mul_exBC m q j]
      simp only [hi, eq_self, ↓reduceIte, witnessU_ne_V m q j, witnessW_ne_V m q j j,
        false_and, and_false, true_and]
      have hc1 : -((2 * j.1 + 2 : ℕ) : ℚ) + ((2 * j.1 + 2 : ℕ) : ℚ) * (1 / 2 : ℚ) +
          ((2 * j.1 + 2 : ℕ) : ℚ) * (1 / 2 : ℚ) = 0 := by ring
      have hc0 : -((2 * j.1 + 2 : ℕ) : ℚ) * ((2 * j.1 + 4 : ℕ) : ℚ) +
          ((2 * j.1 + 2 : ℕ) : ℚ) * ((1 / 2 : ℚ) * h) +
          ((2 * j.1 + 2 : ℕ) : ℚ) * ((1 / 2 : ℚ) * h + ((2 * j.1 + 4 : ℕ) : ℚ)) =
          h * ((2 * j.1 + 2 : ℕ) : ℚ) := by ring
      have hlin : Polynomial.C (-((2 * j.1 + 2 : ℕ) : ℚ)) *
            (Polynomial.X + Polynomial.C ((2 * j.1 + 4 : ℕ) : ℚ)) +
          Polynomial.C ((2 * j.1 + 2 : ℕ) : ℚ) *
            (Polynomial.C (1 / 2 : ℚ) * (Polynomial.X + Polynomial.C h)) +
          Polynomial.C ((2 * j.1 + 2 : ℕ) : ℚ) *
            (Polynomial.C (1 / 2 : ℚ) * (Polynomial.X + Polynomial.C h) +
              Polynomial.C ((2 * j.1 + 4 : ℕ) : ℚ)) =
          Polynomial.C (h * ((2 * j.1 + 2 : ℕ) : ℚ)) := by
        calc _ = Polynomial.C (-((2 * j.1 + 2 : ℕ) : ℚ) +
              ((2 * j.1 + 2 : ℕ) : ℚ) * (1 / 2 : ℚ) +
              ((2 * j.1 + 2 : ℕ) : ℚ) * (1 / 2 : ℚ)) * Polynomial.X +
            Polynomial.C (-((2 * j.1 + 2 : ℕ) : ℚ) * ((2 * j.1 + 4 : ℕ) : ℚ) +
              ((2 * j.1 + 2 : ℕ) : ℚ) * ((1 / 2 : ℚ) * h) +
              ((2 * j.1 + 2 : ℕ) : ℚ) * ((1 / 2 : ℚ) * h + ((2 * j.1 + 4 : ℕ) : ℚ))) := by
              simp only [map_add, map_mul, map_neg]; ring
          _ = _ := by rw [hc1, hc0, map_zero, zero_mul, zero_add]
      calc _ = (Polynomial.X + Polynomial.C ((2 * j.1 + 3 : ℕ) : ℚ)) *
            (Polynomial.C (-((2 * j.1 + 2 : ℕ) : ℚ)) *
              (Polynomial.X + Polynomial.C ((2 * j.1 + 4 : ℕ) : ℚ)) +
            Polynomial.C ((2 * j.1 + 2 : ℕ) : ℚ) *
              (Polynomial.C (1 / 2 : ℚ) * (Polynomial.X + Polynomial.C h)) +
            Polynomial.C ((2 * j.1 + 2 : ℕ) : ℚ) *
              (Polynomial.C (1 / 2 : ℚ) * (Polynomial.X + Polynomial.C h) +
                Polynomial.C ((2 * j.1 + 4 : ℕ) : ℚ))) * witQ0ExBC m q j := by ring
        _ = _ := by rw [hlin]; ring
    · have hne : witnessW m q j ≠ witnessW m q i := fun heq => hji (witnessW_inj m q heq)
      simp [hji, hne, witnessW_ne_V m q j i]
  -- 5. `polySnd (denomPoly M r)`
  have hD : polySnd (denomPoly M r) =
      if i.1 = 0 then
        -Polynomial.C (2 * (witP0 m q).eval 0 * h * ((2 * i.1 + 2 : ℕ) : ℚ)) *
          (witQBEx m ⟨0, hm⟩ * witQCEx m ⟨0, hm⟩)
      else
        -Polynomial.C (2 * h * ((2 * i.1 + 2 : ℕ) : ℚ)) * witQ0ExBC m q i := by
    have hcol := congrArg polySnd (col_eq_adjugate M hloop r (witnessO m q))
    rw [show M.output = witnessO m q from rfl, ite_eq_left rfl,
      map_sub, polySnd_mul, polySnd_finset_sum] at hcol
    have hO_snd : ∀ w, TrivSqZeroExt.snd (rateOf M r (witnessO m q) w) = 0 := fun w => by
      rw [hrsnd, rateOf_witXi_eq m hm ver q omitOpt skipCross i hi]
      simp [witnessO_ne_W m q i, witnessO_ne_V m q i]
    have hleak : (if witnessO m q = M.leak then r none else 0) = 0 :=
      if_neg (witnessU_ne_O m q).symm
    have hsndR : polySnd (Polynomial.X + Polynomial.C
        ((∑ w ∈ Finset.univ.erase (witnessO m q), rateOf M r (witnessO m q) w) +
          if witnessO m q = M.leak then r none else 0)) = 0 := by
      rw [hleak, add_zero, map_add, polySnd_X, zero_add, polySnd_C, TrivSqZeroExt.snd_sum]
      simp [hO_snd]
    rw [hNO, hsndR, mul_zero, zero_mul, add_zero, zero_sub] at hcol
    -- Compute `polySnd (numPoly M r (branchStart m hm q))`
    have hNstart : polySnd (numPoly M r (branchStart m hm q)) =
        if i.1 = 0 then
          Polynomial.C ((witP0 m q).eval 0 * h * ((2 * i.1 + 2 : ℕ) : ℚ)) *
            (witQBEx m ⟨0, hm⟩ * witQCEx m ⟨0, hm⟩)
        else 0 := by
      have hcp := congrArg polySnd (chain_prop_any m hm ver q omitOpt skipCross r)
      rw [polySnd_mul, polySnd_mul] at hcp
      have hP_fst : polyFst (∏ ℓ : Fin q, (Polynomial.X +
          Polynomial.C (rateOf M r (witnessP m q ℓ) (chainNext m hm q ℓ)))) = witP0 m q := by
        rw [map_prod]; unfold witP0
        exact Finset.prod_congr rfl fun ℓ _ => by
          rw [map_add, polyFst_X, polyFst_C, hrfst, rateOf_witBase_P]
      have hP_snd : polySnd (∏ ℓ : Fin q, (Polynomial.X +
          Polynomial.C (rateOf M r (witnessP m q ℓ) (chainNext m hm q ℓ)))) = 0 := by
        rw [polySnd_prod]
        refine Finset.sum_eq_zero fun ℓ _ => ?_
        rw [map_add, polySnd_X, zero_add, polySnd_C, hrsnd,
          rateOf_witXi_eq m hm ver q omitOpt skipCross i hi]
        simp [(witnessW_ne_P m q i ℓ).symm, (witnessV_ne_P m q i ℓ).symm]
      have hP0_fst : polyFst (Polynomial.C (∏ ℓ : Fin q,
          rateOf M r (witnessP m q ℓ) (chainNext m hm q ℓ))) = Polynomial.C ((witP0 m q).eval 0) := by
        rw [polyFst_C]
        change Polynomial.C ((TrivSqZeroExt.fstHom ℚ ℚ ℚ) (∏ ℓ : Fin q,
          rateOf M r (witnessP m q ℓ) (chainNext m hm q ℓ))) = _
        rw [map_prod]; congr 1; unfold witP0; rw [Polynomial.eval_prod]
        exact Finset.prod_congr rfl fun ℓ _ => by
          change TrivSqZeroExt.fst (rateOf M r (witnessP m q ℓ) (chainNext m hm q ℓ)) = _
          rw [hrfst, rateOf_witBase_P]; simp
      have hP0_snd : polySnd (Polynomial.C (∏ ℓ : Fin q,
          rateOf M r (witnessP m q ℓ) (chainNext m hm q ℓ))) = 0 := by
        rw [polySnd_C]
        have h0 : TrivSqZeroExt.snd (∏ ℓ : Fin q,
            rateOf M r (witnessP m q ℓ) (chainNext m hm q ℓ)) = 0 := by
          have : ∀ ℓ : Fin q, TrivSqZeroExt.snd (rateOf M r (witnessP m q ℓ)
              (chainNext m hm q ℓ)) = 0 := fun ℓ => by
            rw [hrsnd, rateOf_witXi_eq m hm ver q omitOpt skipCross i hi]
            simp [(witnessW_ne_P m q i ℓ).symm, (witnessV_ne_P m q i ℓ).symm]
          clear hcp hP_fst hP_snd hP0_fst
          induction (Finset.univ : Finset (Fin q)) using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.prod_insert ha, DualNumber.snd_mul, ih, this a, mul_zero, zero_mul, add_zero]
        rw [h0, map_zero]
      rw [hP_fst, hP_snd, hP0_fst, hP0_snd, zero_mul, add_zero, zero_mul, add_zero,
        hNW ⟨0, hm⟩] at hcp
      have hP_ne : witP0 m q ≠ 0 := fun h0 => witP0_eval_zero_ne_zero m q (by rw [h0, Polynomial.eval_zero])
      apply mul_left_cancel₀ hP_ne
      rw [hcp]
      by_cases hi0 : i.1 = 0
      · have hi' : (⟨0, hm⟩ : Fin m) = i := Fin.ext hi0.symm
        rw [if_pos hi', if_pos hi0, ← hi']
        unfold witQ0ExBC
        simp only [map_mul]; ring
      · have hi' : (⟨0, hm⟩ : Fin m) ≠ i := fun h => hi0 (congrArg Fin.val h).symm
        rw [if_neg hi', if_neg hi0, mul_zero, mul_zero]
    -- Now evaluate the sum over outgoing edges from `O`
    have hsumO : ∑ w ∈ Finset.univ.erase (witnessO m q),
        polySnd (Polynomial.C (rateOf M r (witnessO m q) w) * numPoly M r w) =
        Polynomial.C 2 * polySnd (numPoly M r (branchStart m hm q)) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin m => 0 < j.1),
            Polynomial.C 2 * polySnd (numPoly M r (witnessW m q j)) := by
      have hterm : ∀ w ∈ Finset.univ.erase (witnessO m q),
          polySnd (Polynomial.C (rateOf M r (witnessO m q) w) * numPoly M r w) =
          Polynomial.C (rateOf M (witBase m hm ver q omitOpt skipCross h) (witnessO m q) w) *
            polySnd (numPoly M r w) := fun w _ => by
        rw [polySnd_mul, polyFst_C, polySnd_C, hrfst, hO_snd w, map_zero, zero_mul, add_zero]
      rw [Finset.sum_congr rfl hterm]
      let sWpos : Finset (Fin (2 * m + 2 + q)) :=
        (Finset.univ.filter fun j : Fin m => 0 < j.1).image (witnessW m q)
      have hbs_ne_O : branchStart m hm q ≠ witnessO m q := by
        cases q with
        | zero => exact (witnessO_ne_W m 0 _).symm
        | succ q' => exact (witnessO_ne_P m _ _).symm
      have hbs_not_Wpos : branchStart m hm q ∉ sWpos := by
        simp only [sWpos, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        rintro ⟨j, hj, hEq⟩
        cases q with
        | zero =>
          have := congrArg Fin.val (witnessW_inj m 0 hEq); dsimp at this; omega
        | succ q' => exact witnessW_ne_P m (q' + 1) j ⟨0, Nat.zero_lt_succ q'⟩ hEq
      have hsub : insert (branchStart m hm q) sWpos ⊆ Finset.univ.erase (witnessO m q) := by
        intro w hw
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ _⟩
        rw [Finset.mem_insert] at hw
        rcases hw with rfl | hw
        · exact hbs_ne_O
        · simp only [sWpos, Finset.mem_image] at hw
          rcases hw with ⟨j, -, rfl⟩
          exact (witnessO_ne_W m q j).symm
      rw [← Finset.sum_subset hsub (fun w _ hwnot => by
        by_cases hwU : w = witnessU m q
        · rw [hwU, hNU, mul_zero]
        · have hnot : (witnessO m q, w) ∉ M.edges := by
            rw [witness_mem_edges_O]
            rintro (rfl | ⟨-, rfl⟩ | ⟨j, hj, rfl⟩)
            · exact hwnot (Finset.mem_insert_self _ _)
            · exact hwU rfl
            · exact hwnot (Finset.mem_insert_of_mem (Finset.mem_image.2
                ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩, rfl⟩))
          simp [rateOf, hnot])]
      rw [Finset.sum_insert hbs_not_Wpos, rateOf_witBase_O_branchStart]
      congr 1
      rw [Finset.sum_image (fun a _ b _ h => witnessW_inj m q h)]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [rateOf_witBase_O_Wi m hm ver q omitOpt skipCross h j (Finset.mem_filter.1 hj).2]
    rw [← hcol, hsumO, hNstart]
    by_cases hi0 : i.1 = 0
    · simp only [hi0, ↓reduceIte]
      have hsum0 : ∑ j ∈ Finset.univ.filter (fun j : Fin m => 0 < j.1),
          Polynomial.C (2 : ℚ) * polySnd (numPoly M r (witnessW m q j)) = 0 :=
        Finset.sum_eq_zero fun j hj => by
          have hji : j ≠ i := fun h => by
            have := (Finset.mem_filter.1 hj).2; rw [h] at this; omega
          rw [hNW j, ite_eq_right hji, mul_zero]
      rw [hsum0, add_zero]
      simp only [map_mul, map_ofNat]
      ring
    · simp only [hi0, ↓reduceIte, mul_zero, zero_add]
      have himem : i ∈ Finset.univ.filter (fun j : Fin m => 0 < j.1) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩
      rw [Finset.sum_eq_single i]
      · rw [hNW i, ite_eq_left rfl]
        simp only [map_mul, map_ofNat]
        ring
      · intro j _ hji
        rw [hNW j, ite_eq_right hji, mul_zero]
      · intro hnot; exact absurd himem hnot
  exact ⟨hNU, hNW, hD⟩

/-! ### The constant matrix `K₀` and its kernel triviality -/

/-- The `r_i` edge `(W_i, V_i)` viewed in `Option M.edges`. -/
noncomputable def witREdge (i : Fin m) :
    Option (witnessModel m hm ver q omitOpt skipCross).edges :=
  some ⟨(witnessW m q i, witnessV m q i), by
    by_cases hi : 0 < i.1
    · exact (witness_mem_edges_Wi m hm ver q omitOpt skipCross i hi _).2 (Or.inr (Or.inl rfl))
    · have hi0 : i = ⟨0, hm⟩ := Fin.ext (by show i.1 = 0; omega)
      rw [hi0]; exact (witness_mem_edges_W0 m hm ver q omitOpt skipCross _).2 (Or.inr ⟨_, rfl⟩)⟩

theorem witREdge_inj : Function.Injective (witREdge m hm ver q omitOpt skipCross) := by
  intro i j h
  have h1 := congrArg (fun x => x.map Subtype.val) h
  simp only [witREdge, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
  exact witnessW_inj m q h1.1

/-- Set of `r_i` columns corresponding to present optional `V_i → O` edges. -/
noncomputable def witOptCols :
    Finset (Option (witnessModel m hm ver q omitOpt skipCross).edges) :=
  (witOptSet m hm ver q omitOpt skipCross).image (witREdge m hm ver q omitOpt skipCross)

theorem witOptCols_card :
    (witOptCols m hm ver q omitOpt skipCross).card = (witnessOptEdges m ver q \ omitOpt).card := by
  rw [witOptCols, Finset.card_image_of_injective _ (witREdge_inj m hm ver q omitOpt skipCross),
    witOptSet_card]

/-- `J₀`: parent Jacobian evaluated at `(k₀, 0)`. -/
noncomputable def witJ0 :
    Matrix (parentSlots (witnessModel m hm ver q omitOpt skipCross))
      (Option (witnessModel m hm ver q omitOpt skipCross).edges) ℚ :=
  (parentJacobian (witnessModel m hm ver q omitOpt skipCross)).map
    (MvPolynomial.eval (witBase m hm ver q omitOpt skipCross 0))

/-- `J₁`: `h`-slope of the parent Jacobian at `k₀` (`J(k₀, 1) - J(k₀, 0)`). -/
noncomputable def witJ1 :
    Matrix (parentSlots (witnessModel m hm ver q omitOpt skipCross))
      (Option (witnessModel m hm ver q omitOpt skipCross).edges) ℚ :=
  (parentJacobian (witnessModel m hm ver q omitOpt skipCross)).map
    (MvPolynomial.eval (witBase m hm ver q omitOpt skipCross 1)) -
    witJ0 m hm ver q omitOpt skipCross

theorem witJ0_mulVec_witXi (i : Fin m) (hi : i ∈ witOptSet m hm ver q omitOpt skipCross) :
    (witJ0 m hm ver q omitOpt skipCross).mulVec (witXi m hm ver q omitOpt skipCross i) = 0 := by
  let M := witnessModel m hm ver q omitOpt skipCross
  obtain ⟨hNU, hNW, hD⟩ := polySnd_witXi m hm ver q omitOpt skipCross i hi 0
  funext ⟨α, hα⟩
  change ∑ x : Option M.edges, MvPolynomial.eval (witBase m hm ver q omitOpt skipCross 0)
    (MvPolynomial.pderiv x (slotPoly M α)) * witXi m hm ver q omitOpt skipCross i x = 0
  rcases α with ⟨o, k⟩
  cases o with
  | none =>
    rw [← polySnd_denomPoly_coeff M (witBase m hm ver q omitOpt skipCross 0)
      (witXi m hm ver q omitOpt skipCross i) k, hD]
    split_ifs <;> simp
  | some inp =>
    rw [← polySnd_numPoly_coeff M (witBase m hm ver q omitOpt skipCross 0)
      (witXi m hm ver q omitOpt skipCross i) inp k]
    have hinp : inp.1 ∈ M.inputs := inp.2
    simp only [M, witnessModel, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and] at hinp
    rcases hinp with hU | ⟨j, -, hW⟩
    · rw [hU, hNU]; simp
    · rw [← hW, hNW j]; split_ifs <;> simp

/-- Column-operation matrix `C`: identity except column `r_i` (`i ∈ optSet`) is `ξ_i`. -/
noncomputable def witCMat :
    Matrix (Option (witnessModel m hm ver q omitOpt skipCross).edges)
      (Option (witnessModel m hm ver q omitOpt skipCross).edges) ℚ :=
  fun u v =>
    if h : ∃ i ∈ witOptSet m hm ver q omitOpt skipCross, v = witREdge m hm ver q omitOpt skipCross i
    then witXi m hm ver q omitOpt skipCross (Classical.choose h) u
    else if u = v then 1 else 0

theorem witCMat_det_ne_zero : (witCMat m hm ver q omitOpt skipCross).det ≠ 0 := by
  intro hdet
  obtain ⟨w, hwne, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  -- First `w (witREdge i) = 0` for all `i ∈ optSet`
  have hw_opt : ∀ i ∈ witOptSet m hm ver q omitOpt skipCross,
      w (witREdge m hm ver q omitOpt skipCross i) = 0 := by
    intro i hi
    have hrow := congrFun hw0 (witREdge m hm ver q omitOpt skipCross i)
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
    rw [Finset.sum_eq_single (witREdge m hm ver q omitOpt skipCross i)] at hrow
    · have hex : ∃ j ∈ witOptSet m hm ver q omitOpt skipCross,
          witREdge m hm ver q omitOpt skipCross i = witREdge m hm ver q omitOpt skipCross j :=
        ⟨i, hi, rfl⟩
      have hch : Classical.choose hex = i :=
        (witREdge_inj m hm ver q omitOpt skipCross (Classical.choose_spec hex).2).symm
      rw [witCMat, dif_pos hex, hch] at hrow
      have hxi : witXi m hm ver q omitOpt skipCross i (witREdge m hm ver q omitOpt skipCross i) =
          ((2 * i.1 + 2 : ℕ) : ℚ) := by simp [witXi, witREdge]
      rw [hxi] at hrow
      have hpos : ((2 * i.1 + 2 : ℕ) : ℚ) ≠ 0 := by positivity
      exact (mul_eq_zero.1 hrow).resolve_left hpos
    · intro v _ hvne
      by_cases hex : ∃ j ∈ witOptSet m hm ver q omitOpt skipCross,
          v = witREdge m hm ver q omitOpt skipCross j
      · have hne : Classical.choose hex ≠ i := fun heq =>
          hvne ((Classical.choose_spec hex).2.trans (by rw [heq]))
        have hxi0 : witXi m hm ver q omitOpt skipCross (Classical.choose hex)
            (witREdge m hm ver q omitOpt skipCross i) = 0 := by
          generalize Classical.choose hex = c at hne ⊢
          have hWne : witnessW m q i ≠ witnessW m q c :=
            fun h => hne (witnessW_inj m q h).symm
          have hWV : witnessW m q i ≠ witnessV m q c :=
            witnessW_ne_V m q i c
          simp [witXi, witREdge, hWne, hWV]
        rw [witCMat, dite_eq_left hex, hxi0, zero_mul]
      · rw [witCMat, dite_eq_right hex, ite_eq_right (Ne.symm hvne), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Then `w v = 0` for all remaining `v`
  apply hwne
  funext u
  by_cases hu : ∃ i ∈ witOptSet m hm ver q omitOpt skipCross,
      u = witREdge m hm ver q omitOpt skipCross i
  · rcases hu with ⟨i, hi, rfl⟩; exact hw_opt i hi
  · have hrow := congrFun hw0 u
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
    rw [Finset.sum_eq_single u] at hrow
    · rw [witCMat, dif_neg hu, if_pos rfl, one_mul] at hrow; exact hrow
    · intro v _ hvne
      by_cases hv : ∃ i ∈ witOptSet m hm ver q omitOpt skipCross,
          v = witREdge m hm ver q omitOpt skipCross i
      · rcases hv with ⟨i, hi, rfl⟩; rw [hw_opt i hi, mul_zero]
      · rw [witCMat, dif_neg hv, if_neg (Ne.symm hvne), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Constant rational matrix `K₀`: column `v` is `J₁ *ᵥ ξ_i` for `v = r_i` (`i ∈ optSet`),
else `J₀ (·, v)`. -/
noncomputable def witK0 :
    Matrix (parentSlots (witnessModel m hm ver q omitOpt skipCross))
      (Option (witnessModel m hm ver q omitOpt skipCross).edges) ℚ :=
  fun α v =>
    if h : ∃ i ∈ witOptSet m hm ver q omitOpt skipCross, v = witREdge m hm ver q omitOpt skipCross i
    then (witJ1 m hm ver q omitOpt skipCross).mulVec
      (witXi m hm ver q omitOpt skipCross (Classical.choose h)) α
    else witJ0 m hm ver q omitOpt skipCross α v

/-- Step 0 of kernel triviality: translate `K₀ *ᵥ w = 0` into the three whole-polynomial
`polySnd` identities for `N_U`, `N_{W_i}` (`i > 0`), and `D`. -/
theorem witK0_polySnd_eqs (w : Option (witnessModel m hm ver q omitOpt skipCross).edges → ℚ)
    (hw : (witK0 m hm ver q omitOpt skipCross).mulVec w = 0) :
    let M := witnessModel m hm ver q omitOpt skipCross
    let wOrd : Option M.edges → ℚ := fun v =>
      if v ∈ witOptCols m hm ver q omitOpt skipCross then 0 else w v
    let lam : Fin m → ℚ := fun i =>
      if i ∈ witOptSet m hm ver q omitOpt skipCross then
        w (witREdge m hm ver q omitOpt skipCross i)
      else 0
    let r := dualVec (witBase m hm ver q omitOpt skipCross 0) wOrd
    polySnd (numPoly M r (witnessU m q)) = 0 ∧
    (∀ i : Fin m, 0 < i.1 →
      polySnd (numPoly M r (witnessW m q i)) =
        -Polynomial.C (lam i * ((2 * i.1 + 2 : ℕ) : ℚ)) * witQ0ExBC m q i) ∧
    polySnd (denomPoly M r) =
      Polynomial.C (lam ⟨0, hm⟩ * (2 * (witP0 m q).eval 0 * 2)) *
        (witQBEx m ⟨0, hm⟩ * witQCEx m ⟨0, hm⟩) +
      ∑ i ∈ Finset.univ.filter (fun i : Fin m => 0 < i.1),
        Polynomial.C (lam i * (2 * ((2 * i.1 + 2 : ℕ) : ℚ))) * witQ0ExBC m q i := by
  intro M wOrd lam r
  have hK_slot : ∀ α : Option M.inputs × Fin (2 * m + 2 + q),
      (∑ v : Option M.edges, MvPolynomial.eval (witBase m hm ver q omitOpt skipCross 0)
          (MvPolynomial.pderiv v (slotPoly M α)) * wOrd v) +
        ∑ i ∈ witOptSet m hm ver q omitOpt skipCross,
          lam i * (∑ v : Option M.edges, MvPolynomial.eval (witBase m hm ver q omitOpt skipCross 1)
            (MvPolynomial.pderiv v (slotPoly M α)) * witXi m hm ver q omitOpt skipCross i v) = 0 := by
    intro α
    by_cases hα : α ∈ parentSlots M
    · have hrow := congrFun hw ⟨α, hα⟩
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
      have hleft : ∑ v ∈ Finset.univ.filter (fun v => v ∈ witOptCols m hm ver q omitOpt skipCross),
          witK0 m hm ver q omitOpt skipCross ⟨α, hα⟩ v * w v =
          ∑ i ∈ witOptSet m hm ver q omitOpt skipCross,
            lam i * (∑ v : Option M.edges,
              MvPolynomial.eval (witBase m hm ver q omitOpt skipCross 1)
                (MvPolynomial.pderiv v (slotPoly M α)) *
                witXi m hm ver q omitOpt skipCross i v) := by
        have hflt : Finset.univ.filter (fun v => v ∈ witOptCols m hm ver q omitOpt skipCross) =
            witOptCols m hm ver q omitOpt skipCross := by ext v; simp
        rw [hflt, witOptCols, Finset.sum_image
          (fun a _ b _ h => witREdge_inj m hm ver q omitOpt skipCross h)]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hex : ∃ j ∈ witOptSet m hm ver q omitOpt skipCross,
            witREdge m hm ver q omitOpt skipCross i = witREdge m hm ver q omitOpt skipCross j :=
          ⟨i, hi, rfl⟩
        have hch : Classical.choose hex = i :=
          (witREdge_inj m hm ver q omitOpt skipCross (Classical.choose_spec hex).2).symm
        rw [witK0, dif_pos hex, hch]
        have hj0 := congrFun (witJ0_mulVec_witXi m hm ver q omitOpt skipCross i hi) ⟨α, hα⟩
        have hj1 : (witJ1 m hm ver q omitOpt skipCross).mulVec
            (witXi m hm ver q omitOpt skipCross i) ⟨α, hα⟩ =
            ∑ v : Option M.edges, MvPolynomial.eval (witBase m hm ver q omitOpt skipCross 1)
              (MvPolynomial.pderiv v (slotPoly M α)) *
              witXi m hm ver q omitOpt skipCross i v := by
          have hsub : (witJ1 m hm ver q omitOpt skipCross).mulVec
              (witXi m hm ver q omitOpt skipCross i) ⟨α, hα⟩ =
              ((parentJacobian M).map (MvPolynomial.eval (witBase m hm ver q omitOpt skipCross 1))).mulVec
                (witXi m hm ver q omitOpt skipCross i) ⟨α, hα⟩ -
              (witJ0 m hm ver q omitOpt skipCross).mulVec
                (witXi m hm ver q omitOpt skipCross i) ⟨α, hα⟩ := by
            simp only [witJ1, Matrix.sub_mulVec, Pi.sub_apply]; rfl
          rw [hsub, hj0, Pi.zero_apply, sub_zero]
          rfl
        rw [hj1, show lam i = w (witREdge m hm ver q omitOpt skipCross i) from ite_eq_left hi,
          mul_comm]
      have hright : ∑ v ∈ Finset.univ.filter (fun v => ¬ v ∈ witOptCols m hm ver q omitOpt skipCross),
          witK0 m hm ver q omitOpt skipCross ⟨α, hα⟩ v * w v =
          ∑ v : Option M.edges, MvPolynomial.eval (witBase m hm ver q omitOpt skipCross 0)
            (MvPolynomial.pderiv v (slotPoly M α)) * wOrd v := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun v => ¬ v ∈ witOptCols m hm ver q omitOpt skipCross)]
        have hzero : ∑ v ∈ Finset.univ.filter (fun v => ¬ ¬ v ∈ witOptCols m hm ver q omitOpt skipCross),
            MvPolynomial.eval (witBase m hm ver q omitOpt skipCross 0)
              (MvPolynomial.pderiv v (slotPoly M α)) * wOrd v = 0 :=
          Finset.sum_eq_zero fun v hv => by
            have hmem : v ∈ witOptCols m hm ver q omitOpt skipCross := by
              have := (Finset.mem_filter.1 hv).2; push Not at this; exact this
            simp [wOrd, hmem]
        rw [hzero, add_zero]
        refine Finset.sum_congr rfl fun v hv => ?_
        have hnot : v ∉ witOptCols m hm ver q omitOpt skipCross := (Finset.mem_filter.1 hv).2
        have hnot_ex : ¬ ∃ i ∈ witOptSet m hm ver q omitOpt skipCross,
            v = witREdge m hm ver q omitOpt skipCross i := by
          rintro ⟨i, hi, rfl⟩
          exact hnot (Finset.mem_image.2 ⟨i, hi, rfl⟩)
        rw [witK0, dite_eq_right hnot_ex]
        dsimp only [wOrd]
        rw [ite_eq_right hnot]
        rfl
      have hsplit : ∑ v : Option M.edges, witK0 m hm ver q omitOpt skipCross ⟨α, hα⟩ v * w v =
          (∑ v ∈ Finset.univ.filter (fun v => v ∈ witOptCols m hm ver q omitOpt skipCross),
            witK0 m hm ver q omitOpt skipCross ⟨α, hα⟩ v * w v) +
          (∑ v ∈ Finset.univ.filter (fun v => ¬ v ∈ witOptCols m hm ver q omitOpt skipCross),
            witK0 m hm ver q omitOpt skipCross ⟨α, hα⟩ v * w v) :=
        (Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun v => v ∈ witOptCols m hm ver q omitOpt skipCross) _).symm
      calc (∑ v : Option M.edges, MvPolynomial.eval (witBase m hm ver q omitOpt skipCross 0)
              (MvPolynomial.pderiv v (slotPoly M α)) * wOrd v) +
            ∑ i ∈ witOptSet m hm ver q omitOpt skipCross,
              lam i * (∑ v : Option M.edges, MvPolynomial.eval (witBase m hm ver q omitOpt skipCross 1)
                (MvPolynomial.pderiv v (slotPoly M α)) * witXi m hm ver q omitOpt skipCross i v)
          = (∑ v ∈ Finset.univ.filter (fun v => v ∈ witOptCols m hm ver q omitOpt skipCross),
              witK0 m hm ver q omitOpt skipCross ⟨α, hα⟩ v * w v) +
            (∑ v ∈ Finset.univ.filter (fun v => ¬ v ∈ witOptCols m hm ver q omitOpt skipCross),
              witK0 m hm ver q omitOpt skipCross ⟨α, hα⟩ v * w v) := by
              rw [hleft, hright, add_comm]
        _ = 0 := by rw [← hsplit, hrow]
    · have hp0 : ∀ v, MvPolynomial.pderiv v (slotPoly M α) = 0 :=
        pderiv_eq_zero_of_not_mem_parentSlots M hα
      simp [hp0]
  -- Assemble whole-polynomial equations for `N_U`, `N_{W_i}` (`i > 0`), and `D`
  have hNU_eq : polySnd (numPoly M r (witnessU m q)) = 0 := by
    ext k
    by_cases hk : k < 2 * m + 2 + q
    · have hU_inp : witnessU m q ∈ M.inputs := Finset.mem_insert_self _ _
      have hs := hK_slot (some ⟨witnessU m q, hU_inp⟩, ⟨k, hk⟩)
      rw [← polySnd_numPoly_coeff M (witBase m hm ver q omitOpt skipCross 0) wOrd
        ⟨witnessU m q, hU_inp⟩ ⟨k, hk⟩] at hs
      have hxi0 : ∑ i ∈ witOptSet m hm ver q omitOpt skipCross,
          lam i * (∑ v : Option M.edges,
            MvPolynomial.eval (witBase m hm ver q omitOpt skipCross 1)
              (MvPolynomial.pderiv v (slotPoly M (some ⟨witnessU m q, hU_inp⟩, ⟨k, hk⟩))) *
              witXi m hm ver q omitOpt skipCross i v) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          rw [← polySnd_numPoly_coeff M (witBase m hm ver q omitOpt skipCross 1)
            (witXi m hm ver q omitOpt skipCross i) ⟨witnessU m q, hU_inp⟩ ⟨k, hk⟩,
            (polySnd_witXi m hm ver q omitOpt skipCross i hi 1).1]
          simp
      rw [hxi0, add_zero] at hs
      simpa using hs
    · rw [polySnd_coeff, numPoly_natDegree_lt M r _ (by omega), TrivSqZeroExt.snd_zero,
        Polynomial.coeff_zero]
  have hNW_eq : ∀ i : Fin m, 0 < i.1 →
      polySnd (numPoly M r (witnessW m q i)) =
        -Polynomial.C (lam i * ((2 * i.1 + 2 : ℕ) : ℚ)) * witQ0ExBC m q i := by
    intro i hi
    ext k
    by_cases hk : k < 2 * m + 2 + q
    · have hW_inp : witnessW m q i ∈ M.inputs :=
        Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, rfl⟩)
      have hs := hK_slot (some ⟨witnessW m q i, hW_inp⟩, ⟨k, hk⟩)
      rw [← polySnd_numPoly_coeff M (witBase m hm ver q omitOpt skipCross 0) wOrd
        ⟨witnessW m q i, hW_inp⟩ ⟨k, hk⟩] at hs
      have hxi : ∑ j ∈ witOptSet m hm ver q omitOpt skipCross,
          lam j * (∑ v : Option M.edges,
            MvPolynomial.eval (witBase m hm ver q omitOpt skipCross 1)
              (MvPolynomial.pderiv v (slotPoly M (some ⟨witnessW m q i, hW_inp⟩, ⟨k, hk⟩))) *
              witXi m hm ver q omitOpt skipCross j v) =
          (Polynomial.C (lam i * ((2 * i.1 + 2 : ℕ) : ℚ)) * witQ0ExBC m q i).coeff k := by
        have hterm : ∀ j ∈ witOptSet m hm ver q omitOpt skipCross,
            lam j * (∑ v : Option M.edges,
              MvPolynomial.eval (witBase m hm ver q omitOpt skipCross 1)
                (MvPolynomial.pderiv v (slotPoly M (some ⟨witnessW m q i, hW_inp⟩, ⟨k, hk⟩))) *
                witXi m hm ver q omitOpt skipCross j v) =
            if i = j then lam j * (((2 * j.1 + 2 : ℕ) : ℚ) * (witQ0ExBC m q j).coeff k)
            else 0 := fun j hj => by
          rw [← polySnd_numPoly_coeff M (witBase m hm ver q omitOpt skipCross 1)
            (witXi m hm ver q omitOpt skipCross j) ⟨witnessW m q i, hW_inp⟩ ⟨k, hk⟩,
            (polySnd_witXi m hm ver q omitOpt skipCross j hj 1).2.1 i]
          by_cases hij : i = j
          · rw [ite_eq_left hij, ite_eq_left hij, one_mul, Polynomial.coeff_C_mul]
          · rw [ite_eq_right hij, ite_eq_right hij, Polynomial.coeff_zero, mul_zero]
        rw [Finset.sum_congr rfl hterm]
        by_cases hopt : i ∈ witOptSet m hm ver q omitOpt skipCross
        · rw [Finset.sum_eq_single i]
          · rw [ite_eq_left rfl, Polynomial.coeff_C_mul]; ring
          · intro j _ hji; rw [ite_eq_right hji.symm]
          · intro hnot; exact absurd hopt hnot
        · rw [Finset.sum_eq_zero (fun j hj => ite_eq_right (fun heq => hopt (by rwa [heq])))]
          simp [lam, hopt]
      rw [hxi] at hs
      have := eq_neg_of_add_eq_zero_left hs
      simpa [neg_mul, Polynomial.coeff_neg] using this
    · rw [polySnd_coeff, numPoly_natDegree_lt M r _ (by omega), TrivSqZeroExt.snd_zero]
      have hdeg : (witQ0ExBC m q i).natDegree < 2 * m + 2 + q := by
        have h1 : witQ0 m q = (Polynomial.X + Polynomial.C ((2 * i.1 + 3 : ℕ) : ℚ)) *
            ((Polynomial.X + Polynomial.C ((2 * i.1 + 4 : ℕ) : ℚ)) * witQ0ExBC m q i) := by
          rw [witQ0_eq_mul_exC m q i, witQ0ExC_eq_mul_exBC m q i]; ring
        have h2 : (witQ0ExBC m q i).natDegree ≤ (witQ0 m q).natDegree := by
          have hm1 : ((Polynomial.X + Polynomial.C ((2 * i.1 + 3 : ℕ) : ℚ)) *
              (Polynomial.X + Polynomial.C ((2 * i.1 + 4 : ℕ) : ℚ))).Monic :=
            (Polynomial.monic_X_add_C _).mul (Polynomial.monic_X_add_C _)
          have hne : witQ0ExBC m q i ≠ 0 := fun h0 =>
            witQ0ExBC_eval_negB_ne_zero m q i (by rw [h0, Polynomial.eval_zero])
          rw [h1, ← mul_assoc, Polynomial.Monic.natDegree_mul' hm1 hne]
          omega
        rw [witQ0_natDegree] at h2
        omega
      rw [neg_mul, Polynomial.coeff_neg, Polynomial.coeff_C_mul,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, neg_zero]
  have hD_eq : polySnd (denomPoly M r) =
      Polynomial.C (lam ⟨0, hm⟩ * (2 * (witP0 m q).eval 0 * 2)) *
        (witQBEx m ⟨0, hm⟩ * witQCEx m ⟨0, hm⟩) +
      ∑ i ∈ Finset.univ.filter (fun i : Fin m => 0 < i.1),
        Polynomial.C (lam i * (2 * ((2 * i.1 + 2 : ℕ) : ℚ))) * witQ0ExBC m q i := by
    ext k
    by_cases hk : k < 2 * m + 2 + q
    · have hs := hK_slot (none, ⟨k, hk⟩)
      rw [← polySnd_denomPoly_coeff M (witBase m hm ver q omitOpt skipCross 0) wOrd ⟨k, hk⟩] at hs
      have hterm : ∀ j ∈ witOptSet m hm ver q omitOpt skipCross,
          lam j * (∑ v : Option M.edges,
            MvPolynomial.eval (witBase m hm ver q omitOpt skipCross 1)
              (MvPolynomial.pderiv v (slotPoly M (none, ⟨k, hk⟩))) *
              witXi m hm ver q omitOpt skipCross j v) =
          -(if j.1 = 0 then
              (Polynomial.C (lam j * (2 * (witP0 m q).eval 0 * 2)) *
                (witQBEx m ⟨0, hm⟩ * witQCEx m ⟨0, hm⟩)).coeff k
            else
              (Polynomial.C (lam j * (2 * ((2 * j.1 + 2 : ℕ) : ℚ))) *
                witQ0ExBC m q j).coeff k) := fun j hj => by
        rw [← polySnd_denomPoly_coeff M (witBase m hm ver q omitOpt skipCross 1)
          (witXi m hm ver q omitOpt skipCross j) ⟨k, hk⟩,
          (polySnd_witXi m hm ver q omitOpt skipCross j hj 1).2.2]
        by_cases hj0 : j.1 = 0
        · rw [ite_eq_left hj0, ite_eq_left hj0, hj0]
          simp only [neg_mul, Polynomial.coeff_neg, Polynomial.coeff_C_mul, Nat.mul_zero, zero_add,
            Nat.cast_ofNat, mul_one]; ring
        · rw [ite_eq_right hj0, ite_eq_right hj0]
          simp only [neg_mul, Polynomial.coeff_neg, Polynomial.coeff_C_mul, mul_one]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib] at hs
      have hsum_all : ∑ j ∈ witOptSet m hm ver q omitOpt skipCross,
          (if j.1 = 0 then
            (Polynomial.C (lam j * (2 * (witP0 m q).eval 0 * 2)) *
              (witQBEx m ⟨0, hm⟩ * witQCEx m ⟨0, hm⟩)).coeff k
          else
            (Polynomial.C (lam j * (2 * ((2 * j.1 + 2 : ℕ) : ℚ))) *
              witQ0ExBC m q j).coeff k) =
          (Polynomial.C (lam ⟨0, hm⟩ * (2 * (witP0 m q).eval 0 * 2)) *
            (witQBEx m ⟨0, hm⟩ * witQCEx m ⟨0, hm⟩)).coeff k +
          ∑ i ∈ Finset.univ.filter (fun i : Fin m => 0 < i.1),
            (Polynomial.C (lam i * (2 * ((2 * i.1 + 2 : ℕ) : ℚ))) *
              witQ0ExBC m q i).coeff k := by
        rw [Finset.sum_subset (Finset.subset_univ (witOptSet m hm ver q omitOpt skipCross))
          (fun j _ hjnot => by split_ifs <;> simp [lam, hjnot])]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, hm⟩ : Fin m))]
        have hflt : Finset.univ.erase (⟨0, hm⟩ : Fin m) =
            Finset.univ.filter (fun i : Fin m => 0 < i.1) := by
          ext i
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter,
            true_and, ne_eq, Fin.ext_iff]
          omega
        rw [hflt, ite_eq_left rfl]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjpos := (Finset.mem_filter.1 hj).2
        rw [ite_eq_right (by omega)]
      rw [hsum_all] at hs
      rw [Polynomial.coeff_add, Polynomial.finsetSum_coeff]
      linarith
    · rw [polySnd_coeff, denomPoly_coeff_of_ge M r (by omega)]
      have hlhs0 : TrivSqZeroExt.snd (if k = 2 * m + 2 + q then (1 : DualNumber ℚ) else 0) = 0 := by
        split_ifs <;> simp
      rw [hlhs0]
      have hdeg1 : (witQBEx m ⟨0, hm⟩ * witQCEx m ⟨0, hm⟩).natDegree < 2 * m + 2 + q := by
        have hne1 : witQBEx m ⟨0, hm⟩ ≠ 0 :=
          (Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_add_C _).ne_zero
        have hne2 : witQCEx m ⟨0, hm⟩ ≠ 0 :=
          (Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_add_C _).ne_zero
        have hm1 : (witQBEx m ⟨0, hm⟩).Monic :=
          Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_add_C _
        have hd1 : (witQBEx m ⟨0, hm⟩).natDegree = m - 1 := by
          unfold witQBEx
          rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_add_C _]
          simp only [Polynomial.natDegree_X_add_C, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, mul_one]
        have hd2 : (witQCEx m ⟨0, hm⟩).natDegree = m - 1 := by
          unfold witQCEx
          rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_add_C _]
          simp only [Polynomial.natDegree_X_add_C, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, mul_one]
        rw [Polynomial.Monic.natDegree_mul' hm1 hne2, hd1, hd2]
        omega
      have hdeg2 : ∀ i : Fin m, (witQ0ExBC m q i).natDegree < 2 * m + 2 + q := fun i => by
        have h1 : witQ0 m q = (Polynomial.X + Polynomial.C ((2 * i.1 + 3 : ℕ) : ℚ)) *
            ((Polynomial.X + Polynomial.C ((2 * i.1 + 4 : ℕ) : ℚ)) * witQ0ExBC m q i) := by
          rw [witQ0_eq_mul_exC m q i, witQ0ExC_eq_mul_exBC m q i]; ring
        have h2 : (witQ0ExBC m q i).natDegree ≤ (witQ0 m q).natDegree := by
          have hm1 : ((Polynomial.X + Polynomial.C ((2 * i.1 + 3 : ℕ) : ℚ)) *
              (Polynomial.X + Polynomial.C ((2 * i.1 + 4 : ℕ) : ℚ))).Monic :=
            (Polynomial.monic_X_add_C _).mul (Polynomial.monic_X_add_C _)
          have hne : witQ0ExBC m q i ≠ 0 := fun h0 =>
            witQ0ExBC_eval_negB_ne_zero m q i (by rw [h0, Polynomial.eval_zero])
          rw [h1, ← mul_assoc, Polynomial.Monic.natDegree_mul' hm1 hne]
          omega
        rw [witQ0_natDegree] at h2; omega
      rw [Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, zero_add,
        Polynomial.finsetSum_coeff]
      exact (Finset.sum_eq_zero fun i _ => by
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hdeg2 i; omega),
          mul_zero]).symm
  exact ⟨hNU_eq, hNW_eq, hD_eq⟩

/-- Steps A–C of kernel triviality: deduce `δa, δρ_ℓ, δB̂_i, δC_i = 0`, explicit `δN_O`, `δN_{V_i}`,
`δN_{W_i}` column equations, and vanishings on all branches `i > 0`. -/
theorem witK0_stepABC (w : Option (witnessModel m hm ver q omitOpt skipCross).edges → ℚ)
    (hw : (witK0 m hm ver q omitOpt skipCross).mulVec w = 0) :
    let M := witnessModel m hm ver q omitOpt skipCross
    let wOrd : Option M.edges → ℚ := fun v =>
      if v ∈ witOptCols m hm ver q omitOpt skipCross then 0 else w v
    let lam : Fin m → ℚ := fun i =>
      if i ∈ witOptSet m hm ver q omitOpt skipCross then
        w (witREdge m hm ver q omitOpt skipCross i)
      else 0
    let r := dualVec (witBase m hm ver q omitOpt skipCross 0) wOrd
    rateOf M wOrd (witnessU m q) (witnessO m q) = 0 ∧
    (∀ ℓ : Fin q, rateOf M wOrd (witnessP m q ℓ) (chainNext m hm q ℓ) = 0) ∧
    (∀ i : Fin m, ∑ w ∈ Finset.univ.erase (witnessW m q i), rateOf M wOrd (witnessW m q i) w = 0) ∧
    (∀ i : Fin m, rateOf M wOrd (witnessV m q i) (witnessU m q) +
      rateOf M wOrd (witnessV m q i) (witnessO m q) = 0) ∧
    polySnd (numPoly M r (witnessO m q)) = Polynomial.C (wOrd none) * witQ0 m q ∧
    (∀ i : Fin m,
      (Polynomial.X + Polynomial.C ((2 * i.1 + 3 : ℕ) : ℚ)) * polySnd (numPoly M r (witnessW m q i)) =
        (Polynomial.C (rateOf M wOrd (witnessW m q i) (witnessU m q)) *
            (Polynomial.X + Polynomial.C ((2 * i.1 + 4 : ℕ) : ℚ)) +
          Polynomial.C (rateOf M wOrd (witnessW m q i) (witnessV m q i)) *
            (Polynomial.C (if i ∈ witOptSet m hm ver q omitOpt skipCross then (1 / 2 : ℚ) else 0) *
              Polynomial.X + Polynomial.C ((2 * i.1 + 4 : ℕ) : ℚ)) +
          Polynomial.C ((2 * i.1 + 2 : ℕ) : ℚ) *
            (Polynomial.C (rateOf M wOrd (witnessV m q i) (witnessO m q)) * Polynomial.X +
              Polynomial.C ((if i ∈ witOptSet m hm ver q omitOpt skipCross then (1 / 2 : ℚ) else 0) *
                wOrd none))) * witQ0ExC m q i +
        ∑ w ∈ ((Finset.univ.erase (witnessW m q i)).erase (witnessU m q)).erase (witnessV m q i),
          Polynomial.C (rateOf M wOrd (witnessW m q i) w) *
            numPoly M (witBase m hm ver q omitOpt skipCross 0) w) ∧
    (∀ i : Fin m, 0 < i.1 →
      (∀ j : Fin m, j ≠ i → rateOf M wOrd (witnessW m q i) (witnessW m q j) = 0 ∧
        rateOf M wOrd (witnessW m q i) (witnessV m q j) = 0) ∧
      rateOf M wOrd (witnessW m q i) (witnessU m q) = 0 ∧
      rateOf M wOrd (witnessW m q i) (witnessV m q i) = 0 ∧
      rateOf M wOrd (witnessV m q i) (witnessO m q) = 0 ∧
      rateOf M wOrd (witnessV m q i) (witnessU m q) = 0 ∧
      lam i = -(if i ∈ witOptSet m hm ver q omitOpt skipCross then (1 / 2 : ℚ) else 0) *
        wOrd none) := by
  intro M wOrd lam r
  have hloop := witnessModel_loopless_all m hm ver q omitOpt skipCross
  have hrfst : ∀ u v, TrivSqZeroExt.fst (rateOf M r u v) =
      rateOf M (witBase m hm ver q omitOpt skipCross 0) u v := fun u v => by
    by_cases hmem : (u, v) ∈ M.edges <;> simp [rateOf, hmem, r]
  have hrsnd : ∀ u v, TrivSqZeroExt.snd (rateOf M r u v) = rateOf M wOrd u v := fun u v => by
    by_cases hmem : (u, v) ∈ M.edges <;> simp [rateOf, hmem, r]
  obtain ⟨hNU_eq, hNW_eq, -⟩ := witK0_polySnd_eqs m hm ver q omitOpt skipCross w hw
  -- === STEP A: From `δN_U = 0`, deduce `δa = 0`, `δρ_ℓ = 0`, `δB̂_i = 0`, `δC_i = 0` ===
  have hstepA :
      rateOf M wOrd (witnessU m q) (witnessO m q) = 0 ∧
      (∀ ℓ : Fin q, rateOf M wOrd (witnessP m q ℓ) (chainNext m hm q ℓ) = 0) ∧
      (∀ i : Fin m, ∑ w ∈ Finset.univ.erase (witnessW m q i), rateOf M wOrd (witnessW m q i) w = 0) ∧
      (∀ i : Fin m, rateOf M wOrd (witnessV m q i) (witnessU m q) +
        rateOf M wOrd (witnessV m q i) (witnessO m q) = 0) := by
    have hdual := numPoly_witnessU_dual hm ver q omitOpt skipCross r (fun a b ha hab => by
      rw [hrfst]
      exact rateOf_witBase_W_other m hm ver q omitOpt skipCross 0 a (witnessW m q b)
        (witnessU_ne_W m q b).symm (witnessW_ne_V m q b a))
    have h0 := congrArg polySnd hdual
    rw [hNU_eq] at h0
    have hP_fst : polyFst (∏ ℓ : Fin q, (Polynomial.X +
        Polynomial.C (rateOf M r (witnessP m q ℓ) (chainNext m hm q ℓ)))) = witP0 m q := by
      rw [map_prod]; unfold witP0
      refine Finset.prod_congr rfl fun ℓ _ => by
        rw [map_add, polyFst_X, polyFst_C, hrfst, rateOf_witBase_P]
    have hW_fst : polyFst (∏ i : Fin m, (Polynomial.X + Polynomial.C
        (∑ w ∈ Finset.univ.erase (witnessW m q i), rateOf M r (witnessW m q i) w))) = witQB m := by
      rw [map_prod]; unfold witQB
      refine Finset.prod_congr rfl fun i _ => by
        rw [map_add, polyFst_X, polyFst_C, TrivSqZeroExt.fst_sum]
        simp_rw [hrfst]
        rw [rateOf_witBase_W_sum]
    have hV_fst : polyFst (∏ i : Fin m, (Polynomial.X + Polynomial.C
        (rateOf M r (witnessV m q i) (witnessU m q) +
          rateOf M r (witnessV m q i) (witnessO m q)))) = witQC m := by
      rw [map_prod]; unfold witQC
      refine Finset.prod_congr rfl fun i _ => by
        rw [map_add, polyFst_X, polyFst_C, TrivSqZeroExt.fst_add, hrfst, hrfst, rateOf_witBase_V_sum]
    have hP_snd : polySnd (∏ ℓ : Fin q, (Polynomial.X +
        Polynomial.C (rateOf M r (witnessP m q ℓ) (chainNext m hm q ℓ)))) =
        ∑ ℓ : Fin q, Polynomial.C (rateOf M wOrd (witnessP m q ℓ) (chainNext m hm q ℓ)) *
          witP0Ex m q ℓ := by
      rw [polySnd_prod]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [map_add, polySnd_X, zero_add, polySnd_C, hrsnd]
      congr 1; unfold witP0Ex
      exact Finset.prod_congr (by ext x; simp) fun ℓ' _ => by
        rw [map_add, polyFst_X, polyFst_C, hrfst, rateOf_witBase_P]
    have hW_snd : polySnd (∏ i : Fin m, (Polynomial.X + Polynomial.C
        (∑ w ∈ Finset.univ.erase (witnessW m q i), rateOf M r (witnessW m q i) w))) =
        ∑ i : Fin m, Polynomial.C (∑ w ∈ Finset.univ.erase (witnessW m q i),
            rateOf M wOrd (witnessW m q i) w) * witQBEx m i := by
      rw [polySnd_prod]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_add, polySnd_X, zero_add, polySnd_C, TrivSqZeroExt.snd_sum]
      simp_rw [hrsnd]
      congr 1; unfold witQBEx
      exact Finset.prod_congr (by ext x; simp) fun j _ => by
        rw [map_add, polyFst_X, polyFst_C, TrivSqZeroExt.fst_sum]
        simp_rw [hrfst]
        rw [rateOf_witBase_W_sum]
    have hV_snd : polySnd (∏ i : Fin m, (Polynomial.X + Polynomial.C
        (rateOf M r (witnessV m q i) (witnessU m q) +
          rateOf M r (witnessV m q i) (witnessO m q)))) =
        ∑ i : Fin m, Polynomial.C (rateOf M wOrd (witnessV m q i) (witnessU m q) +
            rateOf M wOrd (witnessV m q i) (witnessO m q)) * witQCEx m i := by
      rw [polySnd_prod]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_add, polySnd_X, zero_add, polySnd_C, TrivSqZeroExt.snd_add, hrsnd, hrsnd]
      congr 1; unfold witQCEx
      exact Finset.prod_congr (by ext x; simp) fun j _ => by
        rw [map_add, polyFst_X, polyFst_C, TrivSqZeroExt.fst_add, hrfst, hrfst, rateOf_witBase_V_sum]
    have hId : Polynomial.C (rateOf M wOrd (witnessU m q) (witnessO m q)) * witQ0 m q +
        (∑ ℓ : Fin q, Polynomial.C (rateOf M wOrd (witnessP m q ℓ) (chainNext m hm q ℓ)) *
          (witP0Ex m q ℓ * witQB m * witQC m)) +
        (∑ i : Fin m, Polynomial.C (∑ w ∈ Finset.univ.erase (witnessW m q i),
            rateOf M wOrd (witnessW m q i) w) * witQ0ExB m q i) +
        (∑ i : Fin m, Polynomial.C (rateOf M wOrd (witnessV m q i) (witnessU m q) +
            rateOf M wOrd (witnessV m q i) (witnessO m q)) * witQ0ExC m q i) = 0 := by
      rw [polySnd_mul, polySnd_mul, polySnd_mul] at h0
      simp only [map_mul] at h0
      rw [polyFst_C, polySnd_C, hrfst, hrsnd, rateOf_witBase_UO, map_one, one_mul,
        hP_fst, hW_fst, hV_fst, hP_snd, hW_snd, hV_snd] at h0
      simp only [one_mul, add_mul, mul_add, Finset.sum_mul, Finset.mul_sum] at h0
      rw [h0]
      unfold witQ0 witQ0ExB witQ0ExC
      have s1 : (∑ ℓ : Fin q, Polynomial.C (rateOf M wOrd (witnessP m q ℓ) (chainNext m hm q ℓ)) *
            (witP0Ex m q ℓ * witQB m * witQC m)) =
          ∑ ℓ : Fin q, Polynomial.C (rateOf M wOrd (witnessP m q ℓ) (chainNext m hm q ℓ)) *
            witP0Ex m q ℓ * witQB m * witQC m :=
        Finset.sum_congr rfl fun _ _ => by ring
      have s2 : (∑ i : Fin m, Polynomial.C (∑ w ∈ Finset.univ.erase (witnessW m q i),
            rateOf M wOrd (witnessW m q i) w) * (witP0 m q * witQBEx m i * witQC m)) =
          ∑ i : Fin m, witP0 m q *
            (Polynomial.C (∑ w ∈ Finset.univ.erase (witnessW m q i),
              rateOf M wOrd (witnessW m q i) w) * witQBEx m i) * witQC m :=
        Finset.sum_congr rfl fun _ _ => by ring
      have s3 : (∑ i : Fin m, Polynomial.C (rateOf M wOrd (witnessV m q i) (witnessU m q) +
            rateOf M wOrd (witnessV m q i) (witnessO m q)) *
            (witP0 m q * witQB m * witQCEx m i)) =
          ∑ i : Fin m, witP0 m q * witQB m *
            (Polynomial.C (rateOf M wOrd (witnessV m q i) (witnessU m q) +
              rateOf M wOrd (witnessV m q i) (witnessO m q)) * witQCEx m i) :=
        Finset.sum_congr rfl fun _ _ => by ring
      rw [s1, s2, s3]
      ring
    -- Leading coeff `[z^{2m+q}]` kills `δa`
    have hda : rateOf M wOrd (witnessU m q) (witnessO m q) = 0 := by
      have hc := congrArg (fun p : Polynomial ℚ => p.coeff (2 * m + q)) hId
      have hdeg_lt : ∀ (P : Polynomial ℚ) (c : ℚ), P.natDegree < 2 * m + q →
          (Polynomial.C c * P).coeff (2 * m + q) = 0 := fun P c hlt => by
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
      have hdP : ∀ ℓ : Fin q, (witP0Ex m q ℓ * witQB m * witQC m).natDegree < 2 * m + q := fun ℓ => by
        have heq : witQ0 m q = (Polynomial.X + Polynomial.C ((2 * m + 3 + ℓ.1 : ℕ) : ℚ)) *
            (witP0Ex m q ℓ * witQB m * witQC m) := by
          unfold witQ0; rw [witP0_eq_mul_ex m q ℓ]; ring
        have hne : witP0Ex m q ℓ * witQB m * witQC m ≠ 0 := fun h =>
          witQ0_exP_eval_ne_zero m q ℓ (by rw [h, Polynomial.eval_zero])
        have hd := witQ0_natDegree m q
        rw [heq, Polynomial.Monic.natDegree_mul' (Polynomial.monic_X_add_C _) hne,
          Polynomial.natDegree_X_add_C] at hd
        omega
      have hdB : ∀ i : Fin m, (witQ0ExB m q i).natDegree < 2 * m + q := fun i => by
        have heq := witQ0_eq_mul_exB m q i
        have hne : witQ0ExB m q i ≠ 0 := fun h =>
          witQ0ExB_eval_ne_zero m q i (by rw [h, Polynomial.eval_zero])
        have hd := witQ0_natDegree m q
        rw [heq, Polynomial.Monic.natDegree_mul' (Polynomial.monic_X_add_C _) hne,
          Polynomial.natDegree_X_add_C] at hd
        omega
      have hdC : ∀ i : Fin m, (witQ0ExC m q i).natDegree < 2 * m + q := fun i => by
        have heq := witQ0_eq_mul_exC m q i
        have hne := witQ0ExC_ne_zero m q i
        have hd := witQ0_natDegree m q
        rw [heq, Polynomial.Monic.natDegree_mul' (Polynomial.monic_X_add_C _) hne,
          Polynomial.natDegree_X_add_C] at hd
        omega
      simp only [Polynomial.coeff_add, Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hc
      rw [Finset.sum_eq_zero (fun ℓ _ => hdeg_lt _ _ (hdP ℓ)),
        Finset.sum_eq_zero (fun i _ => hdeg_lt _ _ (hdB i)),
        Finset.sum_eq_zero (fun i _ => hdeg_lt _ _ (hdC i)),
        add_zero, add_zero, add_zero, Polynomial.coeff_C_mul, ← witQ0_natDegree m q,
        (witQ0_monic m q).coeff_natDegree, mul_one] at hc
      exact hc
    -- Evaluate `hId` at `-ρ_ℓ`, `-B_i`, `-C_i`
    have hdρ : ∀ ℓ : Fin q, rateOf M wOrd (witnessP m q ℓ) (chainNext m hm q ℓ) = 0 := fun ℓ => by
      have hev := congrArg (Polynomial.eval (-((2 * m + 3 + ℓ.1 : ℕ) : ℚ))) hId
      have hQ0_0 : Polynomial.eval (-((2 * m + 3 + ℓ.1 : ℕ) : ℚ)) (witP0 m q) = 0 := by
        rw [witP0_eq_mul_ex m q ℓ, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
          Polynomial.eval_C, neg_add_cancel, zero_mul]
      simp only [hda, map_zero, zero_mul, zero_add, Polynomial.eval_add, Polynomial.eval_finset_sum,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_zero, witQ0ExB, witQ0ExC,
        hQ0_0, mul_zero, zero_mul, Finset.sum_const_zero, add_zero] at hev
      rw [Finset.sum_eq_single ℓ] at hev
      · exact (mul_eq_zero.1 hev).resolve_right (by
          simpa only [Polynomial.eval_mul] using witQ0_exP_eval_ne_zero m q ℓ)
      · intro ℓ' _ hne
        have hmem : ℓ ∈ Finset.univ.erase ℓ' := Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ _⟩
        have h0' : Polynomial.eval (-((2 * m + 3 + ℓ.1 : ℕ) : ℚ)) (witP0Ex m q ℓ') = 0 := by
          unfold witP0Ex
          rw [← Finset.mul_prod_erase _ _ hmem, Polynomial.eval_mul, Polynomial.eval_add,
            Polynomial.eval_X, Polynomial.eval_C, neg_add_cancel, zero_mul]
        rw [h0', zero_mul, zero_mul, mul_zero]
      · intro h; exact absurd (Finset.mem_univ ℓ) h
    have hdB : ∀ i : Fin m,
        ∑ w ∈ Finset.univ.erase (witnessW m q i), rateOf M wOrd (witnessW m q i) w = 0 := fun i => by
      have hev := congrArg (Polynomial.eval (-((2 * i.1 + 3 : ℕ) : ℚ))) hId
      have hQB_0 : Polynomial.eval (-((2 * i.1 + 3 : ℕ) : ℚ)) (witQB m) = 0 := by
        rw [witQB_eq_mul_ex m i, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
          Polynomial.eval_C, neg_add_cancel, zero_mul]
      simp only [hda, hdρ, map_zero, zero_mul, Finset.sum_const_zero, zero_add, Polynomial.eval_add,
        Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_zero,
        witQ0ExC, hQB_0, mul_zero, zero_mul, add_zero] at hev
      rw [Finset.sum_eq_single i] at hev
      · exact (mul_eq_zero.1 hev).resolve_right (witQ0ExB_eval_ne_zero m q i)
      · intro j _ hne
        have hmem : i ∈ Finset.univ.erase j := Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ _⟩
        have h0' : Polynomial.eval (-((2 * i.1 + 3 : ℕ) : ℚ)) (witQBEx m j) = 0 := by
          unfold witQBEx
          rw [← Finset.mul_prod_erase _ _ hmem, Polynomial.eval_mul, Polynomial.eval_add,
            Polynomial.eval_X, Polynomial.eval_C, neg_add_cancel, zero_mul]
        simp only [witQ0ExB, Polynomial.eval_mul, h0', mul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hdC : ∀ i : Fin m, rateOf M wOrd (witnessV m q i) (witnessU m q) +
        rateOf M wOrd (witnessV m q i) (witnessO m q) = 0 := fun i => by
      have hev := congrArg (Polynomial.eval (-((2 * i.1 + 4 : ℕ) : ℚ))) hId
      simp only [hda, hdρ, hdB, map_zero, zero_mul, Finset.sum_const_zero, zero_add,
        Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_zero] at hev
      rw [Finset.sum_eq_single i] at hev
      · exact (mul_eq_zero.1 hev).resolve_right (witQ0ExC_eval_ne_zero m q i)
      · intro j _ hne
        have hmem : i ∈ Finset.univ.erase j := Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ _⟩
        have h0' : Polynomial.eval (-((2 * i.1 + 4 : ℕ) : ℚ)) (witQCEx m j) = 0 := by
          unfold witQCEx
          rw [← Finset.mul_prod_erase _ _ hmem, Polynomial.eval_mul, Polynomial.eval_add,
            Polynomial.eval_X, Polynomial.eval_C, neg_add_cancel, zero_mul]
        simp only [witQ0ExC, Polynomial.eval_mul, h0', mul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    exact ⟨hda, hdρ, hdB, hdC⟩
  obtain ⟨hda, hdρ, hdB, hdC⟩ := hstepA
  -- === STEP B: `δN_O = δh * Q₀` and `δN_{V_i} = (δe_i * z + e_i * δh) * Q₀ExC i` ===
  have hNO_eq : polySnd (numPoly M r (witnessO m q)) = Polynomial.C (wOrd none) * witQ0 m q := by
    have hcol := congrArg polySnd (col_eq_adjugate M hloop r (witnessU m q))
    rw [show M.output = witnessO m q from rfl, ite_eq_right (witnessU_ne_O m q),
      map_zero, map_sub, polySnd_mul, polySnd_finset_sum] at hcol
    have hsum : ∑ w ∈ Finset.univ.erase (witnessU m q), rateOf M r (witnessU m q) w =
        rateOf M r (witnessU m q) (witnessO m q) := by
      rw [Finset.sum_eq_single (witnessO m q)]
      · intro w _ hne
        have hnot : (witnessU m q, w) ∉ M.edges := by rw [witness_mem_edges_U]; exact hne
        simp [rateOf, hnot]
      · intro hnot; exact absurd (Finset.mem_erase.2 ⟨(witnessU_ne_O m q).symm, Finset.mem_univ _⟩) hnot
    have hsumN : ∑ w ∈ Finset.univ.erase (witnessU m q),
        polySnd (Polynomial.C (rateOf M r (witnessU m q) w) * numPoly M r w) =
        polySnd (numPoly M r (witnessO m q)) := by
      rw [Finset.sum_eq_single (witnessO m q)]
      · rw [polySnd_mul, polyFst_C, polySnd_C, hrfst, hrsnd, rateOf_witBase_UO, hda]
        simp
      · intro w _ hne
        have hnot : (witnessU m q, w) ∉ M.edges := by rw [witness_mem_edges_U]; exact hne
        simp [rateOf, hnot]
      · intro hnot; exact absurd (Finset.mem_erase.2 ⟨(witnessU_ne_O m q).symm, Finset.mem_univ _⟩) hnot
    have hleak : (if witnessU m q = M.leak then r none else 0) = TrivSqZeroExt.inr (wOrd none) := by
      simp [M, witnessModel, r, dualVec, witBase]
    have hsndU : polySnd (Polynomial.X + Polynomial.C
        ((∑ w ∈ Finset.univ.erase (witnessU m q), rateOf M r (witnessU m q) w) +
          if witnessU m q = M.leak then r none else 0)) = Polynomial.C (wOrd none) := by
      rw [hsum, hleak, map_add, polySnd_X, zero_add, polySnd_C, TrivSqZeroExt.snd_add, hrsnd, hda]
      simp
    rw [hNU_eq, hsndU, hsumN, mul_zero, zero_add, polyFst_numPoly, numPoly_witBase_U] at hcol
    exact (sub_eq_zero.1 hcol).symm
  have hNV_eq : ∀ i : Fin m, polySnd (numPoly M r (witnessV m q i)) =
      (Polynomial.C (rateOf M wOrd (witnessV m q i) (witnessO m q)) * Polynomial.X +
        Polynomial.C ((if i ∈ witOptSet m hm ver q omitOpt skipCross then (1 / 2 : ℚ) else 0) *
          wOrd none)) * witQ0ExC m q i := by
    intro i
    have hcol := congrArg polySnd (col_eq_adjugate M hloop r (witnessV m q i))
    rw [show M.output = witnessO m q from rfl, ite_eq_right (witnessO_ne_V m q i).symm,
      map_zero, map_sub, polySnd_mul, polySnd_finset_sum] at hcol
    have hU_mem : witnessU m q ∈ Finset.univ.erase (witnessV m q i) :=
      Finset.mem_erase.2 ⟨witnessU_ne_V m q i, Finset.mem_univ _⟩
    have hO_mem : witnessO m q ∈ (Finset.univ.erase (witnessV m q i)).erase (witnessU m q) :=
      Finset.mem_erase.2 ⟨(witnessU_ne_O m q).symm,
        Finset.mem_erase.2 ⟨witnessO_ne_V m q i, Finset.mem_univ _⟩⟩
    have hsum_r : ∑ w ∈ Finset.univ.erase (witnessV m q i), rateOf M r (witnessV m q i) w =
        rateOf M r (witnessV m q i) (witnessU m q) + rateOf M r (witnessV m q i) (witnessO m q) := by
      rw [← Finset.add_sum_erase _ _ hU_mem, ← Finset.add_sum_erase _ _ hO_mem]
      have h0 : ∑ w ∈ ((Finset.univ.erase (witnessV m q i)).erase (witnessU m q)).erase
          (witnessO m q), rateOf M r (witnessV m q i) w = 0 := Finset.sum_eq_zero fun w hw => by
        have hnot : (witnessV m q i, w) ∉ M.edges := by
          rw [witness_mem_edges_V]; rintro (rfl | ⟨rfl, -⟩)
          · exact Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw) rfl
          · exact Finset.ne_of_mem_erase hw rfl
        simp [rateOf, hnot]
      rw [h0, add_zero]
    have hleak : (if witnessV m q i = M.leak then r none else 0) = 0 :=
      if_neg (witnessU_ne_V m q i).symm
    have hfstC : polyFst (Polynomial.X + Polynomial.C
        ((∑ w ∈ Finset.univ.erase (witnessV m q i), rateOf M r (witnessV m q i) w) +
          if witnessV m q i = M.leak then r none else 0)) =
        Polynomial.X + Polynomial.C ((2 * i.1 + 4 : ℕ) : ℚ) := by
      rw [hsum_r, hleak, add_zero, map_add, polyFst_X, polyFst_C, TrivSqZeroExt.fst_add, hrfst,
        hrfst, rateOf_witBase_V_sum]
    have hsndC : polySnd (Polynomial.X + Polynomial.C
        ((∑ w ∈ Finset.univ.erase (witnessV m q i), rateOf M r (witnessV m q i) w) +
          if witnessV m q i = M.leak then r none else 0)) = 0 := by
      rw [hsum_r, hleak, add_zero, map_add, polySnd_X, zero_add, polySnd_C, TrivSqZeroExt.snd_add,
        hrsnd, hrsnd, hdC i, map_zero]
    have hsumN : ∑ w ∈ Finset.univ.erase (witnessV m q i),
        polySnd (Polynomial.C (rateOf M r (witnessV m q i) w) * numPoly M r w) =
        Polynomial.C (rateOf M wOrd (witnessV m q i) (witnessU m q)) * witQ0 m q +
        Polynomial.C (if i ∈ witOptSet m hm ver q omitOpt skipCross then (1 / 2 : ℚ) else 0) *
          (Polynomial.C (wOrd none) * witQ0 m q) +
        Polynomial.C (rateOf M wOrd (witnessV m q i) (witnessO m q)) *
          ((Polynomial.X + Polynomial.C 1) * witQ0 m q) := by
      rw [← Finset.add_sum_erase _ _ hU_mem, ← Finset.add_sum_erase _ _ hO_mem]
      have h0 : ∑ w ∈ ((Finset.univ.erase (witnessV m q i)).erase (witnessU m q)).erase
          (witnessO m q), polySnd (Polynomial.C (rateOf M r (witnessV m q i) w) * numPoly M r w) = 0 :=
        Finset.sum_eq_zero fun w hw => by
          have hnot : (witnessV m q i, w) ∉ M.edges := by
            rw [witness_mem_edges_V]; rintro (rfl | ⟨rfl, -⟩)
            · exact Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw) rfl
            · exact Finset.ne_of_mem_erase hw rfl
          simp [rateOf, hnot]
      rw [h0, add_zero, polySnd_mul, polySnd_mul, hNU_eq, hNO_eq, mul_zero, zero_add,
        polyFst_C, polySnd_C, polySnd_C, hrfst, hrsnd, hrsnd, rateOf_witBase_V_O,
        polyFst_numPoly, polyFst_numPoly, numPoly_witBase_U, numPoly_witBase_O]
      simp only [add_zero]; ring
    rw [hfstC, hsndC, zero_mul, add_zero, hsumN] at hcol
    have hfac : Polynomial.X + Polynomial.C ((2 * i.1 + 4 : ℕ) : ℚ) ≠ 0 :=
      (Polynomial.monic_X_add_C _).ne_zero
    apply mul_left_cancel₀ hfac
    rw [sub_eq_zero.1 hcol, witQ0_eq_mul_exC m q i]
    have hdu : rateOf M wOrd (witnessV m q i) (witnessU m q) =
        -rateOf M wOrd (witnessV m q i) (witnessO m q) := eq_neg_of_add_eq_zero_left (hdC i)
    rw [hdu]
    simp only [map_neg, map_mul, map_one]; ring
  -- === STEP C: For every `i > 0`, kill cross edges `W_i → W_j, V_j` and branch-`i` rates ===
  have hWi_col_snd : ∀ i : Fin m,
      (Polynomial.X + Polynomial.C ((2 * i.1 + 3 : ℕ) : ℚ)) * polySnd (numPoly M r (witnessW m q i)) =
        (Polynomial.C (rateOf M wOrd (witnessW m q i) (witnessU m q)) *
            (Polynomial.X + Polynomial.C ((2 * i.1 + 4 : ℕ) : ℚ)) +
          Polynomial.C (rateOf M wOrd (witnessW m q i) (witnessV m q i)) *
            (Polynomial.C (if i ∈ witOptSet m hm ver q omitOpt skipCross then (1 / 2 : ℚ) else 0) *
              Polynomial.X + Polynomial.C ((2 * i.1 + 4 : ℕ) : ℚ)) +
          Polynomial.C ((2 * i.1 + 2 : ℕ) : ℚ) *
            (Polynomial.C (rateOf M wOrd (witnessV m q i) (witnessO m q)) * Polynomial.X +
              Polynomial.C ((if i ∈ witOptSet m hm ver q omitOpt skipCross then (1 / 2 : ℚ) else 0) *
                wOrd none))) * witQ0ExC m q i +
        ∑ w ∈ ((Finset.univ.erase (witnessW m q i)).erase (witnessU m q)).erase (witnessV m q i),
          Polynomial.C (rateOf M wOrd (witnessW m q i) w) *
            numPoly M (witBase m hm ver q omitOpt skipCross 0) w := by
    intro i
    have hcol := congrArg polySnd (col_eq_adjugate M hloop r (witnessW m q i))
    rw [show M.output = witnessO m q from rfl, ite_eq_right (witnessO_ne_W m q i).symm,
      map_zero, map_sub, polySnd_mul, polySnd_finset_sum] at hcol
    have hleak : (if witnessW m q i = M.leak then r none else 0) = 0 :=
      if_neg (witnessU_ne_W m q i).symm
    have hfstB : polyFst (Polynomial.X + Polynomial.C
        ((∑ w ∈ Finset.univ.erase (witnessW m q i), rateOf M r (witnessW m q i) w) +
          if witnessW m q i = M.leak then r none else 0)) =
        Polynomial.X + Polynomial.C ((2 * i.1 + 3 : ℕ) : ℚ) := by
      rw [hleak, add_zero, map_add, polyFst_X, polyFst_C, TrivSqZeroExt.fst_sum]
      simp_rw [hrfst]
      rw [rateOf_witBase_W_sum]
    have hsndB : polySnd (Polynomial.X + Polynomial.C
        ((∑ w ∈ Finset.univ.erase (witnessW m q i), rateOf M r (witnessW m q i) w) +
          if witnessW m q i = M.leak then r none else 0)) = 0 := by
      rw [hleak, add_zero, map_add, polySnd_X, zero_add, polySnd_C, TrivSqZeroExt.snd_sum]
      simp only [hrsnd, hdB i, map_zero]
    have hU : witnessU m q ∈ Finset.univ.erase (witnessW m q i) :=
      Finset.mem_erase.2 ⟨witnessU_ne_W m q i, Finset.mem_univ _⟩
    have hV : witnessV m q i ∈ (Finset.univ.erase (witnessW m q i)).erase (witnessU m q) :=
      Finset.mem_erase.2 ⟨(witnessU_ne_V m q i).symm,
        Finset.mem_erase.2 ⟨(witnessW_ne_V m q i i).symm, Finset.mem_univ _⟩⟩
    rw [hfstB, hsndB, zero_mul, add_zero, ← Finset.add_sum_erase _ _ hU,
      ← Finset.add_sum_erase _ _ hV] at hcol
    rw [sub_eq_zero.1 hcol]
    have hrest : ∑ w ∈ ((Finset.univ.erase (witnessW m q i)).erase (witnessU m q)).erase
        (witnessV m q i), polySnd (Polynomial.C (rateOf M r (witnessW m q i) w) * numPoly M r w) =
        ∑ w ∈ ((Finset.univ.erase (witnessW m q i)).erase (witnessU m q)).erase (witnessV m q i),
          Polynomial.C (rateOf M wOrd (witnessW m q i) w) *
            numPoly M (witBase m hm ver q omitOpt skipCross 0) w :=
      Finset.sum_congr rfl fun w hw => by
        rw [polySnd_mul, polyFst_C, polySnd_C, hrfst, hrsnd,
          rateOf_witBase_W_other m hm ver q omitOpt skipCross 0 i w
            (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw)) (Finset.ne_of_mem_erase hw),
          map_zero, zero_mul, zero_add, polyFst_numPoly]
    rw [hrest, polySnd_mul, polySnd_mul, hNU_eq, hNV_eq i, mul_zero, zero_add, polyFst_C,
      polySnd_C, polySnd_C, hrfst, hrsnd, hrsnd, rateOf_witBase_W_Vi, polyFst_numPoly,
      polyFst_numPoly, numPoly_witBase_U, numPoly_witBase_V, witQ0_eq_mul_exC m q i]
    simp only [map_zero, add_zero]; ring
  -- Kill cross edges from `W_i` (`i > 0`) and pin branch-`i` rates (`i > 0`)
  have hstepC : ∀ i : Fin m, 0 < i.1 →
      (∀ j : Fin m, j ≠ i → rateOf M wOrd (witnessW m q i) (witnessW m q j) = 0 ∧
        rateOf M wOrd (witnessW m q i) (witnessV m q j) = 0) ∧
      rateOf M wOrd (witnessW m q i) (witnessU m q) = 0 ∧
      rateOf M wOrd (witnessW m q i) (witnessV m q i) = 0 ∧
      rateOf M wOrd (witnessV m q i) (witnessO m q) = 0 ∧
      rateOf M wOrd (witnessV m q i) (witnessU m q) = 0 ∧
      lam i = -(if i ∈ witOptSet m hm ver q omitOpt skipCross then (1 / 2 : ℚ) else 0) *
        wOrd none := by
    intro i hi
    have hEq := hWi_col_snd i
    rw [hNW_eq i hi, ← mul_assoc, mul_comm (Polynomial.X + Polynomial.C _), mul_assoc,
      ← witQ0ExC_eq_mul_exBC m q i] at hEq
    -- Rewrite the cross sum over `j ≠ i`
    let sCrossW : Finset (Fin (2 * m + 2 + q)) := (Finset.univ.erase i).image (witnessW m q)
    let sCrossV : Finset (Fin (2 * m + 2 + q)) := (Finset.univ.erase i).image (witnessV m q)
    have hdisjWV : Disjoint sCrossW sCrossV := Finset.disjoint_left.2 fun v h1 h2 => by
      simp only [sCrossW, sCrossV, Finset.mem_image] at h1 h2
      rcases h1 with ⟨a, -, rfl⟩; rcases h2 with ⟨b, -, hb⟩; exact witnessW_ne_V m q a b hb.symm
    have hsubC : sCrossW ∪ sCrossV ⊆
        ((Finset.univ.erase (witnessW m q i)).erase (witnessU m q)).erase (witnessV m q i) := by
      intro w hw
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, sCrossW, sCrossV,
        Finset.mem_image] at hw ⊢
      rcases hw with ⟨j, hji, rfl⟩ | ⟨j, hji, rfl⟩
      · exact ⟨witnessW_ne_V m q j i, (witnessU_ne_W m q j).symm,
          fun h => hji (witnessW_inj m q h)⟩
      · exact ⟨fun h => hji (witnessV_inj m q h), (witnessU_ne_V m q j).symm,
          (witnessW_ne_V m q i j).symm⟩
    have hsumC : ∑ w ∈ ((Finset.univ.erase (witnessW m q i)).erase (witnessU m q)).erase
        (witnessV m q i), Polynomial.C (rateOf M wOrd (witnessW m q i) w) *
          numPoly M (witBase m hm ver q omitOpt skipCross 0) w =
        (∑ j ∈ Finset.univ.erase i,
          Polynomial.C (rateOf M wOrd (witnessW m q i) (witnessW m q j)) *
            (witL0 m hm ver q omitOpt skipCross j 0 * witQ0ExBC m q j)) +
        (∑ j ∈ Finset.univ.erase i,
          Polynomial.C (rateOf M wOrd (witnessW m q i) (witnessV m q j)) *
            ((Polynomial.C (if j ∈ witOptSet m hm ver q omitOpt skipCross then (1 / 2 : ℚ) else 0) *
                Polynomial.X + Polynomial.C ((2 * j.1 + 4 : ℕ) : ℚ)) * witQ0ExC m q j)) := by
      rw [← Finset.sum_subset hsubC (fun w hw hnot => by
        have hnotE : (witnessW m q i, w) ∉ M.edges := by
          rw [witness_mem_edges_Wi m hm ver q omitOpt skipCross i hi]
          rintro (rfl | rfl | ⟨j, hji, rfl, -⟩ | ⟨j, hji, rfl, -⟩)
          · exact Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw) rfl
          · exact Finset.ne_of_mem_erase hw rfl
          · exact hnot (Finset.mem_union_left _ (Finset.mem_image.2
              ⟨j, Finset.mem_erase.2 ⟨hji, Finset.mem_univ _⟩, rfl⟩))
          · exact hnot (Finset.mem_union_right _ (Finset.mem_image.2
              ⟨j, Finset.mem_erase.2 ⟨hji, Finset.mem_univ _⟩, rfl⟩))
        simp [rateOf, hnotE])]
      rw [Finset.sum_union hdisjWV,
        Finset.sum_image (fun a _ b _ h => witnessW_inj m q h),
        Finset.sum_image (fun a _ b _ h => witnessV_inj m q h)]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => by rw [numPoly_witBase_W]
      · refine Finset.sum_congr rfl fun j _ => by rw [numPoly_witBase_V]; simp
    rw [hsumC] at hEq
    -- 1. Evaluate at `-B_j` (`j ≠ i`) to kill `W_i → W_j`
    have hα0 : ∀ j : Fin m, j ≠ i → rateOf M wOrd (witnessW m q i) (witnessW m q j) = 0 := by
      intro j hji
      have hev := congrArg (Polynomial.eval (-((2 * j.1 + 3 : ℕ) : ℚ))) hEq
      have hQB_0 : Polynomial.eval (-((2 * j.1 + 3 : ℕ) : ℚ)) (witQB m) = 0 := by
        rw [witQB_eq_mul_ex m j, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
          Polynomial.eval_C, neg_add_cancel, zero_mul]
      have hQ0C_0 : ∀ k : Fin m, Polynomial.eval (-((2 * j.1 + 3 : ℕ) : ℚ)) (witQ0ExC m q k) = 0 :=
        fun k => by simp only [witQ0ExC, Polynomial.eval_mul, hQB_0, mul_zero, zero_mul]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C,
        Polynomial.eval_finset_sum, hQ0C_0, mul_zero, Finset.sum_const_zero, add_zero, zero_add] at hev
      rw [Finset.sum_eq_single j] at hev
      · have hne1 := witL0_eval_negB_ne_zero m hm ver q omitOpt skipCross j
        have hne2 := witQ0ExBC_eval_negB_ne_zero m q j
        exact (mul_eq_zero.1 hev.symm).resolve_right (mul_ne_zero hne1 hne2)
      · intro k hk hkj
        have hmem : j ∈ Finset.univ.erase k := Finset.mem_erase.2 ⟨hkj.symm, Finset.mem_univ _⟩
        have h0' : Polynomial.eval (-((2 * j.1 + 3 : ℕ) : ℚ)) (witQBEx m k) = 0 := by
          unfold witQBEx
          rw [← Finset.mul_prod_erase _ _ hmem, Polynomial.eval_mul, Polynomial.eval_add,
            Polynomial.eval_X, Polynomial.eval_C, neg_add_cancel, zero_mul]
        simp only [witQ0ExBC, Polynomial.eval_mul, h0', mul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_erase.2 ⟨hji, Finset.mem_univ _⟩) h
    -- 2. Evaluate at `-C_j` (`j ≠ i`) to kill `W_i → V_j`
    have hβ0 : ∀ j : Fin m, j ≠ i → rateOf M wOrd (witnessW m q i) (witnessV m q j) = 0 := by
      intro j hji
      have hev := congrArg (Polynomial.eval (-((2 * j.1 + 4 : ℕ) : ℚ))) hEq
      have hQ0C_i : Polynomial.eval (-((2 * j.1 + 4 : ℕ) : ℚ)) (witQ0ExC m q i) = 0 := by
        have hmem : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hji, Finset.mem_univ _⟩
        unfold witQ0ExC witQCEx
        rw [← Finset.mul_prod_erase _ _ hmem, Polynomial.eval_mul, Polynomial.eval_mul,
          Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
          neg_add_cancel, zero_mul, mul_zero]
      have hsumα : ∑ k ∈ Finset.univ.erase i,
          rateOf M wOrd (witnessW m q i) (witnessW m q k) *
            (Polynomial.eval (-((2 * j.1 + 4 : ℕ) : ℚ)) (witL0 m hm ver q omitOpt skipCross k 0) *
              Polynomial.eval (-((2 * j.1 + 4 : ℕ) : ℚ)) (witQ0ExBC m q k)) = 0 :=
        Finset.sum_eq_zero fun k hk => by rw [hα0 k (Finset.ne_of_mem_erase hk), zero_mul]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C,
        Polynomial.eval_finset_sum, hQ0C_i, mul_zero, zero_add] at hev
      rw [hsumα, zero_add] at hev
      rw [Finset.sum_eq_single j] at hev
      · have hne1 : (if j ∈ witOptSet m hm ver q omitOpt skipCross then (1 / 2 : ℚ) else 0) *
            Polynomial.eval (-((2 * j.1 + 4 : ℕ) : ℚ)) Polynomial.X +
            ((2 * j.1 + 4 : ℕ) : ℚ) ≠ 0 := by
          rw [Polynomial.eval_X]
          split_ifs <;> (push_cast; have : (0 : ℚ) ≤ (j.1 : ℚ) := Nat.cast_nonneg _; linarith)
        have hne2 := witQ0ExC_eval_ne_zero m q j
        exact (mul_eq_zero.1 hev.symm).resolve_right (mul_ne_zero hne1 hne2)
      · intro k _ hkj
        have hmem : j ∈ Finset.univ.erase k := Finset.mem_erase.2 ⟨hkj.symm, Finset.mem_univ _⟩
        have h0' : Polynomial.eval (-((2 * j.1 + 4 : ℕ) : ℚ)) (witQCEx m k) = 0 := by
          unfold witQCEx
          rw [← Finset.mul_prod_erase _ _ hmem, Polynomial.eval_mul, Polynomial.eval_add,
            Polynomial.eval_X, Polynomial.eval_C, neg_add_cancel, zero_mul]
        simp only [witQ0ExC, Polynomial.eval_mul, h0', mul_zero]
      · intro h; exact absurd (Finset.mem_erase.2 ⟨hji, Finset.mem_univ _⟩) h
    -- 3. Now all cross terms from `W_i` vanish, so `δb_i + δr_i = 0`, and cancel `witQ0ExC m q i`
    have hbr_sum : rateOf M wOrd (witnessW m q i) (witnessU m q) +
        rateOf M wOrd (witnessW m q i) (witnessV m q i) = 0 := by
      have hB := hdB i
      have hU : witnessU m q ∈ Finset.univ.erase (witnessW m q i) :=
        Finset.mem_erase.2 ⟨witnessU_ne_W m q i, Finset.mem_univ _⟩
      have hV : witnessV m q i ∈ (Finset.univ.erase (witnessW m q i)).erase (witnessU m q) :=
        Finset.mem_erase.2 ⟨(witnessU_ne_V m q i).symm,
          Finset.mem_erase.2 ⟨(witnessW_ne_V m q i i).symm, Finset.mem_univ _⟩⟩
      rw [← Finset.add_sum_erase _ _ hU, ← Finset.add_sum_erase _ _ hV] at hB
      have hrest0 : ∑ w ∈ ((Finset.univ.erase (witnessW m q i)).erase (witnessU m q)).erase
          (witnessV m q i), rateOf M wOrd (witnessW m q i) w = 0 :=
        Finset.sum_eq_zero fun w hw => by
          by_cases hmem : (witnessW m q i, w) ∈ M.edges
          · rw [witness_mem_edges_Wi m hm ver q omitOpt skipCross i hi] at hmem
            rcases hmem with rfl | rfl | ⟨j, hji, rfl, -⟩ | ⟨j, hji, rfl, -⟩
            · exact absurd rfl (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw))
            · exact absurd rfl (Finset.ne_of_mem_erase hw)
            · exact hα0 j hji
            · exact hβ0 j hji
          · simp [rateOf, hmem]
      rw [hrest0, add_zero] at hB
      exact hB
    have hlin : -Polynomial.C (lam i * ((2 * i.1 + 2 : ℕ) : ℚ)) =
        Polynomial.C (rateOf M wOrd (witnessW m q i) (witnessU m q)) *
            (Polynomial.X + Polynomial.C ((2 * i.1 + 4 : ℕ) : ℚ)) +
          Polynomial.C (rateOf M wOrd (witnessW m q i) (witnessV m q i)) *
            (Polynomial.C (if i ∈ witOptSet m hm ver q omitOpt skipCross then (1 / 2 : ℚ) else 0) *
              Polynomial.X + Polynomial.C ((2 * i.1 + 4 : ℕ) : ℚ)) +
          Polynomial.C ((2 * i.1 + 2 : ℕ) : ℚ) *
            (Polynomial.C (rateOf M wOrd (witnessV m q i) (witnessO m q)) * Polynomial.X +
              Polynomial.C ((if i ∈ witOptSet m hm ver q omitOpt skipCross then (1 / 2 : ℚ) else 0) *
                wOrd none)) := by
      have hsum0a : ∑ j ∈ Finset.univ.erase i,
          Polynomial.C (rateOf M wOrd (witnessW m q i) (witnessW m q j)) *
            (witL0 m hm ver q omitOpt skipCross j 0 * witQ0ExBC m q j) = 0 :=
        Finset.sum_eq_zero fun j hj => by rw [hα0 j (Finset.ne_of_mem_erase hj)]; simp
      have hsum0b : ∑ j ∈ Finset.univ.erase i,
          Polynomial.C (rateOf M wOrd (witnessW m q i) (witnessV m q j)) *
            ((Polynomial.C (if j ∈ witOptSet m hm ver q omitOpt skipCross then (1 / 2 : ℚ) else 0) *
                Polynomial.X + Polynomial.C ((2 * j.1 + 4 : ℕ) : ℚ)) * witQ0ExC m q j) = 0 :=
        Finset.sum_eq_zero fun j hj => by rw [hβ0 j (Finset.ne_of_mem_erase hj)]; simp
      rw [hsum0a, hsum0b, add_zero, add_zero] at hEq
      exact mul_right_cancel₀ (witQ0ExC_ne_zero m q i) hEq
    have hc1 := congrArg (fun p : Polynomial ℚ => p.coeff 1) hlin
    have hc0 := congrArg (fun p : Polynomial ℚ => p.coeff 0) hlin
    simp only [Polynomial.coeff_neg, Polynomial.coeff_add, Polynomial.coeff_mul_X,
      Polynomial.coeff_C_mul, Polynomial.coeff_C, Polynomial.coeff_X,
      Nat.one_ne_zero, ite_false, ite_true, mul_zero, mul_one, add_zero, zero_add] at hc1 hc0
    have hri_pos : ((2 * i.1 + 2 : ℕ) : ℚ) ≠ 0 := by positivity
    by_cases hopt : i ∈ witOptSet m hm ver q omitOpt skipCross
    · rw [if_pos hopt] at hc1 hc0
      have hdr : rateOf M wOrd (witnessW m q i) (witnessV m q i) = 0 := by
        have hmem : (witnessW m q i, witnessV m q i) ∈ M.edges :=
          (witness_mem_edges_Wi m hm ver q omitOpt skipCross i hi _).2 (Or.inr (Or.inl rfl))
        rw [rateOf, dif_pos hmem]
        have hcol : witREdge m hm ver q omitOpt skipCross i ∈
            witOptCols m hm ver q omitOpt skipCross := Finset.mem_image.2 ⟨i, hopt, rfl⟩
        exact if_pos hcol
      have hdb : rateOf M wOrd (witnessW m q i) (witnessU m q) = 0 := by linarith
      have hde : rateOf M wOrd (witnessV m q i) (witnessO m q) = 0 := by
        rw [hdb, hdr] at hc1
        have : ((2 * i.1 + 2 : ℕ) : ℚ) * rateOf M wOrd (witnessV m q i) (witnessO m q) = 0 := by
          linarith
        exact (mul_eq_zero.1 this).resolve_left hri_pos
      have hdu : rateOf M wOrd (witnessV m q i) (witnessU m q) = 0 := by
        have := hdC i; linarith
      have hlam : lam i = -(1 / 2 : ℚ) * wOrd none := by
        rw [hdb, hdr] at hc0
        have : ((2 * i.1 + 2 : ℕ) : ℚ) * (lam i + (1 / 2 : ℚ) * wOrd none) = 0 := by linarith
        have h0 := (mul_eq_zero.1 this).resolve_left hri_pos
        linarith
      exact ⟨fun j hji => ⟨hα0 j hji, hβ0 j hji⟩, hdb, hdr, hde, hdu, by rw [if_pos hopt]; exact hlam⟩
    · rw [if_neg hopt] at hc1 hc0
      have hde : rateOf M wOrd (witnessV m q i) (witnessO m q) = 0 := by
        have hnot : (witnessV m q i, witnessO m q) ∉ M.edges := fun hmem =>
          hopt (Finset.mem_filter.2 ⟨Finset.mem_univ _, hmem⟩)
        simp [rateOf, hnot]
      have hdu : rateOf M wOrd (witnessV m q i) (witnessU m q) = 0 := by
        have := hdC i; linarith
      have hdb : rateOf M wOrd (witnessW m q i) (witnessU m q) = 0 := by
        rw [hde] at hc1; linarith
      have hdr : rateOf M wOrd (witnessW m q i) (witnessV m q i) = 0 := by linarith
      have hlam : lam i = 0 := if_neg hopt
      exact ⟨fun j hji => ⟨hα0 j hji, hβ0 j hji⟩, hdb, hdr, hde, hdu,
        by rw [if_neg hopt]; simp [hlam]⟩
  exact ⟨hda, hdρ, hdB, hdC, hNO_eq, hWi_col_snd, hstepC⟩

/-- **Core algebraic theorem (Sections 4–5):** `K₀` has trivial right kernel over `ℚ`. -/
theorem witK0_mulVec_inj (w : Option (witnessModel m hm ver q omitOpt skipCross).edges → ℚ)
    (hw : (witK0 m hm ver q omitOpt skipCross).mulVec w = 0) : w = 0 := by
  let M := witnessModel m hm ver q omitOpt skipCross
  have hloop := witnessModel_loopless_all m hm ver q omitOpt skipCross
  let wOrd : Option M.edges → ℚ := fun v =>
    if v ∈ witOptCols m hm ver q omitOpt skipCross then 0 else w v
  let lam : Fin m → ℚ := fun i =>
    if i ∈ witOptSet m hm ver q omitOpt skipCross then
      w (witREdge m hm ver q omitOpt skipCross i)
    else 0
  let r := dualVec (witBase m hm ver q omitOpt skipCross 0) wOrd
  have hrfst : ∀ u v, TrivSqZeroExt.fst (rateOf M r u v) =
      rateOf M (witBase m hm ver q omitOpt skipCross 0) u v := fun u v => by
    by_cases hmem : (u, v) ∈ M.edges <;> simp [rateOf, hmem, r]
  have hrsnd : ∀ u v, TrivSqZeroExt.snd (rateOf M r u v) = rateOf M wOrd u v := fun u v => by
    by_cases hmem : (u, v) ∈ M.edges <;> simp [rateOf, hmem, r]
  obtain ⟨hNU_eq, hNW_eq, hD_eq⟩ := witK0_polySnd_eqs m hm ver q omitOpt skipCross w hw
  obtain ⟨hda, hdρ, hdB, hdC, hNO_eq, hWi_col_snd, hstepC⟩ :=
    witK0_stepABC m hm ver q omitOpt skipCross w hw
  -- === STEP D: Column `O` kills `δf_j (j>0)`, `δη_j (j>0)`, `δh`, `δg`, `δf_0`, branch-0 rates ===
  have hColO := congrArg polySnd (col_eq_adjugate M hloop r (witnessO m q))
  rw [show M.output = witnessO m q from rfl, ite_eq_left rfl,
    map_sub, polySnd_mul, polySnd_finset_sum] at hColO
  -- Compute `polySnd (numPoly M r (branchStart m hm q))` via `chain_prop_any`
  have hP_prop : witP0 m q * polySnd (numPoly M r (branchStart m hm q)) =
      Polynomial.C ((witP0 m q).eval 0) * polySnd (numPoly M r (witnessW m q ⟨0, hm⟩)) := by
    have hcp := congrArg polySnd (chain_prop_any m hm ver q omitOpt skipCross r)
    rw [polySnd_mul, polySnd_mul] at hcp
    have hP_fst : polyFst (∏ ℓ : Fin q, (Polynomial.X +
        Polynomial.C (rateOf M r (witnessP m q ℓ) (chainNext m hm q ℓ)))) = witP0 m q := by
      rw [map_prod]; unfold witP0
      exact Finset.prod_congr rfl fun ℓ _ => by
        rw [map_add, polyFst_X, polyFst_C, hrfst, rateOf_witBase_P]
    have hP_snd : polySnd (∏ ℓ : Fin q, (Polynomial.X +
        Polynomial.C (rateOf M r (witnessP m q ℓ) (chainNext m hm q ℓ)))) = 0 := by
      rw [polySnd_prod]
      refine Finset.sum_eq_zero fun ℓ _ => by
        rw [map_add, polySnd_X, zero_add, polySnd_C, hrsnd, hdρ ℓ, map_zero, zero_mul]
    have hP0_fst : polyFst (Polynomial.C (∏ ℓ : Fin q,
        rateOf M r (witnessP m q ℓ) (chainNext m hm q ℓ))) = Polynomial.C ((witP0 m q).eval 0) := by
      rw [polyFst_C]
      change Polynomial.C ((TrivSqZeroExt.fstHom ℚ ℚ ℚ) (∏ ℓ : Fin q,
        rateOf M r (witnessP m q ℓ) (chainNext m hm q ℓ))) = _
      rw [map_prod]; congr 1; unfold witP0; rw [Polynomial.eval_prod]
      exact Finset.prod_congr rfl fun ℓ _ => by
        change TrivSqZeroExt.fst (rateOf M r (witnessP m q ℓ) (chainNext m hm q ℓ)) = _
        rw [hrfst, rateOf_witBase_P]; simp
    have hP0_snd : polySnd (Polynomial.C (∏ ℓ : Fin q,
        rateOf M r (witnessP m q ℓ) (chainNext m hm q ℓ))) = 0 := by
      rw [polySnd_C]
      have h0 : TrivSqZeroExt.snd (∏ ℓ : Fin q,
          rateOf M r (witnessP m q ℓ) (chainNext m hm q ℓ)) = 0 := by
        have hℓ0 : ∀ ℓ : Fin q, TrivSqZeroExt.snd (rateOf M r (witnessP m q ℓ)
            (chainNext m hm q ℓ)) = 0 := fun ℓ => by rw [hrsnd, hdρ ℓ]
        clear hcp hP_fst hP_snd hP0_fst
        induction (Finset.univ : Finset (Fin q)) using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, DualNumber.snd_mul, ih, hℓ0 a, mul_zero, zero_mul, add_zero]
      rw [h0, map_zero]
    rw [hP_fst, hP_snd, hP0_fst, hP0_snd, zero_mul, add_zero, zero_mul, add_zero] at hcp
    exact hcp
  -- Abbreviations for column `O` rates and variations
  let g0 : ℚ := match ver with | .A => 0 | .B => 1
  let dg : ℚ := rateOf M wOrd (witnessO m q) (witnessU m q)
  let df0 : ℚ := rateOf M wOrd (witnessO m q) (branchStart m hm q)
  let df : Fin m → ℚ := fun j => rateOf M wOrd (witnessO m q) (witnessW m q j)
  let R0 : ℚ := g0 + 2 * (m : ℚ)
  let dR : ℚ := dg + df0 + ∑ j ∈ Finset.univ.filter (fun j : Fin m => 0 < j.1), df j
  -- Evaluate the column-`O` outgoing-edge sums
  have hO_sum_gen : ∀ (f : Fin (2 * m + 2 + q) → Polynomial ℚ),
      (∀ w, (witnessO m q, w) ∉ M.edges → f w = 0) →
      ∑ w ∈ Finset.univ.erase (witnessO m q), f w =
        (if ver = .B then f (witnessU m q) else 0) + f (branchStart m hm q) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin m => 0 < j.1), f (witnessW m q j) := by
    intro f hf
    let sWpos : Finset (Fin (2 * m + 2 + q)) :=
      (Finset.univ.filter fun j : Fin m => 0 < j.1).image (witnessW m q)
    have hbs_ne_O : branchStart m hm q ≠ witnessO m q := by
      cases q with
      | zero => exact (witnessO_ne_W m 0 _).symm
      | succ q' => exact (witnessO_ne_P m _ _).symm
    have hbs_ne_U : branchStart m hm q ≠ witnessU m q := by
      cases q with
      | zero => exact (witnessU_ne_W m 0 _).symm
      | succ q' => exact (witnessU_ne_P m _ _).symm
    have hbs_not_Wpos : branchStart m hm q ∉ sWpos := by
      simp only [sWpos, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      rintro ⟨j, hj, hEq⟩
      cases q with
      | zero => have := congrArg Fin.val (witnessW_inj m 0 hEq); dsimp at this; omega
      | succ q' => exact witnessW_ne_P m (q' + 1) j ⟨0, Nat.zero_lt_succ q'⟩ hEq
    have hU_not : witnessU m q ∉ insert (branchStart m hm q) sWpos := by
      simp only [sWpos, Finset.mem_insert, Finset.mem_image]
      rintro (h | ⟨j, -, h⟩)
      · exact hbs_ne_U h.symm
      · exact witnessU_ne_W m q j h.symm
    have hsub : insert (witnessU m q) (insert (branchStart m hm q) sWpos) ⊆
        Finset.univ.erase (witnessO m q) := by
      intro w hw
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      simp only [Finset.mem_insert, sWpos, Finset.mem_image] at hw
      rcases hw with rfl | rfl | ⟨j, -, rfl⟩
      · exact witnessU_ne_O m q
      · exact hbs_ne_O
      · exact (witnessO_ne_W m q j).symm
    rw [← Finset.sum_subset hsub (fun w _ hwnot => hf w (by
      rw [witness_mem_edges_O]
      rintro (rfl | ⟨-, rfl⟩ | ⟨j, hj, rfl⟩)
      · exact hwnot (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      · exact hwnot (Finset.mem_insert_self _ _)
      · exact hwnot (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩, rfl⟩)))))]
    rw [Finset.sum_insert hU_not, Finset.sum_insert hbs_not_Wpos,
      Finset.sum_image (fun a _ b _ h => witnessW_inj m q h)]
    cases ver with
    | A =>
      have hnotU : (witnessO m q, witnessU m q) ∉
          (witnessModel m hm .A q omitOpt skipCross).edges := by
        rw [witness_mem_edges_O]
        rintro (h1 | ⟨h2, -⟩ | ⟨j, -, h3⟩)
        · exact hbs_ne_U h1.symm
        · cases h2
        · exact witnessU_ne_W m q j h3
      rw [if_neg (by decide), hf _ hnotU]; ring
    | B => rw [if_pos rfl]; ring
  have hO_R0 : ∑ w ∈ Finset.univ.erase (witnessO m q),
      rateOf M (witBase m hm ver q omitOpt skipCross 0) (witnessO m q) w = R0 := by
    have h1 := hO_sum_gen (fun w => Polynomial.C
        (rateOf M (witBase m hm ver q omitOpt skipCross 0) (witnessO m q) w))
      (fun w hw => by simp [rateOf, hw])
    rw [← map_sum] at h1
    have hcard : (Finset.univ.filter fun j : Fin m => 0 < j.1).card = m - 1 := by
      have heq : Finset.univ.filter (fun j : Fin m => 0 < j.1) =
          Finset.univ.erase (⟨0, hm⟩ : Fin m) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
          and_true, ne_eq, Fin.ext_iff]
        omega
      rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hsum2 : ∑ j ∈ Finset.univ.filter (fun j : Fin m => 0 < j.1),
        Polynomial.C (rateOf M (witBase m hm ver q omitOpt skipCross 0) (witnessO m q)
          (witnessW m q j)) = Polynomial.C (2 * ((m - 1 : ℕ) : ℚ)) := by
      rw [Finset.sum_congr rfl (fun j hj => by
        rw [rateOf_witBase_O_Wi m hm ver q omitOpt skipCross 0 j (Finset.mem_filter.1 hj).2])]
      rw [Finset.sum_const, hcard, nsmul_eq_mul, ← map_natCast Polynomial.C, ← map_mul Polynomial.C]
      ring_nf
    rw [hsum2, rateOf_witBase_O_branchStart, rateOf_witBase_OU] at h1
    have hcast : ((m - 1 : ℕ) : ℚ) = (m : ℚ) - 1 := Nat.cast_sub hm
    apply Polynomial.C_injective
    rw [h1, hcast]
    cases ver <;> simp [g0, R0] <;> ring
  have hO_dR : ∑ w ∈ Finset.univ.erase (witnessO m q), rateOf M wOrd (witnessO m q) w = dR := by
    have h1 := hO_sum_gen (fun w => Polynomial.C (rateOf M wOrd (witnessO m q) w))
      (fun w hw => by simp [rateOf, hw])
    rw [← map_sum] at h1
    apply Polynomial.C_injective
    rw [h1]
    have hdgA : ver = .A → dg = 0 := fun hA => by
      have hnot : (witnessO m q, witnessU m q) ∉ M.edges := by
        dsimp only [M]; rw [hA, witness_mem_edges_O]
        rintro (h1 | ⟨h2, -⟩ | ⟨j, -, h3⟩)
        · cases q with
          | zero => exact (witnessU_ne_W m 0 _).symm h1.symm
          | succ q' => exact (witnessU_ne_P m _ _).symm h1.symm
        · cases h2
        · exact witnessU_ne_W m q j h3
      simp [dg, rateOf, hnot]
    cases ver with
    | A => simp [dR, hdgA rfl, df0, df, map_add, map_sum]
    | B => simp [dR, dg, df0, df, map_add, map_sum]
  -- Simplify `hColO` and multiply by `(z + B_0) * P_0(z)`
  have hleakO : (if witnessO m q = M.leak then r none else 0) = 0 :=
    if_neg (witnessU_ne_O m q).symm
  have hO_fst : polyFst (Polynomial.X + Polynomial.C
      ((∑ w ∈ Finset.univ.erase (witnessO m q), rateOf M r (witnessO m q) w) +
        if witnessO m q = M.leak then r none else 0)) = Polynomial.X + Polynomial.C R0 := by
    rw [hleakO, add_zero, map_add, polyFst_X, polyFst_C, TrivSqZeroExt.fst_sum]
    simp only [hrfst, hO_R0]
  have hO_snd : polySnd (Polynomial.X + Polynomial.C
      ((∑ w ∈ Finset.univ.erase (witnessO m q), rateOf M r (witnessO m q) w) +
        if witnessO m q = M.leak then r none else 0)) = Polynomial.C dR := by
    rw [hleakO, add_zero, map_add, polySnd_X, zero_add, polySnd_C, TrivSqZeroExt.snd_sum]
    simp only [hrsnd, hO_dR]
  have hO_sumN : ∑ w ∈ Finset.univ.erase (witnessO m q),
      polySnd (Polynomial.C (rateOf M r (witnessO m q) w) * numPoly M r w) =
      Polynomial.C dg * witQ0 m q +
      (Polynomial.C 2 * polySnd (numPoly M r (branchStart m hm q)) +
        Polynomial.C df0 * numPoly M (witBase m hm ver q omitOpt skipCross 0) (branchStart m hm q)) +
      ∑ j ∈ Finset.univ.filter (fun j : Fin m => 0 < j.1),
        (Polynomial.C 2 * (-Polynomial.C (lam j * ((2 * j.1 + 2 : ℕ) : ℚ)) * witQ0ExBC m q j) +
          Polynomial.C (df j) * (witL0 m hm ver q omitOpt skipCross j 0 * witQ0ExBC m q j)) := by
    rw [hO_sum_gen _ (fun w hw => by simp [rateOf, hw])]
    have hUterm : (if ver = .B then polySnd (Polynomial.C (rateOf M r (witnessO m q) (witnessU m q)) *
        numPoly M r (witnessU m q)) else 0) = Polynomial.C dg * witQ0 m q := by
      by_cases hv : ver = .B
      · rw [ite_eq_left hv, polySnd_mul, hNU_eq, mul_zero, zero_add, polySnd_C, hrsnd,
          polyFst_numPoly, numPoly_witBase_U]
      · have hvA : ver = .A := by cases ver <;> simp_all
        rw [ite_eq_right hv]
        have hnot : (witnessO m q, witnessU m q) ∉ M.edges := by
          dsimp only [M]; rw [hvA, witness_mem_edges_O]
          rintro (h1 | ⟨h2, -⟩ | ⟨j, -, h3⟩)
          · cases q with
            | zero => exact (witnessU_ne_W m 0 _).symm h1.symm
            | succ q' => exact (witnessU_ne_P m _ _).symm h1.symm
          · cases h2
          · exact witnessU_ne_W m q j h3
        simp [dg, rateOf, hnot]
    rw [hUterm]
    congr 1
    · congr 1
      rw [polySnd_mul, polyFst_C, polySnd_C, hrfst, hrsnd, rateOf_witBase_O_branchStart,
        polyFst_numPoly]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hjpos := (Finset.mem_filter.1 hj).2
      rw [polySnd_mul, polyFst_C, polySnd_C, hrfst, hrsnd,
        rateOf_witBase_O_Wi m hm ver q omitOpt skipCross 0 j hjpos, hNW_eq j hjpos,
        polyFst_numPoly, numPoly_witBase_W]
  rw [hO_fst, hO_snd, hNO_eq, polyFst_numPoly, numPoly_witBase_O, hO_sumN, hD_eq] at hColO
  -- Notice the `∑_{j>0} lam j` terms cancel identically between LHS and RHS!
  have hColO_clean :
      ((Polynomial.X + Polynomial.C R0) * (Polynomial.C (wOrd none) * witQ0 m q) +
        Polynomial.C dR * ((Polynomial.X + Polynomial.C 1) * witQ0 m q) -
        Polynomial.C dg * witQ0 m q) -
      (Polynomial.C 2 * polySnd (numPoly M r (branchStart m hm q)) +
        Polynomial.C df0 * numPoly M (witBase m hm ver q omitOpt skipCross 0) (branchStart m hm q)) -
      (∑ j ∈ Finset.univ.filter (fun j : Fin m => 0 < j.1),
        Polynomial.C (df j) * (witL0 m hm ver q omitOpt skipCross j 0 * witQ0ExBC m q j)) =
      Polynomial.C (lam ⟨0, hm⟩ * (2 * (witP0 m q).eval 0 * 2)) *
        (witQBEx m ⟨0, hm⟩ * witQCEx m ⟨0, hm⟩) := by
    have hsplit : ∑ j ∈ Finset.univ.filter (fun j : Fin m => 0 < j.1),
        (Polynomial.C 2 * (-Polynomial.C (lam j * ((2 * j.1 + 2 : ℕ) : ℚ)) * witQ0ExBC m q j) +
          Polynomial.C (df j) * (witL0 m hm ver q omitOpt skipCross j 0 * witQ0ExBC m q j)) =
        -(∑ j ∈ Finset.univ.filter (fun j : Fin m => 0 < j.1),
            Polynomial.C (lam j * (2 * ((2 * j.1 + 2 : ℕ) : ℚ))) * witQ0ExBC m q j) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin m => 0 < j.1),
          Polynomial.C (df j) * (witL0 m hm ver q omitOpt skipCross j 0 * witQ0ExBC m q j) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by simp only [map_mul, map_ofNat]; ring
    rw [hsplit] at hColO
    simp only [add_zero] at hColO
    linear_combination hColO
  -- Multiply by `(X + B_0) * witP0 m q` and substitute `hP_prop` and `hWi_col_snd 0`!
  have hW0_sum : ∑ w ∈ ((Finset.univ.erase (witnessW m q ⟨0, hm⟩)).erase (witnessU m q)).erase
      (witnessV m q ⟨0, hm⟩), Polynomial.C (rateOf M wOrd (witnessW m q ⟨0, hm⟩) w) *
        numPoly M (witBase m hm ver q omitOpt skipCross 0) w =
      ∑ j ∈ Finset.univ.filter (fun j : Fin m => 0 < j.1),
        Polynomial.C (rateOf M wOrd (witnessW m q ⟨0, hm⟩) (witnessV m q j)) *
          ((Polynomial.C (if j ∈ witOptSet m hm ver q omitOpt skipCross then (1 / 2 : ℚ) else 0) *
              Polynomial.X + Polynomial.C ((2 * j.1 + 4 : ℕ) : ℚ)) * witQ0ExC m q j) := by
    let sVpos : Finset (Fin (2 * m + 2 + q)) :=
      (Finset.univ.filter fun j : Fin m => 0 < j.1).image (witnessV m q)
    have hsub : sVpos ⊆ ((Finset.univ.erase (witnessW m q ⟨0, hm⟩)).erase (witnessU m q)).erase
        (witnessV m q ⟨0, hm⟩) := by
      intro w hw
      simp only [sVpos, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, and_true] at hw ⊢
      rcases hw with ⟨j, hj, rfl⟩
      exact ⟨fun h => by have := congrArg Fin.val (witnessV_inj m q h); dsimp at this; omega,
        (witnessU_ne_V m q j).symm, (witnessW_ne_V m q ⟨0, hm⟩ j).symm⟩
    rw [← Finset.sum_subset hsub (fun w hw hnot => by
      have hnotE : (witnessW m q ⟨0, hm⟩, w) ∉ M.edges := by
        rw [witness_mem_edges_W0]
        rintro (rfl | ⟨j, rfl⟩)
        · exact Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw) rfl
        · by_cases hj : 0 < j.1
          · exact hnot (Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩, rfl⟩)
          · have hj0 : j = ⟨0, hm⟩ := Fin.ext (by show j.1 = 0; omega)
            rw [hj0] at hw; exact Finset.ne_of_mem_erase hw rfl
      simp [rateOf, hnotE])]
    rw [Finset.sum_image (fun a _ b _ h => witnessV_inj m q h)]
    refine Finset.sum_congr rfl fun j _ => by rw [numPoly_witBase_V]; simp
  have hMaster :
      (Polynomial.X + Polynomial.C ((2 * (0 : ℕ) + 3 : ℕ) : ℚ)) * witP0 m q *
        ((Polynomial.X + Polynomial.C R0) * (Polynomial.C (wOrd none) * witQ0 m q) +
          Polynomial.C dR * ((Polynomial.X + Polynomial.C 1) * witQ0 m q) -
          Polynomial.C dg * witQ0 m q) -
      Polynomial.C ((witP0 m q).eval 0) *
        (Polynomial.C 2 *
          ((Polynomial.C (rateOf M wOrd (witnessW m q ⟨0, hm⟩) (witnessU m q)) *
              (Polynomial.X + Polynomial.C ((2 * (0 : ℕ) + 4 : ℕ) : ℚ)) +
            Polynomial.C (rateOf M wOrd (witnessW m q ⟨0, hm⟩) (witnessV m q ⟨0, hm⟩)) *
              (Polynomial.C (if (⟨0, hm⟩ : Fin m) ∈ witOptSet m hm ver q omitOpt skipCross
                  then (1 / 2 : ℚ) else 0) *
                Polynomial.X + Polynomial.C ((2 * (0 : ℕ) + 4 : ℕ) : ℚ)) +
            Polynomial.C ((2 * (0 : ℕ) + 2 : ℕ) : ℚ) *
              (Polynomial.C (rateOf M wOrd (witnessV m q ⟨0, hm⟩) (witnessO m q)) * Polynomial.X +
                Polynomial.C ((if (⟨0, hm⟩ : Fin m) ∈ witOptSet m hm ver q omitOpt skipCross
                    then (1 / 2 : ℚ) else 0) * wOrd none))) * witQ0ExC m q ⟨0, hm⟩ +
          ∑ j ∈ Finset.univ.filter (fun j : Fin m => 0 < j.1),
            Polynomial.C (rateOf M wOrd (witnessW m q ⟨0, hm⟩) (witnessV m q j)) *
              ((Polynomial.C (if j ∈ witOptSet m hm ver q omitOpt skipCross then (1 / 2 : ℚ) else 0) *
                  Polynomial.X + Polynomial.C ((2 * j.1 + 4 : ℕ) : ℚ)) * witQ0ExC m q j)) +
        Polynomial.C df0 * (witL0 m hm ver q omitOpt skipCross ⟨0, hm⟩ 0 * witQ0ExC m q ⟨0, hm⟩)) -
      (Polynomial.X + Polynomial.C ((2 * (0 : ℕ) + 3 : ℕ) : ℚ)) * witP0 m q *
        (∑ j ∈ Finset.univ.filter (fun j : Fin m => 0 < j.1),
          Polynomial.C (df j) * (witL0 m hm ver q omitOpt skipCross j 0 * witQ0ExBC m q j)) =
      Polynomial.C (lam ⟨0, hm⟩ * (2 * (witP0 m q).eval 0 * 2)) * witQ0ExC m q ⟨0, hm⟩ := by
    have hmul := congrArg (fun p => (Polynomial.X + Polynomial.C ((2 * (0 : ℕ) + 3 : ℕ) : ℚ)) *
        witP0 m q * p) hColO_clean
    have hW0 := hWi_col_snd ⟨0, hm⟩
    rw [hW0_sum] at hW0
    have hbs := numPoly_witBase_branchStart m hm ver q omitOpt skipCross 0
    have hRHS : (Polynomial.X + Polynomial.C ((2 * (0 : ℕ) + 3 : ℕ) : ℚ)) * witP0 m q *
        (Polynomial.C (lam ⟨0, hm⟩ * (2 * (witP0 m q).eval 0 * 2)) *
          (witQBEx m ⟨0, hm⟩ * witQCEx m ⟨0, hm⟩)) =
        Polynomial.C (lam ⟨0, hm⟩ * (2 * (witP0 m q).eval 0 * 2)) * witQ0ExC m q ⟨0, hm⟩ := by
      rw [witQ0ExC_eq_mul_exBC m q ⟨0, hm⟩]; unfold witQ0ExBC; ring
    have hB0_eq : (Polynomial.X + Polynomial.C ((2 * (0 : ℕ) + 3 : ℕ) : ℚ)) * witP0 m q *
        (Polynomial.C 2 * polySnd (numPoly M r (branchStart m hm q)) +
          Polynomial.C df0 * numPoly M (witBase m hm ver q omitOpt skipCross 0) (branchStart m hm q)) =
        Polynomial.C ((witP0 m q).eval 0) *
          (Polynomial.C 2 * ((Polynomial.X + Polynomial.C ((2 * (0 : ℕ) + 3 : ℕ) : ℚ)) *
              polySnd (numPoly M r (witnessW m q ⟨0, hm⟩))) +
            Polynomial.C df0 * (witL0 m hm ver q omitOpt skipCross ⟨0, hm⟩ 0 *
              witQ0ExC m q ⟨0, hm⟩)) := by
      have h1 : (Polynomial.X + Polynomial.C ((2 * (0 : ℕ) + 3 : ℕ) : ℚ)) * witP0 m q *
          (Polynomial.C 2 * polySnd (numPoly M r (branchStart m hm q))) =
          Polynomial.C ((witP0 m q).eval 0) * (Polynomial.C 2 *
            ((Polynomial.X + Polynomial.C ((2 * (0 : ℕ) + 3 : ℕ) : ℚ)) *
              polySnd (numPoly M r (witnessW m q ⟨0, hm⟩)))) := by
        calc _ = Polynomial.C 2 * (Polynomial.X + Polynomial.C ((2 * (0 : ℕ) + 3 : ℕ) : ℚ)) *
              (witP0 m q * polySnd (numPoly M r (branchStart m hm q))) := by ring
          _ = Polynomial.C 2 * (Polynomial.X + Polynomial.C ((2 * (0 : ℕ) + 3 : ℕ) : ℚ)) *
              (Polynomial.C ((witP0 m q).eval 0) *
                polySnd (numPoly M r (witnessW m q ⟨0, hm⟩))) := by rw [hP_prop]
          _ = _ := by ring
      have h2 : (Polynomial.X + Polynomial.C ((2 * (0 : ℕ) + 3 : ℕ) : ℚ)) * witP0 m q *
          (Polynomial.C df0 * numPoly M (witBase m hm ver q omitOpt skipCross 0)
            (branchStart m hm q)) =
          Polynomial.C ((witP0 m q).eval 0) * (Polynomial.C df0 *
            (witL0 m hm ver q omitOpt skipCross ⟨0, hm⟩ 0 * witQ0ExC m q ⟨0, hm⟩)) := by
        calc _ = Polynomial.C df0 * (Polynomial.X + Polynomial.C ((2 * (0 : ℕ) + 3 : ℕ) : ℚ)) *
              (witP0 m q * numPoly M (witBase m hm ver q omitOpt skipCross 0)
                (branchStart m hm q)) := by ring
          _ = Polynomial.C df0 * (Polynomial.X + Polynomial.C ((2 * (0 : ℕ) + 3 : ℕ) : ℚ)) *
              (Polynomial.C ((witP0 m q).eval 0) *
                (witL0 m hm ver q omitOpt skipCross ⟨0, hm⟩ 0 * witQ0ExBC m q ⟨0, hm⟩)) := by
                rw [hbs]
          _ = _ := by rw [witQ0ExC_eq_mul_exBC m q ⟨0, hm⟩]; ring
      rw [mul_add, h1, h2, mul_add]
    rw [mul_sub, mul_sub, hB0_eq, hW0, hRHS] at hmul
    exact hmul
  -- 1. Evaluate `hMaster` at `-B_j` (`j > 0`) to kill `df j`!
  have hdf_pos : ∀ j : Fin m, 0 < j.1 → df j = 0 := by
    intro j hj
    have hev := congrArg (Polynomial.eval (-((2 * j.1 + 3 : ℕ) : ℚ))) hMaster
    have hQB_0 : Polynomial.eval (-((2 * j.1 + 3 : ℕ) : ℚ)) (witQB m) = 0 := by
      rw [witQB_eq_mul_ex m j, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C, neg_add_cancel, zero_mul]
    have hQ0_0 : Polynomial.eval (-((2 * j.1 + 3 : ℕ) : ℚ)) (witQ0 m q) = 0 := by
      simp only [witQ0, Polynomial.eval_mul, hQB_0, mul_zero, zero_mul]
    have hQ0C_0 : ∀ k : Fin m, Polynomial.eval (-((2 * j.1 + 3 : ℕ) : ℚ)) (witQ0ExC m q k) = 0 :=
      fun k => by simp only [witQ0ExC, Polynomial.eval_mul, hQB_0, mul_zero, zero_mul]
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_finset_sum, hQ0_0, hQ0C_0, mul_zero, zero_mul, Finset.sum_const_zero,
      add_zero, sub_zero, zero_sub, neg_eq_zero] at hev
    rw [Finset.sum_eq_single j] at hev
    · have hneB0 : Polynomial.eval (-((2 * j.1 + 3 : ℕ) : ℚ)) Polynomial.X +
          ((2 * (0 : ℕ) + 3 : ℕ) : ℚ) ≠ 0 := by
        simpa only [Polynomial.eval_add, Polynomial.eval_C] using
          (eval_neg_nat_X_add_C (2 * j.1 + 3) (2 * 0 + 3)).2 (by omega)
      have hneP0 : Polynomial.eval (-((2 * j.1 + 3 : ℕ) : ℚ)) (witP0 m q) ≠ 0 :=
        eval_prod_X_add_C_ne_zero _ _ _ fun ℓ _ => by have := j.2; omega
      have hneL : Polynomial.eval (-((2 * j.1 + 3 : ℕ) : ℚ))
          (witL0 m hm ver q omitOpt skipCross j 0) ≠ 0 :=
        witL0_eval_negB_ne_zero m hm ver q omitOpt skipCross j
      have hneBC := witQ0ExBC_eval_negB_ne_zero m q j
      exact (mul_eq_zero.1 ((mul_eq_zero.1 hev).resolve_left (mul_ne_zero hneB0 hneP0))).resolve_right
        (mul_ne_zero hneL hneBC)
    · intro k _ hkj
      have hmem : j ∈ Finset.univ.erase k := Finset.mem_erase.2 ⟨hkj.symm, Finset.mem_univ _⟩
      have h0' : Polynomial.eval (-((2 * j.1 + 3 : ℕ) : ℚ)) (witQBEx m k) = 0 := by
        unfold witQBEx
        rw [← Finset.mul_prod_erase _ _ hmem, Polynomial.eval_mul, Polynomial.eval_add,
          Polynomial.eval_X, Polynomial.eval_C, neg_add_cancel, zero_mul]
      simp only [witQ0ExBC, Polynomial.eval_mul, h0', mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩) h
  -- 2. Evaluate `hMaster` at `-C_j` (`j > 0`) to kill `η_j = rateOf wOrd (W 0) (V j)`!
  have hη_pos : ∀ j : Fin m, 0 < j.1 →
      rateOf M wOrd (witnessW m q ⟨0, hm⟩) (witnessV m q j) = 0 := by
    intro j hj
    have hev := congrArg (Polynomial.eval (-((2 * j.1 + 4 : ℕ) : ℚ))) hMaster
    have hQC_0 : Polynomial.eval (-((2 * j.1 + 4 : ℕ) : ℚ)) (witQC m) = 0 := by
      rw [witQC_eq_mul_ex m j, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C, neg_add_cancel, zero_mul]
    have hQ0_0 : Polynomial.eval (-((2 * j.1 + 4 : ℕ) : ℚ)) (witQ0 m q) = 0 := by
      simp only [witQ0, Polynomial.eval_mul, hQC_0, mul_zero]
    have hQ0C0 : Polynomial.eval (-((2 * j.1 + 4 : ℕ) : ℚ)) (witQ0ExC m q ⟨0, hm⟩) = 0 := by
      have hmem : j ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m) :=
        Finset.mem_erase.2 ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩
      unfold witQ0ExC witQCEx
      rw [← Finset.mul_prod_erase _ _ hmem, Polynomial.eval_mul, Polynomial.eval_mul,
        Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
        neg_add_cancel, zero_mul, mul_zero]
    have hsumdf : ∑ k ∈ Finset.univ.filter (fun k : Fin m => 0 < k.1),
        df k * (Polynomial.eval (-((2 * j.1 + 4 : ℕ) : ℚ))
            (witL0 m hm ver q omitOpt skipCross k 0) *
          Polynomial.eval (-((2 * j.1 + 4 : ℕ) : ℚ)) (witQ0ExBC m q k)) = 0 :=
      Finset.sum_eq_zero fun k hk => by rw [hdf_pos k (Finset.mem_filter.1 hk).2, zero_mul]
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_finset_sum, hQ0_0, hQ0C0, mul_zero, zero_mul, add_zero, zero_add,
      sub_zero, zero_sub] at hev
    rw [hsumdf, mul_zero, sub_zero, neg_eq_zero] at hev
    rw [Finset.sum_eq_single j] at hev
    · have hneP := witP0_eval_zero_ne_zero m q
      have hne1 : (if j ∈ witOptSet m hm ver q omitOpt skipCross then (1 / 2 : ℚ) else 0) *
          Polynomial.eval (-((2 * j.1 + 4 : ℕ) : ℚ)) Polynomial.X +
          ((2 * j.1 + 4 : ℕ) : ℚ) ≠ 0 := by
        rw [Polynomial.eval_X]
        split_ifs <;> (push_cast; have : (0 : ℚ) ≤ (j.1 : ℚ) := Nat.cast_nonneg _; linarith)
      have hne2 := witQ0ExC_eval_ne_zero m q j
      have h3 := (mul_eq_zero.1 ((mul_eq_zero.1 hev).resolve_left hneP)).resolve_left (by norm_num)
      exact (mul_eq_zero.1 h3).resolve_right (mul_ne_zero hne1 hne2)
    · intro k _ hkj
      have hmem : j ∈ Finset.univ.erase k := Finset.mem_erase.2 ⟨hkj.symm, Finset.mem_univ _⟩
      have h0' : Polynomial.eval (-((2 * j.1 + 4 : ℕ) : ℚ)) (witQCEx m k) = 0 := by
        unfold witQCEx
        rw [← Finset.mul_prod_erase _ _ hmem, Polynomial.eval_mul, Polynomial.eval_add,
          Polynomial.eval_X, Polynomial.eval_C, neg_add_cancel, zero_mul]
      simp only [witQ0ExC, Polynomial.eval_mul, h0', mul_zero]
    · intro h; exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩) h
  -- 3. Now cancel `witQ0ExC m q 0` and separate degrees `≥ 2` vs `≤ 1` on branch 0!
  have hdR_eq : dR = dg + df0 := by
    dsimp only [dR]
    rw [Finset.sum_eq_zero (fun j hj => hdf_pos j (Finset.mem_filter.1 hj).2), add_zero]
  have hbr0_sum : rateOf M wOrd (witnessW m q ⟨0, hm⟩) (witnessU m q) +
      rateOf M wOrd (witnessW m q ⟨0, hm⟩) (witnessV m q ⟨0, hm⟩) = 0 := by
    have hB := hdB ⟨0, hm⟩
    have hU : witnessU m q ∈ Finset.univ.erase (witnessW m q ⟨0, hm⟩) :=
      Finset.mem_erase.2 ⟨witnessU_ne_W m q _, Finset.mem_univ _⟩
    have hV : witnessV m q ⟨0, hm⟩ ∈ (Finset.univ.erase (witnessW m q ⟨0, hm⟩)).erase (witnessU m q) :=
      Finset.mem_erase.2 ⟨(witnessU_ne_V m q _).symm,
        Finset.mem_erase.2 ⟨(witnessW_ne_V m q _ _).symm, Finset.mem_univ _⟩⟩
    rw [← Finset.add_sum_erase _ _ hU, ← Finset.add_sum_erase _ _ hV] at hB
    have hrest0 : ∑ w ∈ ((Finset.univ.erase (witnessW m q ⟨0, hm⟩)).erase (witnessU m q)).erase
        (witnessV m q ⟨0, hm⟩), rateOf M wOrd (witnessW m q ⟨0, hm⟩) w = 0 :=
      Finset.sum_eq_zero fun w hw => by
        by_cases hmem : (witnessW m q ⟨0, hm⟩, w) ∈ M.edges
        · rw [witness_mem_edges_W0] at hmem
          rcases hmem with rfl | ⟨j, rfl⟩
          · exact absurd rfl (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw))
          · by_cases hj : 0 < j.1
            · exact hη_pos j hj
            · have hj0 : j = ⟨0, hm⟩ := Fin.ext (by show j.1 = 0; omega)
              rw [hj0] at hw; exact absurd rfl (Finset.ne_of_mem_erase hw)
        · simp [rateOf, hmem]
    rw [hrest0, add_zero] at hB
    exact hB
  have hBranch0 :
      (Polynomial.X + Polynomial.C ((2 * (0 : ℕ) + 3 : ℕ) : ℚ)) *
        (Polynomial.X + Polynomial.C ((2 * (0 : ℕ) + 4 : ℕ) : ℚ)) * witP0 m q *
        ((Polynomial.X + Polynomial.C R0) * Polynomial.C (wOrd none) +
          Polynomial.C dR * (Polynomial.X + Polynomial.C 1) - Polynomial.C dg) =
      Polynomial.C ((witP0 m q).eval 0) *
        (Polynomial.C 2 *
          (Polynomial.C (rateOf M wOrd (witnessW m q ⟨0, hm⟩) (witnessU m q)) *
              (Polynomial.X + Polynomial.C ((2 * (0 : ℕ) + 4 : ℕ) : ℚ)) +
            Polynomial.C (rateOf M wOrd (witnessW m q ⟨0, hm⟩) (witnessV m q ⟨0, hm⟩)) *
              (Polynomial.C (if (⟨0, hm⟩ : Fin m) ∈ witOptSet m hm ver q omitOpt skipCross
                  then (1 / 2 : ℚ) else 0) *
                Polynomial.X + Polynomial.C ((2 * (0 : ℕ) + 4 : ℕ) : ℚ)) +
            Polynomial.C ((2 * (0 : ℕ) + 2 : ℕ) : ℚ) *
              (Polynomial.C (rateOf M wOrd (witnessV m q ⟨0, hm⟩) (witnessO m q)) * Polynomial.X +
                Polynomial.C ((if (⟨0, hm⟩ : Fin m) ∈ witOptSet m hm ver q omitOpt skipCross
                    then (1 / 2 : ℚ) else 0) * wOrd none))) +
          Polynomial.C df0 * witL0 m hm ver q omitOpt skipCross ⟨0, hm⟩ 0 +
          Polynomial.C (lam ⟨0, hm⟩ * 4)) := by
    have hsumdf0 : ∑ j ∈ Finset.univ.filter (fun j : Fin m => 0 < j.1),
        Polynomial.C (df j) * (witL0 m hm ver q omitOpt skipCross j 0 * witQ0ExBC m q j) = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [hdf_pos j (Finset.mem_filter.1 hj).2]; simp
    have hsumη0 : ∑ j ∈ Finset.univ.filter (fun j : Fin m => 0 < j.1),
        Polynomial.C (rateOf M wOrd (witnessW m q ⟨0, hm⟩) (witnessV m q j)) *
          ((Polynomial.C (if j ∈ witOptSet m hm ver q omitOpt skipCross then (1 / 2 : ℚ) else 0) *
              Polynomial.X + Polynomial.C ((2 * j.1 + 4 : ℕ) : ℚ)) * witQ0ExC m q j) = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [hη_pos j (Finset.mem_filter.1 hj).2]; simp
    rw [hsumdf0, hsumη0] at hMaster
    apply mul_right_cancel₀ (witQ0ExC_ne_zero m q ⟨0, hm⟩)
    have hfac : witQ0 m q = (Polynomial.X + Polynomial.C ((2 * (0 : ℕ) + 4 : ℕ) : ℚ)) *
        witQ0ExC m q ⟨0, hm⟩ := witQ0_eq_mul_exC m q ⟨0, hm⟩
    have hM' : (Polynomial.X + Polynomial.C ((2 * (0 : ℕ) + 3 : ℕ) : ℚ)) * witP0 m q *
        ((Polynomial.X + Polynomial.C R0) * (Polynomial.C (wOrd none) * witQ0 m q) +
          Polynomial.C dR * ((Polynomial.X + Polynomial.C 1) * witQ0 m q) -
          Polynomial.C dg * witQ0 m q) =
        Polynomial.C ((witP0 m q).eval 0) *
          (Polynomial.C 2 *
            ((Polynomial.C (rateOf M wOrd (witnessW m q ⟨0, hm⟩) (witnessU m q)) *
                (Polynomial.X + Polynomial.C ((2 * (0 : ℕ) + 4 : ℕ) : ℚ)) +
              Polynomial.C (rateOf M wOrd (witnessW m q ⟨0, hm⟩) (witnessV m q ⟨0, hm⟩)) *
                (Polynomial.C (if (⟨0, hm⟩ : Fin m) ∈ witOptSet m hm ver q omitOpt skipCross
                    then (1 / 2 : ℚ) else 0) *
                  Polynomial.X + Polynomial.C ((2 * (0 : ℕ) + 4 : ℕ) : ℚ)) +
              Polynomial.C ((2 * (0 : ℕ) + 2 : ℕ) : ℚ) *
                (Polynomial.C (rateOf M wOrd (witnessV m q ⟨0, hm⟩) (witnessO m q)) * Polynomial.X +
                  Polynomial.C ((if (⟨0, hm⟩ : Fin m) ∈ witOptSet m hm ver q omitOpt skipCross
                      then (1 / 2 : ℚ) else 0) * wOrd none))) * witQ0ExC m q ⟨0, hm⟩) +
          Polynomial.C df0 * (witL0 m hm ver q omitOpt skipCross ⟨0, hm⟩ 0 * witQ0ExC m q ⟨0, hm⟩)) +
        Polynomial.C (lam ⟨0, hm⟩ * (2 * (witP0 m q).eval 0 * 2)) * witQ0ExC m q ⟨0, hm⟩ := by
      linear_combination hMaster
    rw [hfac] at hM'
    calc _ = (Polynomial.X + Polynomial.C ((2 * (0 : ℕ) + 3 : ℕ) : ℚ)) * witP0 m q *
          ((Polynomial.X + Polynomial.C R0) *
              (Polynomial.C (wOrd none) *
                ((Polynomial.X + Polynomial.C ((2 * (0 : ℕ) + 4 : ℕ) : ℚ)) *
                  witQ0ExC m q ⟨0, hm⟩)) +
            Polynomial.C dR *
              ((Polynomial.X + Polynomial.C 1) *
                ((Polynomial.X + Polynomial.C ((2 * (0 : ℕ) + 4 : ℕ) : ℚ)) *
                  witQ0ExC m q ⟨0, hm⟩)) -
            Polynomial.C dg *
              ((Polynomial.X + Polynomial.C ((2 * (0 : ℕ) + 4 : ℕ) : ℚ)) *
                witQ0ExC m q ⟨0, hm⟩)) := by ring
      _ = _ := by
        rw [hM']
        simp only [map_mul, map_ofNat]
        ring
  -- Both sides of `hBranch0` MUST be zero (LHS has a monic factor of degree `q + 2 ≥ 2`, RHS has degree `≤ 1`)
  let S_lin : Polynomial ℚ :=
    (Polynomial.X + Polynomial.C R0) * Polynomial.C (wOrd none) +
      Polynomial.C dR * (Polynomial.X + Polynomial.C 1) - Polynomial.C dg
  have hS_zero : S_lin = 0 := by
    by_contra hSne
    let F_deg : Polynomial ℚ :=
      (Polynomial.X + Polynomial.C ((2 * (0 : ℕ) + 3 : ℕ) : ℚ)) *
        (Polynomial.X + Polynomial.C ((2 * (0 : ℕ) + 4 : ℕ) : ℚ)) * witP0 m q
    have hF_monic : F_deg.Monic :=
      ((Polynomial.monic_X_add_C _).mul (Polynomial.monic_X_add_C _)).mul
        (Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_add_C _)
    have hF_deg : 2 ≤ F_deg.natDegree := by
      have hm12 : ((Polynomial.X + Polynomial.C ((2 * (0 : ℕ) + 3 : ℕ) : ℚ)) *
          (Polynomial.X + Polynomial.C ((2 * (0 : ℕ) + 4 : ℕ) : ℚ))).Monic :=
        (Polynomial.monic_X_add_C _).mul (Polynomial.monic_X_add_C _)
      have hP_ne : witP0 m q ≠ 0 := fun h =>
        witP0_eval_zero_ne_zero m q (by rw [h, Polynomial.eval_zero])
      dsimp only [F_deg]
      rw [Polynomial.Monic.natDegree_mul' hm12 hP_ne,
        Polynomial.Monic.natDegree_mul' (Polynomial.monic_X_add_C _)
          (Polynomial.monic_X_add_C _).ne_zero,
        Polynomial.natDegree_X_add_C, Polynomial.natDegree_X_add_C]
      omega
    have hLHS_deg : 2 ≤ (F_deg * S_lin).natDegree := by
      rw [Polynomial.Monic.natDegree_mul' hF_monic hSne]; omega
    -- Show RHS has degree `≤ 1`, i.e. its `N`-th coeff is `0` for all `N ≥ 2`!
    have hRHS_coeff_all : ∀ N : ℕ, 2 ≤ N → (F_deg * S_lin).coeff N = 0 := by
      intro N hN2
      rw [show F_deg * S_lin = _ from hBranch0]
      have hX0 : (Polynomial.X : Polynomial ℚ).coeff N = 0 := by
        rw [Polynomial.coeff_X, ite_eq_right (by omega)]
      have hC0 : ∀ c : ℚ, (Polynomial.C c).coeff N = 0 := fun c => by
        rw [Polynomial.coeff_C, ite_eq_right (by omega)]
      have hlin0 : ∀ a b : ℚ, (Polynomial.C a * Polynomial.X + Polynomial.C b).coeff N = 0 :=
        fun a b => by rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, hX0, mul_zero, hC0, add_zero]
      have hL00 : (witL0 m hm ver q omitOpt skipCross ⟨0, hm⟩ 0).coeff N = 0 := hlin0 _ _
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_add, hX0, hC0, hL00, mul_zero, add_zero]
    exact (Polynomial.leadingCoeff_ne_zero.2 (mul_ne_zero hF_monic.ne_zero hSne))
      (hRHS_coeff_all _ hLHS_deg)
  have hRHS_zero :
      Polynomial.C 2 *
          (Polynomial.C (rateOf M wOrd (witnessW m q ⟨0, hm⟩) (witnessU m q)) *
              (Polynomial.X + Polynomial.C ((2 * (0 : ℕ) + 4 : ℕ) : ℚ)) +
            Polynomial.C (rateOf M wOrd (witnessW m q ⟨0, hm⟩) (witnessV m q ⟨0, hm⟩)) *
              (Polynomial.C (if (⟨0, hm⟩ : Fin m) ∈ witOptSet m hm ver q omitOpt skipCross
                  then (1 / 2 : ℚ) else 0) *
                Polynomial.X + Polynomial.C ((2 * (0 : ℕ) + 4 : ℕ) : ℚ)) +
            Polynomial.C ((2 * (0 : ℕ) + 2 : ℕ) : ℚ) *
              (Polynomial.C (rateOf M wOrd (witnessV m q ⟨0, hm⟩) (witnessO m q)) * Polynomial.X +
                Polynomial.C ((if (⟨0, hm⟩ : Fin m) ∈ witOptSet m hm ver q omitOpt skipCross
                    then (1 / 2 : ℚ) else 0) * wOrd none))) +
        Polynomial.C df0 * witL0 m hm ver q omitOpt skipCross ⟨0, hm⟩ 0 +
        Polynomial.C (lam ⟨0, hm⟩ * 4) = 0 := by
    have h0 := hBranch0.symm
    change _ = _ * S_lin at h0
    rw [hS_zero] at h0
    have h0' := h0.trans (mul_zero _)
    exact (mul_eq_zero.1 h0').resolve_left
      (Polynomial.C_ne_zero.2 (witP0_eval_zero_ne_zero m q))
  -- Extract `[z^1]` and `[z^0]` from `hS_zero` and `hRHS_zero`
  have hS1 : wOrd none + dR = 0 := by
    have := congrArg (fun p : Polynomial ℚ => p.coeff 1) hS_zero
    simp only [S_lin, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_mul_C,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C, Nat.one_ne_zero,
      ite_true, ite_false, add_zero, zero_add, mul_zero, mul_one, sub_zero,
      Polynomial.coeff_zero] at this
    linarith
  have hS0 : R0 * wOrd none + dR - dg = 0 := by
    have := congrArg (fun p : Polynomial ℚ => p.coeff 0) hS_zero
    simp only [S_lin, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_mul_C,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C, Nat.zero_ne_one,
      Nat.one_ne_zero, ite_true, ite_false, zero_add, mul_one, Polynomial.coeff_zero] at this
    linarith
  have hR1 := congrArg (fun p : Polynomial ℚ => p.coeff 1) hRHS_zero
  have hR0 := congrArg (fun p : Polynomial ℚ => p.coeff 0) hRHS_zero
  simp only [witL0, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X,
    Polynomial.coeff_X, Polynomial.coeff_C, Nat.one_ne_zero, Nat.zero_ne_one, ite_true,
    ite_false, add_zero, zero_add, mul_zero, mul_one, Polynomial.coeff_zero] at hR1 hR0
  -- Solve the tiny 2×2 system for `(wOrd none, dg, df0)` and branch-0 rates!
  have hdh_dg_df0 : wOrd none = 0 ∧ dg = 0 ∧ df0 = 0 ∧
      rateOf M wOrd (witnessW m q ⟨0, hm⟩) (witnessU m q) = 0 ∧
      rateOf M wOrd (witnessW m q ⟨0, hm⟩) (witnessV m q ⟨0, hm⟩) = 0 ∧
      rateOf M wOrd (witnessV m q ⟨0, hm⟩) (witnessO m q) = 0 ∧
      rateOf M wOrd (witnessV m q ⟨0, hm⟩) (witnessU m q) = 0 ∧
      lam ⟨0, hm⟩ = 0 := by
    have hdC0 := hdC ⟨0, hm⟩
    clear hNU_eq hNW_eq hD_eq hNO_eq hWi_col_snd hstepC hColO hP_prop hO_sum_gen
      hO_R0 hO_dR hleakO hO_fst hO_snd hO_sumN hColO_clean hW0_sum hMaster hdf_pos hη_pos
      hBranch0 hS_zero hRHS_zero hda hdρ hdB hdC hrfst hrsnd hloop hw
    cases ver with
    | A =>
      have hdg0 : dg = 0 := by
        have hnot : (witnessO m q, witnessU m q) ∉ M.edges := by
          dsimp only [M]; rw [witness_mem_edges_O]
          rintro (h1 | ⟨h2, -⟩ | ⟨j, -, h3⟩)
          · cases q with
            | zero => exact (witnessU_ne_W m 0 _).symm h1.symm
            | succ q' => exact (witnessU_ne_P m _ _).symm h1.symm
          · cases h2
          · exact witnessU_ne_W m q j h3
        simp [dg, rateOf, hnot]
      have hR0_ge : (2 : ℚ) ≤ R0 := by
        dsimp only [R0, g0]; have : (1 : ℚ) ≤ (m : ℚ) := Nat.one_le_cast.2 hm; linarith
      have hdh0 : wOrd none = 0 := by
        have : (R0 - 1) * wOrd none = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_left (by linarith)
      have hdf00 : df0 = 0 := by linarith
      rw [hdf00] at hR1
      rw [hdh0, hdf00] at hR0
      by_cases hopt0 : (⟨0, hm⟩ : Fin m) ∈ witOptSet m hm .A q omitOpt skipCross
      · rw [ite_eq_left hopt0] at hR1 hR0
        have hdr0 : rateOf M wOrd (witnessW m q ⟨0, hm⟩) (witnessV m q ⟨0, hm⟩) = 0 := by
          have hmem : (witnessW m q ⟨0, hm⟩, witnessV m q ⟨0, hm⟩) ∈ M.edges :=
            (witness_mem_edges_W0 m hm .A q omitOpt skipCross _).2 (Or.inr ⟨_, rfl⟩)
          rw [rateOf, dite_eq_left hmem]
          dsimp only [wOrd]
          exact ite_eq_left (Finset.mem_image.2 ⟨(⟨0, hm⟩ : Fin m), hopt0, rfl⟩)
        have hdb0 : rateOf M wOrd (witnessW m q ⟨0, hm⟩) (witnessU m q) = 0 := by linarith
        have hde0 : rateOf M wOrd (witnessV m q ⟨0, hm⟩) (witnessO m q) = 0 := by
          norm_num [hdb0, hdr0] at hR1; linarith
        have hdu0 : rateOf M wOrd (witnessV m q ⟨0, hm⟩) (witnessU m q) = 0 := by linarith
        have hlam0 : lam ⟨0, hm⟩ = 0 := by
          norm_num [hdb0, hdr0] at hR0; linarith
        exact ⟨hdh0, hdg0, hdf00, hdb0, hdr0, hde0, hdu0, hlam0⟩
      · rw [ite_eq_right hopt0] at hR1 hR0
        have hde0 : rateOf M wOrd (witnessV m q ⟨0, hm⟩) (witnessO m q) = 0 := by
          have hnot : (witnessV m q ⟨0, hm⟩, witnessO m q) ∉ M.edges := fun hmem =>
            hopt0 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hmem⟩)
          simp [rateOf, hnot]
        have hdu0 : rateOf M wOrd (witnessV m q ⟨0, hm⟩) (witnessU m q) = 0 := by linarith
        have hdb0 : rateOf M wOrd (witnessW m q ⟨0, hm⟩) (witnessU m q) = 0 := by
          norm_num [hde0] at hR1; linarith
        have hdr0 : rateOf M wOrd (witnessW m q ⟨0, hm⟩) (witnessV m q ⟨0, hm⟩) = 0 := by linarith
        have hlam0 : lam ⟨0, hm⟩ = 0 := ite_eq_right hopt0
        exact ⟨hdh0, hdg0, hdf00, hdb0, hdr0, hde0, hdu0, hlam0⟩
    | B =>
      have hopt0 : (⟨0, hm⟩ : Fin m) ∉ witOptSet m hm .B q omitOpt skipCross := by
        intro hmem
        have hE := (Finset.mem_filter.1 hmem).2
        rw [witness_mem_edges_V] at hE
        rcases hE with hUO | ⟨-, hdiff⟩
        · exact witnessU_ne_O m q hUO.symm
        · have hopt := (Finset.mem_sdiff.1 hdiff).1
          simp only [witnessOptEdges, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and, Prod.mk.injEq] at hopt
          rcases hopt with ⟨j, hj, hV, -⟩
          have := congrArg Fin.val (witnessV_inj m q hV); dsimp at this; omega
      have hlam0 : lam ⟨0, hm⟩ = 0 := ite_eq_right hopt0
      have hde0 : rateOf M wOrd (witnessV m q ⟨0, hm⟩) (witnessO m q) = 0 := by
        have hnot : (witnessV m q ⟨0, hm⟩, witnessO m q) ∉ M.edges := fun hmem =>
          hopt0 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hmem⟩)
        simp [rateOf, hnot]
      have hdu0 : rateOf M wOrd (witnessV m q ⟨0, hm⟩) (witnessU m q) = 0 := by linarith
      rw [ite_eq_right hopt0] at hR1
      rw [ite_eq_right hopt0, hlam0] at hR0
      have hdf00 : df0 = 0 := by
        norm_num at hR0
        linarith
      have hR0_ge : (3 : ℚ) ≤ R0 := by
        dsimp only [R0, g0]; have : (1 : ℚ) ≤ (m : ℚ) := Nat.one_le_cast.2 hm; linarith
      have hdh0 : wOrd none = 0 := by
        have : R0 * wOrd none = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_left (by linarith)
      have hdg0 : dg = 0 := by linarith
      have hdb0 : rateOf M wOrd (witnessW m q ⟨0, hm⟩) (witnessU m q) = 0 := by
        norm_num [hdf00, hde0] at hR1; linarith
      have hdr0 : rateOf M wOrd (witnessW m q ⟨0, hm⟩) (witnessV m q ⟨0, hm⟩) = 0 := by linarith
      exact ⟨hdh0, hdg0, hdf00, hdb0, hdr0, hde0, hdu0, hlam0⟩
  obtain ⟨hdh0, hdg0, hdf00, hdb0, hdr0, hde0, hdu0, hlam0⟩ := hdh_dg_df0
  -- === Conclude `w = 0` on EVERY `v : Option M.edges`! ===
  have hlam_all : ∀ i : Fin m, lam i = 0 := fun i => by
    by_cases hi : 0 < i.1
    · have hli : lam i = -(if i ∈ witOptSet m hm ver q omitOpt skipCross then (1 / 2 : ℚ) else 0) *
          wOrd none := (hstepC i hi).2.2.2.2.2
      rw [hli, hdh0, mul_zero]
    · have hi0 : i = ⟨0, hm⟩ := Fin.ext (by show i.1 = 0; omega)
      rw [hi0]; exact hlam0
  have hwOrd_edge : ∀ u v : Fin (2 * m + 2 + q), rateOf M wOrd u v = 0 := by
    intro u v
    by_cases hmem : (u, v) ∈ M.edges
    swap
    · simp [rateOf, hmem]
    rcases witness_vertex_cases m q u with rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨ℓ, rfl⟩
    · rw [witness_mem_edges_U] at hmem; subst hmem; exact hda
    · rw [witness_mem_edges_O] at hmem
      rcases hmem with rfl | ⟨-, rfl⟩ | ⟨i, hi, rfl⟩
      · exact hdf00
      · exact hdg0
      · exact hdf_pos i hi
    · by_cases hi : 0 < i.1
      · rw [witness_mem_edges_Wi m hm ver q omitOpt skipCross i hi] at hmem
        rcases hmem with rfl | rfl | ⟨j, hji, rfl, -⟩ | ⟨j, hji, rfl, -⟩
        · exact (hstepC i hi).2.1
        · exact (hstepC i hi).2.2.1
        · exact ((hstepC i hi).1 j hji).1
        · exact ((hstepC i hi).1 j hji).2
      · have hi0 : i = ⟨0, hm⟩ := Fin.ext (by show i.1 = 0; omega)
        subst hi0
        rw [witness_mem_edges_W0] at hmem
        rcases hmem with rfl | ⟨j, rfl⟩
        · exact hdb0
        · by_cases hj : 0 < j.1
          · exact hη_pos j hj
          · have hj0 : j = ⟨0, hm⟩ := Fin.ext (by show j.1 = 0; omega)
            rw [hj0]; exact hdr0
    · rw [witness_mem_edges_V] at hmem
      rcases hmem with rfl | ⟨rfl, -⟩
      · by_cases hi : 0 < i.1
        · exact (hstepC i hi).2.2.2.2.1
        · have hi0 : i = ⟨0, hm⟩ := Fin.ext (by show i.1 = 0; omega)
          rw [hi0]; exact hdu0
      · by_cases hi : 0 < i.1
        · exact (hstepC i hi).2.2.2.1
        · have hi0 : i = ⟨0, hm⟩ := Fin.ext (by show i.1 = 0; omega)
          rw [hi0]; exact hde0
    · rw [witness_mem_edges_P] at hmem; subst hmem; exact hdρ ℓ
  funext v
  cases v with
  | none =>
    have hnot : (none : Option M.edges) ∉ witOptCols m hm ver q omitOpt skipCross := by
      simp [witOptCols, witREdge]
    simpa [wOrd, hnot] using hdh0
  | some e =>
    by_cases hcol : some e ∈ witOptCols m hm ver q omitOpt skipCross
    · simp only [witOptCols, Finset.mem_image] at hcol
      rcases hcol with ⟨i, hi, heq⟩
      rw [← heq]
      have hli := hlam_all i
      simpa [lam, hi] using hli
    · have h0 := hwOrd_edge e.1.1 e.1.2
      rw [rateOf, dif_pos e.2] at h0
      simpa [wOrd, hcol] using h0

end WitnessJac

/-! ### Main theorem: `∃ rows, ¬ X none ^ (k + 1) ∣ det ((parentJacobian M).submatrix rows id)` -/

theorem witnessModel_exists_minor_not_dvd (m : ℕ) (hm : 1 ≤ m) (ver : WitnessVersion) (q : ℕ)
    (omitOpt skipCross : Finset (Fin (2 * m + 2 + q) × Fin (2 * m + 2 + q))) :
    ∃ rows : Option (witnessModel m hm ver q omitOpt skipCross).edges →
        parentSlots (witnessModel m hm ver q omitOpt skipCross),
      ¬ (MvPolynomial.X none :
            MvPolynomial (Option (witnessModel m hm ver q omitOpt skipCross).edges) ℚ) ^
          ((witnessOptEdges m ver q \ omitOpt).card + 1) ∣
        ((parentJacobian (witnessModel m hm ver q omitOpt skipCross)).submatrix rows id).det := by
  let M := witnessModel m hm ver q omitOpt skipCross
  let K₀ := witK0 m hm ver q omitOpt skipCross
  -- Step 1: `K₀` has trivial right kernel, hence full column rank and a nonzero full minor `rows`
  have hker : LinearMap.ker K₀.mulVecLin = ⊥ :=
    LinearMap.ker_eq_bot'.2 (witK0_mulVec_inj m hm ver q omitOpt skipCross)
  have hrank : K₀.rank = Fintype.card (Option M.edges) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker K₀.mulVecLin
    rw [hker, finrank_bot, add_zero, Module.finrank_fintype_fun_eq_card] at hrn
    exact hrn
  obtain ⟨rs', cs', hdet₀'⟩ := matrix_exists_submatrix_det_ne_zero K₀
  let e_rk : Fin (Fintype.card (Option M.edges)) ≃ Fin K₀.rank := finCongr hrank.symm
  let rs := rs' ∘ e_rk
  let cs := cs' ∘ e_rk
  have hdet₀ : (K₀.submatrix rs cs).det ≠ 0 := by
    have hsub : K₀.submatrix rs cs = (K₀.submatrix rs' cs').submatrix e_rk e_rk := by
      ext i j; rfl
    rw [hsub, Matrix.det_submatrix_equiv_self]
    exact hdet₀'
  have hcs_inj : Function.Injective cs := by
    intro i j hij; by_contra hne
    exact hdet₀ (Matrix.det_zero_of_column_eq hne fun k => by simp [Matrix.submatrix_apply, hij])
  have hcs_bij : Function.Bijective cs :=
    (Fintype.bijective_iff_injective_and_card cs).2 ⟨hcs_inj, by rw [Fintype.card_fin]⟩
  let e_cs : Fin (Fintype.card (Option M.edges)) ≃ Option M.edges := Equiv.ofBijective cs hcs_bij
  let rows : Option M.edges → parentSlots M := rs ∘ e_cs.symm
  have hdet_K0 : (K₀.submatrix rows id).det ≠ 0 := by
    have hsub : K₀.submatrix rows id = (K₀.submatrix rs cs).submatrix e_cs.symm e_cs.symm := by
      ext i j
      simp only [Matrix.submatrix_apply, Function.comp_apply, id_eq, rows]
      congr 1
      exact (e_cs.apply_symm_apply j).symm
    rw [hsub, Matrix.det_submatrix_equiv_self]
    exact hdet₀
  refine ⟨rows, ?_⟩
  -- Step 2: Specialize `ℚ[k, h] → ℚ[h]` at `k₀` (`X none ↦ Polynomial.X`, `X (some e) ↦ C (k₀ e)`)
  let φ : MvPolynomial (Option M.edges) ℚ →+* Polynomial ℚ :=
    MvPolynomial.eval₂Hom Polynomial.C
      (fun v => match v with
        | none => Polynomial.X
        | some e => Polynomial.C (witBasePair m hm ver q omitOpt skipCross e.1.1 e.1.2))
  have hφ_X : φ (X none) = Polynomial.X := by simp [φ]
  have hφ_eval0 : ∀ P : MvPolynomial (Option M.edges) ℚ,
      Polynomial.eval 0 (φ P) = MvPolynomial.eval (witBase m hm ver q omitOpt skipCross 0) P := by
    have h : (Polynomial.evalRingHom 0).comp φ =
        MvPolynomial.eval (witBase m hm ver q omitOpt skipCross 0) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [φ]
      · intro v; cases v <;> simp [φ, witBase]
    exact RingHom.congr_fun h
  have hφ_eval1 : ∀ P : MvPolynomial (Option M.edges) ℚ,
      Polynomial.eval 1 (φ P) = MvPolynomial.eval (witBase m hm ver q omitOpt skipCross 1) P := by
    have h : (Polynomial.evalRingHom 1).comp φ =
        MvPolynomial.eval (witBase m hm ver q omitOpt skipCross 1) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [φ]
      · intro v; cases v <;> simp [φ, witBase]
    exact RingHom.congr_fun h
  -- Every entry of `(parentJacobian M).map φ` is affine in `Polynomial.X`: `J₀ + X • J₁`
  let J0 := witJ0 m hm ver q omitOpt skipCross
  let J1 := witJ1 m hm ver q omitOpt skipCross
  have hJ_aff : (parentJacobian M).map φ =
      J0.map (Polynomial.C : ℚ → Polynomial ℚ) +
        (Polynomial.X : Polynomial ℚ) • J1.map (Polynomial.C : ℚ → Polynomial ℚ) := by
    ext α v
    have hP := slotPoly_eq_affine M α.1
    have hderiv_aff : ∃ a b : MvPolynomial M.edges ℚ,
        parentJacobian M α v = rename some a + X none * rename some b := by
      unfold parentJacobian
      rw [hP]
      cases v with
      | none =>
        refine ⟨setLeakZero M (pderiv none (slotPoly M α.1)), 0, ?_⟩
        rw [map_add, pderiv_none_rename_some, zero_add, pderiv_mul, pderiv_X_self,
          pderiv_none_rename_some, one_mul, mul_zero, add_zero, map_zero, mul_zero, add_zero]
      | some e =>
        refine ⟨pderiv e (setLeakZero M (slotPoly M α.1)),
          pderiv e (setLeakZero M (pderiv none (slotPoly M α.1))), ?_⟩
        have hr : ∀ Q : MvPolynomial M.edges ℚ,
            pderiv (some e) (rename some Q) = rename some (pderiv e Q) := fun Q => by
          induction Q using MvPolynomial.induction_on with
          | C c => simp
          | add p q hp hq => simp [hp, hq]
          | mul_X p f hp =>
            rw [map_mul, rename_X, pderiv_mul, pderiv_mul, hp, map_add, map_mul, map_mul, rename_X]
            by_cases hfe : f = e
            · subst hfe; simp
            · have hfe' : some f ≠ some e := fun h => hfe (Option.some_injective _ h)
              simp [pderiv_X_of_ne hfe, pderiv_X_of_ne hfe']
        rw [map_add, hr, pderiv_mul, pderiv_X_of_ne (Option.some_ne_none e).symm, zero_mul,
          zero_add, hr]
    obtain ⟨a, b, hab⟩ := hderiv_aff
    have hφ_ren : ∀ Q : MvPolynomial M.edges ℚ,
        φ (rename some Q) = Polynomial.C
          (MvPolynomial.eval (fun e => witBasePair m hm ver q omitOpt skipCross e.1.1 e.1.2) Q) := by
      intro Q
      have h : φ.comp (rename some).toRingHom =
          Polynomial.C.comp (MvPolynomial.eval
            (fun e => witBasePair m hm ver q omitOpt skipCross e.1.1 e.1.2)) := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [φ]
        · intro e; simp [φ]
      exact RingHom.congr_fun h Q
    have hφP : φ (parentJacobian M α v) =
        Polynomial.C (MvPolynomial.eval (fun e => witBasePair m hm ver q omitOpt skipCross e.1.1 e.1.2) a) +
        Polynomial.X *
          Polynomial.C (MvPolynomial.eval (fun e => witBasePair m hm ver q omitOpt skipCross e.1.1 e.1.2) b) := by
      rw [hab, map_add, map_mul, hφ_X, hφ_ren, hφ_ren]
    have h0 : J0 α v =
        MvPolynomial.eval (fun e => witBasePair m hm ver q omitOpt skipCross e.1.1 e.1.2) a := by
      have := hφ_eval0 (parentJacobian M α v)
      rw [hφP] at this
      simpa [J0, witJ0] using this.symm
    have h1 : J1 α v =
        MvPolynomial.eval (fun e => witBasePair m hm ver q omitOpt skipCross e.1.1 e.1.2) b := by
      have h1' := hφ_eval1 (parentJacobian M α v)
      rw [hφP] at h1'
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        one_mul] at h1'
      have : J1 α v = MvPolynomial.eval (witBase m hm ver q omitOpt skipCross 1)
          (parentJacobian M α v) - J0 α v := rfl
      rw [this, ← h1', h0]; ring
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hφP, h0, h1]
  -- Step 3: Multiply on the right by `C_mat` to factor out `X ^ k`
  let C_mat := witCMat m hm ver q omitOpt skipCross
  let optCols := witOptCols m hm ver q omitOpt skipCross
  let Kh : Matrix (parentSlots M) (Option M.edges) (Polynomial ℚ) :=
    fun α v =>
      if h : ∃ i ∈ witOptSet m hm ver q omitOpt skipCross,
          v = witREdge m hm ver q omitOpt skipCross i
      then Polynomial.C (J1.mulVec (witXi m hm ver q omitOpt skipCross (Classical.choose h)) α)
      else ((parentJacobian M).map φ) α v
  have hmul_eq : ((parentJacobian M).map φ) * C_mat.map Polynomial.C =
      Kh * Matrix.diagonal (fun v => if v ∈ optCols then Polynomial.X else 1) := by
    apply Matrix.ext
    intro α v
    rw [Matrix.mul_diagonal]
    by_cases hv : ∃ i ∈ witOptSet m hm ver q omitOpt skipCross,
        v = witREdge m hm ver q omitOpt skipCross i
    · have hv_mem : v ∈ optCols := by
        rcases hv with ⟨i, hi, rfl⟩; exact Finset.mem_image.2 ⟨i, hi, rfl⟩
      rw [ite_eq_left hv_mem, show Kh α v = Polynomial.C
        (J1.mulVec (witXi m hm ver q omitOpt skipCross (Classical.choose hv)) α) from dite_eq_left hv]
      rw [hJ_aff, Matrix.add_mul, Matrix.smul_mul]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
        Matrix.map_apply]
      have hcolC : ∀ u, C_mat u v = witXi m hm ver q omitOpt skipCross (Classical.choose hv) u :=
        fun u => dite_eq_left hv
      simp only [hcolC, ← map_mul, ← map_sum]
      have hj0 : (∑ u : Option M.edges, J0 α u *
          witXi m hm ver q omitOpt skipCross (Classical.choose hv) u) = 0 :=
        congrFun (witJ0_mulVec_witXi m hm ver q omitOpt skipCross
          (Classical.choose hv) (Classical.choose_spec hv).1) α
      rw [hj0, map_zero, zero_add]
      show Polynomial.X * Polynomial.C (J1.mulVec (witXi m hm ver q omitOpt skipCross
        (Classical.choose hv)) α) = _
      ring
    · have hv_not : v ∉ optCols := by
        intro hmem; simp only [optCols, witOptCols, Finset.mem_image] at hmem
        rcases hmem with ⟨i, hi, heq⟩; exact hv ⟨i, hi, heq.symm⟩
      rw [ite_eq_right hv_not, mul_one,
        show Kh α v = ((parentJacobian M).map φ) α v from dite_eq_right hv]
      simp only [Matrix.mul_apply, Matrix.map_apply]
      rw [Finset.sum_eq_single v]
      · simp [C_mat, witCMat, hv]
      · intro u _ huv
        have : C_mat u v = 0 := by simp [C_mat, witCMat, hv, huv]
        rw [this, map_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ v) h
  -- Evaluate `Kh` at `0`: equals `K₀`!
  have hKh_eval0 : Kh.map (Polynomial.evalRingHom 0) = K₀ := by
    apply Matrix.ext
    intro α v
    change Polynomial.eval 0 (Kh α v) = K₀ α v
    dsimp only [Kh, K₀, witK0]
    by_cases hv : ∃ i ∈ witOptSet m hm ver q omitOpt skipCross,
        v = witREdge m hm ver q omitOpt skipCross i
    · rw [dite_eq_left hv, dite_eq_left hv, Polynomial.eval_C]
    · rw [dite_eq_right hv, dite_eq_right hv, Matrix.map_apply, hφ_eval0]
      rfl
  -- Step 4: Conclude `¬ X none ^ (k + 1) ∣ det`
  intro hdvd
  have hdvd_φ : Polynomial.X ^ ((witnessOptEdges m ver q \ omitOpt).card + 1) ∣
      (((parentJacobian M).map φ).submatrix rows id).det := by
    have h1 := map_dvd φ hdvd
    rwa [map_pow, hφ_X, ← matrix_det_submatrix_map] at h1
  have hdet_mul : (((parentJacobian M).map φ).submatrix rows id).det *
      Polynomial.C C_mat.det =
      (Kh.submatrix rows id).det * Polynomial.X ^ (witnessOptEdges m ver q \ omitOpt).card := by
    have hsub : (((parentJacobian M).map φ).submatrix rows id) * C_mat.map Polynomial.C =
        (Kh.submatrix rows id) * Matrix.diagonal (fun v => if v ∈ optCols then Polynomial.X else 1) := by
      apply Matrix.ext
      intro i j
      simpa only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply] using
        congrFun (congrFun hmul_eq (rows i)) j
    have hdet := congrArg Matrix.det hsub
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at hdet
    have hCdet : (C_mat.map (Polynomial.C : ℚ → Polynomial ℚ)).det = Polynomial.C C_mat.det := by
      change (Polynomial.C.mapMatrix C_mat).det = _
      exact (RingHom.map_det Polynomial.C C_mat).symm
    rw [hCdet] at hdet
    have hprod : ∏ v : Option M.edges, (if v ∈ optCols then (Polynomial.X : Polynomial ℚ) else 1) =
        Polynomial.X ^ (witnessOptEdges m ver q \ omitOpt).card := by
      rw [← Finset.prod_filter, Finset.prod_const]
      have hflt : Finset.univ.filter (fun v => v ∈ optCols) = optCols := by ext v; simp
      rw [hflt, witOptCols_card]
    rwa [hprod] at hdet
  have hdvd_rhs : Polynomial.X ^ ((witnessOptEdges m ver q \ omitOpt).card + 1) ∣
      (Kh.submatrix rows id).det * Polynomial.X ^ (witnessOptEdges m ver q \ omitOpt).card := by
    rw [← hdet_mul]
    exact dvd_mul_of_dvd_left hdvd_φ _
  have hdvd_X : (Polynomial.X : Polynomial ℚ) ∣ (Kh.submatrix rows id).det := by
    rcases hdvd_rhs with ⟨Q, hQ⟩
    refine ⟨Q, ?_⟩
    have hXne : (Polynomial.X : Polynomial ℚ) ^ (witnessOptEdges m ver q \ omitOpt).card ≠ 0 :=
      pow_ne_zero _ Polynomial.X_ne_zero
    apply mul_right_cancel₀ hXne
    calc (Kh.submatrix rows id).det * Polynomial.X ^ (witnessOptEdges m ver q \ omitOpt).card
        = Polynomial.X ^ ((witnessOptEdges m ver q \ omitOpt).card + 1) * Q := hQ
      _ = Polynomial.X * Q * Polynomial.X ^ (witnessOptEdges m ver q \ omitOpt).card := by
          rw [pow_succ]; ring
  have heval0 : Polynomial.eval 0 (Kh.submatrix rows id).det = 0 := by
    rcases hdvd_X with ⟨Q, hQ⟩
    rw [hQ, Polynomial.eval_mul, Polynomial.eval_X, zero_mul]
  have heval0' : Polynomial.eval 0 (Kh.submatrix rows id).det = (K₀.submatrix rows id).det := by
    rw [← Polynomial.coe_evalRingHom, ← matrix_det_submatrix_map, hKh_eval0]
  rw [heval0'] at heval0
  exact hdet_K0 heval0

end LeakRemovalRange
