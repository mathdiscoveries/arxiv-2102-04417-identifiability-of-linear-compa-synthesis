/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LeakRemovalRange

/-!
# Sanity tests and hypothesis-satisfiability witnesses (`LeakRemovalRange.Sanity`)

1. Canonical `∃ binders, True` hypothesis-satisfiability witnesses for every compared core theorem
   (`C1`–`C5`), plus stronger affirmative witnesses inhabiting inner universal premises.
2. Affirmative and negative tests exercising every project-local definition in `Challenge.lean`
   (`LCM`, `IsStronglyConnected`, `IsValidLCM`, `edgeElemMatrix`, `leakElemMatrix`, `compMatrix`,
   `denomPoly`, `numPoly`, `slotPoly`, `IsNonconstant`, `parentSlots`, `paramCount`,
   `excessSlots`, `setLeakZero`, `parentJacobian`, `leaklessJacobian`, `parentGenericRank`,
   `leaklessGenericRank`, `IsGenLocallyIdentifiable`, `defect`, `LeakPowDividesMinors`,
   `leakMultiplicity`, `PosOrthant`, `parentMapReal`, `leaklessMapReal`, `parentJacobianReal`,
   `leaklessJacobianReal`, `IsAnalyticChartAt`, `squareNormalForm`, `WitnessVersion`,
   `witnessU`, `witnessO`, `witnessW`, `witnessV`, `witnessP`, `witnessChainEdges`,
   `witnessFixedEdges`, `witnessOptEdges`, `witnessCrossEdges`, `witnessModel`).
-/

@[expose] public section

namespace LeakRemovalRange.Sanity

open Classical
open MvPolynomial

/-! ### Concrete small models for definition sanity tests -/

/-- One-compartment model with no edges, one input, one output, and one leak. -/
def model1 : LCM 1 where
  edges := ∅
  inputs := {0}
  output := 0
  leak := 0

/-- Strongly connected 2-cycle `0 ↔ 1` with input `{0}`, output `0`, leak `0`. -/
def modelCycle2 : LCM 2 where
  edges := {(0, 1), (1, 0)}
  inputs := {0}
  output := 0
  leak := 0

/-- Non-strongly-connected 2-compartment model `0 → 1` (no path `1 → 0`). -/
def modelOneWay2 : LCM 2 where
  edges := {(0, 1)}
  inputs := {0}
  output := 0
  leak := 0

/-- Invalid 1-compartment model with a self-loop `(0, 0)`. -/
def modelSelfLoop : LCM 1 where
  edges := {(0, 0)}
  inputs := {0}
  output := 0
  leak := 0

/-- Invalid 1-compartment model with empty input set. -/
def modelEmptyInputs : LCM 1 where
  edges := ∅
  inputs := ∅
  output := 0
  leak := 0

/-- Complete loopless 3-compartment graph `K_3` with a single input: 7 parameters (`6` edges
plus `1` leak) but at most `6` coefficient slots, hence NOT generically locally identifiable. -/
def modelK3SingleInput : LCM 3 where
  edges := (Finset.univ : Finset (Fin 3 × Fin 3)).filter fun e => e.1 ≠ e.2
  inputs := {0}
  output := 0
  leak := 0

/-! ### Exact computations on `model1` -/

theorem model1_isValid : IsValidLCM model1 := by
  refine ⟨le_rfl, by simp [model1], ⟨0, by simp [model1]⟩, ?_⟩
  intro u v
  rw [Subsingleton.elim u v]

theorem model1_compMatrix {R : Type*} [CommRing R] (r : Option model1.edges → R) :
    compMatrix model1 r = Matrix.of ![![-r none]] := by
  ext i j
  fin_cases i; fin_cases j
  unfold compMatrix
  have hsum : (∑ e : model1.edges, r (some e) • edgeElemMatrix (n := 1) (R := R) e.1) = 0 :=
    Finset.sum_eq_zero fun e _ => absurd e.2 (Finset.notMem_empty _)
  rw [hsum]
  simp [leakElemMatrix, model1]

theorem model1_denomPoly {R : Type*} [CommRing R] (r : Option model1.edges → R) :
    denomPoly model1 r = Polynomial.X + Polynomial.C (r none) := by
  unfold denomPoly
  rw [model1_compMatrix, Matrix.det_fin_one, Matrix.charmatrix_apply_eq]
  simp [sub_neg_eq_add]

theorem model1_numPoly {R : Type*} [CommRing R] (r : Option model1.edges → R) :
    numPoly model1 r 0 = 1 := by
  unfold numPoly
  rw [Matrix.adjugate_fin_one]
  rfl

theorem model1_slotPoly_none :
    slotPoly model1 (none, 0) = MvPolynomial.X none := by
  show (denomPoly model1 MvPolynomial.X).coeff 0 = MvPolynomial.X none
  rw [model1_denomPoly]
  simp

theorem model1_slotPoly_some (u : model1.inputs) :
    slotPoly model1 (some u, 0) = MvPolynomial.C 1 := by
  have hu : u.1 = 0 := Subsingleton.elim u.1 0
  show (numPoly model1 MvPolynomial.X u.1).coeff 0 = MvPolynomial.C 1
  rw [hu, model1_numPoly]
  simp

theorem model1_parentSlots :
    parentSlots model1 = {(none, (0 : Fin 1))} := by
  ext ⟨i, k⟩
  have hk : k = 0 := Subsingleton.elim k 0
  subst hk
  simp only [parentSlots, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    Prod.mk.injEq, and_true]
  cases i with
  | none =>
    refine ⟨fun _ => rfl, fun _ => ?_⟩
    rw [model1_slotPoly_none]
    intro c hc
    have h := congrArg (MvPolynomial.pderiv (none : Option model1.edges)) hc
    simp at h
  | some u =>
    refine ⟨fun h => ?_, fun h => by cases h⟩
    rw [model1_slotPoly_some u] at h
    exact absurd rfl (h 1)

theorem model1_paramCount : paramCount model1 = 1 := by
  simp [paramCount, model1]

theorem model1_excessSlots : excessSlots model1 = 0 := by
  simp [excessSlots, model1_parentSlots, model1_paramCount]

theorem model1_parentJacobian_apply :
    parentJacobian model1 ⟨(none, 0), by simp [model1_parentSlots]⟩ none = 1 := by
  simp [parentJacobian, model1_slotPoly_none]

theorem model1_leaklessJacobian_empty (e : model1.edges) :
    leaklessJacobian model1 ⟨(none, 0), by simp [model1_parentSlots]⟩ e = 0 :=
  absurd e.2 (Finset.notMem_empty _)

theorem model1_isGenLocallyIdentifiable : IsGenLocallyIdentifiable model1 := by
  unfold IsGenLocallyIdentifiable
  rw [parentGenericRank_eq_genRank, model1_paramCount]
  let rows : Option model1.edges → parentSlots model1 :=
    fun _ => ⟨(none, 0), by simp [model1_parentSlots]⟩
  have hcard : Fintype.card (Option model1.edges) = 1 := by
    simp [model1]
  have hdet : ((parentJacobian model1).submatrix rows id).det ≠ 0 := by
    have heq : ((parentJacobian model1).submatrix rows id).det = 1 := by
      let e : Fin 1 ≃ Option model1.edges :=
        { toFun := fun _ => none
          invFun := fun _ => 0
          left_inv := fun i => Subsingleton.elim _ _
          right_inv := fun v => by
            cases v with
            | none => rfl
            | some x => exact absurd x.2 (Finset.notMem_empty _) }
      rw [← Matrix.det_submatrix_equiv_self e]
      rw [Matrix.det_fin_one]
      simpa [e, rows] using model1_parentJacobian_apply
    rw [heq]
    exact one_ne_zero
  rw [genRank_eq_card_of_det_ne_zero _ rows hdet, hcard]

theorem model1_parentGenericRank : parentGenericRank model1 = 1 :=
  model1_isGenLocallyIdentifiable.trans model1_paramCount

theorem model1_leaklessGenericRank : leaklessGenericRank model1 = 0 := by
  have h := leaklessGenericRank_le_card model1
  simp [model1] at h
  exact h

theorem model1_defect : defect model1 = 0 := by
  simp [defect, model1]

theorem model1_leakPowDividesMinors_zero : LeakPowDividesMinors model1 0 :=
  fun _ => by simp

theorem model1_not_leakPowDividesMinors_one : ¬ LeakPowDividesMinors model1 1 := by
  intro h
  let rows : Option model1.edges → parentSlots model1 :=
    fun _ => ⟨(none, 0), by simp [model1_parentSlots]⟩
  have hdvd := h rows
  have hdet : ((parentJacobian model1).submatrix rows id).det = 1 := by
    let e : Fin 1 ≃ Option model1.edges :=
      { toFun := fun _ => none
        invFun := fun _ => 0
        left_inv := fun i => Subsingleton.elim _ _
        right_inv := fun v => by
          cases v with
          | none => rfl
          | some x => exact absurd x.2 (Finset.notMem_empty _) }
    rw [← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_one]
    simpa [e, rows] using model1_parentJacobian_apply
  rw [pow_one, hdet] at hdvd
  rcases hdvd with ⟨q, hq⟩
  have h0 := congrArg (MvPolynomial.eval (0 : Option model1.edges → ℚ)) hq
  simp at h0

theorem model1_leakMultiplicity : leakMultiplicity model1 = 0 := by
  have hle : leakMultiplicity model1 ≤ 0 := by
    by_contra hpos
    have h1 : 1 ≤ leakMultiplicity model1 := by omega
    exact model1_not_leakPowDividesMinors_one
      ((leakPowDividesMinors_iff_le model1_isGenLocallyIdentifiable 1).2 h1)
  omega

theorem model1_real_evaluations (r : Option model1.edges → ℝ) (k : model1.edges → ℝ) :
    parentMapReal model1 r ⟨(none, 0), by simp [model1_parentSlots]⟩ = r none ∧
    leaklessMapReal model1 k ⟨(none, 0), by simp [model1_parentSlots]⟩ = 0 ∧
    parentJacobianReal model1 r ⟨(none, 0), by simp [model1_parentSlots]⟩ none = 1 ∧
    ∀ e : model1.edges, leaklessJacobianReal model1 k ⟨(none, 0), by simp [model1_parentSlots]⟩ e = 0 := by
  refine ⟨?_, ?_, ?_, fun e => absurd e.2 (Finset.notMem_empty _)⟩
  · simp [parentMapReal, model1_slotPoly_none]
  · simp [leaklessMapReal, model1_slotPoly_none, setLeakZero_X_none]
  · simp [parentJacobianReal, model1_parentJacobian_apply]

/-! ### Affirmative and negative tests for every remaining `Challenge.lean` definition -/

theorem isStronglyConnected_modelCycle2 : IsStronglyConnected modelCycle2 := by
  intro u v
  fin_cases u <;> fin_cases v
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single (by simp [modelCycle2])
  · exact Relation.ReflTransGen.single (by simp [modelCycle2])
  · exact Relation.ReflTransGen.refl

theorem not_isStronglyConnected_modelOneWay2 : ¬ IsStronglyConnected modelOneWay2 := by
  intro h
  rcases Relation.ReflTransGen.cases_head (h 1 0) with h0 | ⟨_, hstep, _⟩
  · exact absurd h0 (by decide : (1 : Fin 2) ≠ 0)
  · simp [modelOneWay2] at hstep

theorem isValidLCM_modelCycle2 : IsValidLCM modelCycle2 :=
  ⟨by omega, by intro e he; simp [modelCycle2] at he; rcases he with rfl | rfl <;> decide,
    ⟨0, by simp [modelCycle2]⟩, isStronglyConnected_modelCycle2⟩

theorem not_isValidLCM_selfLoop : ¬ IsValidLCM modelSelfLoop := fun h =>
  h.2.1 (0, 0) (by simp [modelSelfLoop]) rfl

theorem not_isValidLCM_emptyInputs : ¬ IsValidLCM modelEmptyInputs := fun h => by
  rcases h.2.2.1 with ⟨x, hx⟩
  simp [modelEmptyInputs] at hx

theorem not_isValidLCM_oneWay2 : ¬ IsValidLCM modelOneWay2 := fun h =>
  not_isStronglyConnected_modelOneWay2 h.2.2.2

theorem modelCycle2_ne_modelOneWay2 : (modelCycle2 : LCM 2) ≠ modelOneWay2 := by
  intro h
  have hm := congrArg (fun M : LCM 2 => (1, 0) ∈ M.edges) h
  simp [modelCycle2, modelOneWay2] at hm

theorem edgeElemMatrix_and_leakElemMatrix_check :
    edgeElemMatrix (n := 2) (R := ℚ) (0, 1) 1 0 = 1 ∧
    edgeElemMatrix (n := 2) (R := ℚ) (0, 1) 0 0 = -1 ∧
    edgeElemMatrix (n := 2) (R := ℚ) (0, 1) 0 1 = 0 ∧
    leakElemMatrix (n := 2) (R := ℚ) 0 0 0 = 1 ∧
    leakElemMatrix (n := 2) (R := ℚ) 0 1 1 = 0 := by
  norm_num [edgeElemMatrix, leakElemMatrix]

theorem edgeElemMatrix_ne_zero : edgeElemMatrix (n := 2) (R := ℚ) (0, 1) 1 0 ≠ 0 := by
  norm_num [edgeElemMatrix]

theorem leakElemMatrix_ne_zero : leakElemMatrix (n := 2) (R := ℚ) 0 0 0 ≠ 0 := by
  norm_num [leakElemMatrix]

theorem compMatrix_model1_ne_zero :
    compMatrix model1 (fun _ => (1 : ℚ)) 0 0 ≠ 0 := by
  rw [model1_compMatrix]
  norm_num

theorem denomPoly_model1_ne_zero :
    denomPoly model1 (fun _ => (1 : ℚ)) ≠ 0 := by
  rw [model1_denomPoly]
  exact (Polynomial.monic_X_add_C (1 : ℚ)).ne_zero

theorem numPoly_model1_ne_zero :
    numPoly model1 (fun _ => (1 : ℚ)) 0 ≠ 0 := by
  rw [model1_numPoly]
  exact one_ne_zero

theorem slotPoly_model1_none_ne_zero :
    slotPoly model1 (none, 0) ≠ 0 := by
  rw [model1_slotPoly_none]
  exact MvPolynomial.X_ne_zero _

theorem isNonconstant_X_none :
    IsNonconstant (MvPolynomial.X (none : Option model1.edges) :
      MvPolynomial (Option model1.edges) ℚ) := by
  intro c hc
  have h := congrArg (MvPolynomial.pderiv (none : Option model1.edges)) hc
  simp at h

theorem not_isNonconstant_C :
    ¬ IsNonconstant (MvPolynomial.C (7 : ℚ) : MvPolynomial (Option model1.edges) ℚ) :=
  fun h => h 7 rfl

theorem parentSlots_model1_ne_empty : parentSlots model1 ≠ ∅ := by
  rw [model1_parentSlots]
  exact Finset.singleton_ne_empty _

theorem paramCount_model1_ne_zero : paramCount model1 ≠ 0 := by
  rw [model1_paramCount]
  exact one_ne_zero

theorem excessSlots_witness_q1_ne_zero :
    excessSlots (witnessModel 2 (Nat.le_succ 1) .A 1 ∅ ∅) ≠ 0 := by
  have h := (witness_family_exact_invariants 2 (Nat.le_succ 1) .A 1 ∅ ∅
    (Finset.empty_subset _) (Finset.empty_subset _)).2.2.2.2.2.1
  simp at h
  omega

theorem setLeakZero_pos_and_neg :
    setLeakZero modelCycle2 (MvPolynomial.X none) = 0 ∧
    setLeakZero modelCycle2 (MvPolynomial.X (some ⟨(0, 1), by simp [modelCycle2]⟩)) =
      MvPolynomial.X ⟨(0, 1), by simp [modelCycle2]⟩ :=
  ⟨setLeakZero_X_none modelCycle2, setLeakZero_X_some modelCycle2 _⟩

theorem setLeakZero_X_some_ne_zero :
    setLeakZero modelCycle2 (MvPolynomial.X (some ⟨(0, 1), by simp [modelCycle2]⟩)) ≠ 0 := by
  rw [setLeakZero_X_some]
  exact MvPolynomial.X_ne_zero _

theorem parentJacobian_model1_ne_zero :
    parentJacobian model1 ⟨(none, 0), by simp [model1_parentSlots]⟩ none ≠ 0 := by
  rw [model1_parentJacobian_apply]
  exact one_ne_zero

theorem leaklessJacobian_witnessA2_ne_zero :
    leaklessJacobian (witnessModel 2 (Nat.le_succ 1) .A 0 ∅ ∅) ≠ 0 := by
  intro h
  have h0 : leaklessGenericRank (witnessModel 2 (Nat.le_succ 1) .A 0 ∅ ∅) = 0 := by
    unfold leaklessGenericRank
    rw [h, Matrix.map_zero _ (map_zero _), Matrix.rank_zero]
  have h12 : leaklessGenericRank (witnessModel 2 (Nat.le_succ 1) .A 0 ∅ ∅) = 12 :=
    six_vertex_counts.2.2.2.2.2
  omega

theorem parentGenericRank_model1_ne_zero : parentGenericRank model1 ≠ 0 := by
  rw [model1_parentGenericRank]
  exact one_ne_zero

theorem leaklessGenericRank_witnessA2_ne_zero :
    leaklessGenericRank (witnessModel 2 (Nat.le_succ 1) .A 0 ∅ ∅) ≠ 0 := by
  rw [six_vertex_counts.2.2.2.2.2]
  decide

theorem defect_witnessA2_ne_zero :
    defect (witnessModel 2 (Nat.le_succ 1) .A 0 ∅ ∅) ≠ 0 := by
  have h := (witness_square_pair 2 (Nat.le_succ 1)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  omega

theorem leakMultiplicity_witnessA2_ne_zero :
    leakMultiplicity (witnessModel 2 (Nat.le_succ 1) .A 0 ∅ ∅) ≠ 0 := by
  have h := (witness_square_pair 2 (Nat.le_succ 1)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  omega

theorem parentMapReal_model1_ne_zero :
    parentMapReal model1 (fun _ => 1) ⟨(none, 0), by simp [model1_parentSlots]⟩ ≠ 0 := by
  rw [(model1_real_evaluations (fun _ => 1) (fun e => absurd e.2 (Finset.notMem_empty _))).1]
  exact one_ne_zero

theorem leaklessMapReal_model1_ne_one :
    leaklessMapReal model1 (fun e => absurd e.2 (Finset.notMem_empty _))
      ⟨(none, 0), by simp [model1_parentSlots]⟩ ≠ 1 := by
  rw [(model1_real_evaluations (fun _ => 1) (fun e => absurd e.2 (Finset.notMem_empty _))).2.1]
  exact zero_ne_one

theorem parentJacobianReal_model1_ne_zero :
    parentJacobianReal model1 (fun _ => 1) ⟨(none, 0), by simp [model1_parentSlots]⟩ none ≠ 0 := by
  rw [(model1_real_evaluations (fun _ => 1) (fun e => absurd e.2 (Finset.notMem_empty _))).2.2.1]
  exact one_ne_zero

/-- Negative test for `IsGenLocallyIdentifiable`: `K_3` with a single input has `7` parameters
(`6` directed edges plus `1` leak) and at most `6` coefficient slots (`3` denominator + `3`
numerator slots), so its parent Jacobian rank is at most `6 < 7`. -/
theorem not_isGenLocallyIdentifiable_K3SingleInput :
    ¬ IsGenLocallyIdentifiable modelK3SingleInput := by
  intro hident
  have hrank : parentGenericRank modelK3SingleInput ≤ (parentSlots modelK3SingleInput).card := by
    rw [parentGenericRank_eq_genRank]
    simpa [Fintype.card_coe] using genRank_le_card_height (parentJacobian modelK3SingleInput)
  have hslots : (parentSlots modelK3SingleInput).card ≤ 6 := by
    calc (parentSlots modelK3SingleInput).card
        ≤ Fintype.card (Option modelK3SingleInput.inputs × Fin 3) :=
          Finset.card_le_univ _
      _ = 6 := by
          rw [Fintype.card_prod, Fintype.card_option, Fintype.card_coe, Fintype.card_fin]
          simp [modelK3SingleInput]
  have hparam : paramCount modelK3SingleInput = 7 := by
    unfold paramCount modelK3SingleInput
    decide
  unfold IsGenLocallyIdentifiable at hident
  omega

theorem posOrthant_ones_mem :
    (fun _ : Fin 1 => (1 : ℝ)) ∈ PosOrthant (Fin 1) :=
  fun _ => zero_lt_one

theorem not_mem_posOrthant_zero :
    (fun _ : Fin 1 => (0 : ℝ)) ∉ PosOrthant (Fin 1) :=
  fun h => lt_irrefl (0 : ℝ) (h 0)

theorem isAnalyticChartAt_refl_zero :
    IsAnalyticChartAt (OpenPartialHomeomorph.refl ℝ) 0 :=
  ⟨Set.mem_univ 0, rfl, analyticAt_id, analyticAt_id⟩

theorem not_isAnalyticChartAt_refl_one :
    ¬ IsAnalyticChartAt (OpenPartialHomeomorph.refl ℝ) 1 := fun h =>
  one_ne_zero h.2.1

theorem squareNormalForm_check :
    squareNormalForm 1 1 (fun _ => 3, (2 : ℝ), fun _ => 5) =
      (fun _ => 3, (2 : ℝ), fun _ => 10) ∧
    squareNormalForm 1 1 (fun _ => 3, (0 : ℝ), fun _ => 1) =
      squareNormalForm 1 1 (fun _ => 3, (0 : ℝ), fun _ => 2) := by
  constructor
  · refine Prod.ext rfl (Prod.ext rfl (funext fun _ => by simp [squareNormalForm]; norm_num))
  · refine Prod.ext rfl (Prod.ext rfl (funext fun _ => by simp [squareNormalForm]))

theorem squareNormalForm_ne_zero :
    squareNormalForm 1 1 (fun _ => 3, (2 : ℝ), fun _ => 5) ≠
      (fun _ => 0, (0 : ℝ), fun _ => 0) := by
  intro h
  have h2 : (2 : ℝ) = 0 := congrArg (fun z => z.2.1) h
  norm_num at h2

theorem witness_defs_sanity :
    WitnessVersion.A ≠ WitnessVersion.B ∧
    (witnessU 2 1).1 = 0 ∧ (witnessO 2 1).1 = 1 ∧
    (witnessW 2 1 ⟨0, by omega⟩).1 = 2 ∧ (witnessV 2 1 ⟨0, by omega⟩).1 = 3 ∧
    (witnessP 2 1 ⟨0, by omega⟩).1 = 6 ∧
    (witnessChainEdges 2 (Nat.le_succ 1) 1).card = 2 ∧
    (witnessOptEdges 2 .A 0).card = 2 ∧
    (witnessOptEdges 2 .B 0).card = 1 ∧
    (witnessCrossEdges 2 0).card = 2 ∧
    (witnessFixedEdges 2 (Nat.le_succ 1) .A 0).card = 10 ∧
    (witnessModel 2 (Nat.le_succ 1) .A 0 ∅ ∅).edges.card = 14 := by
  decide

theorem witnessU_ne_witnessO_sanity : witnessU 2 1 ≠ witnessO 2 1 :=
  witnessU_ne_O 2 1

theorem witnessW_ne_witnessV_sanity :
    witnessW 2 1 ⟨0, by omega⟩ ≠ witnessV 2 1 ⟨0, by omega⟩ :=
  witnessW_ne_V 2 1 ⟨0, by omega⟩ ⟨0, by omega⟩

theorem witnessP_ne_witnessU_sanity :
    witnessP 2 1 ⟨0, by omega⟩ ≠ witnessU 2 1 :=
  (witnessU_ne_P 2 1 ⟨0, by omega⟩).symm

theorem witnessChainEdges_ne_empty :
    witnessChainEdges 2 (Nat.le_succ 1) 1 ≠ ∅ := by
  intro h
  have hc := congrArg Finset.card h
  rw [witnessChainEdges_card] at hc
  simp at hc

theorem witnessFixedEdges_ne_empty :
    witnessFixedEdges 2 (Nat.le_succ 1) .A 0 ≠ ∅ := by
  intro h
  have hc := congrArg Finset.card h
  rw [witnessFixedEdges_card] at hc
  simp at hc

theorem witnessOptEdges_A_ne_B :
    witnessOptEdges 2 .A 0 ≠ witnessOptEdges 2 .B 0 := by
  intro h
  have hc := congrArg Finset.card h
  rw [witnessOptEdges_card, witnessOptEdges_card] at hc
  norm_num at hc

theorem witnessCrossEdges_ne_empty :
    witnessCrossEdges 2 0 ≠ ∅ := by
  intro h
  have hc := congrArg Finset.card h
  rw [witnessCrossEdges_card] at hc
  norm_num at hc

theorem witnessModel_A_ne_B :
    witnessModel 2 (Nat.le_succ 1) .A 0 ∅ ∅ ≠
      witnessModel 2 (Nat.le_succ 1) .B 0 ∅ ∅ := by
  intro h
  have hd := congrArg defect h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hAd, -, -, hBd, -⟩ :=
    witness_square_pair 2 (Nat.le_succ 1)
  omega

/-! ### Canonical `∃ binders, True` hypothesis-satisfiability witnesses (`C1`–`C5`) -/

/-- **C1 hypothesis-satisfiability witness:** inhabits every binder of
`universal_bounds_and_leak_multiplicity`. -/
theorem universal_bounds_and_leak_multiplicity_hyp_sat :
    ∃ (n : ℕ) (M : LCM n) (_ : IsValidLCM M) (_ : IsGenLocallyIdentifiable M), True :=
  ⟨1, model1, model1_isValid, model1_isGenLocallyIdentifiable, trivial⟩

/-- **C2 hypothesis-satisfiability witness:** inhabits every binder of
`witness_family_exact_invariants` (proved using `m = 2`, `q = 1`, and a singleton `omitOpt`). -/
theorem witness_family_exact_invariants_hyp_sat :
    ∃ (m : ℕ) (_ : 1 ≤ m) (ver : WitnessVersion) (q : ℕ)
      (omitOpt skipCross : Finset (Fin (2 * m + 2 + q) × Fin (2 * m + 2 + q)))
      (_ : omitOpt ⊆ witnessOptEdges m ver q)
      (_ : skipCross ⊆ witnessCrossEdges m q), True :=
  ⟨2, Nat.le_succ 1, .A, 1,
    {(witnessV 2 1 ⟨0, by omega⟩, witnessO 2 1)}, ∅,
    fun e he => by
      rw [Finset.mem_singleton] at he
      subst he
      exact Finset.mem_image.2 ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩,
    Finset.empty_subset _, trivial⟩

/-- **C3 hypothesis-satisfiability witness:** inhabits every binder of
`exact_defect_range_classification`. -/
theorem exact_defect_range_classification_hyp_sat :
    ∃ (m : ℕ) (_ : 1 ≤ m) (_ _ : ℕ), True :=
  ⟨2, Nat.le_succ 1, 1, 1, trivial⟩

/-- **C4 hypothesis-satisfiability witness:** inhabits every binder of
`square_dichotomy_and_six_vertex_pair`. -/
theorem square_dichotomy_and_six_vertex_pair_hyp_sat :
    ∃ (m : ℕ) (_ : 1 ≤ m), True :=
  ⟨2, Nat.le_succ 1, trivial⟩

/-- **C5 hypothesis-satisfiability witness:** inhabits every binder of
`square_local_real_analytic_normal_form`. -/
theorem square_local_real_analytic_normal_form_hyp_sat :
    ∃ (n : ℕ) (M : LCM n) (_ : IsValidLCM M) (_ : IsGenLocallyIdentifiable M)
      (_ : excessSlots M = 0) (_ : leakMultiplicity M = defect M), True :=
  ⟨1, model1, model1_isValid, model1_isGenLocallyIdentifiable,
    model1_excessSlots, model1_leakMultiplicity.trans model1_defect.symm, trivial⟩

/-! ### Inner-quantifier and nontrivial instance checks (`C1`–`C5`) -/

/-- **C1 inner-premise check:** there exists a valid identifiable model with `defect M = 2`
admitting a strictly positive edge-rate vector `k₀ ∈ PosOrthant M.edges` attaining
`leaklessGenericRank M` (witnessed in the proof by `witnessModel 2 _ .A 0 ∅ ∅`). -/
theorem universal_bounds_and_leak_multiplicity_inner_check :
    ∃ (n : ℕ) (M : LCM n),
      IsValidLCM M ∧ IsGenLocallyIdentifiable M ∧
      defect M = 2 ∧
      ∃ k₀ ∈ PosOrthant M.edges, (leaklessJacobianReal M k₀).rank = leaklessGenericRank M := by
  let M := witnessModel 2 (Nat.le_succ 1) .A 0 ∅ ∅
  obtain ⟨hval, -, -, -, hident, -, hdef, -⟩ :=
    witness_family_exact_invariants 2 (Nat.le_succ 1) .A 0 ∅ ∅
      (Finset.empty_subset _) (Finset.empty_subset _)
  obtain ⟨-, -, -, -, -, -, hdense, -⟩ :=
    universal_bounds_and_leak_multiplicity M hval hident
  have h1 : (fun _ : M.edges => (1 : ℝ)) ∈ PosOrthant M.edges := fun _ => zero_lt_one
  have hmem := hdense h1
  rw [mem_closure_iff_nhds] at hmem
  rcases hmem Set.univ Filter.univ_mem with ⟨k₀, -, hk₀_pos, hk₀_rank⟩
  refine ⟨_, M, hval, hident, ?_, k₀, hk₀_pos, hk₀_rank⟩
  simpa using hdef

/-- Negative test for `leaklessJacobianReal`: on the 6-vertex witness `M_A`, the real leakless
Jacobian is not identically zero across the positive orthant (generic rank `12`). -/
theorem not_forall_leaklessJacobianReal_zero :
    ¬ ∀ k ∈ PosOrthant (witnessModel 2 (Nat.le_succ 1) .A 0 ∅ ∅).edges,
      leaklessJacobianReal (witnessModel 2 (Nat.le_succ 1) .A 0 ∅ ∅) k = 0 := by
  intro hall
  let M := witnessModel 2 (Nat.le_succ 1) .A 0 ∅ ∅
  obtain ⟨hval, -, -, -, hident, -, -, -⟩ :=
    witness_family_exact_invariants 2 (Nat.le_succ 1) .A 0 ∅ ∅
      (Finset.empty_subset _) (Finset.empty_subset _)
  obtain ⟨-, -, -, -, -, -, hdense, -⟩ :=
    universal_bounds_and_leak_multiplicity M hval hident
  have h1 : (fun _ : M.edges => (1 : ℝ)) ∈ PosOrthant M.edges := fun _ => zero_lt_one
  have hmem := hdense h1
  rw [mem_closure_iff_nhds] at hmem
  rcases hmem Set.univ Filter.univ_mem with ⟨k₀, -, hk₀_pos, hk₀_rank⟩
  have hzero : (leaklessJacobianReal M k₀).rank = 0 := by
    rw [hall k₀ hk₀_pos, Matrix.rank_zero]
  have h12 : leaklessGenericRank M = 12 := six_vertex_counts.2.2.2.2.2
  omega

/-- **C3 concrete interior realization check:** at `m = 2`, `s = 1`, `d = 1` (interior to
`m - 1 - s ≤ d ≤ m`), there exists a valid identifiable model with `M.inputs.card = 2`,
`M.output ∉ M.inputs`, `excessSlots M = 1`, and `defect M = 1`. -/
theorem exact_defect_range_classification_interior_check :
    ∃ (n : ℕ) (M : LCM n),
      IsValidLCM M ∧ IsGenLocallyIdentifiable M ∧
      M.inputs.card = 2 ∧ M.output ∉ M.inputs ∧
      excessSlots M = 1 ∧ defect M = 1 := by
  obtain ⟨_, hreal⟩ := exact_defect_range_classification 2 (Nat.le_succ 1) 1 1
  obtain ⟨n, M, h1, h2, h3, h4, _, h5, h6, _⟩ := hreal ⟨by omega, by omega⟩
  exact ⟨n, M, h1, h2, h3, h4, h5, h6⟩

/-- **C4 both-disjuncts check:** there exists `m ≥ 1` (witnessed by `m = 2`) for which both
disjuncts `defect M = m - 1` and `defect M = m` in the dichotomy clause of
`square_dichotomy_and_six_vertex_pair` are inhabited by valid identifiable square models. -/
theorem square_dichotomy_both_disjuncts_check :
    ∃ (m : ℕ), 1 ≤ m ∧
      (∃ (n : ℕ) (M : LCM n), IsValidLCM M ∧ IsGenLocallyIdentifiable M ∧
        M.inputs.card = m ∧ M.output ∉ M.inputs ∧ excessSlots M = 0 ∧ defect M = m - 1) ∧
      (∃ (n : ℕ) (M : LCM n), IsValidLCM M ∧ IsGenLocallyIdentifiable M ∧
        M.inputs.card = m ∧ M.output ∉ M.inputs ∧ excessSlots M = 0 ∧ defect M = m) := by
  obtain ⟨hA1, hB1, hA5, hB5, hIeq, hOeq, -, hAI, hAO, -, -, -, -, hAs, hAd, -, hBs, hBd, -⟩ :=
    witness_square_pair 2 (Nat.le_succ 1)
  refine ⟨2, Nat.le_succ 1,
    ⟨_, _, hB1, hB5, (congrArg Finset.card hIeq.symm).trans hAI, by rwa [← hOeq, ← hIeq], hBs, hBd⟩,
    ⟨_, _, hA1, hA5, hAI, hAO, hAs, hAd⟩⟩

/-- **C5 nontrivial singular-fiber check:** there exists a valid identifiable square model with
`leakMultiplicity M = defect M` and `defect M = 2 > 0` (witnessed by `witnessModel 2 _ .A 0 ∅ ∅`). -/
theorem square_local_real_analytic_normal_form_nontrivial_check :
    ∃ (n : ℕ) (M : LCM n),
      IsValidLCM M ∧ IsGenLocallyIdentifiable M ∧
      excessSlots M = 0 ∧ leakMultiplicity M = defect M ∧
      defect M = 2 := by
  obtain ⟨hA1, -, hA5, -, -, -, -, -, -, -, -, -, -, hAs, hAd, hAnu, -, -, -⟩ :=
    witness_square_pair 2 (Nat.le_succ 1)
  exact ⟨_, _, hA1, hA5, hAs, hAnu.trans hAd.symm, hAd⟩

end LeakRemovalRange.Sanity
