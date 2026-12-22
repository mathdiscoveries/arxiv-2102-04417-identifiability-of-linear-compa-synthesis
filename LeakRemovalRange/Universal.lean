/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LeakRemovalRange.Bounds
public import LeakRemovalRange.ConstantRank
public import LeakRemovalRange.UpperBound

/-!
# C1: universal bounds, generic rank and the local fiber chart

Assembly of Section 1: `d ≤ ν`, `m - 1 - s ≤ d`, `d ≤ m - 1_{O ∈ I}`, open dense generic
rank on the positive orthants, and the centered analytic fiber chart of dimension `d`.
-/

@[expose] public section

open scoped Topology

namespace LeakRemovalRange

theorem universal_bounds_and_leak_multiplicity {n : ℕ} (M : LCM n)
    (hvalid : IsValidLCM M) (hident : IsGenLocallyIdentifiable M) :
    defect M ≤ leakMultiplicity M ∧
    M.inputs.card - 1 - excessSlots M ≤ defect M ∧
    defect M ≤ M.inputs.card - (if M.output ∈ M.inputs then 1 else 0) ∧
    IsOpen { r ∈ PosOrthant (Option M.edges) |
      (parentJacobianReal M r).rank = parentGenericRank M } ∧
    PosOrthant (Option M.edges) ⊆
      closure { r ∈ PosOrthant (Option M.edges) |
        (parentJacobianReal M r).rank = parentGenericRank M } ∧
    IsOpen { k ∈ PosOrthant M.edges |
      (leaklessJacobianReal M k).rank = leaklessGenericRank M } ∧
    PosOrthant M.edges ⊆
      closure { k ∈ PosOrthant M.edges |
        (leaklessJacobianReal M k).rank = leaklessGenericRank M } ∧
    ∀ k₀ ∈ PosOrthant M.edges,
      (leaklessJacobianReal M k₀).rank = leaklessGenericRank M →
      ∃ Φ : OpenPartialHomeomorph (M.edges → ℝ)
          ((Fin (leaklessGenericRank M) → ℝ) × (Fin (defect M) → ℝ)),
        IsAnalyticChartAt Φ k₀ ∧
        ∀ᶠ k in 𝓝 k₀, leaklessMapReal M k = leaklessMapReal M k₀ ↔ (Φ k).1 = 0 := by
  refine ⟨defect_le_leakMultiplicity hident, inputs_card_sub_le_defect hvalid,
    defect_le_inputs_card_sub hvalid hident,
    isOpen_posOrthant.inter (isOpen_setOf_rank_eq_genRank (parentJacobian M)),
    posOrthant_subset_closure_rank_eq_genRank (parentJacobian M),
    isOpen_posOrthant.inter (isOpen_setOf_rank_eq_genRank (leaklessJacobian M)),
    posOrthant_subset_closure_rank_eq_genRank (leaklessJacobian M), ?_⟩
  intro k₀ _ hk₀
  have hle := leaklessGenericRank_le_card M
  have hd : leaklessGenericRank M + defect M = Fintype.card M.edges := by
    rw [Fintype.card_coe]
    unfold defect
    omega
  exact exists_analytic_fiber_chart
    (fun α : parentSlots M => setLeakZero M (slotPoly M α.1)) rfl hd k₀ hk₀

end LeakRemovalRange
