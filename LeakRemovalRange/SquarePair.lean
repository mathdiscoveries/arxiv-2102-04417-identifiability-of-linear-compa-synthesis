/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LeakRemovalRange.Universal
public import LeakRemovalRange.Witness

/-!
# C4: the square dichotomy and the single-edge-swap pair

At `s = 0` with `O ∉ I` the universal bounds leave `d ∈ {m - 1, m}`. The square witnesses
`M_A = witnessModel m hm .A 0 ∅ ∅` and `M_B = witnessModel m hm .B 0 ∅ ∅` realize both values with
the same input, output and leak sets, and differ by swapping `(V_1, O)` for `(O, U)`. At `m = 2`
both have `14` edges, so `rank J_G = 14 - d` is `13` for `B` and `12` for `A`.
-/

@[expose] public section

namespace LeakRemovalRange

open Classical

theorem square_defect_dichotomy (m : ℕ) {n : ℕ} (M : LCM n) (hvalid : IsValidLCM M)
    (hident : IsGenLocallyIdentifiable M) (hI : M.inputs.card = m) (hO : M.output ∉ M.inputs)
    (hs : excessSlots M = 0) :
    defect M = m - 1 ∨ defect M = m := by
  obtain ⟨-, hlow, hup, -⟩ := universal_bounds_and_leak_multiplicity M hvalid hident
  rw [ite_eq_right hO] at hup
  omega

theorem witness_square_pair (m : ℕ) (hm : 1 ≤ m) :
    IsValidLCM (witnessModel m hm .A 0 ∅ ∅) ∧ IsValidLCM (witnessModel m hm .B 0 ∅ ∅) ∧
    IsGenLocallyIdentifiable (witnessModel m hm .A 0 ∅ ∅) ∧
    IsGenLocallyIdentifiable (witnessModel m hm .B 0 ∅ ∅) ∧
    (witnessModel m hm .A 0 ∅ ∅).inputs = (witnessModel m hm .B 0 ∅ ∅).inputs ∧
    (witnessModel m hm .A 0 ∅ ∅).output = (witnessModel m hm .B 0 ∅ ∅).output ∧
    (witnessModel m hm .A 0 ∅ ∅).leak = (witnessModel m hm .B 0 ∅ ∅).leak ∧
    (witnessModel m hm .A 0 ∅ ∅).inputs.card = m ∧
    (witnessModel m hm .A 0 ∅ ∅).output ∉ (witnessModel m hm .A 0 ∅ ∅).inputs ∧
    (witnessModel m hm .A 0 ∅ ∅).leak ∈ (witnessModel m hm .A 0 ∅ ∅).inputs ∧
    (witnessV m 0 ⟨0, hm⟩, witnessO m 0) ∈ (witnessModel m hm .A 0 ∅ ∅).edges ∧
    (witnessO m 0, witnessU m 0) ∉ (witnessModel m hm .A 0 ∅ ∅).edges ∧
    (witnessModel m hm .B 0 ∅ ∅).edges = insert (witnessO m 0, witnessU m 0)
      ((witnessModel m hm .A 0 ∅ ∅).edges.erase (witnessV m 0 ⟨0, hm⟩, witnessO m 0)) ∧
    excessSlots (witnessModel m hm .A 0 ∅ ∅) = 0 ∧
    defect (witnessModel m hm .A 0 ∅ ∅) = m ∧
    leakMultiplicity (witnessModel m hm .A 0 ∅ ∅) = m ∧
    excessSlots (witnessModel m hm .B 0 ∅ ∅) = 0 ∧
    defect (witnessModel m hm .B 0 ∅ ∅) = m - 1 ∧
    leakMultiplicity (witnessModel m hm .B 0 ∅ ∅) = m - 1 := by
  obtain ⟨hA1, hA2, hA3, hA4, hA5, hA6, hA7, hA8⟩ :=
    witness_family_exact_invariants m hm .A 0 ∅ ∅ (Finset.empty_subset _)
      (Finset.empty_subset _)
  obtain ⟨hB1, -, -, -, hB5, hB6, hB7, hB8⟩ :=
    witness_family_exact_invariants m hm .B 0 ∅ ∅ (Finset.empty_subset _)
      (Finset.empty_subset _)
  obtain ⟨hs1, hs2, hs3⟩ := witnessModel_swap m hm
  have hdA : defect (witnessModel m hm .A 0 ∅ ∅) = m := by
    rw [hA7]
    simp
  have hdB : defect (witnessModel m hm .B 0 ∅ ∅) = m - 1 := by
    rw [hB7]
    simp
  have hsA : excessSlots (witnessModel m hm .A 0 ∅ ∅) = 0 := by
    rw [hA6]
    simp
  have hsB : excessSlots (witnessModel m hm .B 0 ∅ ∅) = 0 := by
    rw [hB6]
    simp
  exact ⟨hA1, hB1, hA5, hB5, rfl, rfl, rfl, hA2, hA3, hA4, hs1, hs2, hs3, hsA, hdA,
    hA8.trans hdA, hsB, hdB, hB8.trans hdB⟩

theorem six_vertex_counts :
    paramCount (witnessModel 2 (Nat.le_succ 1) .A 0 ∅ ∅) = 15 ∧
    paramCount (witnessModel 2 (Nat.le_succ 1) .B 0 ∅ ∅) = 15 ∧
    (witnessModel 2 (Nat.le_succ 1) .A 0 ∅ ∅).edges.card = 14 ∧
    (witnessModel 2 (Nat.le_succ 1) .B 0 ∅ ∅).edges.card = 14 ∧
    leaklessGenericRank (witnessModel 2 (Nat.le_succ 1) .B 0 ∅ ∅) = 13 ∧
    leaklessGenericRank (witnessModel 2 (Nat.le_succ 1) .A 0 ∅ ∅) = 12 := by
  have hdA : defect (witnessModel 2 (Nat.le_succ 1) .A 0 ∅ ∅) = 2 := by
    rw [(witness_family_exact_invariants 2 (Nat.le_succ 1) .A 0 ∅ ∅ (Finset.empty_subset _)
      (Finset.empty_subset _)).2.2.2.2.2.2.1]
    simp
  have hdB : defect (witnessModel 2 (Nat.le_succ 1) .B 0 ∅ ∅) = 1 := by
    rw [(witness_family_exact_invariants 2 (Nat.le_succ 1) .B 0 ∅ ∅ (Finset.empty_subset _)
      (Finset.empty_subset _)).2.2.2.2.2.2.1]
    simp
  have hEA := witnessModel_edges_card 2 (Nat.le_succ 1) .A 0 ∅ ∅ (Finset.empty_subset _)
    (Finset.empty_subset _)
  have hEB := witnessModel_edges_card 2 (Nat.le_succ 1) .B 0 ∅ ∅ (Finset.empty_subset _)
    (Finset.empty_subset _)
  rw [Finset.card_empty] at hEA hEB
  simp only [Nat.reduceSub, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, add_zero] at hEA hEB
  have hlA := leaklessGenericRank_le_card (witnessModel 2 (Nat.le_succ 1) .A 0 ∅ ∅)
  have hlB := leaklessGenericRank_le_card (witnessModel 2 (Nat.le_succ 1) .B 0 ∅ ∅)
  unfold defect at hdA hdB
  unfold paramCount
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem square_dichotomy_and_six_vertex_pair (m : ℕ) (hm : 1 ≤ m) :
    (∀ {n : ℕ} (M : LCM n),
      IsValidLCM M → IsGenLocallyIdentifiable M →
      M.inputs.card = m → M.output ∉ M.inputs → excessSlots M = 0 →
      defect M = m - 1 ∨ defect M = m) ∧
    (let MA := witnessModel m hm .A 0 ∅ ∅
     let MB := witnessModel m hm .B 0 ∅ ∅
     IsValidLCM MA ∧ IsValidLCM MB ∧
     IsGenLocallyIdentifiable MA ∧ IsGenLocallyIdentifiable MB ∧
     MA.inputs = MB.inputs ∧ MA.output = MB.output ∧ MA.leak = MB.leak ∧
     MA.inputs.card = m ∧ MA.output ∉ MA.inputs ∧ MA.leak ∈ MA.inputs ∧
     (witnessV m 0 ⟨0, hm⟩, witnessO m 0) ∈ MA.edges ∧
     (witnessO m 0, witnessU m 0) ∉ MA.edges ∧
     MB.edges = insert (witnessO m 0, witnessU m 0)
       (MA.edges.erase (witnessV m 0 ⟨0, hm⟩, witnessO m 0)) ∧
     excessSlots MA = 0 ∧ defect MA = m ∧ leakMultiplicity MA = m ∧
     excessSlots MB = 0 ∧ defect MB = m - 1 ∧ leakMultiplicity MB = m - 1) ∧
    (let MA2 := witnessModel 2 (Nat.le_succ 1) .A 0 ∅ ∅
     let MB2 := witnessModel 2 (Nat.le_succ 1) .B 0 ∅ ∅
     paramCount MA2 = 15 ∧ paramCount MB2 = 15 ∧
     MA2.edges.card = 14 ∧ MB2.edges.card = 14 ∧
     leaklessGenericRank MB2 = 13 ∧ leaklessGenericRank MA2 = 12) :=
  ⟨fun M hvalid hident hI hO hs => square_defect_dichotomy m M hvalid hident hI hO hs,
    witness_square_pair m hm, six_vertex_counts⟩

end LeakRemovalRange
