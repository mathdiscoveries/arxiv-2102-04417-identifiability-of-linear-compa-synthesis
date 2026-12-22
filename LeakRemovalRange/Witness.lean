/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LeakRemovalRange.Bounds
public import LeakRemovalRange.WitnessJacobian
import Mathlib.Tactic.Ring

/-!
# C2: exact invariants of the explicit witness family

A `p × p` minor of `J_F` not divisible by `h^{k+1}` is nonzero, so the parent is generically
locally identifiable, and it forces `ν ≤ k`. Together with `d ≤ ν` (Section 1) and the `k`
independent hidden symmetries (`k ≤ d`), this pins `d = ν = k`, the number of present
`V_i → O` edges. The excess follows from the slot count and the edge count.
-/

@[expose] public section

namespace LeakRemovalRange

open Classical

/-- A row selection whose minor is not divisible by `h^{k+1}`, together with `k ≤ d`, gives
identifiability and `d = ν = k`. -/
theorem ident_and_exact_of_minor_not_dvd {n : ℕ} {M : LCM n} {k : ℕ}
    (rows : Option M.edges → parentSlots M)
    (hrows : ¬ (MvPolynomial.X none : MvPolynomial (Option M.edges) ℚ) ^ (k + 1) ∣
      ((parentJacobian M).submatrix rows id).det)
    (hk : k ≤ defect M) :
    IsGenLocallyIdentifiable M ∧ defect M = k ∧ leakMultiplicity M = k := by
  have hdet : ((parentJacobian M).submatrix rows id).det ≠ 0 := by
    intro h0
    rw [h0] at hrows
    exact hrows (dvd_zero _)
  have hident : IsGenLocallyIdentifiable M := by
    unfold IsGenLocallyIdentifiable paramCount
    rw [parentGenericRank_eq_genRank, genRank_eq_card_of_det_ne_zero _ rows hdet,
      Fintype.card_option, Fintype.card_coe]
  have hnu : leakMultiplicity M ≤ k := by
    by_contra hlt
    exact hrows ((leakPowDividesMinors_iff_le hident (k + 1)).mpr (by omega) rows)
  have hdnu := defect_le_leakMultiplicity hident
  exact ⟨hident, by omega, by omega⟩

/-- Arithmetic of the excess: `#F - p = m q + |omitOpt| + |skipCross|`. -/
theorem witness_excess_arith (m q E t c : ℕ) (hm : 1 ≤ m)
    (hE : E + t + c = 6 * m + q + 2 * (m - 1) ^ 2) :
    2 * m ^ 2 + 2 * m + 3 + (m + 1) * q - (E + 1) = m * q + t + c := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have e1 : 2 * (m' + 1) ^ 2 + 2 * (m' + 1) + 3 + (m' + 1 + 1) * q =
      2 * m' ^ 2 + 6 * m' + 7 + m' * q + 2 * q := by ring
  have e2 : (m' + 1) * q = m' * q + q := by ring
  rw [Nat.add_sub_cancel] at hE
  rw [e1, e2]
  omega

theorem witness_family_exact_invariants (m : ℕ) (hm : 1 ≤ m) (ver : WitnessVersion) (q : ℕ)
    (omitOpt skipCross : Finset (Fin (2 * m + 2 + q) × Fin (2 * m + 2 + q)))
    (homit : omitOpt ⊆ witnessOptEdges m ver q)
    (hskip : skipCross ⊆ witnessCrossEdges m q) :
    let M := witnessModel m hm ver q omitOpt skipCross
    IsValidLCM M ∧
    M.inputs.card = m ∧
    M.output ∉ M.inputs ∧
    M.leak ∈ M.inputs ∧
    IsGenLocallyIdentifiable M ∧
    excessSlots M = m * q + omitOpt.card + skipCross.card ∧
    defect M = (match ver with | .A => m - omitOpt.card | .B => m - 1 - omitOpt.card) ∧
    leakMultiplicity M = defect M := by
  intro M
  obtain ⟨rows, hrows⟩ := witnessModel_exists_minor_not_dvd m hm ver q omitOpt skipCross
  obtain ⟨hident, hd, hnu⟩ := ident_and_exact_of_minor_not_dvd rows hrows
    (witnessOptEdges_sdiff_card_le_defect m hm ver q omitOpt skipCross)
  have hk := witnessOptEdges_sdiff_card m ver q omitOpt homit
  have hS := witnessModel_parentSlots_card m hm ver q omitOpt skipCross
  have hx := witness_excess_arith m q _ _ _ hm
    (witnessModel_edges_card m hm ver q omitOpt skipCross homit hskip)
  rw [← hS] at hx
  exact ⟨witnessModel_isValidLCM m hm ver q omitOpt skipCross,
    witnessModel_inputs_card m hm ver q omitOpt skipCross,
    witnessModel_output_not_mem_inputs m hm ver q omitOpt skipCross,
    witnessModel_leak_mem_inputs m hm ver q omitOpt skipCross,
    hident, hx, hd.trans hk, hnu.trans hd.symm⟩

end LeakRemovalRange
