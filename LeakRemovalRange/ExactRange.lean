/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LeakRemovalRange.Universal
public import LeakRemovalRange.Witness

/-!
# C3: the exact defect range at fixed `m` and `s`

Necessity is the pair of universal bounds `m - 1 - s ≤ d ≤ m` (with `O ∉ I`). Sufficiency uses
the witness family: version `A` with no omitted edge for `d = m`, version `B` with
`m - 1 - d` omitted `V_i → O` edges for `d ≤ m - 1`, and the remaining excess
`s - t = m q + c` (`c < m ≤ 2 (m - 1)² + 1`) spent on `q` subdivisions and `c` skipped cross
edges.
-/

@[expose] public section

namespace LeakRemovalRange

open Classical

/-- Every `d` with `m - 1 - s ≤ d ≤ m` is realized by a witness model with `ν = d`. -/
theorem witness_realization (m : ℕ) (hm : 1 ≤ m) (s d : ℕ) (h : m - 1 - s ≤ d ∧ d ≤ m) :
    ∃ (n : ℕ) (M : LCM n),
      IsValidLCM M ∧ IsGenLocallyIdentifiable M ∧
      M.inputs.card = m ∧ M.output ∉ M.inputs ∧ M.leak ∈ M.inputs ∧
      excessSlots M = s ∧ defect M = d ∧ leakMultiplicity M = d := by
  obtain ⟨ver, t, hts, htopt, hdef⟩ : ∃ (ver : WitnessVersion) (t : ℕ), t ≤ s ∧
      t ≤ (match ver with | .A => m | .B => m - 1) ∧
      (match ver with | .A => m - t | .B => m - 1 - t) = d := by
    by_cases hdm : d = m
    · exact ⟨.A, 0, Nat.zero_le _, Nat.zero_le _, by show m - 0 = d; omega⟩
    · exact ⟨.B, m - 1 - d, by omega, by show m - 1 - d ≤ m - 1; omega,
        by show m - 1 - (m - 1 - d) = d; omega⟩
  obtain ⟨q, c, hqc, hcm⟩ : ∃ q c : ℕ, m * q + c = s - t ∧ c < m :=
    ⟨(s - t) / m, (s - t) % m, Nat.div_add_mod _ _, Nat.mod_lt _ (by omega)⟩
  obtain ⟨omitOpt, homit, hoc⟩ := Finset.exists_subset_card_eq
    (s := witnessOptEdges m ver q) (n := t) (by rw [witnessOptEdges_card]; exact htopt)
  have hsq : m - 1 ≤ (m - 1) ^ 2 := by
    rw [Nat.pow_two]
    exact Nat.le_mul_self _
  obtain ⟨skipCross, hskip, hsc⟩ := Finset.exists_subset_card_eq
    (s := witnessCrossEdges m q) (n := c) (by rw [witnessCrossEdges_card]; omega)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    witness_family_exact_invariants m hm ver q omitOpt skipCross homit hskip
  have hd : defect (witnessModel m hm ver q omitOpt skipCross) = d := by
    rw [h7, hoc]
    cases ver <;> exact hdef
  refine ⟨_, _, h1, h5, h2, h3, h4, ?_, hd, h8.trans hd⟩
  rw [h6, hoc, hsc]
  omega

theorem exact_defect_range_classification (m : ℕ) (hm : 1 ≤ m) (s d : ℕ) :
    ((∃ (n : ℕ) (M : LCM n),
        IsValidLCM M ∧ IsGenLocallyIdentifiable M ∧
        M.inputs.card = m ∧ M.output ∉ M.inputs ∧
        excessSlots M = s ∧ defect M = d) ↔
      (m - 1 - s ≤ d ∧ d ≤ m)) ∧
    ((m - 1 - s ≤ d ∧ d ≤ m) →
      ∃ (n : ℕ) (M : LCM n),
        IsValidLCM M ∧ IsGenLocallyIdentifiable M ∧
        M.inputs.card = m ∧ M.output ∉ M.inputs ∧ M.leak ∈ M.inputs ∧
        excessSlots M = s ∧ defect M = d ∧ leakMultiplicity M = d) := by
  refine ⟨⟨?_, fun h => ?_⟩, witness_realization m hm s d⟩
  · rintro ⟨n, M, hvalid, hident, hI, hO, hs, hd⟩
    obtain ⟨-, hlow, hup, -⟩ := universal_bounds_and_leak_multiplicity M hvalid hident
    rw [ite_eq_right hO] at hup
    omega
  · obtain ⟨n, M, h1, h2, h3, h4, -, h6, h7, -⟩ := witness_realization m hm s d h
    exact ⟨n, M, h1, h2, h3, h4, h6, h7⟩

end LeakRemovalRange
