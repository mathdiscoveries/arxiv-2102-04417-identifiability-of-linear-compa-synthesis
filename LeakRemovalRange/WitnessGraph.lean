/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LeakRemovalRange.Defs

/-!
# The witness family: graph facts

Validity (no self-loops, inputs nonempty, strong connectivity through `U → O` and the
in-arborescence `P → W_1 → U`, `V_i → U`, `W_i → U` with the out-edges `O → W_i`, `O → P_1`),
input, output and leak placement, the cardinalities of the optional families, the edge count
`|E| + |omitOpt| + |skipCross| = 6m + q + 2(m - 1)²`, and the single-edge swap between versions
`A` and `B` at `q = 0`.
-/

@[expose] public section

namespace LeakRemovalRange

open Classical

/-! ### Index arithmetic, injectivity and pairwise distinctness -/

@[simp] theorem witnessU_val (m q : ℕ) : (witnessU m q).1 = 0 := rfl
@[simp] theorem witnessO_val (m q : ℕ) : (witnessO m q).1 = 1 := rfl
@[simp] theorem witnessW_val (m q : ℕ) (i : Fin m) : (witnessW m q i).1 = 2 * i.1 + 2 := rfl
@[simp] theorem witnessV_val (m q : ℕ) (i : Fin m) : (witnessV m q i).1 = 2 * i.1 + 3 := rfl
@[simp] theorem witnessP_val (m q : ℕ) (ℓ : Fin q) : (witnessP m q ℓ).1 = 2 * m + 2 + ℓ.1 := rfl

theorem witnessW_injective (m q : ℕ) : Function.Injective (witnessW m q) := by
  intro i j h
  have hv := congrArg Fin.val h
  simp only [witnessW_val] at hv
  exact Fin.ext (by omega)

theorem witnessV_injective (m q : ℕ) : Function.Injective (witnessV m q) := by
  intro i j h
  have hv := congrArg Fin.val h
  simp only [witnessV_val] at hv
  exact Fin.ext (by omega)

theorem witnessP_injective (m q : ℕ) : Function.Injective (witnessP m q) := by
  intro i j h
  have hv := congrArg Fin.val h
  simp only [witnessP_val] at hv
  exact Fin.ext (by omega)

theorem witnessU_ne_O (m q : ℕ) : witnessU m q ≠ witnessO m q := by
  intro h; have := congrArg Fin.val h; simp at this

theorem witnessU_ne_W (m q : ℕ) (i : Fin m) : witnessU m q ≠ witnessW m q i := by
  intro h; have := congrArg Fin.val h; simp at this

theorem witnessU_ne_V (m q : ℕ) (i : Fin m) : witnessU m q ≠ witnessV m q i := by
  intro h; have := congrArg Fin.val h; simp at this

theorem witnessU_ne_P (m q : ℕ) (ℓ : Fin q) : witnessU m q ≠ witnessP m q ℓ := by
  intro h; have := congrArg Fin.val h; simp at this; omega

theorem witnessO_ne_W (m q : ℕ) (i : Fin m) : witnessO m q ≠ witnessW m q i := by
  intro h; have := congrArg Fin.val h; simp at this

theorem witnessO_ne_V (m q : ℕ) (i : Fin m) : witnessO m q ≠ witnessV m q i := by
  intro h; have := congrArg Fin.val h; simp at this

theorem witnessO_ne_P (m q : ℕ) (ℓ : Fin q) : witnessO m q ≠ witnessP m q ℓ := by
  intro h; have := congrArg Fin.val h; simp at this; omega

theorem witnessW_ne_V (m q : ℕ) (i j : Fin m) : witnessW m q i ≠ witnessV m q j := by
  intro h; have := congrArg Fin.val h; simp at this; omega

theorem witnessW_ne_P (m q : ℕ) (i : Fin m) (ℓ : Fin q) : witnessW m q i ≠ witnessP m q ℓ := by
  intro h; have := congrArg Fin.val h; simp at this; omega

theorem witnessV_ne_P (m q : ℕ) (i : Fin m) (ℓ : Fin q) : witnessV m q i ≠ witnessP m q ℓ := by
  intro h; have := congrArg Fin.val h; simp at this; omega

/-- Every compartment of the witness family is `U`, `O`, some `W_i`, some `V_i`, or some `P_ℓ`. -/
theorem witness_vertex_cases (m q : ℕ) (x : Fin (2 * m + 2 + q)) :
    x = witnessU m q ∨ x = witnessO m q ∨
    (∃ i : Fin m, x = witnessW m q i) ∨
    (∃ i : Fin m, x = witnessV m q i) ∨
    (∃ ℓ : Fin q, x = witnessP m q ℓ) := by
  by_cases hx0 : x.1 = 0
  · exact Or.inl (Fin.ext hx0)
  by_cases hx1 : x.1 = 1
  · exact Or.inr (Or.inl (Fin.ext hx1))
  by_cases hxp : x.1 < 2 * m + 2
  · have hi : (x.1 - 2) / 2 < m := by omega
    by_cases hev : x.1 % 2 = 0
    · exact Or.inr (Or.inr (Or.inl ⟨⟨(x.1 - 2) / 2, hi⟩, Fin.ext (by simp; omega)⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(x.1 - 2) / 2, hi⟩, Fin.ext (by simp; omega)⟩)))
  · have hℓ : x.1 - (2 * m + 2) < q := by omega
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨x.1 - (2 * m + 2), hℓ⟩, Fin.ext (by simp; omega)⟩)))

/-! ### Edge family helpers -/

theorem witnessChainEdges_cases {m : ℕ} {hm : 1 ≤ m} {q : ℕ}
    {e : Fin (2 * m + 2 + q) × Fin (2 * m + 2 + q)}
    (he : e ∈ witnessChainEdges m hm q) :
    (e = (witnessO m q, witnessW m q ⟨0, hm⟩)) ∨
    (∃ ℓ : Fin q, e = (witnessO m q, witnessP m q ℓ)) ∨
    (∃ ℓ : Fin q, e = (witnessP m q ℓ, witnessW m q ⟨0, hm⟩)) ∨
    (∃ ℓ₁ ℓ₂ : Fin q, ℓ₁ ≠ ℓ₂ ∧ e = (witnessP m q ℓ₁, witnessP m q ℓ₂)) := by
  cases q with
  | zero =>
    simp only [witnessChainEdges, Finset.mem_singleton] at he
    exact Or.inl he
  | succ q' =>
    simp only [witnessChainEdges, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
      true_and] at he
    rcases he with rfl | rfl | ⟨ℓ, rfl⟩
    · exact Or.inr (Or.inl ⟨⟨0, Nat.zero_lt_succ q'⟩, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨⟨q', Nat.lt_succ_self q'⟩, rfl⟩))
    · refine Or.inr (Or.inr (Or.inr ⟨⟨ℓ.1, Nat.lt_succ_of_lt ℓ.2⟩,
        ⟨ℓ.1 + 1, Nat.succ_lt_succ ℓ.2⟩, ?_, rfl⟩))
      intro h
      have := congrArg Fin.val h
      simp at this

theorem mem_witnessModel_edges_of_fixed {m : ℕ} {hm : 1 ≤ m} {ver : WitnessVersion} {q : ℕ}
    {omitOpt skipCross : Finset (Fin (2 * m + 2 + q) × Fin (2 * m + 2 + q))}
    {e : Fin (2 * m + 2 + q) × Fin (2 * m + 2 + q)}
    (he : e ∈ witnessFixedEdges m hm ver q) :
    e ∈ (witnessModel m hm ver q omitOpt skipCross).edges :=
  Finset.mem_union_left _ (Finset.mem_union_left _ he)

theorem mem_witnessFixedEdges_UO (m : ℕ) (hm : 1 ≤ m) (ver : WitnessVersion) (q : ℕ) :
    (witnessU m q, witnessO m q) ∈ witnessFixedEdges m hm ver q := by
  simp [witnessFixedEdges]

theorem mem_witnessFixedEdges_chain {m : ℕ} {hm : 1 ≤ m} {ver : WitnessVersion} {q : ℕ}
    {e : Fin (2 * m + 2 + q) × Fin (2 * m + 2 + q)} (he : e ∈ witnessChainEdges m hm q) :
    e ∈ witnessFixedEdges m hm ver q := by
  simp [witnessFixedEdges, he]

theorem mem_witnessFixedEdges_OW (m : ℕ) (hm : 1 ≤ m) (ver : WitnessVersion) (q : ℕ)
    (i : Fin m) (hi : 0 < i.1) :
    (witnessO m q, witnessW m q i) ∈ witnessFixedEdges m hm ver q := by
  simp only [witnessFixedEdges, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, hi, rfl⟩))))

theorem mem_witnessFixedEdges_WU (m : ℕ) (hm : 1 ≤ m) (ver : WitnessVersion) (q : ℕ)
    (i : Fin m) :
    (witnessW m q i, witnessU m q) ∈ witnessFixedEdges m hm ver q := by
  simp only [witnessFixedEdges, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inl (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))

theorem mem_witnessFixedEdges_WV (m : ℕ) (hm : 1 ≤ m) (ver : WitnessVersion) (q : ℕ)
    (i : Fin m) :
    (witnessW m q i, witnessV m q i) ∈ witnessFixedEdges m hm ver q := by
  simp only [witnessFixedEdges, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))

theorem mem_witnessFixedEdges_VU (m : ℕ) (hm : 1 ≤ m) (ver : WitnessVersion) (q : ℕ)
    (i : Fin m) :
    (witnessV m q i, witnessU m q) ∈ witnessFixedEdges m hm ver q := by
  simp only [witnessFixedEdges, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inl (Or.inr ⟨i, rfl⟩)

theorem mem_witnessFixedEdges_W0V (m : ℕ) (hm : 1 ≤ m) (ver : WitnessVersion) (q : ℕ)
    (i : Fin m) (hi : 0 < i.1) :
    (witnessW m q ⟨0, hm⟩, witnessV m q i) ∈ witnessFixedEdges m hm ver q := by
  simp only [witnessFixedEdges, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  exact Or.inr ⟨i, hi, rfl⟩

/-- Case decomposition of an edge in `witnessFixedEdges`. -/
theorem witnessFixedEdges_cases {m : ℕ} {hm : 1 ≤ m} {ver : WitnessVersion} {q : ℕ}
    {e : Fin (2 * m + 2 + q) × Fin (2 * m + 2 + q)}
    (he : e ∈ witnessFixedEdges m hm ver q) :
    e = (witnessU m q, witnessO m q) ∨
    e ∈ witnessChainEdges m hm q ∨
    (ver = .B ∧ e = (witnessO m q, witnessU m q)) ∨
    (∃ i : Fin m, 0 < i.1 ∧ e = (witnessO m q, witnessW m q i)) ∨
    (∃ i : Fin m, e = (witnessW m q i, witnessU m q)) ∨
    (∃ i : Fin m, e = (witnessW m q i, witnessV m q i)) ∨
    (∃ i : Fin m, e = (witnessV m q i, witnessU m q)) ∨
    (∃ i : Fin m, 0 < i.1 ∧ e = (witnessW m q ⟨0, hm⟩, witnessV m q i)) := by
  simp only [witnessFixedEdges, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and] at he
  rcases he with (((((((rfl | h) | h) | ⟨i, hi, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩) |
      ⟨i, hi, rfl⟩)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl h)
  · cases ver with
    | A => simp at h
    | B =>
      simp only [Finset.mem_singleton] at h
      exact Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hi, rfl⟩))))))

theorem witnessOptEdges_cases {m : ℕ} {ver : WitnessVersion} {q : ℕ}
    {e : Fin (2 * m + 2 + q) × Fin (2 * m + 2 + q)}
    (he : e ∈ witnessOptEdges m ver q) :
    ∃ i : Fin m, e = (witnessV m q i, witnessO m q) := by
  cases ver with
  | A =>
    simp only [witnessOptEdges, Finset.mem_image, Finset.mem_univ, true_and] at he
    rcases he with ⟨i, rfl⟩
    exact ⟨i, rfl⟩
  | B =>
    simp only [witnessOptEdges, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at he
    rcases he with ⟨i, -, rfl⟩
    exact ⟨i, rfl⟩

theorem witnessCrossEdges_cases {m q : ℕ}
    {e : Fin (2 * m + 2 + q) × Fin (2 * m + 2 + q)}
    (he : e ∈ witnessCrossEdges m q) :
    (∃ i j : Fin m, 0 < i.1 ∧ i ≠ j ∧ e = (witnessW m q i, witnessW m q j)) ∨
    (∃ i j : Fin m, 0 < i.1 ∧ i ≠ j ∧ e = (witnessW m q i, witnessV m q j)) := by
  simp only [witnessCrossEdges, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product, Finset.mem_univ, true_and, and_true] at he
  rcases he with ⟨⟨i, j⟩, ⟨hi, hne⟩, rfl⟩ | ⟨⟨i, j⟩, ⟨hi, hne⟩, rfl⟩
  · exact Or.inl ⟨i, j, hi, hne, rfl⟩
  · exact Or.inr ⟨i, j, hi, hne, rfl⟩

theorem witnessModel_edges_cases {m : ℕ} {hm : 1 ≤ m} {ver : WitnessVersion} {q : ℕ}
    {omitOpt skipCross : Finset (Fin (2 * m + 2 + q) × Fin (2 * m + 2 + q))}
    {e : Fin (2 * m + 2 + q) × Fin (2 * m + 2 + q)}
    (he : e ∈ (witnessModel m hm ver q omitOpt skipCross).edges) :
    e ∈ witnessFixedEdges m hm ver q ∨
    e ∈ witnessOptEdges m ver q ∨
    e ∈ witnessCrossEdges m q := by
  simp only [witnessModel, Finset.mem_union, Finset.mem_sdiff] at he
  rcases he with (h | ⟨h, _⟩) | ⟨h, _⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-! ### Structural incidence properties (used in `WitnessSlots` and `WitnessSymmetry`) -/

theorem witnessModel_not_mem_WO (m : ℕ) (hm : 1 ≤ m) (ver : WitnessVersion) (q : ℕ)
    (omitOpt skipCross : Finset (Fin (2 * m + 2 + q) × Fin (2 * m + 2 + q))) (i : Fin m) :
    (witnessW m q i, witnessO m q) ∉ (witnessModel m hm ver q omitOpt skipCross).edges := by
  intro he
  rcases witnessModel_edges_cases he with hf | ho | hc
  · rcases witnessFixedEdges_cases hf with
      h | h | ⟨-, h⟩ | ⟨j, -, h⟩ | ⟨j, h⟩ | ⟨j, h⟩ | ⟨j, h⟩ | ⟨j, -, h⟩
    · exact witnessU_ne_W m q i (Prod.mk.inj h).1.symm
    · rcases witnessChainEdges_cases h with h' | ⟨ℓ, h'⟩ | ⟨ℓ, h'⟩ | ⟨ℓ₁, ℓ₂, -, h'⟩
      · exact witnessO_ne_W m q i (Prod.mk.inj h').1.symm
      · exact witnessO_ne_W m q i (Prod.mk.inj h').1.symm
      · exact witnessW_ne_P m q i ℓ (Prod.mk.inj h').1
      · exact witnessW_ne_P m q i ℓ₁ (Prod.mk.inj h').1
    · exact witnessO_ne_W m q i (Prod.mk.inj h).1.symm
    · exact witnessO_ne_W m q i (Prod.mk.inj h).1.symm
    · exact witnessU_ne_O m q (Prod.mk.inj h).2.symm
    · exact witnessO_ne_V m q j (Prod.mk.inj h).2
    · exact witnessW_ne_V m q i j (Prod.mk.inj h).1
    · exact witnessO_ne_V m q j (Prod.mk.inj h).2
  · obtain ⟨j, h⟩ := witnessOptEdges_cases ho
    exact witnessW_ne_V m q i j (Prod.mk.inj h).1
  · rcases witnessCrossEdges_cases hc with ⟨a, b, -, -, h⟩ | ⟨a, b, -, -, h⟩
    · exact witnessO_ne_W m q b (Prod.mk.inj h).2
    · exact witnessO_ne_V m q b (Prod.mk.inj h).2

theorem witnessModel_out_U {m : ℕ} {hm : 1 ≤ m} {ver : WitnessVersion} {q : ℕ}
    {omitOpt skipCross : Finset (Fin (2 * m + 2 + q) × Fin (2 * m + 2 + q))}
    {e : Fin (2 * m + 2 + q) × Fin (2 * m + 2 + q)}
    (he : e ∈ (witnessModel m hm ver q omitOpt skipCross).edges) (h1 : e.1 = witnessU m q) :
    e.2 = witnessO m q := by
  rcases witnessModel_edges_cases he with hf | ho | hc
  · rcases witnessFixedEdges_cases hf with
      rfl | h | ⟨-, rfl⟩ | ⟨j, -, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, -, rfl⟩
    · rfl
    · rcases witnessChainEdges_cases h with rfl | ⟨ℓ, rfl⟩ | ⟨ℓ, rfl⟩ | ⟨ℓ₁, ℓ₂, -, rfl⟩
      · exact absurd h1.symm (witnessU_ne_O m q)
      · exact absurd h1.symm (witnessU_ne_O m q)
      · exact absurd h1.symm (witnessU_ne_P m q ℓ)
      · exact absurd h1.symm (witnessU_ne_P m q ℓ₁)
    · exact absurd h1.symm (witnessU_ne_O m q)
    · exact absurd h1.symm (witnessU_ne_O m q)
    · exact absurd h1.symm (witnessU_ne_W m q j)
    · exact absurd h1.symm (witnessU_ne_W m q j)
    · exact absurd h1.symm (witnessU_ne_V m q j)
    · exact absurd h1.symm (witnessU_ne_W m q ⟨0, hm⟩)
  · obtain ⟨j, rfl⟩ := witnessOptEdges_cases ho
    exact absurd h1.symm (witnessU_ne_V m q j)
  · rcases witnessCrossEdges_cases hc with ⟨a, b, -, -, rfl⟩ | ⟨a, b, -, -, rfl⟩
    · exact absurd h1.symm (witnessU_ne_W m q a)
    · exact absurd h1.symm (witnessU_ne_W m q a)

theorem witnessModel_out_V {m : ℕ} {hm : 1 ≤ m} {ver : WitnessVersion} {q : ℕ}
    {omitOpt skipCross : Finset (Fin (2 * m + 2 + q) × Fin (2 * m + 2 + q))}
    (i : Fin m) {e : Fin (2 * m + 2 + q) × Fin (2 * m + 2 + q)}
    (he : e ∈ (witnessModel m hm ver q omitOpt skipCross).edges) (h1 : e.1 = witnessV m q i) :
    e.2 = witnessO m q ∨ e.2 = witnessU m q := by
  rcases witnessModel_edges_cases he with hf | ho | hc
  · rcases witnessFixedEdges_cases hf with
      rfl | h | ⟨-, rfl⟩ | ⟨j, -, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, -, rfl⟩
    · exact absurd h1 (witnessU_ne_V m q i)
    · rcases witnessChainEdges_cases h with rfl | ⟨ℓ, rfl⟩ | ⟨ℓ, rfl⟩ | ⟨ℓ₁, ℓ₂, -, rfl⟩
      · exact absurd h1 (witnessO_ne_V m q i)
      · exact absurd h1 (witnessO_ne_V m q i)
      · exact absurd h1 (witnessV_ne_P m q i ℓ).symm
      · exact absurd h1 (witnessV_ne_P m q i ℓ₁).symm
    · exact absurd h1 (witnessO_ne_V m q i)
    · exact absurd h1 (witnessO_ne_V m q i)
    · exact absurd h1 (witnessW_ne_V m q j i)
    · exact absurd h1 (witnessW_ne_V m q j i)
    · exact Or.inr rfl
    · exact absurd h1 (witnessW_ne_V m q ⟨0, hm⟩ i)
  · obtain ⟨j, rfl⟩ := witnessOptEdges_cases ho
    exact Or.inl rfl
  · rcases witnessCrossEdges_cases hc with ⟨a, b, -, -, rfl⟩ | ⟨a, b, -, -, rfl⟩
    · exact absurd h1 (witnessW_ne_V m q a i)
    · exact absurd h1 (witnessW_ne_V m q a i)

theorem witnessModel_in_V_src_W {m : ℕ} {hm : 1 ≤ m} {ver : WitnessVersion} {q : ℕ}
    {omitOpt skipCross : Finset (Fin (2 * m + 2 + q) × Fin (2 * m + 2 + q))}
    (i : Fin m) {e : Fin (2 * m + 2 + q) × Fin (2 * m + 2 + q)}
    (he : e ∈ (witnessModel m hm ver q omitOpt skipCross).edges) (h2 : e.2 = witnessV m q i) :
    ∃ k : Fin m, e.1 = witnessW m q k := by
  rcases witnessModel_edges_cases he with hf | ho | hc
  · rcases witnessFixedEdges_cases hf with
      rfl | h | ⟨-, rfl⟩ | ⟨j, -, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, -, rfl⟩
    · exact absurd h2 (witnessO_ne_V m q i)
    · rcases witnessChainEdges_cases h with rfl | ⟨ℓ, rfl⟩ | ⟨ℓ, rfl⟩ | ⟨ℓ₁, ℓ₂, -, rfl⟩
      · exact absurd h2 (witnessW_ne_V m q ⟨0, hm⟩ i)
      · exact absurd h2 (witnessV_ne_P m q i ℓ).symm
      · exact absurd h2 (witnessW_ne_V m q ⟨0, hm⟩ i)
      · exact absurd h2 (witnessV_ne_P m q i ℓ₂).symm
    · exact absurd h2 (witnessU_ne_V m q i)
    · exact absurd h2 (witnessW_ne_V m q j i)
    · exact absurd h2 (witnessU_ne_V m q i)
    · exact ⟨j, rfl⟩
    · exact absurd h2 (witnessU_ne_V m q i)
    · exact ⟨⟨0, hm⟩, rfl⟩
  · obtain ⟨j, rfl⟩ := witnessOptEdges_cases ho
    exact absurd h2 (witnessO_ne_V m q i)
  · rcases witnessCrossEdges_cases hc with ⟨a, b, -, -, rfl⟩ | ⟨a, b, -, -, rfl⟩
    · exact absurd h2 (witnessW_ne_V m q b i)
    · exact ⟨a, rfl⟩

theorem witnessModel_V_not_mem_inputs (m : ℕ) (hm : 1 ≤ m) (ver : WitnessVersion) (q : ℕ)
    (omitOpt skipCross : Finset (Fin (2 * m + 2 + q) × Fin (2 * m + 2 + q))) (i : Fin m) :
    witnessV m q i ∉ (witnessModel m hm ver q omitOpt skipCross).inputs := by
  simp only [witnessModel, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  rintro (h | ⟨j, -, h⟩)
  · exact witnessU_ne_V m q i h.symm
  · exact witnessW_ne_V m q j i h

/-! ### Validity and strong connectivity -/

theorem witnessModel_loopless {m : ℕ} {hm : 1 ≤ m} {ver : WitnessVersion} {q : ℕ}
    {omitOpt skipCross : Finset (Fin (2 * m + 2 + q) × Fin (2 * m + 2 + q))}
    {e : Fin (2 * m + 2 + q) × Fin (2 * m + 2 + q)}
    (he : e ∈ (witnessModel m hm ver q omitOpt skipCross).edges) : e.1 ≠ e.2 := by
  rcases witnessModel_edges_cases he with hf | ho | hc
  · rcases witnessFixedEdges_cases hf with
      rfl | h | ⟨-, rfl⟩ | ⟨i, -, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, -, rfl⟩
    · exact witnessU_ne_O m q
    · rcases witnessChainEdges_cases h with rfl | ⟨ℓ, rfl⟩ | ⟨ℓ, rfl⟩ | ⟨ℓ₁, ℓ₂, hne, rfl⟩
      · exact witnessO_ne_W m q ⟨0, hm⟩
      · exact witnessO_ne_P m q ℓ
      · exact (witnessW_ne_P m q ⟨0, hm⟩ ℓ).symm
      · exact fun h' => hne (witnessP_injective m q h')
    · exact (witnessU_ne_O m q).symm
    · exact witnessO_ne_W m q i
    · exact (witnessU_ne_W m q i).symm
    · exact witnessW_ne_V m q i i
    · exact (witnessU_ne_V m q i).symm
    · exact witnessW_ne_V m q ⟨0, hm⟩ i
  · obtain ⟨i, rfl⟩ := witnessOptEdges_cases ho
    exact (witnessO_ne_V m q i).symm
  · rcases witnessCrossEdges_cases hc with ⟨i, j, -, hne, rfl⟩ | ⟨i, j, -, -, rfl⟩
    · exact fun h' => hne (witnessW_injective m q h')
    · exact witnessW_ne_V m q i j

private theorem witness_chain_reach_P {m : ℕ} {hm : 1 ≤ m} {ver : WitnessVersion} {q' : ℕ}
    {omitOpt skipCross : Finset (Fin (2 * m + 2 + (q' + 1)) × Fin (2 * m + 2 + (q' + 1)))} :
    ∀ k : ℕ, ∀ hk : k < q' + 1,
      Relation.ReflTransGen
        (fun x y => (x, y) ∈ (witnessModel m hm ver (q' + 1) omitOpt skipCross).edges)
        (witnessO m (q' + 1)) (witnessP m (q' + 1) ⟨k, hk⟩) := by
  intro k
  induction k with
  | zero =>
    intro hk
    refine Relation.ReflTransGen.single (mem_witnessModel_edges_of_fixed
      (mem_witnessFixedEdges_chain ?_))
    simp [witnessChainEdges]
  | succ k ih =>
    intro hk
    have hk' : k < q' := Nat.lt_of_succ_lt_succ hk
    refine (ih (Nat.lt_succ_of_lt hk')).tail (mem_witnessModel_edges_of_fixed
      (mem_witnessFixedEdges_chain ?_))
    simp only [witnessChainEdges, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr (Or.inr ⟨⟨k, hk'⟩, rfl⟩)

private theorem witness_P_reach_last {m : ℕ} {hm : 1 ≤ m} {ver : WitnessVersion} {q' : ℕ}
    {omitOpt skipCross : Finset (Fin (2 * m + 2 + (q' + 1)) × Fin (2 * m + 2 + (q' + 1)))} :
    ∀ d : ℕ, ∀ (ℓ : Fin (q' + 1)), ℓ.1 + d = q' →
      Relation.ReflTransGen
        (fun x y => (x, y) ∈ (witnessModel m hm ver (q' + 1) omitOpt skipCross).edges)
        (witnessP m (q' + 1) ℓ) (witnessP m (q' + 1) ⟨q', Nat.lt_succ_self q'⟩) := by
  intro d
  induction d with
  | zero =>
    intro ℓ hℓ
    have h : ℓ = ⟨q', Nat.lt_succ_self q'⟩ := Fin.ext (by omega)
    rw [h]
  | succ d ih =>
    intro ℓ hℓ
    have hlt : ℓ.1 < q' := by omega
    have hstep : (witnessP m (q' + 1) ℓ,
        witnessP m (q' + 1) ⟨ℓ.1 + 1, Nat.succ_lt_succ hlt⟩) ∈
        (witnessModel m hm ver (q' + 1) omitOpt skipCross).edges := by
      refine mem_witnessModel_edges_of_fixed (mem_witnessFixedEdges_chain ?_)
      simp only [witnessChainEdges, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inr (Or.inr ⟨⟨ℓ.1, hlt⟩, rfl⟩)
    exact Relation.ReflTransGen.head hstep (ih ⟨ℓ.1 + 1, Nat.succ_lt_succ hlt⟩ (by dsimp; omega))

theorem witnessModel_isValidLCM (m : ℕ) (hm : 1 ≤ m) (ver : WitnessVersion) (q : ℕ)
    (omitOpt skipCross : Finset (Fin (2 * m + 2 + q) × Fin (2 * m + 2 + q))) :
    IsValidLCM (witnessModel m hm ver q omitOpt skipCross) := by
  let M := witnessModel m hm ver q omitOpt skipCross
  let R := fun x y : Fin (2 * m + 2 + q) => (x, y) ∈ M.edges
  have hUO : R (witnessU m q) (witnessO m q) :=
    mem_witnessModel_edges_of_fixed (mem_witnessFixedEdges_UO m hm ver q)
  have hWU : ∀ i : Fin m, R (witnessW m q i) (witnessU m q) :=
    fun i => mem_witnessModel_edges_of_fixed (mem_witnessFixedEdges_WU m hm ver q i)
  have hWV : ∀ i : Fin m, R (witnessW m q i) (witnessV m q i) :=
    fun i => mem_witnessModel_edges_of_fixed (mem_witnessFixedEdges_WV m hm ver q i)
  have hVU : ∀ i : Fin m, R (witnessV m q i) (witnessU m q) :=
    fun i => mem_witnessModel_edges_of_fixed (mem_witnessFixedEdges_VU m hm ver q i)
  have hOW0 : Relation.ReflTransGen R (witnessO m q) (witnessW m q ⟨0, hm⟩) := by
    cases q with
    | zero =>
      refine Relation.ReflTransGen.single (mem_witnessModel_edges_of_fixed
        (mem_witnessFixedEdges_chain ?_))
      simp [witnessChainEdges]
    | succ q' =>
      refine (witness_chain_reach_P q' (Nat.lt_succ_self q')).tail
        (mem_witnessModel_edges_of_fixed (mem_witnessFixedEdges_chain ?_))
      simp [witnessChainEdges]
  have hOW : ∀ i : Fin m, Relation.ReflTransGen R (witnessO m q) (witnessW m q i) := by
    intro i
    by_cases hi : i.1 = 0
    · have : i = ⟨0, hm⟩ := Fin.ext hi
      rw [this]
      exact hOW0
    · exact Relation.ReflTransGen.single (mem_witnessModel_edges_of_fixed
        (mem_witnessFixedEdges_OW m hm ver q i (by omega)))
  have htoO : ∀ u, Relation.ReflTransGen R u (witnessO m q) := by
    intro u
    rcases witness_vertex_cases m q u with rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨ℓ, rfl⟩
    · exact Relation.ReflTransGen.single hUO
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.head (hWU i) (Relation.ReflTransGen.single hUO)
    · exact Relation.ReflTransGen.head (hVU i) (Relation.ReflTransGen.single hUO)
    · cases q with
      | zero => exact ℓ.elim0
      | succ q' =>
        have hlast : R (witnessP m (q' + 1) ⟨q', Nat.lt_succ_self q'⟩)
            (witnessW m (q' + 1) ⟨0, hm⟩) := by
          refine mem_witnessModel_edges_of_fixed (mem_witnessFixedEdges_chain ?_)
          simp [witnessChainEdges]
        exact (witness_P_reach_last (q' - ℓ.1) ℓ (by omega)).trans
          (Relation.ReflTransGen.head hlast
            (Relation.ReflTransGen.head (hWU ⟨0, hm⟩) (Relation.ReflTransGen.single hUO)))
  have hfromO : ∀ v, Relation.ReflTransGen R (witnessO m q) v := by
    intro v
    rcases witness_vertex_cases m q v with rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨ℓ, rfl⟩
    · exact hOW0.tail (hWU ⟨0, hm⟩)
    · exact Relation.ReflTransGen.refl
    · exact hOW i
    · exact (hOW i).tail (hWV i)
    · cases q with
      | zero => exact ℓ.elim0
      | succ q' => exact witness_chain_reach_P ℓ.1 ℓ.2
  refine ⟨by omega, fun e he => witnessModel_loopless he,
    ⟨witnessU m q, Finset.mem_insert_self _ _⟩, fun u v => (htoO u).trans (hfromO v)⟩

/-! ### Input, output and leak placement -/

theorem card_fin_pos (m : ℕ) :
    ((Finset.univ : Finset (Fin m)).filter fun i => 0 < i.1).card = m - 1 := by
  cases m with
  | zero => simp
  | succ m' =>
    have h : (Finset.univ : Finset (Fin (m' + 1))).filter (fun i => 0 < i.1) =
        Finset.univ.erase ⟨0, Nat.zero_lt_succ m'⟩ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
        Fin.ext_iff, and_true]
      omega
    rw [h, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]

theorem witnessModel_inputs_card (m : ℕ) (hm : 1 ≤ m) (ver : WitnessVersion) (q : ℕ)
    (omitOpt skipCross : Finset (Fin (2 * m + 2 + q) × Fin (2 * m + 2 + q))) :
    (witnessModel m hm ver q omitOpt skipCross).inputs.card = m := by
  simp only [witnessModel]
  have hnotmem : witnessU m q ∉
      ((Finset.univ : Finset (Fin m)).filter fun i => 0 < i.1).image (witnessW m q) := by
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨i, -, hi⟩
    exact witnessU_ne_W m q i hi.symm
  rw [Finset.card_insert_of_notMem hnotmem,
    Finset.card_image_of_injective _ (witnessW_injective m q), card_fin_pos]
  omega

theorem witnessModel_output_not_mem_inputs (m : ℕ) (hm : 1 ≤ m) (ver : WitnessVersion)
    (q : ℕ) (omitOpt skipCross : Finset (Fin (2 * m + 2 + q) × Fin (2 * m + 2 + q))) :
    (witnessModel m hm ver q omitOpt skipCross).output ∉
      (witnessModel m hm ver q omitOpt skipCross).inputs := by
  simp only [witnessModel, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  rintro (h | ⟨i, -, h⟩)
  · exact witnessU_ne_O m q h.symm
  · exact witnessO_ne_W m q i h.symm

theorem witnessModel_leak_mem_inputs (m : ℕ) (hm : 1 ≤ m) (ver : WitnessVersion) (q : ℕ)
    (omitOpt skipCross : Finset (Fin (2 * m + 2 + q) × Fin (2 * m + 2 + q))) :
    (witnessModel m hm ver q omitOpt skipCross).leak ∈
      (witnessModel m hm ver q omitOpt skipCross).inputs :=
  Finset.mem_insert_self _ _

/-! ### Edge cardinalities -/

theorem witnessOptEdges_card (m : ℕ) (ver : WitnessVersion) (q : ℕ) :
    (witnessOptEdges m ver q).card = (match ver with | .A => m | .B => m - 1) := by
  have hinj : Function.Injective (fun i : Fin m => (witnessV m q i, witnessO m q)) :=
    fun i j h => witnessV_injective m q (Prod.mk.inj h).1
  cases ver with
  | A =>
    simp only [witnessOptEdges]
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  | B =>
    simp only [witnessOptEdges]
    rw [Finset.card_image_of_injective _ hinj, card_fin_pos]

theorem witnessCrossEdges_card (m q : ℕ) :
    (witnessCrossEdges m q).card = 2 * (m - 1) ^ 2 := by
  let S : Finset (Fin m) := (Finset.univ : Finset (Fin m)).filter fun i => 0 < i.1
  let pairs : Finset (Fin m × Fin m) := (S ×ˢ Finset.univ).filter fun p => p.1 ≠ p.2
  have hpairs : pairs = (S ×ˢ Finset.univ) \ (S.image fun i => (i, i)) := by
    ext ⟨i, j⟩
    simp only [pairs, S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      and_true, Finset.mem_sdiff, Finset.mem_image]
    constructor
    · rintro ⟨hi, hne⟩
      refine ⟨hi, ?_⟩
      rintro ⟨k, -, hk⟩
      have hk' := Prod.mk.inj hk
      exact hne (hk'.1.symm.trans hk'.2)
    · rintro ⟨hi, hnot⟩
      refine ⟨hi, fun heq => hnot ⟨i, hi, by rw [heq]⟩⟩
  have hsub : S.image (fun i => (i, i)) ⊆ S ×ˢ Finset.univ := by
    intro p hp
    simp only [Finset.mem_image] at hp
    rcases hp with ⟨i, hi, rfl⟩
    exact Finset.mem_product.mpr ⟨hi, Finset.mem_univ i⟩
  have hdiag_inj : Function.Injective (fun i : Fin m => (i, i)) :=
    fun _ _ h => (Prod.mk.inj h).1
  have hcard_sdiff := Finset.card_sdiff_add_card_eq_card hsub
  rw [← hpairs, Finset.card_image_of_injective _ hdiag_inj, Finset.card_product,
    Finset.card_univ, Fintype.card_fin] at hcard_sdiff
  have hS : S.card = m - 1 := card_fin_pos m
  have hpcard : pairs.card = (m - 1) ^ 2 := by
    rw [hS] at hcard_sdiff
    cases m with
    | zero =>
      simp only [Nat.zero_sub, zero_mul, add_zero, zero_pow (by decide : 2 ≠ 0)] at hcard_sdiff ⊢
      exact hcard_sdiff
    | succ m' =>
      simp only [Nat.add_sub_cancel] at hcard_sdiff ⊢
      have : m' * (m' + 1) = m' ^ 2 + m' := by rw [sq, Nat.mul_succ]
      omega
  have hdisj : Disjoint
      (pairs.image fun p => (witnessW m q p.1, witnessW m q p.2))
      (pairs.image fun p => (witnessW m q p.1, witnessV m q p.2)) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [Finset.mem_image] at he1 he2
    rcases he1 with ⟨p, -, rfl⟩
    rcases he2 with ⟨p', -, h⟩
    exact witnessW_ne_V m q p.2 p'.2 (Prod.mk.inj h).2.symm
  have hinj1 : Function.Injective (fun p : Fin m × Fin m => (witnessW m q p.1, witnessW m q p.2)) :=
    fun p p' h => Prod.ext (witnessW_injective m q (Prod.mk.inj h).1)
      (witnessW_injective m q (Prod.mk.inj h).2)
  have hinj2 : Function.Injective (fun p : Fin m × Fin m => (witnessW m q p.1, witnessV m q p.2)) :=
    fun p p' h => Prod.ext (witnessW_injective m q (Prod.mk.inj h).1)
      (witnessV_injective m q (Prod.mk.inj h).2)
  change (pairs.image (fun p => (witnessW m q p.1, witnessW m q p.2)) ∪
    pairs.image (fun p => (witnessW m q p.1, witnessV m q p.2))).card = 2 * (m - 1) ^ 2
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj1,
    Finset.card_image_of_injective _ hinj2, hpcard]
  omega

/-- The number of present optional `V_i → O` edges equals the predicted defect. -/
theorem witnessOptEdges_sdiff_card (m : ℕ) (ver : WitnessVersion) (q : ℕ)
    (omitOpt : Finset (Fin (2 * m + 2 + q) × Fin (2 * m + 2 + q)))
    (homit : omitOpt ⊆ witnessOptEdges m ver q) :
    (witnessOptEdges m ver q \ omitOpt).card =
      (match ver with | .A => m - omitOpt.card | .B => m - 1 - omitOpt.card) := by
  have h := Finset.card_sdiff_add_card_eq_card homit
  rw [witnessOptEdges_card] at h
  cases ver <;> dsimp only at h ⊢ <;> omega

theorem witnessChainEdges_card (m : ℕ) (hm : 1 ≤ m) (q : ℕ) :
    (witnessChainEdges m hm q).card = q + 1 := by
  cases q with
  | zero => simp [witnessChainEdges]
  | succ q' =>
    let img := (Finset.univ : Finset (Fin q')).image fun ℓ =>
      (witnessP m (q' + 1) ⟨ℓ.1, Nat.lt_succ_of_lt ℓ.2⟩,
       witnessP m (q' + 1) ⟨ℓ.1 + 1, Nat.succ_lt_succ ℓ.2⟩)
    have h1 : (witnessP m (q' + 1) ⟨q', Nat.lt_succ_self q'⟩,
        witnessW m (q' + 1) ⟨0, hm⟩) ∉ img := by
      simp only [img, Finset.mem_image, Finset.mem_univ, true_and]
      rintro ⟨ℓ, h⟩
      exact witnessW_ne_P m (q' + 1) ⟨0, hm⟩ ⟨ℓ.1 + 1, Nat.succ_lt_succ ℓ.2⟩ (Prod.mk.inj h).2.symm
    have h2 : (witnessO m (q' + 1), witnessP m (q' + 1) ⟨0, Nat.zero_lt_succ q'⟩) ∉
        insert (witnessP m (q' + 1) ⟨q', Nat.lt_succ_self q'⟩,
          witnessW m (q' + 1) ⟨0, hm⟩) img := by
      simp only [img, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
      rintro (h | ⟨ℓ, h⟩)
      · exact witnessO_ne_P m (q' + 1) ⟨q', Nat.lt_succ_self q'⟩ (Prod.mk.inj h).1
      · exact witnessO_ne_P m (q' + 1) ⟨ℓ.1, Nat.lt_succ_of_lt ℓ.2⟩ (Prod.mk.inj h).1.symm
    have hinj : Function.Injective (fun ℓ : Fin q' =>
        (witnessP m (q' + 1) ⟨ℓ.1, Nat.lt_succ_of_lt ℓ.2⟩,
         witnessP m (q' + 1) ⟨ℓ.1 + 1, Nat.succ_lt_succ ℓ.2⟩)) := by
      intro a b h
      have h' := witnessP_injective m (q' + 1) (Prod.mk.inj h).1
      exact Fin.ext (congrArg (Fin.val : Fin (q' + 1) → ℕ) h')
    change (insert _ (insert _ img)).card = q' + 1 + 1
    rw [Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h1,
      Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

theorem witnessFixedEdges_card (m : ℕ) (hm : 1 ≤ m) (ver : WitnessVersion) (q : ℕ) :
    (witnessFixedEdges m hm ver q).card =
      (match ver with | .A => 5 * m + q | .B => 5 * m + q + 1) := by
  let S1 : Finset (Fin (2 * m + 2 + q) × Fin (2 * m + 2 + q)) := {(witnessU m q, witnessO m q)}
  let S2 := witnessChainEdges m hm q
  let S3 : Finset (Fin (2 * m + 2 + q) × Fin (2 * m + 2 + q)) :=
    match ver with | .A => ∅ | .B => {(witnessO m q, witnessU m q)}
  let S4 := ((Finset.univ : Finset (Fin m)).filter fun i => 0 < i.1).image
    fun i => (witnessO m q, witnessW m q i)
  let S5 := (Finset.univ : Finset (Fin m)).image fun i => (witnessW m q i, witnessU m q)
  let S6 := (Finset.univ : Finset (Fin m)).image fun i => (witnessW m q i, witnessV m q i)
  let S7 := (Finset.univ : Finset (Fin m)).image fun i => (witnessV m q i, witnessU m q)
  let S8 := ((Finset.univ : Finset (Fin m)).filter fun i => 0 < i.1).image
    fun i => (witnessW m q ⟨0, hm⟩, witnessV m q i)
  have hd12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [S1, Finset.mem_singleton] at he1
    subst he1
    rcases witnessChainEdges_cases he2 with h | ⟨ℓ, h⟩ | ⟨ℓ, h⟩ | ⟨ℓ₁, _, _, h⟩
    · exact witnessU_ne_O m q (Prod.mk.inj h).1
    · exact witnessU_ne_O m q (Prod.mk.inj h).1
    · exact witnessU_ne_P m q ℓ (Prod.mk.inj h).1
    · exact witnessU_ne_P m q ℓ₁ (Prod.mk.inj h).1
  have hd123 : Disjoint (S1 ∪ S2) S3 := by
    rw [Finset.disjoint_right]
    intro e he3 he12
    have hOU : e = (witnessO m q, witnessU m q) := by
      cases ver with
      | A => simp [S3] at he3
      | B => simpa [S3] using he3
    subst hOU
    simp only [Finset.mem_union, S1, Finset.mem_singleton] at he12
    rcases he12 with h | h
    · exact witnessU_ne_O m q (Prod.mk.inj h).1.symm
    · rcases witnessChainEdges_cases h with h' | ⟨ℓ, h'⟩ | ⟨ℓ, h'⟩ | ⟨_, ℓ₂, _, h'⟩
      · exact witnessU_ne_W m q ⟨0, hm⟩ (Prod.mk.inj h').2
      · exact witnessU_ne_P m q ℓ (Prod.mk.inj h').2
      · exact witnessU_ne_W m q ⟨0, hm⟩ (Prod.mk.inj h').2
      · exact witnessU_ne_P m q ℓ₂ (Prod.mk.inj h').2
  have hd1234 : Disjoint (S1 ∪ S2 ∪ S3) S4 := by
    rw [Finset.disjoint_right]
    intro e he4 he123
    simp only [S4, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at he4
    rcases he4 with ⟨i, hi, rfl⟩
    simp only [Finset.mem_union, S1, Finset.mem_singleton] at he123
    rcases he123 with (h | h) | h
    · exact witnessU_ne_O m q (Prod.mk.inj h).1.symm
    · rcases witnessChainEdges_cases h with h' | ⟨ℓ, h'⟩ | ⟨ℓ, h'⟩ | ⟨ℓ₁, _, _, h'⟩
      · have := witnessW_injective m q (Prod.mk.inj h').2
        have hv := congrArg Fin.val this
        simp at hv; omega
      · exact witnessW_ne_P m q i ℓ (Prod.mk.inj h').2
      · exact witnessO_ne_P m q ℓ (Prod.mk.inj h').1
      · exact witnessO_ne_P m q ℓ₁ (Prod.mk.inj h').1
    · cases ver with
      | A => simp [S3] at h
      | B =>
        simp only [S3, Finset.mem_singleton] at h
        exact witnessU_ne_W m q i (Prod.mk.inj h).2.symm
  have hd12345 : Disjoint (S1 ∪ S2 ∪ S3 ∪ S4) S5 := by
    rw [Finset.disjoint_right]
    intro e he5 he
    simp only [S5, Finset.mem_image, Finset.mem_univ, true_and] at he5
    rcases he5 with ⟨i, rfl⟩
    simp only [Finset.mem_union, S1, Finset.mem_singleton, S4, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and] at he
    rcases he with ((h | h) | h) | ⟨j, -, h⟩
    · exact witnessU_ne_W m q i (Prod.mk.inj h).1.symm
    · rcases witnessChainEdges_cases h with h' | ⟨ℓ, h'⟩ | ⟨ℓ, h'⟩ | ⟨ℓ₁, _, _, h'⟩
      · exact witnessO_ne_W m q i (Prod.mk.inj h').1.symm
      · exact witnessO_ne_W m q i (Prod.mk.inj h').1.symm
      · exact witnessW_ne_P m q i ℓ (Prod.mk.inj h').1
      · exact witnessW_ne_P m q i ℓ₁ (Prod.mk.inj h').1
    · cases ver with
      | A => simp [S3] at h
      | B =>
        simp only [S3, Finset.mem_singleton] at h
        exact witnessO_ne_W m q i (Prod.mk.inj h).1.symm
    · exact witnessO_ne_W m q i (Prod.mk.inj h).1
  have hd123456 : Disjoint (S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5) S6 := by
    rw [Finset.disjoint_right]
    intro e he6 he
    simp only [S6, Finset.mem_image, Finset.mem_univ, true_and] at he6
    rcases he6 with ⟨i, rfl⟩
    simp only [Finset.mem_union, S1, Finset.mem_singleton, S4, S5, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and] at he
    rcases he with (((h | h) | h) | ⟨j, -, h⟩) | ⟨j, h⟩
    · exact witnessO_ne_V m q i (Prod.mk.inj h).2.symm
    · rcases witnessChainEdges_cases h with h' | ⟨ℓ, h'⟩ | ⟨ℓ, h'⟩ | ⟨_, ℓ₂, _, h'⟩
      · exact witnessW_ne_V m q ⟨0, hm⟩ i (Prod.mk.inj h').2.symm
      · exact witnessV_ne_P m q i ℓ (Prod.mk.inj h').2
      · exact witnessW_ne_V m q ⟨0, hm⟩ i (Prod.mk.inj h').2.symm
      · exact witnessV_ne_P m q i ℓ₂ (Prod.mk.inj h').2
    · cases ver with
      | A => simp [S3] at h
      | B =>
        simp only [S3, Finset.mem_singleton] at h
        exact witnessU_ne_V m q i (Prod.mk.inj h).2.symm
    · exact witnessW_ne_V m q j i (Prod.mk.inj h).2
    · exact witnessU_ne_V m q i (Prod.mk.inj h).2
  have hd1234567 : Disjoint (S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 ∪ S6) S7 := by
    rw [Finset.disjoint_right]
    intro e he7 he
    simp only [S7, Finset.mem_image, Finset.mem_univ, true_and] at he7
    rcases he7 with ⟨i, rfl⟩
    simp only [Finset.mem_union, S1, Finset.mem_singleton, S4, S5, S6, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and] at he
    rcases he with ((((h | h) | h) | ⟨j, -, h⟩) | ⟨j, h⟩) | ⟨j, h⟩
    · exact witnessU_ne_V m q i (Prod.mk.inj h).1.symm
    · rcases witnessChainEdges_cases h with h' | ⟨ℓ, h'⟩ | ⟨ℓ, h'⟩ | ⟨ℓ₁, _, _, h'⟩
      · exact witnessO_ne_V m q i (Prod.mk.inj h').1.symm
      · exact witnessO_ne_V m q i (Prod.mk.inj h').1.symm
      · exact witnessV_ne_P m q i ℓ (Prod.mk.inj h').1
      · exact witnessV_ne_P m q i ℓ₁ (Prod.mk.inj h').1
    · cases ver with
      | A => simp [S3] at h
      | B =>
        simp only [S3, Finset.mem_singleton] at h
        exact witnessO_ne_V m q i (Prod.mk.inj h).1.symm
    · exact witnessO_ne_V m q i (Prod.mk.inj h).1
    · exact witnessW_ne_V m q j i (Prod.mk.inj h).1
    · exact witnessW_ne_V m q j i (Prod.mk.inj h).1
  have hd12345678 : Disjoint (S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 ∪ S6 ∪ S7) S8 := by
    rw [Finset.disjoint_right]
    intro e he8 he
    simp only [S8, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at he8
    rcases he8 with ⟨i, hi, rfl⟩
    simp only [Finset.mem_union, S1, Finset.mem_singleton, S4, S5, S6, S7, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and] at he
    rcases he with (((((h | h) | h) | ⟨j, -, h⟩) | ⟨j, h⟩) | ⟨j, h⟩) | ⟨j, h⟩
    · exact witnessO_ne_V m q i (Prod.mk.inj h).2.symm
    · rcases witnessChainEdges_cases h with h' | ⟨ℓ, h'⟩ | ⟨ℓ, h'⟩ | ⟨_, ℓ₂, _, h'⟩
      · exact witnessW_ne_V m q ⟨0, hm⟩ i (Prod.mk.inj h').2.symm
      · exact witnessV_ne_P m q i ℓ (Prod.mk.inj h').2
      · exact witnessW_ne_V m q ⟨0, hm⟩ i (Prod.mk.inj h').2.symm
      · exact witnessV_ne_P m q i ℓ₂ (Prod.mk.inj h').2
    · cases ver with
      | A => simp [S3] at h
      | B =>
        simp only [S3, Finset.mem_singleton] at h
        exact witnessU_ne_V m q i (Prod.mk.inj h).2.symm
    · exact witnessW_ne_V m q j i (Prod.mk.inj h).2
    · exact witnessU_ne_V m q i (Prod.mk.inj h).2
    · have hj0 : j = ⟨0, hm⟩ := witnessW_injective m q (Prod.mk.inj h).1
      have hji : j = i := witnessV_injective m q (Prod.mk.inj h).2
      rw [hj0] at hji
      have := congrArg Fin.val hji
      simp at this; omega
    · exact witnessU_ne_V m q i (Prod.mk.inj h).2
  change (S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 ∪ S6 ∪ S7 ∪ S8).card = _
  rw [Finset.card_union_of_disjoint hd12345678,
    Finset.card_union_of_disjoint hd1234567,
    Finset.card_union_of_disjoint hd123456,
    Finset.card_union_of_disjoint hd12345,
    Finset.card_union_of_disjoint hd1234,
    Finset.card_union_of_disjoint hd123,
    Finset.card_union_of_disjoint hd12]
  have c1 : S1.card = 1 := Finset.card_singleton _
  have c2 : S2.card = q + 1 := witnessChainEdges_card m hm q
  have c4 : S4.card = m - 1 := by
    dsimp only [S4]
    rw [Finset.card_image_of_injective _ (fun a b h => witnessW_injective m q (Prod.mk.inj h).2),
      card_fin_pos]
  have c5 : S5.card = m := by
    dsimp only [S5]
    rw [Finset.card_image_of_injective _ (fun a b h => witnessW_injective m q (Prod.mk.inj h).1),
      Finset.card_univ, Fintype.card_fin]
  have c6 : S6.card = m := by
    dsimp only [S6]
    rw [Finset.card_image_of_injective _ (fun a b h => witnessW_injective m q (Prod.mk.inj h).1),
      Finset.card_univ, Fintype.card_fin]
  have c7 : S7.card = m := by
    dsimp only [S7]
    rw [Finset.card_image_of_injective _ (fun a b h => witnessV_injective m q (Prod.mk.inj h).1),
      Finset.card_univ, Fintype.card_fin]
  have c8 : S8.card = m - 1 := by
    dsimp only [S8]
    rw [Finset.card_image_of_injective _ (fun a b h => witnessV_injective m q (Prod.mk.inj h).2),
      card_fin_pos]
  rw [c1, c2, c4, c5, c6, c7, c8]
  cases ver with
  | A =>
    have c3 : S3.card = 0 := by simp [S3]
    dsimp only; rw [c3]; omega
  | B =>
    have c3 : S3.card = 1 := Finset.card_singleton _
    dsimp only; rw [c3]; omega

theorem witnessFixedEdges_disjoint_opt (m : ℕ) (hm : 1 ≤ m) (ver : WitnessVersion) (q : ℕ) :
    Disjoint (witnessFixedEdges m hm ver q) (witnessOptEdges m ver q) := by
  rw [Finset.disjoint_right]
  intro e ho hf
  obtain ⟨i, rfl⟩ := witnessOptEdges_cases ho
  rcases witnessFixedEdges_cases hf with
    h | h | ⟨-, h⟩ | ⟨j, -, h⟩ | ⟨j, h⟩ | ⟨j, h⟩ | ⟨j, h⟩ | ⟨j, -, h⟩
  · exact witnessU_ne_V m q i (Prod.mk.inj h).1.symm
  · rcases witnessChainEdges_cases h with h' | ⟨ℓ, h'⟩ | ⟨ℓ, h'⟩ | ⟨ℓ₁, _, _, h'⟩
    · exact witnessO_ne_V m q i (Prod.mk.inj h').1.symm
    · exact witnessO_ne_V m q i (Prod.mk.inj h').1.symm
    · exact witnessV_ne_P m q i ℓ (Prod.mk.inj h').1
    · exact witnessV_ne_P m q i ℓ₁ (Prod.mk.inj h').1
  · exact witnessO_ne_V m q i (Prod.mk.inj h).1.symm
  · exact witnessO_ne_V m q i (Prod.mk.inj h).1.symm
  · exact witnessW_ne_V m q j i (Prod.mk.inj h).1.symm
  · exact witnessW_ne_V m q j i (Prod.mk.inj h).1.symm
  · exact witnessU_ne_O m q (Prod.mk.inj h).2.symm
  · exact witnessW_ne_V m q ⟨0, hm⟩ i (Prod.mk.inj h).1.symm

theorem witnessFixedEdges_disjoint_cross (m : ℕ) (hm : 1 ≤ m) (ver : WitnessVersion) (q : ℕ) :
    Disjoint (witnessFixedEdges m hm ver q) (witnessCrossEdges m q) := by
  rw [Finset.disjoint_right]
  intro e hc hf
  rcases witnessCrossEdges_cases hc with ⟨a, b, ha, hne, rfl⟩ | ⟨a, b, ha, hne, rfl⟩
  · rcases witnessFixedEdges_cases hf with
      h | h | ⟨-, h⟩ | ⟨j, -, h⟩ | ⟨j, h⟩ | ⟨j, h⟩ | ⟨j, h⟩ | ⟨j, -, h⟩
    · exact witnessU_ne_W m q a (Prod.mk.inj h).1.symm
    · rcases witnessChainEdges_cases h with h' | ⟨ℓ, h'⟩ | ⟨ℓ, h'⟩ | ⟨ℓ₁, _, _, h'⟩
      · exact witnessO_ne_W m q a (Prod.mk.inj h').1.symm
      · exact witnessO_ne_W m q a (Prod.mk.inj h').1.symm
      · exact witnessW_ne_P m q a ℓ (Prod.mk.inj h').1
      · exact witnessW_ne_P m q a ℓ₁ (Prod.mk.inj h').1
    · exact witnessO_ne_W m q a (Prod.mk.inj h).1.symm
    · exact witnessO_ne_W m q a (Prod.mk.inj h).1.symm
    · exact witnessU_ne_W m q b (Prod.mk.inj h).2.symm
    · exact witnessW_ne_V m q b j (Prod.mk.inj h).2
    · exact witnessW_ne_V m q a j (Prod.mk.inj h).1
    · exact witnessW_ne_V m q b j (Prod.mk.inj h).2
  · rcases witnessFixedEdges_cases hf with
      h | h | ⟨-, h⟩ | ⟨j, -, h⟩ | ⟨j, h⟩ | ⟨j, h⟩ | ⟨j, h⟩ | ⟨j, -, h⟩
    · exact witnessU_ne_W m q a (Prod.mk.inj h).1.symm
    · rcases witnessChainEdges_cases h with h' | ⟨ℓ, h'⟩ | ⟨ℓ, h'⟩ | ⟨_, ℓ₂, _, h'⟩
      · exact witnessW_ne_V m q ⟨0, hm⟩ b (Prod.mk.inj h').2.symm
      · exact witnessV_ne_P m q b ℓ (Prod.mk.inj h').2
      · exact witnessW_ne_V m q ⟨0, hm⟩ b (Prod.mk.inj h').2.symm
      · exact witnessV_ne_P m q b ℓ₂ (Prod.mk.inj h').2
    · exact witnessO_ne_W m q a (Prod.mk.inj h).1.symm
    · exact witnessO_ne_W m q a (Prod.mk.inj h).1.symm
    · exact witnessU_ne_V m q b (Prod.mk.inj h).2.symm
    · have h1 := witnessW_injective m q (Prod.mk.inj h).1
      have h2 := witnessV_injective m q (Prod.mk.inj h).2
      exact hne (h1.trans h2.symm)
    · exact witnessW_ne_V m q a j (Prod.mk.inj h).1
    · have h1 := witnessW_injective m q (Prod.mk.inj h).1
      have := congrArg Fin.val h1
      simp at this; omega

theorem witnessOptEdges_disjoint_cross (m : ℕ) (ver : WitnessVersion) (q : ℕ) :
    Disjoint (witnessOptEdges m ver q) (witnessCrossEdges m q) := by
  rw [Finset.disjoint_left]
  intro e ho hc
  obtain ⟨i, rfl⟩ := witnessOptEdges_cases ho
  rcases witnessCrossEdges_cases hc with ⟨a, _, _, _, h⟩ | ⟨a, _, _, _, h⟩
  · exact witnessW_ne_V m q a i (Prod.mk.inj h).1.symm
  · exact witnessW_ne_V m q a i (Prod.mk.inj h).1.symm

theorem witnessModel_edges_card (m : ℕ) (hm : 1 ≤ m) (ver : WitnessVersion) (q : ℕ)
    (omitOpt skipCross : Finset (Fin (2 * m + 2 + q) × Fin (2 * m + 2 + q)))
    (homit : omitOpt ⊆ witnessOptEdges m ver q)
    (hskip : skipCross ⊆ witnessCrossEdges m q) :
    (witnessModel m hm ver q omitOpt skipCross).edges.card + omitOpt.card + skipCross.card =
      6 * m + q + 2 * (m - 1) ^ 2 := by
  have hd1 : Disjoint (witnessFixedEdges m hm ver q) (witnessOptEdges m ver q \ omitOpt) :=
    (witnessFixedEdges_disjoint_opt m hm ver q).mono_right Finset.sdiff_subset
  have hd2 : Disjoint (witnessFixedEdges m hm ver q ∪ (witnessOptEdges m ver q \ omitOpt))
      (witnessCrossEdges m q \ skipCross) := by
    rw [Finset.disjoint_union_left]
    exact ⟨(witnessFixedEdges_disjoint_cross m hm ver q).mono_right Finset.sdiff_subset,
      (witnessOptEdges_disjoint_cross m ver q).mono Finset.sdiff_subset Finset.sdiff_subset⟩
  change (witnessFixedEdges m hm ver q ∪ (witnessOptEdges m ver q \ omitOpt) ∪
    (witnessCrossEdges m q \ skipCross)).card + omitOpt.card + skipCross.card = _
  rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  have hopt := Finset.card_sdiff_add_card_eq_card homit
  have hcross := Finset.card_sdiff_add_card_eq_card hskip
  rw [witnessOptEdges_card] at hopt
  rw [witnessCrossEdges_card] at hcross
  rw [witnessFixedEdges_card]
  cases ver <;> dsimp only at hopt ⊢ <;> omega

/-! ### Single-edge swap between versions `A` and `B` at `q = 0` -/

/-- Versions `A` and `B` at `q = 0` differ by the single swap `(V_1, O) ↦ (O, U)`. -/
theorem witnessModel_swap (m : ℕ) (hm : 1 ≤ m) :
    (witnessV m 0 ⟨0, hm⟩, witnessO m 0) ∈ (witnessModel m hm .A 0 ∅ ∅).edges ∧
    (witnessO m 0, witnessU m 0) ∉ (witnessModel m hm .A 0 ∅ ∅).edges ∧
    (witnessModel m hm .B 0 ∅ ∅).edges = insert (witnessO m 0, witnessU m 0)
      ((witnessModel m hm .A 0 ∅ ∅).edges.erase (witnessV m 0 ⟨0, hm⟩, witnessO m 0)) := by
  have hV0_in_A : (witnessV m 0 ⟨0, hm⟩, witnessO m 0) ∈ (witnessModel m hm .A 0 ∅ ∅).edges := by
    simp only [witnessModel, Finset.sdiff_empty, Finset.mem_union, witnessOptEdges,
      Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inl (Or.inr ⟨⟨0, hm⟩, rfl⟩)
  have hOU_not_A : (witnessO m 0, witnessU m 0) ∉ (witnessModel m hm .A 0 ∅ ∅).edges := by
    intro he
    rcases witnessModel_edges_cases he with hf | ho | hc
    · rcases witnessFixedEdges_cases hf with
        h | h | ⟨hver, -⟩ | ⟨i, -, h⟩ | ⟨i, h⟩ | ⟨i, h⟩ | ⟨i, h⟩ | ⟨i, -, h⟩
      · exact witnessU_ne_O m 0 (Prod.mk.inj h).1.symm
      · rcases witnessChainEdges_cases h with h' | ⟨ℓ, -⟩ | ⟨ℓ, -⟩ | ⟨ℓ, -, -, -⟩
        · exact witnessU_ne_W m 0 ⟨0, hm⟩ (Prod.mk.inj h').2
        · exact ℓ.elim0
        · exact ℓ.elim0
        · exact ℓ.elim0
      · exact absurd hver (by decide)
      · exact witnessU_ne_W m 0 i (Prod.mk.inj h).2
      · exact witnessO_ne_W m 0 i (Prod.mk.inj h).1
      · exact witnessO_ne_W m 0 i (Prod.mk.inj h).1
      · exact witnessO_ne_V m 0 i (Prod.mk.inj h).1
      · exact witnessO_ne_W m 0 ⟨0, hm⟩ (Prod.mk.inj h).1
    · obtain ⟨i, h⟩ := witnessOptEdges_cases ho
      exact witnessO_ne_V m 0 i (Prod.mk.inj h).1
    · rcases witnessCrossEdges_cases hc with ⟨a, _, _, _, h⟩ | ⟨a, _, _, _, h⟩
      · exact witnessO_ne_W m 0 a (Prod.mk.inj h).1
      · exact witnessO_ne_W m 0 a (Prod.mk.inj h).1
  refine ⟨hV0_in_A, hOU_not_A, ?_⟩
  ext e
  simp only [witnessModel, Finset.sdiff_empty, Finset.mem_union, Finset.mem_insert,
    Finset.mem_erase]
  have hfixed : e ∈ witnessFixedEdges m hm .B 0 ↔
      e = (witnessO m 0, witnessU m 0) ∨ e ∈ witnessFixedEdges m hm .A 0 := by
    simp only [witnessFixedEdges, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty]
    tauto
  have hopt : e ∈ witnessOptEdges m .B 0 ↔
      e ≠ (witnessV m 0 ⟨0, hm⟩, witnessO m 0) ∧ e ∈ witnessOptEdges m .A 0 := by
    simp only [witnessOptEdges, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨fun h => ?_, ⟨i, rfl⟩⟩
      have := congrArg Fin.val (witnessV_injective m 0 (Prod.mk.inj h).1)
      simp at this; omega
    · rintro ⟨hne, ⟨i, rfl⟩⟩
      refine ⟨i, ?_, rfl⟩
      by_contra h0
      have hi0 : i = ⟨0, hm⟩ := Fin.ext (by dsimp; omega)
      exact hne (by rw [hi0])
  have hV0_not_fixedA : (witnessV m 0 ⟨0, hm⟩, witnessO m 0) ∉ witnessFixedEdges m hm .A 0 :=
    Finset.disjoint_right.mp (witnessFixedEdges_disjoint_opt m hm .A 0) (by
      simp only [witnessOptEdges, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨⟨0, hm⟩, rfl⟩)
  have hV0_not_cross : (witnessV m 0 ⟨0, hm⟩, witnessO m 0) ∉ witnessCrossEdges m 0 :=
    Finset.disjoint_left.mp (witnessOptEdges_disjoint_cross m .A 0) (by
      simp only [witnessOptEdges, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨⟨0, hm⟩, rfl⟩)
  rw [hfixed, hopt]
  constructor
  · rintro (((rfl | h) | ⟨hne, h⟩) | h)
    · exact Or.inl rfl
    · exact Or.inr ⟨fun heq => hV0_not_fixedA (heq ▸ h), Or.inl (Or.inl h)⟩
    · exact Or.inr ⟨hne, Or.inl (Or.inr h)⟩
    · exact Or.inr ⟨fun heq => hV0_not_cross (heq ▸ h), Or.inr h⟩
  · rintro (rfl | ⟨hne, (h | h) | h⟩)
    · exact Or.inl (Or.inl (Or.inl rfl))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr ⟨hne, h⟩)
    · exact Or.inr h

end LeakRemovalRange
