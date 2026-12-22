/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Logic.Relation
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.OpenPartialHomeomorph.Defs

/-!
# Challenge: Exact Range of the Loss of Local Identifiability After Removing One Leak

Formal specification of the five core theorems (`C1`–`C5`) classifying the generic
identifiability defect `d` and leak multiplicity `ν` after removing the sole leak from a
strongly connected, generically locally identifiable linear compartmental model with `m` inputs,
one output `O`, and `s` excess coefficient slots.
-/

@[expose] public section

namespace LeakRemovalRange

open Classical
open scoped Topology

/-- A linear compartmental model on `n` compartments (`Fin n`) with directed edge set `edges`
(where `(j, i) ∈ edges` represents `j → i` with rate `k_{ij}`), input set `inputs`,
sole output `output`, and sole leak compartment `leak`. -/
structure LCM (n : ℕ) where
  edges : Finset (Fin n × Fin n)
  inputs : Finset (Fin n)
  output : Fin n
  leak : Fin n

/-- Strong connectivity of the directed graph of an `LCM`. -/
def IsStronglyConnected {n : ℕ} (M : LCM n) : Prop :=
  ∀ u v : Fin n, Relation.ReflTransGen (fun x y => (x, y) ∈ M.edges) u v

/-- Admissibility of a linear compartmental model: `n ≥ 1`, loopless directed graph,
nonempty input set, and strong connectivity. -/
def IsValidLCM {n : ℕ} (M : LCM n) : Prop :=
  1 ≤ n ∧ (∀ e ∈ M.edges, e.1 ≠ e.2) ∧ M.inputs.Nonempty ∧ IsStronglyConnected M

/-- Elementary column-zero-sum matrix for a directed edge `e = (j, i)` (`j → i`). -/
def edgeElemMatrix {n : ℕ} {R : Type*} [Ring R] (e : Fin n × Fin n) :
    Matrix (Fin n) (Fin n) R :=
  fun i j =>
    if j = e.1 then (if i = e.2 then 1 else 0) - (if i = e.1 then 1 else 0) else 0

/-- Elementary diagonal matrix for a leak at compartment `ℓ`. -/
def leakElemMatrix {n : ℕ} {R : Type*} [Ring R] (ℓ : Fin n) :
    Matrix (Fin n) (Fin n) R :=
  fun i j => if i = ℓ ∧ j = ℓ then 1 else 0

/-- Compartmental matrix `A(k, h)` over a commutative ring `R`, where `r none` is the leak rate `h`
at `M.leak` and `r (some e)` is the edge rate for `e = (j, i) ∈ M.edges`. -/
def compMatrix {n : ℕ} {R : Type*} [CommRing R]
    (M : LCM n) (r : Option M.edges → R) : Matrix (Fin n) (Fin n) R :=
  (∑ e : M.edges, r (some e) • edgeElemMatrix e.1) - r none • leakElemMatrix M.leak

/-- Denominator polynomial `D(z) = det(z I - A)` of the input-output equation. -/
noncomputable def denomPoly {n : ℕ} {R : Type*} [CommRing R]
    (M : LCM n) (r : Option M.edges → R) : Polynomial R :=
  (Matrix.charmatrix (compMatrix M r)).det

/-- Numerator polynomial `N_i(z) = e_Oᵀ adj(z I - A) e_i` for compartment `i`. -/
noncomputable def numPoly {n : ℕ} {R : Type*} [CommRing R]
    (M : LCM n) (r : Option M.edges → R) (i : Fin n) : Polynomial R :=
  (Matrix.charmatrix (compMatrix M r)).adjugate M.output i

/-- Universal coefficient polynomial in `ℚ[k, h]` for slot `α`:
`[z^r] D(z)` when `α = (none, r)` and `[z^r] N_i(z)` when `α = (some i, r)`. -/
noncomputable def slotPoly {n : ℕ} (M : LCM n) (α : Option M.inputs × Fin n) :
    MvPolynomial (Option M.edges) ℚ :=
  match α with
  | (none, r) => (denomPoly M MvPolynomial.X).coeff r.1
  | (some i, r) => (numPoly M MvPolynomial.X i.1).coeff r.1

/-- A polynomial over `ℚ` is nonconstant if it is not equal to any scalar constant `C c`. -/
def IsNonconstant {σ : Type*} (P : MvPolynomial σ ℚ) : Prop :=
  ∀ c : ℚ, P ≠ MvPolynomial.C c

/-- The finite set of nonconstant coefficient slots of the parent coefficient map `F`. -/
noncomputable def parentSlots {n : ℕ} (M : LCM n) : Finset (Option M.inputs × Fin n) :=
  Finset.univ.filter (fun α => IsNonconstant (slotPoly M α))

/-- Number of parent parameters `p = |E| + 1`. -/
def paramCount {n : ℕ} (M : LCM n) : ℕ :=
  M.edges.card + 1

/-- Excess of nonconstant coefficient slots over parent parameters, `s = #F - p`. -/
noncomputable def excessSlots {n : ℕ} (M : LCM n) : ℕ :=
  (parentSlots M).card - paramCount M

/-- Ring homomorphism `ℚ[k, h] →+* ℚ[k]` setting the leak rate `h` to zero. -/
noncomputable def setLeakZero {n : ℕ} (M : LCM n) :
    MvPolynomial (Option M.edges) ℚ →+* MvPolynomial M.edges ℚ :=
  MvPolynomial.eval₂Hom MvPolynomial.C (Option.elim' 0 MvPolynomial.X)

/-- Symbolic Jacobian matrix `J_F` over `ℚ[k, h]`, with `(α, v)` entry `∂F_α / ∂v`. -/
noncomputable def parentJacobian {n : ℕ} (M : LCM n) :
    Matrix (parentSlots M) (Option M.edges) (MvPolynomial (Option M.edges) ℚ) :=
  fun α v => MvPolynomial.pderiv v (slotPoly M α.1)

/-- Symbolic Jacobian matrix `J_G` of the leakless coefficient map `G` over `ℚ[k]`. -/
noncomputable def leaklessJacobian {n : ℕ} (M : LCM n) :
    Matrix (parentSlots M) M.edges (MvPolynomial M.edges ℚ) :=
  fun α e => MvPolynomial.pderiv e (setLeakZero M (slotPoly M α.1))

/-- Generic rank of `J_F` over the rational function field `ℚ(k, h)`. -/
noncomputable def parentGenericRank {n : ℕ} (M : LCM n) : ℕ :=
  ((parentJacobian M).map
    (algebraMap (MvPolynomial (Option M.edges) ℚ)
      (FractionRing (MvPolynomial (Option M.edges) ℚ)))).rank

/-- Generic rank of `J_G` over the rational function field `ℚ(k)`. -/
noncomputable def leaklessGenericRank {n : ℕ} (M : LCM n) : ℕ :=
  ((leaklessJacobian M).map
    (algebraMap (MvPolynomial M.edges ℚ)
      (FractionRing (MvPolynomial M.edges ℚ)))).rank

/-- Generic local identifiability of the parent model: `rank J_F = p = |E| + 1`. -/
def IsGenLocallyIdentifiable {n : ℕ} (M : LCM n) : Prop :=
  parentGenericRank M = paramCount M

/-- Leak-removal identifiability defect `d = |E| - rank J_G`. -/
noncomputable def defect {n : ℕ} (M : LCM n) : ℕ :=
  M.edges.card - leaklessGenericRank M

/-- Divisibility of every `p`-row minor of `J_F` by `h^k` in `ℚ[k, h]`. -/
def LeakPowDividesMinors {n : ℕ} (M : LCM n) (k : ℕ) : Prop :=
  ∀ rows : Option M.edges → parentSlots M,
    (MvPolynomial.X none : MvPolynomial (Option M.edges) ℚ) ^ k ∣
      ((parentJacobian M).submatrix rows id).det

/-- Leak multiplicity `ν`: the largest integer `k` such that `h^k` divides every `p`-row minor
of `J_F` in `ℚ[k, h]`. -/
noncomputable def leakMultiplicity {n : ℕ} (M : LCM n) : ℕ :=
  sSup { k : ℕ | LeakPowDividesMinors M k }

/-- Strictly positive orthant `{ r : σ → ℝ | ∀ v, 0 < r v }`. -/
def PosOrthant (σ : Type*) : Set (σ → ℝ) :=
  { r | ∀ v, 0 < r v }

/-- Real-valued parent coefficient map `F : ℝ^{|E|+1} → ℝ^{#F}`. -/
noncomputable def parentMapReal {n : ℕ} (M : LCM n)
    (r : Option M.edges → ℝ) (α : parentSlots M) : ℝ :=
  MvPolynomial.aeval r (slotPoly M α.1)

/-- Real-valued leakless coefficient map `G : ℝ^{|E|} → ℝ^{#F}`. -/
noncomputable def leaklessMapReal {n : ℕ} (M : LCM n)
    (k : M.edges → ℝ) (α : parentSlots M) : ℝ :=
  MvPolynomial.aeval k (setLeakZero M (slotPoly M α.1))

/-- Real Jacobian matrix `J_F(r)` evaluated at a rate vector `r : Option M.edges → ℝ`. -/
noncomputable def parentJacobianReal {n : ℕ} (M : LCM n)
    (r : Option M.edges → ℝ) : Matrix (parentSlots M) (Option M.edges) ℝ :=
  (parentJacobian M).map (MvPolynomial.aeval r)

/-- Real Jacobian matrix `J_G(k)` evaluated at an edge-rate vector `k : M.edges → ℝ`. -/
noncomputable def leaklessJacobianReal {n : ℕ} (M : LCM n)
    (k : M.edges → ℝ) : Matrix (parentSlots M) M.edges ℝ :=
  (leaklessJacobian M).map (MvPolynomial.aeval k)

/-- A local real-analytic coordinate chart centered at `a`: an `OpenPartialHomeomorph` sending
`a ↦ 0` that is real-analytic at `a` with real-analytic inverse at `0`. -/
def IsAnalyticChartAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Φ : OpenPartialHomeomorph E F) (a : E) : Prop :=
  a ∈ Φ.source ∧ Φ a = 0 ∧ AnalyticAt ℝ Φ a ∧ AnalyticAt ℝ Φ.symm 0

/-- Canonical local normal form `(x, τ, y) ↦ (x, τ, τ • y)` on `ℝ^r × ℝ × ℝ^d`. -/
def squareNormalForm (r d : ℕ) (z : (Fin r → ℝ) × ℝ × (Fin d → ℝ)) :
    (Fin r → ℝ) × ℝ × (Fin d → ℝ) :=
  (z.1, z.2.1, z.2.1 • z.2.2)

/-- Version selector `A` (all `V_i → O` optional, no `O → U`) or `B` (`O → U` present, `V_1 → O`
absent) for the explicit witness family. -/
inductive WitnessVersion where
  | A
  | B
  deriving DecidableEq

/-- Compartment `U` (index `0`) of the `2m + 2 + q`-compartment witness family. -/
def witnessU (m q : ℕ) : Fin (2 * m + 2 + q) :=
  ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1)
    (Nat.le_trans (Nat.le_add_left 2 (2 * m)) (Nat.le_add_right (2 * m + 2) q))⟩

/-- Compartment `O` (index `1`) of the `2m + 2 + q`-compartment witness family. -/
def witnessO (m q : ℕ) : Fin (2 * m + 2 + q) :=
  ⟨1, Nat.lt_of_lt_of_le (Nat.lt_succ_self 1)
    (Nat.le_trans (Nat.le_add_left 2 (2 * m)) (Nat.le_add_right (2 * m + 2) q))⟩

/-- Compartment `W_{i+1}` (index `2i + 2`) of the witness family for `i : Fin m`. -/
def witnessW (m q : ℕ) (i : Fin m) : Fin (2 * m + 2 + q) :=
  ⟨2 * i.1 + 2, Nat.lt_of_lt_of_le
    (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left i.2 (Nat.zero_lt_succ 1)) 2)
    (Nat.le_add_right (2 * m + 2) q)⟩

/-- Compartment `V_{i+1}` (index `2i + 3`) of the witness family for `i : Fin m`. -/
def witnessV (m q : ℕ) (i : Fin m) : Fin (2 * m + 2 + q) :=
  ⟨2 * i.1 + 3, Nat.lt_of_lt_of_le
    (Nat.add_lt_add_right
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self (2 * i.1 + 1)) (Nat.mul_le_mul_left 2 i.2)) 2)
    (Nat.le_add_right (2 * m + 2) q)⟩

/-- Subdivision chain compartment `P_{ℓ+1}` (index `2m + 2 + ℓ`) for `ℓ : Fin q`. -/
def witnessP (m q : ℕ) (ℓ : Fin q) : Fin (2 * m + 2 + q) :=
  ⟨2 * m + 2 + ℓ.1, Nat.add_lt_add_left ℓ.2 (2 * m + 2)⟩

/-- Directed chain edges subdividing `O → W_1` with `q` internal vertices. -/
def witnessChainEdges (m : ℕ) (hm : 1 ≤ m) (q : ℕ) :
    Finset (Fin (2 * m + 2 + q) × Fin (2 * m + 2 + q)) :=
  match q with
  | 0 => {(witnessO m 0, witnessW m 0 ⟨0, hm⟩)}
  | q' + 1 =>
    insert (witnessO m (q' + 1), witnessP m (q' + 1) ⟨0, Nat.zero_lt_succ q'⟩)
      (insert (witnessP m (q' + 1) ⟨q', Nat.lt_succ_self q'⟩, witnessW m (q' + 1) ⟨0, hm⟩)
        ((Finset.univ : Finset (Fin q')).image fun ℓ =>
          (witnessP m (q' + 1) ⟨ℓ.1, Nat.lt_succ_of_lt ℓ.2⟩,
           witnessP m (q' + 1) ⟨ℓ.1 + 1, Nat.succ_lt_succ ℓ.2⟩)))

/-- Mandatory fixed edges of the witness family (version `A` or `B`). -/
def witnessFixedEdges (m : ℕ) (hm : 1 ≤ m) (ver : WitnessVersion) (q : ℕ) :
    Finset (Fin (2 * m + 2 + q) × Fin (2 * m + 2 + q)) :=
  {(witnessU m q, witnessO m q)} ∪
  witnessChainEdges m hm q ∪
  (match ver with | .A => ∅ | .B => {(witnessO m q, witnessU m q)}) ∪
  (((Finset.univ : Finset (Fin m)).filter fun i => 0 < i.1).image
    fun i => (witnessO m q, witnessW m q i)) ∪
  ((Finset.univ : Finset (Fin m)).image fun i => (witnessW m q i, witnessU m q)) ∪
  ((Finset.univ : Finset (Fin m)).image fun i => (witnessW m q i, witnessV m q i)) ∪
  ((Finset.univ : Finset (Fin m)).image fun i => (witnessV m q i, witnessU m q)) ∪
  (((Finset.univ : Finset (Fin m)).filter fun i => 0 < i.1).image
    fun i => (witnessW m q ⟨0, hm⟩, witnessV m q i))

/-- Optional `V_i → O` edges (`m` edges in version `A`, `m - 1` edges `i ≥ 2` in version `B`). -/
def witnessOptEdges (m : ℕ) (ver : WitnessVersion) (q : ℕ) :
    Finset (Fin (2 * m + 2 + q) × Fin (2 * m + 2 + q)) :=
  match ver with
  | .A => (Finset.univ : Finset (Fin m)).image fun i => (witnessV m q i, witnessO m q)
  | .B => ((Finset.univ : Finset (Fin m)).filter fun i => 0 < i.1).image
      fun i => (witnessV m q i, witnessO m q)

/-- Optional cross edges `W_i → W_j` and `W_i → V_j` for `2 ≤ i ≤ m`, `1 ≤ j ≤ m`, `j ≠ i`
(`2(m - 1)²` edges in total). -/
def witnessCrossEdges (m q : ℕ) :
    Finset (Fin (2 * m + 2 + q) × Fin (2 * m + 2 + q)) :=
  let pairs :=
    (((Finset.univ : Finset (Fin m)).filter fun i => 0 < i.1) ×ˢ
      (Finset.univ : Finset (Fin m))).filter fun p => p.1 ≠ p.2
  pairs.image (fun p => (witnessW m q p.1, witnessW m q p.2)) ∪
  pairs.image (fun p => (witnessW m q p.1, witnessV m q p.2))

/-- Explicit `(2m + 2 + q)`-compartment realization `M(m, ver, q, omitOpt, skipCross)` with inputs
`{U, W_2, ..., W_m}`, sole output `O ∉ I`, and sole leak at `U ∈ I`. -/
def witnessModel (m : ℕ) (hm : 1 ≤ m) (ver : WitnessVersion) (q : ℕ)
    (omitOpt skipCross : Finset (Fin (2 * m + 2 + q) × Fin (2 * m + 2 + q))) :
    LCM (2 * m + 2 + q) where
  edges :=
    witnessFixedEdges m hm ver q ∪
    (witnessOptEdges m ver q \ omitOpt) ∪
    (witnessCrossEdges m q \ skipCross)
  inputs :=
    insert (witnessU m q)
      (((Finset.univ : Finset (Fin m)).filter fun i => 0 < i.1).image (witnessW m q))
  output := witnessO m q
  leak := witnessU m q


/-! ## Compared Core Theorems (`C1`–`C5`) -/

/-- **C1 (Universal Bounds, Leak Multiplicity Lower Bound, and Positive-Orthant Generic Rank &
Local Fiber Dimension):**
For every valid strongly connected, generically locally identifiable linear compartmental model
`M` on `n ≥ 1` compartments, removing the sole leak yields defect `d = |E| - rank J_G` and leak
multiplicity `ν` satisfying `d ≤ ν`, `max(0, m - 1 - s) ≤ d` (written with `ℕ` subtraction
`m - 1 - s ≤ d`), and `d ≤ m - 1_{O ∈ I}`. Moreover, the sets of strictly positive rate vectors
attaining `parentGenericRank M` and `leaklessGenericRank M` are open and dense in their positive
orthants, and at every strictly positive edge-rate vector `k₀` attaining `leaklessGenericRank M`,
there is a centered real-analytic coordinate chart `Φ` on `ℝ^{|E|}` whose first `|E| - d`
coordinates locally cut out the fiber of `G` through `k₀` (giving local fiber dimension `d`). -/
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
  sorry

/-- **C2 (Explicit Realization Family Invariants):**
For every `m ≥ 1`, version `ver ∈ {A, B}`, subdivision length `q ≥ 0`, `omitOpt ⊆ witnessOptEdges`,
and `skipCross ⊆ witnessCrossEdges`, the explicit `(2m + 2 + q)`-compartment model
`M = witnessModel m hm ver q omitOpt skipCross` is valid, has `m` inputs with `O ∉ I` and
`leak ∈ I`, is generically locally identifiable, and satisfies `s = m * q + |omitOpt| + |skipCross|`
and `ν = d = m - |omitOpt|` (version `A`) or `ν = d = m - 1 - |omitOpt|` (version `B`). -/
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
  sorry

/-- **C3 (Exact Defect Range Classification at Fixed Input Count `m ≥ 1` and Excess `s ≥ 0`):**
Among all valid strongly connected, generically locally identifiable linear compartmental models
with `m ≥ 1` inputs, one separate output (`O ∉ I`), one leak, and `s` excess coefficient slots
(allowing the number of compartments `n` to vary), a defect `d : ℕ` occurs if and only if
`max(0, m - 1 - s) ≤ d ≤ m`. Moreover, every integer `d` in this interval is attained with
`ν = d` and the sole leak placed at an input. -/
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
  sorry

/-- **C4 (Square Dichotomy and Explicit Six-Vertex Single-Edge-Swap Pair):**
For every `m ≥ 1`:
1. Every valid strongly connected, generically locally identifiable square (`s = 0`) model with
   `m` inputs and separate output (`O ∉ I`) satisfies `d = m - 1` or `d = m`.
2. Both values occur on `2m + 2` compartments with identical input, output, and leak sets via
   `M_A = witnessModel m hm .A 0 ∅ ∅` (`d = ν = m`) and `M_B = witnessModel m hm .B 0 ∅ ∅`
   (`d = ν = m - 1`), differing by replacing the single edge `(V_1, O)` with `(O, U)`.
3. For `m = 2`, both six-compartment square parents have `p = 15` rates and `14` surviving edge
   rates, with leakless generic ranks `13` (version `B`, `d = 1`) and `12` (version `A`, `d = 2`). -/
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
     leaklessGenericRank MB2 = 13 ∧ leaklessGenericRank MA2 = 12) := by
  sorry

/-- **C5 (Centered Real-Analytic Local Normal Form for Square Parents with `ν = d`):**
For every valid strongly connected, generically locally identifiable square (`s = 0`) model `M`
with `leakMultiplicity M = defect M`, there exists an open dense subset `U` of the strictly
positive edge-rate orthant `PosOrthant M.edges` such that at every point `p₀ = (k₀, 0)` on the
leak hyperplane with `k₀ ∈ U`, there exist centered real-analytic local coordinate charts `Φ` at
`p₀` and `Ψ` at `F(p₀)` satisfying `Ψ (F (Φ.symm z)) = (x, τ, τ • y)` near `0` on
`ℝ^{p - 1 - d} × ℝ × ℝ^d`, where locally near `p₀` the coordinate hyperplane `τ = 0` coincides
with the leak hyperplane `h = 0`. -/
theorem square_local_real_analytic_normal_form {n : ℕ} (M : LCM n)
    (hvalid : IsValidLCM M) (hident : IsGenLocallyIdentifiable M)
    (hsq : excessSlots M = 0) (hnu : leakMultiplicity M = defect M) :
    ∃ U : Set (M.edges → ℝ),
      IsOpen U ∧ U ⊆ PosOrthant M.edges ∧ PosOrthant M.edges ⊆ closure U ∧
      ∀ k₀ ∈ U,
        let p₀ : Option M.edges → ℝ := Option.elim' 0 k₀
        let r := M.edges.card - defect M
        let d := defect M
        ∃ (Φ : OpenPartialHomeomorph (Option M.edges → ℝ)
              ((Fin r → ℝ) × ℝ × (Fin d → ℝ)))
          (Ψ : OpenPartialHomeomorph (parentSlots M → ℝ)
              ((Fin r → ℝ) × ℝ × (Fin d → ℝ))),
          IsAnalyticChartAt Φ p₀ ∧
          IsAnalyticChartAt Ψ (parentMapReal M p₀) ∧
          (∀ᶠ z in 𝓝 (0 : (Fin r → ℝ) × ℝ × (Fin d → ℝ)),
            Ψ (parentMapReal M (Φ.symm z)) = squareNormalForm r d z) ∧
          (∀ᶠ q in 𝓝 p₀, (Φ q).2.1 = 0 ↔ q none = 0) := by
  sorry

end LeakRemovalRange
