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

/-! # Specification Definitions for `LeakRemovalRange` -/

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

end LeakRemovalRange
