/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LeakRemovalRange.ConstantRank
public import LeakRemovalRange.WitnessJacobian
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Independent-`Y` intermediate map, augmented Jacobian identification, and local analytic recovery

Formalizes the intermediate coordinate system of `sources/proof.md` §§4–5 for the witness family
`M = witnessModel m hm ver q omitOpt skipCross`, and proves local real-analytic recovery by a rank
argument: a square minor of the intermediate Jacobian is nonzero at the rational base point
`interBase`, so it is a nonzero polynomial whose nonvanishing set is open and dense, and
`exists_analytic_left_inverse` turns full column rank at each such point into a real-analytic local
left inverse. The explicit reconstruction in `sources/proof.md` §§4–5 (labelling simple roots and
separating partial fractions) is the companion informal proof and is not formalized here.

1. **Intermediate map (`interSlotPoly`, `interMapReal`):** defines the coefficient map of equation
   `(2)` together with `N_U = a Q` in the independent variables `(a, h, g?, ρ_ℓ, f_i, B_i, C_i,
   M_i, Y_i)` (with `Y_i` present on `i ∈ witOptSet` and fixed at `0` otherwise).
2. **Exact equation `(2)` identity (`inter_eq_parent_of_zeroCross_ring`,
   `inter_eq_parent_of_zeroCross`):** under the coordinate map `coordMap` (setting `B_i = b_i + r_i`,
   `C_i = u_i + e_i`, `M_i = b_i + r_i e_i / a`, `Y_i = h r_i e_i / a`) at zero cross rates with
   invertible `a`, `interNU`, `interNW`, and `interD` equal `numPoly M r U`, `numPoly M r (W_i)`,
   and `denomPoly M r` identically over any commutative ring.
3. **Block-diagonal Jacobian factorization (`parentJacobian_zeroCross_factorization`,
   `coordJac_det`):** at zero cross rates with `a ≠ 0` and arbitrary `h`, the reindexed parent
   Jacobian factors as `augInterJac r * fromBlocks (coordJac r) 0 0 1`, where `augInterJac r`
   consists of the intermediate independent-`Y` columns followed by the actual cross-edge
   derivative columns, and `det (coordJac r) = (-1)^m * h^k * ∏_{i ∈ witOptSet} (r_i / a)`.
4. **Basis identification with `witK0` (`witK0_eq_augInterJac_mul_witCoordTrans`,
   `augInterJac_base_mulVec_inj`, `interJac_base_mulVec_inj`):** at the rational base point
   `witBase 0` (`h = 0, Y = 0`), the `W_i → V_i` rate column `witREdge i` of `witK0` equals
   `(2i + 2)` times the independent-`Y_i` column of `augInterJac`, for each `i ∈ witOptSet` (the
   branches whose optional `V_i → O` edge is present, which decides which `r_i` columns are
   replaced), yielding `augInterJac * witCoordTrans = witK0`
   with square `witCoordTrans`. Triviality of `ker witK0` immediately yields injectivity of both
   the augmented differential (with cross columns) and the intermediate differential alone.
5. **Generic differential injectivity and local real-analytic recovery
   (`interMapReal_generic_local_analytic_recovery`):** on an open dense subset of the strictly
   positive base orthant at `h = 0, Y = 0`, the differential of `interMapReal` is injective and
   admits a real-analytic local left inverse `R` satisfying `R (interMapReal x) = x` near `x₀`.
-/

@[expose] public section

open scoped Topology

namespace LeakRemovalRange

open Classical
open MvPolynomial

/-! ### 1. Generic real-analytic local left inverse for polynomial immersions -/

/-- If a rational polynomial map `F : ι → MvPolynomial σ ℚ` has full column rank `|σ|` at a real
point `x₀ : σ → ℝ`, then its differential at `x₀` is injective and `polyMap F` admits a
real-analytic local left inverse `R` at `polyMap F x₀`. -/
theorem exists_analytic_left_inverse {σ ι : Type*} [Fintype σ] [Fintype ι] [DecidableEq σ]
    (F : ι → MvPolynomial σ ℚ) (x₀ : σ → ℝ)
    (hx₀ : ((polyJac F).map (MvPolynomial.aeval x₀)).rank = Fintype.card σ) :
    LinearMap.ker (fderiv ℝ (polyMap F) x₀).toLinearMap = ⊥ ∧
    ∃ R : (ι → ℝ) → (σ → ℝ),
      AnalyticAt ℝ R (polyMap F x₀) ∧
      ∀ᶠ x in 𝓝 x₀, R (polyMap F x) = x := by
  let r := Fintype.card σ
  obtain ⟨rs, cs, hdet₀⟩ := matrix_exists_submatrix_det_ne_zero_of_rank_eq hx₀
  have hcs : Function.Injective cs := by
    intro i j hij
    by_contra hne
    exact hdet₀ (Matrix.det_zero_of_column_eq hne fun k => by
      simp only [Matrix.submatrix_apply, hij])
  have hcs_surj : Function.Surjective cs := by
    have hcard : Fintype.card (Fin r) = Fintype.card σ := Fintype.card_fin r
    exact (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq hcard)).mp hcs
  obtain ⟨Pr, hPr⟩ : ∃ Pr : (ι → ℝ) →L[ℝ] (Fin r → ℝ), ∀ y a, Pr y a = y (rs a) :=
    ⟨ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj (rs a), fun _ _ => rfl⟩
  obtain ⟨J, hJd, hJ⟩ : ∃ J : (σ → ℝ) → ((σ → ℝ) →L[ℝ] (ι → ℝ)),
      (∀ z, HasStrictFDerivAt (polyMap F) (J z) z) ∧
        ∀ z w, J z w = ((polyJac F).map (MvPolynomial.aeval z)).mulVec w :=
    ⟨fun z => LinearMap.toContinuousLinearMap
        (Matrix.toLin' ((polyJac F).map (MvPolynomial.aeval z))),
      fun z => hasStrictFDerivAt_polyMap F z, fun _ _ => rfl⟩
  have hker_PrJ : ∀ w : σ → ℝ, (Pr.comp (J x₀)) w = 0 → w = 0 := by
    intro w hw
    refine matrix_mulVec_inj_of_minor ((polyJac F).map (MvPolynomial.aeval x₀)) rs cs hcs
      hdet₀ (fun b : Fin 0 => Fin.elim0 b) (fun v => Or.inl (hcs_surj v)) w
      (fun a => ?_) (fun b => Fin.elim0 b)
    have h := congrFun hw a
    simpa only [ContinuousLinearMap.comp_apply, hPr, hJ, Pi.zero_apply] using h
  have hker_J : LinearMap.ker (fderiv ℝ (polyMap F) x₀).toLinearMap = ⊥ := by
    rw [(hJd x₀).hasFDerivAt.fderiv]
    refine LinearMap.ker_eq_bot'.mpr fun w hw => hker_PrJ w ?_
    change Pr ((J x₀) w) = 0
    rw [show (J x₀) w = 0 from hw, map_zero]
  have hfr : Module.finrank ℝ (σ → ℝ) = Module.finrank ℝ (Fin r → ℝ) := by
    rw [Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card]
  have hkerbot : LinearMap.ker (Pr.comp (J x₀)).toLinearMap = ⊥ :=
    LinearMap.ker_eq_bot'.mpr hker_PrJ
  have hrangetop : LinearMap.range (Pr.comp (J x₀)).toLinearMap = ⊤ :=
    (LinearMap.ker_eq_bot_iff_range_eq_top_of_finrank_eq_finrank hfr).1 hkerbot
  obtain ⟨Lequiv, hLcoe⟩ : ∃ Lequiv : (σ → ℝ) ≃L[ℝ] (Fin r → ℝ),
      (Lequiv : (σ → ℝ) →L[ℝ] (Fin r → ℝ)) = Pr.comp (J x₀) :=
    ⟨ContinuousLinearEquiv.ofBijective _ hkerbot hrangetop,
      ContinuousLinearEquiv.coe_ofBijective _ _ _⟩
  let G : (σ → ℝ) → (Fin r → ℝ) := fun x => Pr (polyMap F x - polyMap F x₀)
  have hGd : HasStrictFDerivAt G (Lequiv : (σ → ℝ) →L[ℝ] (Fin r → ℝ)) x₀ := by
    rw [hLcoe]
    exact HasStrictFDerivAt.comp x₀ (ContinuousLinearMap.hasStrictFDerivAt Pr)
      (HasStrictFDerivAt.sub_const (polyMap F x₀) (hJd x₀))
  let Φ := HasStrictFDerivAt.toOpenPartialHomeomorph G hGd
  have hx₀s : x₀ ∈ Φ.source := HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source hGd
  have hΦG : ∀ x, Φ x = G x := fun _ => rfl
  have hΦ0 : Φ x₀ = 0 := by simp [hΦG, G]
  have hGan : AnalyticAt ℝ G x₀ :=
    AnalyticAt.comp (ContinuousLinearMap.analyticAt Pr _)
      (AnalyticAt.sub (analyticAt_polyMap F x₀) analyticAt_const)
  have hΦan : AnalyticAt ℝ Φ x₀ := hGan
  have hfd : fderiv ℝ Φ x₀ = (Lequiv : (σ → ℝ) →L[ℝ] (Fin r → ℝ)) :=
    HasFDerivAt.fderiv (HasStrictFDerivAt.hasFDerivAt hGd)
  have hsymman : AnalyticAt ℝ Φ.symm 0 := by
    have := OpenPartialHomeomorph.analyticAt_symm' Φ hx₀s hΦan hfd
    rwa [hΦ0] at this
  let R : (ι → ℝ) → (σ → ℝ) := fun y => Φ.symm (Pr (y - polyMap F x₀))
  have hRan : AnalyticAt ℝ R (polyMap F x₀) := by
    have hlin : AnalyticAt ℝ (fun y : ι → ℝ => Pr (y - polyMap F x₀)) (polyMap F x₀) :=
      AnalyticAt.comp (ContinuousLinearMap.analyticAt Pr _)
        (AnalyticAt.sub analyticAt_id analyticAt_const)
    have hval0 : Pr (polyMap F x₀ - polyMap F x₀) = 0 := by simp
    exact AnalyticAt.comp (f := fun y => Pr (y - polyMap F x₀)) (g := Φ.symm)
      (by rwa [hval0]) hlin
  refine ⟨hker_J, R, hRan, ?_⟩
  filter_upwards [Φ.open_source.mem_nhds hx₀s] with x hx
  change Φ.symm (Φ x) = x
  exact Φ.left_inv hx

/-! ### 2. Intermediate variables, slice coordinates, and cross-edge partition -/

section InterY

variable (m : ℕ) (hm : 1 ≤ m) (ver : WitnessVersion) (q : ℕ)
variable (omitOpt skipCross : Finset (Fin (2 * m + 2 + q) × Fin (2 * m + 2 + q)))

/-- Number of `O → U` rate parameters (`0` in version `A`, `1` in version `B`). -/
def verGDim : WitnessVersion → ℕ
  | .A => 0
  | .B => 1

/-- Independent intermediate variables of equation `(2)` in `sources/proof.md` §4. -/
inductive InterVar where
  | a
  | h
  | g (idx : Fin (verGDim ver))
  | rho (ℓ : Fin q)
  | f (i : Fin m)
  | B (i : Fin m)
  | C (i : Fin m)
  | Mv (i : Fin m)
  | Y (i : witOptSet m hm ver q omitOpt skipCross)

/-- The non-`(h, Y)` intermediate base coordinates (`a, g?, ρ_ℓ, f_i, B_i, C_i, M_i`). -/
inductive InterBaseVar where
  | a
  | g (idx : Fin (verGDim ver))
  | rho (ℓ : Fin q)
  | f (i : Fin m)
  | B (i : Fin m)
  | C (i : Fin m)
  | Mv (i : Fin m)
  deriving DecidableEq

/-- Equivalence packaging `InterVar` as a finite sum for `Fintype`. -/
def interVarEquivSum :
    InterVar m hm ver q omitOpt skipCross ≃
      ((Unit ⊕ Unit) ⊕ (Fin (verGDim ver) ⊕ Fin q) ⊕
       ((Fin m ⊕ Fin m) ⊕ (Fin m ⊕ Fin m)) ⊕
       witOptSet m hm ver q omitOpt skipCross) where
  toFun
    | .a => Sum.inl (Sum.inl ())
    | .h => Sum.inl (Sum.inr ())
    | .g idx => Sum.inr (Sum.inl (Sum.inl idx))
    | .rho ℓ => Sum.inr (Sum.inl (Sum.inr ℓ))
    | .f i => Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl i))))
    | .B i => Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr i))))
    | .C i => Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl i))))
    | .Mv i => Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr i))))
    | .Y i => Sum.inr (Sum.inr (Sum.inr i))
  invFun
    | Sum.inl (Sum.inl ()) => .a
    | Sum.inl (Sum.inr ()) => .h
    | Sum.inr (Sum.inl (Sum.inl idx)) => .g idx
    | Sum.inr (Sum.inl (Sum.inr ℓ)) => .rho ℓ
    | Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl i)))) => .f i
    | Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr i)))) => .B i
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl i)))) => .C i
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr i)))) => .Mv i
    | Sum.inr (Sum.inr (Sum.inr i)) => .Y i
  left_inv v := by cases v <;> rfl
  right_inv v := by
    rcases v with (⟨⟩ | ⟨⟩) | (idx | ℓ) | (((i | i) | (i | i)) | i) <;> rfl

/-- Equivalence packaging `InterBaseVar` as a finite sum for `Fintype`. -/
def interBaseVarEquivSum :
    InterBaseVar m ver q ≃
      (Unit ⊕ (Fin (verGDim ver) ⊕ Fin q) ⊕
       ((Fin m ⊕ Fin m) ⊕ (Fin m ⊕ Fin m))) where
  toFun
    | .a => Sum.inl ()
    | .g idx => Sum.inr (Sum.inl (Sum.inl idx))
    | .rho ℓ => Sum.inr (Sum.inl (Sum.inr ℓ))
    | .f i => Sum.inr (Sum.inr (Sum.inl (Sum.inl i)))
    | .B i => Sum.inr (Sum.inr (Sum.inl (Sum.inr i)))
    | .C i => Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))
    | .Mv i => Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))
  invFun
    | Sum.inl () => .a
    | Sum.inr (Sum.inl (Sum.inl idx)) => .g idx
    | Sum.inr (Sum.inl (Sum.inr ℓ)) => .rho ℓ
    | Sum.inr (Sum.inr (Sum.inl (Sum.inl i))) => .f i
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr i))) => .B i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) => .C i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr i))) => .Mv i
  left_inv v := by cases v <;> rfl
  right_inv v := by
    rcases v with ⟨⟩ | (idx | ℓ) | ((i | i) | (i | i)) <;> rfl

noncomputable instance : Fintype (InterVar m hm ver q omitOpt skipCross) :=
  Fintype.ofEquiv _ (interVarEquivSum m hm ver q omitOpt skipCross).symm

noncomputable instance : Fintype (InterBaseVar m ver q) :=
  Fintype.ofEquiv _ (interBaseVarEquivSum m ver q).symm

/-- Embed base coordinates `z : InterBaseVar → R` onto the `(h = 0, Y = 0)` slice of `InterVar`. -/
def embedZeroHY {R : Type*} [Zero R] (z : InterBaseVar m ver q → R) :
    InterVar m hm ver q omitOpt skipCross → R
  | .a => z .a
  | .h => 0
  | .g idx => z (.g idx)
  | .rho ℓ => z (.rho ℓ)
  | .f i => z (.f i)
  | .B i => z (.B i)
  | .C i => z (.C i)
  | .Mv i => z (.Mv i)
  | .Y _ => 0

/-- Cross edges of `witnessModel`: the `η_j` edges `W_1 → V_j` (`j ≥ 2`, i.e. 0-based `0 < j.1`)
and the surviving `witnessCrossEdges` (`W_i → W_j, V_j` for `i ≥ 2, j ≠ i`). -/
def IsWitCrossPair (e : Fin (2 * m + 2 + q) × Fin (2 * m + 2 + q)) : Prop :=
  e ∈ witnessCrossEdges m q ∨
    ∃ i : Fin m, 0 < i.1 ∧ e = (witnessW m q ⟨0, hm⟩, witnessV m q i)

/-- Subtype of cross edges inside `M.edges`. -/
abbrev WitCrossEdge :=
  { e : (witnessModel m hm ver q omitOpt skipCross).edges // IsWitCrossPair m hm q e.1 }

/-- A rate vector `r : Option M.edges → R` has zero cross rates when every cross edge has rate `0`. -/
def IsZeroCross {R : Type*} [Zero R]
    (r : Option (witnessModel m hm ver q omitOpt skipCross).edges → R) : Prop :=
  ∀ e : WitCrossEdge m hm ver q omitOpt skipCross, r (some e.1) = 0

/-- Map each `InterVar` to its paired original non-cross parameter in `Option M.edges`:
`(.a ↔ U→O, .h ↔ leak, .g ↔ O→U, .rho ℓ ↔ P_ℓ→next, .f i ↔ O→branch_i,
  .B i ↔ W_i→U, .C i ↔ V_i→U, .Mv i ↔ W_i→V_i, .Y i ↔ V_i→O)`. -/
noncomputable def nonCrossParam :
    InterVar m hm ver q omitOpt skipCross →
      Option (witnessModel m hm ver q omitOpt skipCross).edges
  | .a => some ⟨(witnessU m q, witnessO m q),
      (witness_mem_edges_U m hm ver q omitOpt skipCross _).2 rfl⟩
  | .h => none
  | .g idx => some ⟨(witnessO m q, witnessU m q), by
      cases ver with
      | A => exact Fin.elim0 idx
      | B => exact (witness_mem_edges_O m hm .B q omitOpt skipCross _).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  | .rho ℓ => some ⟨(witnessP m q ℓ, chainNext m hm q ℓ),
      (witness_mem_edges_P m hm ver q omitOpt skipCross ℓ _).2 rfl⟩
  | .f i =>
      if hi : 0 < i.1 then
        some ⟨(witnessO m q, witnessW m q i),
          (witness_mem_edges_O m hm ver q omitOpt skipCross _).2
            (Or.inr (Or.inr ⟨i, hi, rfl⟩))⟩
      else
        some ⟨(witnessO m q, branchStart m hm q),
          (witness_mem_edges_O m hm ver q omitOpt skipCross _).2 (Or.inl rfl)⟩
  | .B i => some ⟨(witnessW m q i, witnessU m q), by
      by_cases hi : 0 < i.1
      · exact (witness_mem_edges_Wi m hm ver q omitOpt skipCross i hi _).2 (Or.inl rfl)
      · have hi0 : i = ⟨0, hm⟩ := Fin.ext (by show i.1 = 0; omega)
        rw [hi0]; exact (witness_mem_edges_W0 m hm ver q omitOpt skipCross _).2 (Or.inl rfl)⟩
  | .C i => some ⟨(witnessV m q i, witnessU m q),
      (witness_mem_edges_V m hm ver q omitOpt skipCross i _).2 (Or.inl rfl)⟩
  | .Mv i => witREdge m hm ver q omitOpt skipCross i
  | .Y i => some ⟨(witnessV m q i.1, witnessO m q), (Finset.mem_filter.1 i.2).2⟩

private theorem mem_witnessCrossEdges_WW {i j : Fin m} (hi : 0 < i.1) (hji : j ≠ i) :
    (witnessW m q i, witnessW m q j) ∈ witnessCrossEdges m q := by
  unfold witnessCrossEdges
  exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨(i, j),
    Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩,
      Finset.mem_univ _⟩, hji.symm⟩, rfl⟩)

private theorem mem_witnessCrossEdges_WV {i j : Fin m} (hi : 0 < i.1) (hji : j ≠ i) :
    (witnessW m q i, witnessV m q j) ∈ witnessCrossEdges m q := by
  unfold witnessCrossEdges
  exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨(i, j),
    Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩,
      Finset.mem_univ _⟩, hji.symm⟩, rfl⟩)

theorem branchStart_ne_U : branchStart m hm q ≠ witnessU m q := by
  cases q with
  | zero => exact (witnessU_ne_W m 0 ⟨0, hm⟩).symm
  | succ q' => exact (witnessU_ne_P m (q' + 1) ⟨0, Nat.zero_lt_succ q'⟩).symm

theorem branchStart_ne_W_pos (i : Fin m) (hi : 0 < i.1) :
    branchStart m hm q ≠ witnessW m q i := by
  cases q with
  | zero =>
    intro h
    have h0 : (⟨0, hm⟩ : Fin m) = i := witnessW_inj m 0 h
    have : (0 : ℕ) = i.1 := congrArg Fin.val h0
    omega
  | succ q' =>
    exact (witnessW_ne_P m (q' + 1) i ⟨0, Nat.zero_lt_succ q'⟩).symm

/-- Underlying map of `paramEquiv`. -/
noncomputable def paramEquivFun :
    InterVar m hm ver q omitOpt skipCross ⊕ WitCrossEdge m hm ver q omitOpt skipCross →
      Option (witnessModel m hm ver q omitOpt skipCross).edges :=
  Sum.elim (nonCrossParam m hm ver q omitOpt skipCross) (fun e => some e.1)

theorem paramEquivFun_bijective :
    Function.Bijective (paramEquivFun m hm ver q omitOpt skipCross) := by
  have hnotCross : ∀ v : InterVar m hm ver q omitOpt skipCross,
      ∀ e : WitCrossEdge m hm ver q omitOpt skipCross,
        nonCrossParam m hm ver q omitOpt skipCross v ≠ some e.1 := by
    intro v ⟨⟨e, he⟩, hcr⟩ heq
    have hcr_src : ∃ i : Fin m, e.1 = witnessW m q i ∧
        (e.2 ≠ witnessU m q ∧ (i.1 = 0 → e.2 ≠ witnessV m q ⟨0, hm⟩) ∧
         (0 < i.1 → e.2 ≠ witnessV m q i)) := by
      rcases hcr with h1 | ⟨j, hj, he_eq⟩
      · rcases witnessCrossEdges_cases h1 with
          ⟨i, j, hi, hne, he_eq⟩ | ⟨i, j, hi, hne, he_eq⟩
        · dsimp only at he_eq; rw [he_eq]; exact ⟨i, rfl, (witnessU_ne_W m q j).symm, fun h0 => by omega,
            fun _ => witnessW_ne_V m q j i⟩
        · dsimp only at he_eq; rw [he_eq]; exact ⟨i, rfl, (witnessU_ne_V m q j).symm, fun h0 => by omega,
            fun _ hV => hne (witnessV_inj m q hV).symm⟩
      · dsimp only at he_eq; rw [he_eq]; exact ⟨⟨0, hm⟩, rfl, (witnessU_ne_V m q j).symm,
          fun _ hV => by have := congrArg Fin.val (witnessV_inj m q hV); dsimp at this; omega,
          fun h0 => by simp at h0⟩
    obtain ⟨k, hk1, hkU, hk0, hkpos⟩ := hcr_src
    have heq' : Option.map Subtype.val (nonCrossParam m hm ver q omitOpt skipCross v) = some e :=
      congrArg (Option.map Subtype.val) heq
    cases v with
    | a =>
      have h := Option.some.inj heq'
      exact witnessU_ne_W m q k ((congrArg Prod.fst h).trans hk1)
    | h => simp [nonCrossParam] at heq'
    | g idx =>
      have h := Option.some.inj heq'
      exact witnessO_ne_W m q k ((congrArg Prod.fst h).trans hk1)
    | rho ℓ =>
      have h := Option.some.inj heq'
      exact witnessW_ne_P m q k ℓ ((congrArg Prod.fst h).trans hk1).symm
    | f i =>
      dsimp only [nonCrossParam] at heq'
      split_ifs at heq' <;>
        exact witnessO_ne_W m q k ((congrArg Prod.fst (Option.some.inj heq')).trans hk1)
    | B i =>
      have h := Option.some.inj heq'
      exact hkU (congrArg Prod.snd h).symm
    | C i =>
      have h := Option.some.inj heq'
      exact witnessW_ne_V m q k i ((congrArg Prod.fst h).trans hk1).symm
    | Mv i =>
      have h : (witnessW m q i, witnessV m q i) = e := Option.some.inj heq'
      have hki : k = i := witnessW_inj m q (hk1.symm.trans (congrArg Prod.fst h).symm)
      subst hki
      by_cases hk' : 0 < k.1
      · exact hkpos hk' (congrArg Prod.snd h).symm
      · have hk0' : k = ⟨0, hm⟩ := Fin.ext (by show k.1 = 0; omega)
        subst hk0'
        exact hk0 rfl (congrArg Prod.snd h).symm
    | Y i =>
      have h := Option.some.inj heq'
      exact witnessW_ne_V m q k i.1 ((congrArg Prod.fst h).trans hk1).symm
  have hnc_inj : Function.Injective (nonCrossParam m hm ver q omitOpt skipCross) := by
    intro u v huv
    have hval : Option.map Subtype.val (nonCrossParam m hm ver q omitOpt skipCross u) =
        Option.map Subtype.val (nonCrossParam m hm ver q omitOpt skipCross v) :=
      congrArg (Option.map Subtype.val) huv
    have hp : ∀ {a b : Fin (2 * m + 2 + q) × Fin (2 * m + 2 + q)},
        (some a : Option _) = some b → a.1 = b.1 ∧ a.2 = b.2 := fun h =>
      Prod.mk.inj (Option.some.inj h)
    cases u with
    | a =>
      cases v with
      | a => rfl
      | h => simp [nonCrossParam] at hval
      | g _ => exact absurd (hp hval).1 (witnessU_ne_O m q)
      | rho ℓ => exact absurd (hp hval).1 (witnessU_ne_P m q ℓ)
      | f i => dsimp only [nonCrossParam] at hval; split_ifs at hval <;> exact absurd (hp hval).1 (witnessU_ne_O m q)
      | B i => exact absurd (hp hval).1 (witnessU_ne_W m q i)
      | C i => exact absurd (hp hval).1 (witnessU_ne_V m q i)
      | Mv i => exact absurd (hp hval).1 (witnessU_ne_W m q i)
      | Y i => exact absurd (hp hval).1 (witnessU_ne_V m q i.1)
    | h =>
      cases v with
      | h => rfl
      | f _ => dsimp only [nonCrossParam] at hval; split_ifs at hval <;> simp at hval
      | _ => simp [nonCrossParam, witREdge] at hval
    | g idx =>
      cases v with
      | a => exact absurd (hp hval).1.symm (witnessU_ne_O m q)
      | h => simp [nonCrossParam] at hval
      | g j =>
        exact congrArg InterVar.g (by
          cases ver with
          | A => exact Fin.elim0 idx
          | B => exact Fin.ext (by have h1 := idx.2; have h2 := j.2; dsimp [verGDim] at h1 h2; omega))
      | rho ℓ => exact absurd (hp hval).1 (witnessO_ne_P m q ℓ)
      | f i =>
        dsimp only [nonCrossParam] at hval
        split_ifs at hval
        · exact absurd (hp hval).2 (witnessU_ne_W m q i)
        · exact absurd (hp hval).2.symm (branchStart_ne_U m hm q)
      | B i => exact absurd (hp hval).1 (witnessO_ne_W m q i)
      | C i => exact absurd (hp hval).1 (witnessO_ne_V m q i)
      | Mv i => exact absurd (hp hval).1 (witnessO_ne_W m q i)
      | Y i => exact absurd (hp hval).1 (witnessO_ne_V m q i.1)
    | rho ℓ =>
      cases v with
      | a => exact absurd (hp hval).1.symm (witnessU_ne_P m q ℓ)
      | h => simp [nonCrossParam] at hval
      | g _ => exact absurd (hp hval).1.symm (witnessO_ne_P m q ℓ)
      | rho ℓ' => exact congrArg InterVar.rho (witnessP_inj m q (hp hval).1)
      | f i => dsimp only [nonCrossParam] at hval; split_ifs at hval <;> exact absurd (hp hval).1.symm (witnessO_ne_P m q ℓ)
      | B i => exact absurd (hp hval).1.symm (witnessW_ne_P m q i ℓ)
      | C i => exact absurd (hp hval).1.symm (witnessV_ne_P m q i ℓ)
      | Mv i => exact absurd (hp hval).1.symm (witnessW_ne_P m q i ℓ)
      | Y i => exact absurd (hp hval).1.symm (witnessV_ne_P m q i.1 ℓ)
    | f i =>
      cases v with
      | a => dsimp only [nonCrossParam] at hval; split_ifs at hval <;> exact absurd (hp hval).1.symm (witnessU_ne_O m q)
      | h => dsimp only [nonCrossParam] at hval; split_ifs at hval <;> simp at hval
      | g _ =>
        dsimp only [nonCrossParam] at hval
        split_ifs at hval
        · exact absurd (hp hval).2.symm (witnessU_ne_W m q i)
        · exact absurd (hp hval).2 (branchStart_ne_U m hm q)
      | rho ℓ => dsimp only [nonCrossParam] at hval; split_ifs at hval <;> exact absurd (hp hval).1 (witnessO_ne_P m q ℓ)
      | f j =>
        dsimp only [nonCrossParam] at hval
        split_ifs at hval with hi hj hj
        · exact congrArg InterVar.f (witnessW_inj m q (hp hval).2)
        · exact absurd (hp hval).2.symm (branchStart_ne_W_pos m hm q i hi)
        · exact absurd (hp hval).2 (branchStart_ne_W_pos m hm q j hj)
        · exact congrArg InterVar.f (Fin.ext (by omega))
      | B j => dsimp only [nonCrossParam] at hval; split_ifs at hval <;> exact absurd (hp hval).1 (witnessO_ne_W m q j)
      | C j => dsimp only [nonCrossParam] at hval; split_ifs at hval <;> exact absurd (hp hval).1 (witnessO_ne_V m q j)
      | Mv j => dsimp only [nonCrossParam] at hval; split_ifs at hval <;> exact absurd (hp hval).1 (witnessO_ne_W m q j)
      | Y j => dsimp only [nonCrossParam] at hval; split_ifs at hval <;> exact absurd (hp hval).1 (witnessO_ne_V m q j.1)
    | B i =>
      cases v with
      | a => exact absurd (hp hval).1.symm (witnessU_ne_W m q i)
      | h => simp [nonCrossParam] at hval
      | g _ => exact absurd (hp hval).1.symm (witnessO_ne_W m q i)
      | rho ℓ => exact absurd (hp hval).1 (witnessW_ne_P m q i ℓ)
      | f j => dsimp only [nonCrossParam] at hval; split_ifs at hval <;> exact absurd (hp hval).1.symm (witnessO_ne_W m q i)
      | B j => exact congrArg InterVar.B (witnessW_inj m q (hp hval).1)
      | C j => exact absurd (hp hval).1 (witnessW_ne_V m q i j)
      | Mv j => exact absurd (hp hval).2 (witnessU_ne_V m q j)
      | Y j => exact absurd (hp hval).1 (witnessW_ne_V m q i j.1)
    | C i =>
      cases v with
      | a => exact absurd (hp hval).1.symm (witnessU_ne_V m q i)
      | h => simp [nonCrossParam] at hval
      | g _ => exact absurd (hp hval).1.symm (witnessO_ne_V m q i)
      | rho ℓ => exact absurd (hp hval).1 (witnessV_ne_P m q i ℓ)
      | f j => dsimp only [nonCrossParam] at hval; split_ifs at hval <;> exact absurd (hp hval).1.symm (witnessO_ne_V m q i)
      | B j => exact absurd (hp hval).1.symm (witnessW_ne_V m q j i)
      | C j => exact congrArg InterVar.C (witnessV_inj m q (hp hval).1)
      | Mv j => exact absurd (hp hval).1.symm (witnessW_ne_V m q j i)
      | Y j => exact absurd (hp hval).2 (witnessU_ne_O m q)
    | Mv i =>
      cases v with
      | a => exact absurd (hp hval).1.symm (witnessU_ne_W m q i)
      | h => simp [nonCrossParam, witREdge] at hval
      | g _ => exact absurd (hp hval).1.symm (witnessO_ne_W m q i)
      | rho ℓ => exact absurd (hp hval).1 (witnessW_ne_P m q i ℓ)
      | f j => dsimp only [nonCrossParam] at hval; split_ifs at hval <;> exact absurd (hp hval).1.symm (witnessO_ne_W m q i)
      | B j => exact absurd (hp hval).2.symm (witnessU_ne_V m q i)
      | C j => exact absurd (hp hval).1 (witnessW_ne_V m q i j)
      | Mv j => exact congrArg InterVar.Mv (witREdge_inj m hm ver q omitOpt skipCross huv)
      | Y j => exact absurd (hp hval).1 (witnessW_ne_V m q i j.1)
    | Y i =>
      cases v with
      | a => exact absurd (hp hval).1.symm (witnessU_ne_V m q i.1)
      | h => simp [nonCrossParam] at hval
      | g _ => exact absurd (hp hval).1.symm (witnessO_ne_V m q i.1)
      | rho ℓ => exact absurd (hp hval).1 (witnessV_ne_P m q i.1 ℓ)
      | f j => dsimp only [nonCrossParam] at hval; split_ifs at hval <;> exact absurd (hp hval).1.symm (witnessO_ne_V m q i.1)
      | B j => exact absurd (hp hval).1.symm (witnessW_ne_V m q j i.1)
      | C j => exact absurd (hp hval).2.symm (witnessU_ne_O m q)
      | Mv j => exact absurd (hp hval).1.symm (witnessW_ne_V m q j i.1)
      | Y j => exact congrArg InterVar.Y (Subtype.ext (witnessV_inj m q (hp hval).1))
  refine ⟨?_, ?_⟩
  · intro x y hxy
    rcases x with u | e <;> rcases y with v | e'
    · exact congrArg Sum.inl (hnc_inj hxy)
    · exact absurd hxy (hnotCross u e')
    · exact absurd hxy.symm (hnotCross v e)
    · exact congrArg Sum.inr (Subtype.ext (Option.some.inj hxy))
  · intro p
    cases p with
    | none => exact ⟨Sum.inl .h, rfl⟩
    | some e =>
      rcases e with ⟨⟨u, v⟩, he⟩
      rcases witness_vertex_cases m q u with rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨ℓ, rfl⟩
      · have hv := (witness_mem_edges_U m hm ver q omitOpt skipCross v).1 he
        subst hv; exact ⟨Sum.inl .a, rfl⟩
      · rcases (witness_mem_edges_O m hm ver q omitOpt skipCross v).1 he with
          hbr | ⟨hver, hU⟩ | ⟨i, hi, rfl⟩
        · subst hbr; refine ⟨Sum.inl (.f ⟨0, hm⟩), ?_⟩; simp [paramEquivFun, nonCrossParam]
        · subst hU
          cases ver with
          | A => simp at hver
          | B => exact ⟨Sum.inl (.g ⟨0, Nat.zero_lt_one⟩), rfl⟩
        · refine ⟨Sum.inl (.f i), ?_⟩; simp [paramEquivFun, nonCrossParam, hi]
      · by_cases hi : 0 < i.1
        · rcases (witness_mem_edges_Wi m hm ver q omitOpt skipCross i hi v).1 he with
            rfl | rfl | ⟨j, hji, rfl, _⟩ | ⟨j, hji, rfl, _⟩
          · exact ⟨Sum.inl (.B i), rfl⟩
          · exact ⟨Sum.inl (.Mv i), rfl⟩
          · exact ⟨Sum.inr ⟨⟨_, he⟩, Or.inl (mem_witnessCrossEdges_WW m q hi hji)⟩, rfl⟩
          · exact ⟨Sum.inr ⟨⟨_, he⟩, Or.inl (mem_witnessCrossEdges_WV m q hi hji)⟩, rfl⟩
        · have hi0 : i = ⟨0, hm⟩ := Fin.ext (by show i.1 = 0; omega)
          subst hi0
          rcases (witness_mem_edges_W0 m hm ver q omitOpt skipCross v).1 he with rfl | ⟨j, rfl⟩
          · exact ⟨Sum.inl (.B ⟨0, hm⟩), rfl⟩
          · by_cases hj : 0 < j.1
            · exact ⟨Sum.inr ⟨⟨_, he⟩, Or.inr ⟨j, hj, rfl⟩⟩, rfl⟩
            · have hj0 : j = ⟨0, hm⟩ := Fin.ext (by show j.1 = 0; omega)
              subst hj0; exact ⟨Sum.inl (.Mv ⟨0, hm⟩), rfl⟩
      · rcases (witness_mem_edges_V m hm ver q omitOpt skipCross i v).1 he with rfl | ⟨rfl, _⟩
        · exact ⟨Sum.inl (.C i), rfl⟩
        · exact ⟨Sum.inl (.Y ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩⟩), rfl⟩
      · have hv := (witness_mem_edges_P m hm ver q omitOpt skipCross ℓ v).1 he
        subst hv; exact ⟨Sum.inl (.rho ℓ), rfl⟩

/-- Bijection `(InterVar ⊕ WitCrossEdge) ≃ Option M.edges` partitioning all `p = |E| + 1`
parameters into the non-cross parameters (paired with `InterVar`) and cross edges. -/
noncomputable def paramEquiv :
    (InterVar m hm ver q omitOpt skipCross ⊕ WitCrossEdge m hm ver q omitOpt skipCross) ≃
      Option (witnessModel m hm ver q omitOpt skipCross).edges :=
  Equiv.ofBijective (paramEquivFun m hm ver q omitOpt skipCross)
    (paramEquivFun_bijective m hm ver q omitOpt skipCross)

@[simp] theorem paramEquiv_inl (v : InterVar m hm ver q omitOpt skipCross) :
    paramEquiv m hm ver q omitOpt skipCross (Sum.inl v) =
      nonCrossParam m hm ver q omitOpt skipCross v := rfl

@[simp] theorem paramEquiv_inr (e : WitCrossEdge m hm ver q omitOpt skipCross) :
    paramEquiv m hm ver q omitOpt skipCross (Sum.inr e) = some e.1 := rfl

/-! ### 3. Intermediate polynomial map of equation `(2)` and `N_U = a Q` -/

section InterPoly

variable {R : Type*} [CommRing R]

/-- Chain polynomial `P(z) = ∏_ℓ (z + ρ_ℓ)` in intermediate coordinates. -/
noncomputable def interP (x : InterVar m hm ver q omitOpt skipCross → R) : Polynomial R :=
  ∏ ℓ : Fin q, (Polynomial.X + Polynomial.C (x (.rho ℓ)))

/-- Branch polynomial `Q_i(z) = (z + B_i)(z + C_i)` in intermediate coordinates. -/
noncomputable def interQi (x : InterVar m hm ver q omitOpt skipCross → R) (i : Fin m) :
    Polynomial R :=
  (Polynomial.X + Polynomial.C (x (.B i))) * (Polynomial.X + Polynomial.C (x (.C i)))

/-- Product `Q(z) = P(z) ∏_i Q_i(z)` in intermediate coordinates. -/
noncomputable def interQ (x : InterVar m hm ver q omitOpt skipCross → R) : Polynomial R :=
  interP m hm ver q omitOpt skipCross x * ∏ i : Fin m, interQi m hm ver q omitOpt skipCross x i

/-- Independent `Y_i` coordinate (equal to `x (.Y ⟨i, hi⟩)` on present branches and `0` otherwise). -/
noncomputable def interY (x : InterVar m hm ver q omitOpt skipCross → R) (i : Fin m) : R :=
  if hi : i ∈ witOptSet m hm ver q omitOpt skipCross then x (.Y ⟨i, hi⟩) else 0

/-- Linear branch numerator `L_i(z) = M_i z + B_i C_i + Y_i` with independent `Y_i`. -/
noncomputable def interL (x : InterVar m hm ver q omitOpt skipCross → R) (i : Fin m) :
    Polynomial R :=
  Polynomial.C (x (.Mv i)) * Polynomial.X +
    Polynomial.C (x (.B i) * x (.C i) + interY m hm ver q omitOpt skipCross x i)

/-- Rate `g` of `O → U` (`0` in version `A`, `x (.g 0)` in version `B`). -/
def interG (x : InterVar m hm ver q omitOpt skipCross → R) : R :=
  match ver with
  | .A => 0
  | .B => x (.g ⟨0, Nat.zero_lt_one⟩)

/-- Exit sum `R = g + ∑_i f_i` at `O`. -/
def interR (x : InterVar m hm ver q omitOpt skipCross → R) : R :=
  interG m hm ver q omitOpt skipCross x + ∑ i : Fin m, x (.f i)

/-- Intermediate `N_U(z) = a Q(z)`. -/
noncomputable def interNU (x : InterVar m hm ver q omitOpt skipCross → R) : Polynomial R :=
  Polynomial.C (x .a) * interQ m hm ver q omitOpt skipCross x

/-- Intermediate `N_{W_i}(z) = a L_i(z) P(z) ∏_{j ≠ i} Q_j(z)` from equation `(2)`. -/
noncomputable def interNW (x : InterVar m hm ver q omitOpt skipCross → R) (i : Fin m) :
    Polynomial R :=
  Polynomial.C (x .a) * interL m hm ver q omitOpt skipCross x i *
    (interP m hm ver q omitOpt skipCross x *
      ∏ j ∈ Finset.univ.erase i, interQi m hm ver q omitOpt skipCross x j)

/-- Intermediate denominator polynomial `D(z)` from equation `(2)` cleared of `Q(z)`. -/
noncomputable def interD (x : InterVar m hm ver q omitOpt skipCross → R) : Polynomial R :=
  ((Polynomial.X + Polynomial.C (x .a + x .h)) *
      (Polynomial.X + Polynomial.C (interR m hm ver q omitOpt skipCross x)) -
    Polynomial.C (x .a * interG m hm ver q omitOpt skipCross x)) *
    interQ m hm ver q omitOpt skipCross x -
  Polynomial.C (x .a * x (.f ⟨0, hm⟩) * (interP m hm ver q omitOpt skipCross x).eval 0) *
    interL m hm ver q omitOpt skipCross x ⟨0, hm⟩ *
    (∏ j ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m), interQi m hm ver q omitOpt skipCross x j) -
  ∑ i ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m),
    Polynomial.C (x .a * x (.f i)) * interL m hm ver q omitOpt skipCross x i *
      (interP m hm ver q omitOpt skipCross x *
        ∏ j ∈ Finset.univ.erase i, interQi m hm ver q omitOpt skipCross x j)

theorem interP_map {S : Type*} [CommRing S] (φ : R →+* S)
    (x : InterVar m hm ver q omitOpt skipCross → R) :
    (interP m hm ver q omitOpt skipCross x).map φ =
      interP m hm ver q omitOpt skipCross (φ ∘ x) := by
  unfold interP
  rw [← Polynomial.coe_mapRingHom, map_prod]
  refine Finset.prod_congr rfl fun ℓ _ => by simp

theorem interQi_map {S : Type*} [CommRing S] (φ : R →+* S)
    (x : InterVar m hm ver q omitOpt skipCross → R) (i : Fin m) :
    (interQi m hm ver q omitOpt skipCross x i).map φ =
      interQi m hm ver q omitOpt skipCross (φ ∘ x) i := by
  unfold interQi; simp

theorem interQ_map {S : Type*} [CommRing S] (φ : R →+* S)
    (x : InterVar m hm ver q omitOpt skipCross → R) :
    (interQ m hm ver q omitOpt skipCross x).map φ =
      interQ m hm ver q omitOpt skipCross (φ ∘ x) := by
  unfold interQ
  rw [Polynomial.map_mul, interP_map, ← Polynomial.coe_mapRingHom, map_prod]
  congr 1; refine Finset.prod_congr rfl fun i _ => interQi_map m hm ver q omitOpt skipCross φ x i

theorem interL_map {S : Type*} [CommRing S] (φ : R →+* S)
    (x : InterVar m hm ver q omitOpt skipCross → R) (i : Fin m) :
    (interL m hm ver q omitOpt skipCross x i).map φ =
      interL m hm ver q omitOpt skipCross (φ ∘ x) i := by
  unfold interL interY
  split_ifs <;> simp

theorem interG_map {S : Type*} [CommRing S] (φ : R →+* S)
    (x : InterVar m hm ver q omitOpt skipCross → R) :
    φ (interG m hm ver q omitOpt skipCross x) = interG m hm ver q omitOpt skipCross (φ ∘ x) := by
  cases ver <;> simp [interG]

theorem interR_map {S : Type*} [CommRing S] (φ : R →+* S)
    (x : InterVar m hm ver q omitOpt skipCross → R) :
    φ (interR m hm ver q omitOpt skipCross x) = interR m hm ver q omitOpt skipCross (φ ∘ x) := by
  simp [interR, interG_map, map_sum]

theorem interNU_map {S : Type*} [CommRing S] (φ : R →+* S)
    (x : InterVar m hm ver q omitOpt skipCross → R) :
    (interNU m hm ver q omitOpt skipCross x).map φ =
      interNU m hm ver q omitOpt skipCross (φ ∘ x) := by
  unfold interNU; simp [interQ_map]

theorem interNW_map {S : Type*} [CommRing S] (φ : R →+* S)
    (x : InterVar m hm ver q omitOpt skipCross → R) (i : Fin m) :
    (interNW m hm ver q omitOpt skipCross x i).map φ =
      interNW m hm ver q omitOpt skipCross (φ ∘ x) i := by
  unfold interNW
  rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
    interL_map, interP_map, ← Polynomial.coe_mapRingHom, map_prod]
  congr 2; refine Finset.prod_congr rfl fun j _ => interQi_map m hm ver q omitOpt skipCross φ x j

theorem interD_map {S : Type*} [CommRing S] (φ : R →+* S)
    (x : InterVar m hm ver q omitOpt skipCross → R) :
    (interD m hm ver q omitOpt skipCross x).map φ =
      interD m hm ver q omitOpt skipCross (φ ∘ x) := by
  unfold interD
  rw [Polynomial.map_sub, Polynomial.map_sub]
  congr 1
  · congr 1
    · rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_add,
        Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, Polynomial.map_C,
        Polynomial.map_C, map_add, map_mul, interG_map, interR_map, interQ_map]
      rfl
    · rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, map_mul, map_mul,
        ← Polynomial.eval_map_apply, interP_map, interL_map, ← Polynomial.coe_mapRingHom, map_prod]
      congr 1
      · simp
      · refine Finset.prod_congr rfl fun j _ => interQi_map m hm ver q omitOpt skipCross φ x j
  · rw [← Polynomial.coe_mapRingHom, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ((Polynomial.C (x .a * x (.f i)) * interL m hm ver q omitOpt skipCross x i *
      (interP m hm ver q omitOpt skipCross x *
        ∏ j ∈ Finset.univ.erase i, interQi m hm ver q omitOpt skipCross x j))).map φ = _
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, map_mul,
      interL_map, interP_map, ← Polynomial.coe_mapRingHom, map_prod]
    congr 2; refine Finset.prod_congr rfl fun j _ => interQi_map m hm ver q omitOpt skipCross φ x j

end InterPoly

theorem exists_inputBranchIdx (u : (witnessModel m hm ver q omitOpt skipCross).inputs)
    (hu : u.1 ≠ witnessU m q) :
    ∃ i : Fin m, 0 < i.1 ∧ witnessW m q i = u.1 := by
  have hmem := u.2
  simp only [witnessModel, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and] at hmem
  exact hmem.resolve_left hu

/-- Map an input `u : M.inputs` with `u ≠ U` to its branch index `i : Fin m` (`0 < i.1`). -/
noncomputable def inputBranchIdx (u : (witnessModel m hm ver q omitOpt skipCross).inputs)
    (hu : u.1 ≠ witnessU m q) : Fin m :=
  Classical.choose (exists_inputBranchIdx m hm ver q omitOpt skipCross u hu)

theorem inputBranchIdx_spec (u : (witnessModel m hm ver q omitOpt skipCross).inputs)
    (hu : u.1 ≠ witnessU m q) :
    0 < (inputBranchIdx m hm ver q omitOpt skipCross u hu).1 ∧
      witnessW m q (inputBranchIdx m hm ver q omitOpt skipCross u hu) = u.1 :=
  Classical.choose_spec (exists_inputBranchIdx m hm ver q omitOpt skipCross u hu)

/-- Intermediate slot polynomial on `Option M.inputs × Fin n` in `ℚ[InterVar]`. -/
noncomputable def interSlotPolyRaw
    (α : Option (witnessModel m hm ver q omitOpt skipCross).inputs × Fin (2 * m + 2 + q)) :
    MvPolynomial (InterVar m hm ver q omitOpt skipCross) ℚ :=
  match α with
  | (none, k) => (interD m hm ver q omitOpt skipCross MvPolynomial.X).coeff k.1
  | (some u, k) =>
    if hu : u.1 = witnessU m q then
      (interNU m hm ver q omitOpt skipCross MvPolynomial.X).coeff k.1
    else
      (interNW m hm ver q omitOpt skipCross MvPolynomial.X
        (inputBranchIdx m hm ver q omitOpt skipCross u hu)).coeff k.1

/-- Intermediate slot polynomial restricted to `parentSlots M`. -/
noncomputable def interSlotPoly
    (α : parentSlots (witnessModel m hm ver q omitOpt skipCross)) :
    MvPolynomial (InterVar m hm ver q omitOpt skipCross) ℚ :=
  interSlotPolyRaw m hm ver q omitOpt skipCross α.1

/-- Real-valued intermediate coefficient map of equation `(2)` + `N_U = a Q` on `InterVar → ℝ`. -/
noncomputable def interMapReal
    (x : InterVar m hm ver q omitOpt skipCross → ℝ) :
    parentSlots (witnessModel m hm ver q omitOpt skipCross) → ℝ :=
  polyMap (interSlotPoly m hm ver q omitOpt skipCross) x

theorem eval₂Hom_interSlotPolyRaw {R : Type*} [CommRing R] (φ : ℚ →+* R)
    (x : InterVar m hm ver q omitOpt skipCross → R)
    (α : Option (witnessModel m hm ver q omitOpt skipCross).inputs × Fin (2 * m + 2 + q)) :
    MvPolynomial.eval₂Hom φ x (interSlotPolyRaw m hm ver q omitOpt skipCross α) =
      match α with
      | (none, k) => (interD m hm ver q omitOpt skipCross x).coeff k.1
      | (some u, k) =>
        if hu : u.1 = witnessU m q then
          (interNU m hm ver q omitOpt skipCross x).coeff k.1
        else
          (interNW m hm ver q omitOpt skipCross x
            (inputBranchIdx m hm ver q omitOpt skipCross u hu)).coeff k.1 := by
  let ψ := MvPolynomial.eval₂Hom φ x
  have hcomp : (ψ ∘ (MvPolynomial.X : InterVar m hm ver q omitOpt skipCross → _)) = x := by
    funext v; simp [ψ]
  rcases α with ⟨o, k⟩
  cases o with
  | none =>
    change ψ ((interD m hm ver q omitOpt skipCross MvPolynomial.X).coeff k.1) = _
    rw [← Polynomial.coeff_map, interD_map, hcomp]
  | some u =>
    dsimp only [interSlotPolyRaw]
    split_ifs with hu
    · change ψ ((interNU m hm ver q omitOpt skipCross MvPolynomial.X).coeff k.1) = _
      rw [← Polynomial.coeff_map, interNU_map, hcomp]
    · change ψ ((interNW m hm ver q omitOpt skipCross MvPolynomial.X _).coeff k.1) = _
      rw [← Polynomial.coeff_map, interNW_map, hcomp]

/-! ### 4. Coordinate map `coordMap` and exact equation `(2)` identity over any `CommRing` -/

/-- Coordinate map from original rates `r : Option M.edges → R` (using an explicit inverse
`aInv` of `rateOf M r U O`) to `InterVar → R`. -/
noncomputable def coordMapWithInv {R : Type*} [CommRing R]
    (r : Option (witnessModel m hm ver q omitOpt skipCross).edges → R) (aInv : R) :
    InterVar m hm ver q omitOpt skipCross → R
  | .a => rateOf (witnessModel m hm ver q omitOpt skipCross) r (witnessU m q) (witnessO m q)
  | .h => r none
  | .g _ => rateOf (witnessModel m hm ver q omitOpt skipCross) r (witnessO m q) (witnessU m q)
  | .rho ℓ => rateOf (witnessModel m hm ver q omitOpt skipCross) r
      (witnessP m q ℓ) (chainNext m hm q ℓ)
  | .f i =>
      if 0 < i.1 then
        rateOf (witnessModel m hm ver q omitOpt skipCross) r (witnessO m q) (witnessW m q i)
      else
        rateOf (witnessModel m hm ver q omitOpt skipCross) r (witnessO m q) (branchStart m hm q)
  | .B i =>
      rateOf (witnessModel m hm ver q omitOpt skipCross) r (witnessW m q i) (witnessU m q) +
      rateOf (witnessModel m hm ver q omitOpt skipCross) r (witnessW m q i) (witnessV m q i)
  | .C i =>
      rateOf (witnessModel m hm ver q omitOpt skipCross) r (witnessV m q i) (witnessU m q) +
      rateOf (witnessModel m hm ver q omitOpt skipCross) r (witnessV m q i) (witnessO m q)
  | .Mv i =>
      rateOf (witnessModel m hm ver q omitOpt skipCross) r (witnessW m q i) (witnessU m q) +
      rateOf (witnessModel m hm ver q omitOpt skipCross) r (witnessW m q i) (witnessV m q i) *
      rateOf (witnessModel m hm ver q omitOpt skipCross) r (witnessV m q i) (witnessO m q) * aInv
  | .Y i =>
      r none * (
        rateOf (witnessModel m hm ver q omitOpt skipCross) r (witnessW m q i.1) (witnessV m q i.1) *
        rateOf (witnessModel m hm ver q omitOpt skipCross) r (witnessV m q i.1) (witnessO m q) *
        aInv)

/-- Coordinate map over a field `K` (`aInv = a⁻¹`). -/
noncomputable def coordMap {K : Type*} [Field K]
    (r : Option (witnessModel m hm ver q omitOpt skipCross).edges → K) :
    InterVar m hm ver q omitOpt skipCross → K :=
  coordMapWithInv m hm ver q omitOpt skipCross r
    (rateOf (witnessModel m hm ver q omitOpt skipCross) r (witnessU m q) (witnessO m q))⁻¹

theorem rateOf_zero_of_isZeroCross {R : Type*} [CommRing R]
    (r : Option (witnessModel m hm ver q omitOpt skipCross).edges → R)
    (hzc : IsZeroCross m hm ver q omitOpt skipCross r)
    {u v : Fin (2 * m + 2 + q)} (hcr : IsWitCrossPair m hm q (u, v)) :
    rateOf (witnessModel m hm ver q omitOpt skipCross) r u v = 0 := by
  unfold rateOf
  split_ifs with hmem
  · exact hzc ⟨⟨(u, v), hmem⟩, hcr⟩
  · rfl

/-- Exact determinant formula `N_U(z) = a Q(z)` over any commutative ring `R` at zero cross rates. -/
theorem numPoly_witnessU_zeroCross {R : Type*} [CommRing R]
    (r : Option (witnessModel m hm ver q omitOpt skipCross).edges → R)
    (hzc : IsZeroCross m hm ver q omitOpt skipCross r) :
    let M := witnessModel m hm ver q omitOpt skipCross
    numPoly M r (witnessU m q) =
      Polynomial.C (rateOf M r (witnessU m q) (witnessO m q)) *
        (∏ ℓ : Fin q,
          (Polynomial.X + Polynomial.C (rateOf M r (witnessP m q ℓ) (chainNext m hm q ℓ)))) *
        (∏ i : Fin m,
          (Polynomial.X + Polynomial.C (
            rateOf M r (witnessW m q i) (witnessU m q) +
            rateOf M r (witnessW m q i) (witnessV m q i)))) *
        (∏ i : Fin m,
          (Polynomial.X + Polynomial.C (
            rateOf M r (witnessV m q i) (witnessU m q) +
            rateOf M r (witnessV m q i) (witnessO m q)))) := by
  intro M
  have hloop := witnessModel_loopless_all m hm ver q omitOpt skipCross
  let A := compMatrix M r
  let B := (Matrix.charmatrix A).updateRow (witnessU m q) (Pi.single (witnessO m q) 1)
  have hNU : numPoly M r (witnessU m q) = B.det := Matrix.adjugate_apply _ _ _
  have hB_diag : ∀ v : Fin (2 * m + 2 + q), v ≠ witnessU m q →
      B v v = Polynomial.X + Polynomial.C (∑ w ∈ Finset.univ.erase v, rateOf M r v w) := by
    intro v hv
    dsimp only [B, A]
    rw [Matrix.updateRow_ne hv, Matrix.charmatrix_apply_eq, compMatrix_apply_diag M r v]
    have hv_leak : v ≠ M.leak := hv
    simp only [hv_leak, ite_false, sub_zero, map_neg]
    ring
  have hB_off : ∀ u v : Fin (2 * m + 2 + q), u ≠ witnessU m q → u ≠ v →
      B u v = -Polynomial.C (rateOf M r v u) := by
    intro u v hu huv
    dsimp only [B, A]
    rw [Matrix.updateRow_ne hu, Matrix.charmatrix_apply_ne _ _ _ huv,
      compMatrix_apply_ne M r huv.symm]
  have hW_sum : ∀ i : Fin m,
      (∑ w ∈ Finset.univ.erase (witnessW m q i), rateOf M r (witnessW m q i) w) =
        rateOf M r (witnessW m q i) (witnessU m q) +
        rateOf M r (witnessW m q i) (witnessV m q i) := by
    intro i
    have hU_mem : witnessU m q ∈ Finset.univ.erase (witnessW m q i) :=
      Finset.mem_erase.2 ⟨witnessU_ne_W m q i, Finset.mem_univ _⟩
    have hV_mem : witnessV m q i ∈ (Finset.univ.erase (witnessW m q i)).erase (witnessU m q) :=
      Finset.mem_erase.2 ⟨(witnessU_ne_V m q i).symm,
        Finset.mem_erase.2 ⟨(witnessW_ne_V m q i i).symm, Finset.mem_univ _⟩⟩
    rw [← Finset.add_sum_erase _ _ hU_mem, ← Finset.add_sum_erase _ _ hV_mem]
    have hrest : ∑ w ∈ ((Finset.univ.erase (witnessW m q i)).erase (witnessU m q)).erase
        (witnessV m q i), rateOf M r (witnessW m q i) w = 0 := by
      refine Finset.sum_eq_zero fun w hw => ?_
      have hneV := Finset.ne_of_mem_erase hw
      have hneU := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw)
      by_cases hmem : (witnessW m q i, w) ∈ M.edges
      · by_cases hi : 0 < i.1
        · rcases (witness_mem_edges_Wi m hm ver q omitOpt skipCross i hi w).1 hmem with
            rfl | rfl | ⟨j, hji, rfl, _⟩ | ⟨j, hji, rfl, _⟩
          · exact absurd rfl hneU
          · exact absurd rfl hneV
          · exact rateOf_zero_of_isZeroCross m hm ver q omitOpt skipCross r hzc
              (Or.inl (mem_witnessCrossEdges_WW m q hi hji))
          · exact rateOf_zero_of_isZeroCross m hm ver q omitOpt skipCross r hzc
              (Or.inl (mem_witnessCrossEdges_WV m q hi hji))
        · have hi0 : i = ⟨0, hm⟩ := Fin.ext (by show i.1 = 0; omega)
          subst hi0
          rcases (witness_mem_edges_W0 m hm ver q omitOpt skipCross w).1 hmem with rfl | ⟨j, rfl⟩
          · exact absurd rfl hneU
          · by_cases hj : 0 < j.1
            · exact rateOf_zero_of_isZeroCross m hm ver q omitOpt skipCross r hzc
                (Or.inr ⟨j, hj, rfl⟩)
            · have hj0 : j = ⟨0, hm⟩ := Fin.ext (by show j.1 = 0; omega)
              subst hj0; exact absurd rfl hneV
      · simp [rateOf, hmem]
    rw [hrest, add_zero]
  have hdet_single : B.det =
      ((Equiv.Perm.sign (Equiv.swap (witnessU m q) (witnessO m q)) : ℤ) •
        ∏ j : Fin (2 * m + 2 + q), B (Equiv.swap (witnessU m q) (witnessO m q) j) j) := by
    rw [Matrix.det_apply]
    refine Finset.sum_eq_single (Equiv.swap (witnessU m q) (witnessO m q)) ?_ (fun h =>
      absurd (Finset.mem_univ _) h)
    intro σ _ hσ
    suffices hprod : ∏ j : Fin (2 * m + 2 + q), B (σ j) j = 0 by
      rw [hprod, smul_zero]
    by_contra hne
    have hfac : ∀ j, B (σ j) j ≠ 0 := fun j h0 =>
      hne (Finset.prod_eq_zero (Finset.mem_univ j) h0)
    have hσU : σ (witnessU m q) = witnessO m q := by
      have h1 := hfac (witnessU m q)
      by_cases hU : σ (witnessU m q) = witnessU m q
      · dsimp only [B] at h1
        rw [hU, Matrix.updateRow_self, Pi.single_eq_of_ne (witnessU_ne_O m q)] at h1
        exact absurd rfl h1
      · rw [hB_off _ _ hU hU] at h1
        by_contra hO
        have hnot : (witnessU m q, σ (witnessU m q)) ∉ M.edges := by
          rw [witness_mem_edges_U]; exact hO
        simp [rateOf, hnot] at h1
    have hσO : σ (witnessO m q) = witnessU m q := by
      have h1 := hfac (σ.symm (witnessU m q))
      dsimp only [B] at h1
      rw [Equiv.apply_symm_apply, Matrix.updateRow_self] at h1
      have h2 : σ.symm (witnessU m q) = witnessO m q := by
        by_contra hne'
        rw [Pi.single_eq_of_ne hne'] at h1
        exact h1 rfl
      rw [← h2, Equiv.apply_symm_apply]
    have hσ_ne_UO : ∀ v, v ≠ witnessU m q → v ≠ witnessO m q →
        σ v ≠ witnessU m q ∧ σ v ≠ witnessO m q := fun v h1 h2 =>
      ⟨fun h => h2 (σ.injective (h.trans hσO.symm)),
       fun h => h1 (σ.injective (h.trans hσU.symm))⟩
    have hσV : ∀ i : Fin m, σ (witnessV m q i) = witnessV m q i := by
      intro i
      by_contra hne'
      have hUO := hσ_ne_UO (witnessV m q i) (witnessU_ne_V m q i).symm (witnessO_ne_V m q i).symm
      have h1 := hfac (witnessV m q i)
      rw [hB_off _ _ hUO.1 hne'] at h1
      have hmem : (witnessV m q i, σ (witnessV m q i)) ∈ M.edges := by
        by_contra hnot; simp [rateOf, hnot] at h1
      rw [witness_mem_edges_V] at hmem
      rcases hmem with hU | ⟨hO, -⟩
      · exact hUO.1 hU
      · exact hUO.2 hO
    have hσW0 : σ (witnessW m q ⟨0, hm⟩) = witnessW m q ⟨0, hm⟩ := by
      by_contra hne'
      have hUO := hσ_ne_UO (witnessW m q ⟨0, hm⟩) (witnessU_ne_W m q _).symm (witnessO_ne_W m q _).symm
      have h1 := hfac (witnessW m q ⟨0, hm⟩)
      rw [hB_off _ _ hUO.1 hne'] at h1
      have hmem : (witnessW m q ⟨0, hm⟩, σ (witnessW m q ⟨0, hm⟩)) ∈ M.edges := by
        by_contra hnot; simp [rateOf, hnot] at h1
      rw [witness_mem_edges_W0] at hmem
      rcases hmem with hU | ⟨j, hj⟩
      · exact hUO.1 hU
      · exact witnessW_ne_V m q ⟨0, hm⟩ j (σ.injective (hj.trans (hσV j).symm))
    have hσP : ∀ (d : ℕ) (ℓ : Fin q), q - 1 - ℓ.1 = d → σ (witnessP m q ℓ) = witnessP m q ℓ := by
      intro d
      induction d with
      | zero =>
        intro ℓ hℓ
        by_contra hne'
        have hUO := hσ_ne_UO (witnessP m q ℓ) (witnessU_ne_P m q ℓ).symm (witnessO_ne_P m q ℓ).symm
        have h1 := hfac (witnessP m q ℓ)
        rw [hB_off _ _ hUO.1 hne'] at h1
        have hmem : (witnessP m q ℓ, σ (witnessP m q ℓ)) ∈ M.edges := by
          by_contra hnot; simp [rateOf, hnot] at h1
        rw [witness_mem_edges_P, chainNext, dite_eq_right (by omega)] at hmem
        exact (witnessW_ne_P m q _ ℓ).symm (σ.injective (hmem.trans hσW0.symm))
      | succ d ih =>
        intro ℓ hℓ
        by_contra hne'
        have hUO := hσ_ne_UO (witnessP m q ℓ) (witnessU_ne_P m q ℓ).symm (witnessO_ne_P m q ℓ).symm
        have h1 := hfac (witnessP m q ℓ)
        rw [hB_off _ _ hUO.1 hne'] at h1
        have hmem : (witnessP m q ℓ, σ (witnessP m q ℓ)) ∈ M.edges := by
          by_contra hnot; simp [rateOf, hnot] at h1
        have hlt : ℓ.1 + 1 < q := by omega
        rw [witness_mem_edges_P, chainNext, dite_eq_left hlt] at hmem
        have hnext := ih ⟨ℓ.1 + 1, hlt⟩ (by dsimp; omega)
        have heq := σ.injective (hmem.trans hnext.symm)
        have := congrArg Fin.val (witnessP_inj m q heq)
        dsimp at this; omega
    have hσWi : ∀ i : Fin m, 0 < i.1 → σ (witnessW m q i) = witnessW m q i := by
      intro i hi
      by_contra hne'
      have hUO := hσ_ne_UO (witnessW m q i) (witnessU_ne_W m q i).symm (witnessO_ne_W m q i).symm
      have h1 := hfac (witnessW m q i)
      rw [hB_off _ _ hUO.1 hne'] at h1
      have hmem : (witnessW m q i, σ (witnessW m q i)) ∈ M.edges := by
        by_contra hnot; simp [rateOf, hnot] at h1
      rw [witness_mem_edges_Wi m hm ver q omitOpt skipCross i hi] at hmem
      rcases hmem with hU | hV | ⟨j, hji, hj, _⟩ | ⟨j, -, hj, -⟩
      · exact hUO.1 hU
      · exact witnessW_ne_V m q i i (σ.injective (hV.trans (hσV i).symm))
      · rw [hj, rateOf_zero_of_isZeroCross m hm ver q omitOpt skipCross r hzc
          (Or.inl (mem_witnessCrossEdges_WW m q hi hji)), map_zero, neg_zero] at h1
        exact h1 rfl
      · exact witnessW_ne_V m q i j (σ.injective (hj.trans (hσV j).symm))
    apply hσ
    refine Equiv.ext fun v => ?_
    rcases witness_vertex_cases m q v with rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨ℓ, rfl⟩
    · simp [hσU]
    · simp [hσO]
    · rw [Equiv.swap_apply_of_ne_of_ne (witnessU_ne_W m q i).symm (witnessO_ne_W m q i).symm]
      by_cases hi : 0 < i.1
      · exact hσWi i hi
      · have hi0 : i = ⟨0, hm⟩ := Fin.ext (by show i.1 = 0; omega)
        rw [hi0]; exact hσW0
    · rw [hσV i, Equiv.swap_apply_of_ne_of_ne (witnessU_ne_V m q i).symm (witnessO_ne_V m q i).symm]
    · rw [hσP (q - 1 - ℓ.1) ℓ rfl,
        Equiv.swap_apply_of_ne_of_ne (witnessU_ne_P m q ℓ).symm (witnessO_ne_P m q ℓ).symm]
  rw [hNU, hdet_single, Equiv.Perm.sign_swap (witnessU_ne_O m q)]
  let sP : Finset (Fin (2 * m + 2 + q)) := Finset.univ.image (witnessP m q)
  let sW : Finset (Fin (2 * m + 2 + q)) := Finset.univ.image (witnessW m q)
  let sV : Finset (Fin (2 * m + 2 + q)) := Finset.univ.image (witnessV m q)
  have huniv : (Finset.univ : Finset (Fin (2 * m + 2 + q))) =
      insert (witnessU m q) (insert (witnessO m q) (sP ∪ sW ∪ sV)) := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      true_and, true_iff, sP, sW, sV]
    rcases witness_vertex_cases m q v with rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨ℓ, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl (Or.inr ⟨i, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr ⟨i, rfl⟩))
    · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨ℓ, rfl⟩)))
  have hnotU : witnessU m q ∉ insert (witnessO m q) (sP ∪ sW ∪ sV) := by
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      sP, sW, sV]
    rintro (h | ((⟨ℓ, h⟩ | ⟨i, h⟩) | ⟨i, h⟩))
    · exact witnessU_ne_O m q h
    · exact witnessU_ne_P m q ℓ h.symm
    · exact witnessU_ne_W m q i h.symm
    · exact witnessU_ne_V m q i h.symm
  have hnotO : witnessO m q ∉ sP ∪ sW ∪ sV := by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, sP, sW, sV]
    rintro ((⟨ℓ, h⟩ | ⟨i, h⟩) | ⟨i, h⟩)
    · exact witnessO_ne_P m q ℓ h.symm
    · exact witnessO_ne_W m q i h.symm
    · exact witnessO_ne_V m q i h.symm
  have hdisjPW : Disjoint sP sW := Finset.disjoint_left.2 fun v h1 h2 => by
    simp only [sP, sW, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
    obtain ⟨ℓ, rfl⟩ := h1; obtain ⟨i, hi⟩ := h2; exact witnessW_ne_P m q i ℓ hi
  have hdisjPWV : Disjoint (sP ∪ sW) sV := Finset.disjoint_left.2 fun v h1 h2 => by
    simp only [sP, sW, sV, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
    obtain ⟨j, rfl⟩ := h2
    rcases h1 with ⟨ℓ, hℓ⟩ | ⟨i, hi⟩
    · exact witnessV_ne_P m q j ℓ hℓ.symm
    · exact witnessW_ne_V m q i j hi
  conv_lhs =>
    rw [huniv, Finset.prod_insert hnotU, Finset.prod_insert hnotO, Finset.prod_union hdisjPWV,
      Finset.prod_union hdisjPW]
  rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
  have hBOU : B (witnessO m q) (witnessU m q) =
      -Polynomial.C (rateOf M r (witnessU m q) (witnessO m q)) :=
    hB_off (witnessO m q) (witnessU m q) (witnessU_ne_O m q).symm (witnessU_ne_O m q).symm
  have hBUO : B (witnessU m q) (witnessO m q) = 1 := by
    simp [B, Matrix.updateRow_self]
  have hprodP : (∏ x ∈ sP, B (Equiv.swap (witnessU m q) (witnessO m q) x) x) =
      ∏ ℓ : Fin q,
        (Polynomial.X + Polynomial.C (rateOf M r (witnessP m q ℓ) (chainNext m hm q ℓ))) := by
    rw [Finset.prod_image (fun a _ b _ h => witnessP_inj m q h)]
    refine Finset.prod_congr rfl fun ℓ _ => ?_
    rw [Equiv.swap_apply_of_ne_of_ne (witnessU_ne_P m q ℓ).symm (witnessO_ne_P m q ℓ).symm,
      hB_diag _ (witnessU_ne_P m q ℓ).symm]
    congr 2
    rw [Finset.sum_eq_single (chainNext m hm q ℓ)]
    · intro w _ hne
      have hnot : (witnessP m q ℓ, w) ∉ M.edges := by rw [witness_mem_edges_P]; exact hne
      simp [rateOf, hnot]
    · intro hnot
      exfalso; apply hnot
      refine Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩
      intro heq
      have hmem : (witnessP m q ℓ, chainNext m hm q ℓ) ∈ M.edges :=
        (witness_mem_edges_P m hm ver q omitOpt skipCross ℓ _).2 rfl
      exact hloop _ hmem heq.symm
  have hprodW : (∏ x ∈ sW, B (Equiv.swap (witnessU m q) (witnessO m q) x) x) =
      ∏ i : Fin m, (Polynomial.X + Polynomial.C (
        rateOf M r (witnessW m q i) (witnessU m q) +
        rateOf M r (witnessW m q i) (witnessV m q i))) := by
    rw [Finset.prod_image (fun a _ b _ h => witnessW_inj m q h)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Equiv.swap_apply_of_ne_of_ne (witnessU_ne_W m q i).symm (witnessO_ne_W m q i).symm,
      hB_diag _ (witnessU_ne_W m q i).symm, hW_sum i]
  have hprodV : (∏ x ∈ sV, B (Equiv.swap (witnessU m q) (witnessO m q) x) x) =
      ∏ i : Fin m, (Polynomial.X + Polynomial.C (
        rateOf M r (witnessV m q i) (witnessU m q) +
        rateOf M r (witnessV m q i) (witnessO m q))) := by
    rw [Finset.prod_image (fun a _ b _ h => witnessV_inj m q h)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Equiv.swap_apply_of_ne_of_ne (witnessU_ne_V m q i).symm (witnessO_ne_V m q i).symm,
      hB_diag _ (witnessU_ne_V m q i).symm]
    congr 2
    have hU_mem : witnessU m q ∈ Finset.univ.erase (witnessV m q i) :=
      Finset.mem_erase.2 ⟨witnessU_ne_V m q i, Finset.mem_univ _⟩
    have hO_mem : witnessO m q ∈ (Finset.univ.erase (witnessV m q i)).erase (witnessU m q) :=
      Finset.mem_erase.2 ⟨(witnessU_ne_O m q).symm,
        Finset.mem_erase.2 ⟨witnessO_ne_V m q i, Finset.mem_univ _⟩⟩
    rw [← Finset.add_sum_erase _ _ hU_mem, ← Finset.add_sum_erase _ _ hO_mem]
    have hrest : ∑ w ∈ ((Finset.univ.erase (witnessV m q i)).erase (witnessU m q)).erase
        (witnessO m q), rateOf M r (witnessV m q i) w = 0 := by
      refine Finset.sum_eq_zero fun w hw => ?_
      have h1 := Finset.ne_of_mem_erase hw
      have h2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw)
      have hnot : (witnessV m q i, w) ∉ M.edges := by
        rw [witness_mem_edges_V]; rintro (rfl | ⟨rfl, -⟩)
        · exact h2 rfl
        · exact h1 rfl
      simp [rateOf, hnot]
    rw [hrest, add_zero]
  rw [hBOU, hBUO, hprodP, hprodW, hprodV, Units.val_neg, Units.val_one, neg_one_zsmul]
  ring

/-- **Equation `(2)` identity over any commutative ring `R`:** at zero cross rates with
`a * aInv = 1`, the intermediate polynomials `interNU`, `interNW`, and `interD` evaluated at
`coordMapWithInv r aInv` coincide identically with `numPoly M r U`, `numPoly M r (W_i)`, and
`denomPoly M r`. -/
theorem inter_eq_parent_of_zeroCross_ring {R : Type*} [CommRing R]
    (r : Option (witnessModel m hm ver q omitOpt skipCross).edges → R) (aInv : R)
    (hzc : IsZeroCross m hm ver q omitOpt skipCross r)
    (ha : rateOf (witnessModel m hm ver q omitOpt skipCross) r
      (witnessU m q) (witnessO m q) * aInv = 1) :
    let M := witnessModel m hm ver q omitOpt skipCross
    let x := coordMapWithInv m hm ver q omitOpt skipCross r aInv
    interNU m hm ver q omitOpt skipCross x = numPoly M r (witnessU m q) ∧
    (∀ i : Fin m, interNW m hm ver q omitOpt skipCross x i = numPoly M r (witnessW m q i)) ∧
    interD m hm ver q omitOpt skipCross x = denomPoly M r := by
  intro M x
  have hloop := witnessModel_loopless_all m hm ver q omitOpt skipCross
  have ha_comm : aInv * rateOf M r (witnessU m q) (witnessO m q) = 1 := by
    rw [mul_comm]; exact ha
  have hQ_eq : interQ m hm ver q omitOpt skipCross x =
      (∏ ℓ : Fin q,
        (Polynomial.X + Polynomial.C (rateOf M r (witnessP m q ℓ) (chainNext m hm q ℓ)))) *
      (∏ i : Fin m,
        (Polynomial.X + Polynomial.C (
          rateOf M r (witnessW m q i) (witnessU m q) +
          rateOf M r (witnessW m q i) (witnessV m q i)))) *
      (∏ i : Fin m,
        (Polynomial.X + Polynomial.C (
          rateOf M r (witnessV m q i) (witnessU m q) +
          rateOf M r (witnessV m q i) (witnessO m q)))) := by
    unfold interQ interP interQi x coordMapWithInv
    rw [Finset.prod_mul_distrib, mul_assoc]
  -- 1. `N_U = a Q`
  have hNU : interNU m hm ver q omitOpt skipCross x = numPoly M r (witnessU m q) := by
    rw [numPoly_witnessU_zeroCross m hm ver q omitOpt skipCross r hzc]
    unfold interNU; rw [hQ_eq]; dsimp only [x, coordMapWithInv]; ring
  -- 2. `N_O = (z + a + h) Q`
  have hNO : numPoly M r (witnessO m q) =
      (Polynomial.X + Polynomial.C (x .a + x .h)) * interQ m hm ver q omitOpt skipCross x := by
    have hcol := col_eq_adjugate M hloop r (witnessU m q)
    rw [show M.output = witnessO m q from rfl, ite_eq_right (witnessU_ne_O m q),
      show M.leak = witnessU m q from rfl, ite_eq_left rfl] at hcol
    have hsum1 : ∑ w ∈ Finset.univ.erase (witnessU m q), rateOf M r (witnessU m q) w = x .a := by
      rw [Finset.sum_eq_single (witnessO m q)]
      · rfl
      · intro w _ hne
        have hnot : (witnessU m q, w) ∉ M.edges := by rw [witness_mem_edges_U]; exact hne
        simp [rateOf, hnot]
      · intro hnot; exact absurd (Finset.mem_erase.2 ⟨(witnessU_ne_O m q).symm, Finset.mem_univ _⟩) hnot
    have hsum2 : ∑ w ∈ Finset.univ.erase (witnessU m q),
        Polynomial.C (rateOf M r (witnessU m q) w) * numPoly M r w =
        Polynomial.C (x .a) * numPoly M r (witnessO m q) := by
      rw [Finset.sum_eq_single (witnessO m q)]
      · rfl
      · intro w _ hne
        have hnot : (witnessU m q, w) ∉ M.edges := by rw [witness_mem_edges_U]; exact hne
        simp [rateOf, hnot]
      · intro hnot; exact absurd (Finset.mem_erase.2 ⟨(witnessU_ne_O m q).symm, Finset.mem_univ _⟩) hnot
    rw [hsum1, hsum2, sub_eq_zero, ← hNU, interNU] at hcol
    have hmul := congrArg (fun p : Polynomial R => Polynomial.C aInv * p) hcol.symm
    rw [← mul_assoc, ← map_mul, show aInv * x .a = 1 from ha_comm, map_one, one_mul] at hmul
    rw [hmul]
    calc Polynomial.C aInv * ((Polynomial.X + Polynomial.C (x .a + r none)) *
            (Polynomial.C (x .a) * interQ m hm ver q omitOpt skipCross x))
        = (Polynomial.C (aInv * x .a)) * (Polynomial.X + Polynomial.C (x .a + x .h)) *
            interQ m hm ver q omitOpt skipCross x := by
          rw [map_mul, show x .h = r none from rfl]; ring
      _ = _ := by rw [show aInv * x .a = 1 from ha_comm, map_one, one_mul]
  -- 3. `N_{V_i}`
  have hNV : ∀ i : Fin m, numPoly M r (witnessV m q i) =
      (Polynomial.C (x .a * x (.C i)) +
        Polynomial.C (rateOf M r (witnessV m q i) (witnessO m q)) *
          (Polynomial.X + Polynomial.C (x .h))) *
      (interP m hm ver q omitOpt skipCross x *
        (Polynomial.X + Polynomial.C (x (.B i))) *
        ∏ j ∈ Finset.univ.erase i, interQi m hm ver q omitOpt skipCross x j) := by
    intro i
    have hcol := col_eq_adjugate M hloop r (witnessV m q i)
    rw [show M.output = witnessO m q from rfl, ite_eq_right (witnessO_ne_V m q i).symm,
      show M.leak = witnessU m q from rfl, ite_eq_right (witnessU_ne_V m q i).symm, add_zero] at hcol
    have hU_mem : witnessU m q ∈ Finset.univ.erase (witnessV m q i) :=
      Finset.mem_erase.2 ⟨witnessU_ne_V m q i, Finset.mem_univ _⟩
    have hO_mem : witnessO m q ∈ (Finset.univ.erase (witnessV m q i)).erase (witnessU m q) :=
      Finset.mem_erase.2 ⟨(witnessU_ne_O m q).symm,
        Finset.mem_erase.2 ⟨witnessO_ne_V m q i, Finset.mem_univ _⟩⟩
    have hV_rest : ∀ (f : Fin (2 * m + 2 + q) → Polynomial R),
        (∀ w, rateOf M r (witnessV m q i) w = 0 → f w = 0) →
        ∑ w ∈ Finset.univ.erase (witnessV m q i), f w = f (witnessU m q) + f (witnessO m q) := by
      intro f hf
      rw [← Finset.add_sum_erase _ _ hU_mem, ← Finset.add_sum_erase _ _ hO_mem]
      have h0 : ∑ w ∈ ((Finset.univ.erase (witnessV m q i)).erase (witnessU m q)).erase
          (witnessO m q), f w = 0 := Finset.sum_eq_zero fun w hw => by
        apply hf
        have h1 := Finset.ne_of_mem_erase hw
        have h2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw)
        have hnot : (witnessV m q i, w) ∉ M.edges := by
          rw [witness_mem_edges_V]; rintro (rfl | ⟨rfl, -⟩)
          · exact h2 rfl
          · exact h1 rfl
        simp [rateOf, hnot]
      rw [h0, add_zero]
    have hsum1 : ∑ w ∈ Finset.univ.erase (witnessV m q i), rateOf M r (witnessV m q i) w = x (.C i) := by
      have := hV_rest (fun w => Polynomial.C (rateOf M r (witnessV m q i) w)) (fun w hw => by simp [hw])
      have h0 := congrArg (fun p : Polynomial R => p.coeff 0) this
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_add, Polynomial.coeff_C_zero] at h0
      exact h0
    have hsum2 : ∑ w ∈ Finset.univ.erase (witnessV m q i),
        Polynomial.C (rateOf M r (witnessV m q i) w) * numPoly M r w =
        Polynomial.C (rateOf M r (witnessV m q i) (witnessU m q)) * numPoly M r (witnessU m q) +
        Polynomial.C (rateOf M r (witnessV m q i) (witnessO m q)) * numPoly M r (witnessO m q) :=
      hV_rest _ (fun w hw => by simp [hw])
    rw [hsum1, hsum2, sub_eq_zero, ← hNU, interNU, hNO] at hcol
    have hQ_fac : interQ m hm ver q omitOpt skipCross x =
        (Polynomial.X + Polynomial.C (x (.C i))) *
        (interP m hm ver q omitOpt skipCross x * (Polynomial.X + Polynomial.C (x (.B i))) *
          ∏ j ∈ Finset.univ.erase i, interQi m hm ver q omitOpt skipCross x j) := by
      unfold interQ
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), interQi]
      ring
    apply (Polynomial.monic_X_add_C (x (.C i))).isRegular.left
    dsimp only
    rw [hcol, hQ_fac]
    have hCdef : x (.C i) = rateOf M r (witnessV m q i) (witnessU m q) +
        rateOf M r (witnessV m q i) (witnessO m q) := rfl
    rw [hCdef]
    simp only [map_add, map_mul]
    ring
  -- 4. `N_{W_i} = interNW x i`
  have hNW : ∀ i : Fin m, interNW m hm ver q omitOpt skipCross x i = numPoly M r (witnessW m q i) := by
    intro i
    have hcol := col_eq_adjugate M hloop r (witnessW m q i)
    rw [show M.output = witnessO m q from rfl, ite_eq_right (witnessO_ne_W m q i).symm,
      show M.leak = witnessU m q from rfl, ite_eq_right (witnessU_ne_W m q i).symm, add_zero] at hcol
    have hU_mem : witnessU m q ∈ Finset.univ.erase (witnessW m q i) :=
      Finset.mem_erase.2 ⟨witnessU_ne_W m q i, Finset.mem_univ _⟩
    have hV_mem : witnessV m q i ∈ (Finset.univ.erase (witnessW m q i)).erase (witnessU m q) :=
      Finset.mem_erase.2 ⟨(witnessU_ne_V m q i).symm,
        Finset.mem_erase.2 ⟨(witnessW_ne_V m q i i).symm, Finset.mem_univ _⟩⟩
    have hW_zero : ∀ w ∈ ((Finset.univ.erase (witnessW m q i)).erase (witnessU m q)).erase
        (witnessV m q i), rateOf M r (witnessW m q i) w = 0 := by
      intro w hw
      have hneV := Finset.ne_of_mem_erase hw
      have hneU := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw)
      by_cases hmem : (witnessW m q i, w) ∈ M.edges
      · by_cases hi : 0 < i.1
        · rcases (witness_mem_edges_Wi m hm ver q omitOpt skipCross i hi w).1 hmem with
            rfl | rfl | ⟨j, hji, rfl, _⟩ | ⟨j, hji, rfl, _⟩
          · exact absurd rfl hneU
          · exact absurd rfl hneV
          · exact rateOf_zero_of_isZeroCross m hm ver q omitOpt skipCross r hzc
              (Or.inl (mem_witnessCrossEdges_WW m q hi hji))
          · exact rateOf_zero_of_isZeroCross m hm ver q omitOpt skipCross r hzc
              (Or.inl (mem_witnessCrossEdges_WV m q hi hji))
        · have hi0 : i = ⟨0, hm⟩ := Fin.ext (by show i.1 = 0; omega)
          subst hi0
          rcases (witness_mem_edges_W0 m hm ver q omitOpt skipCross w).1 hmem with rfl | ⟨j, rfl⟩
          · exact absurd rfl hneU
          · by_cases hj : 0 < j.1
            · exact rateOf_zero_of_isZeroCross m hm ver q omitOpt skipCross r hzc
                (Or.inr ⟨j, hj, rfl⟩)
            · have hj0 : j = ⟨0, hm⟩ := Fin.ext (by show j.1 = 0; omega)
              subst hj0; exact absurd rfl hneV
      · simp [rateOf, hmem]
    have hsum1 : ∑ w ∈ Finset.univ.erase (witnessW m q i), rateOf M r (witnessW m q i) w = x (.B i) := by
      rw [← Finset.add_sum_erase _ _ hU_mem, ← Finset.add_sum_erase _ _ hV_mem,
        Finset.sum_eq_zero hW_zero, add_zero]; rfl
    have hsum2 : ∑ w ∈ Finset.univ.erase (witnessW m q i),
        Polynomial.C (rateOf M r (witnessW m q i) w) * numPoly M r w =
        Polynomial.C (rateOf M r (witnessW m q i) (witnessU m q)) * numPoly M r (witnessU m q) +
        Polynomial.C (rateOf M r (witnessW m q i) (witnessV m q i)) * numPoly M r (witnessV m q i) := by
      rw [← Finset.add_sum_erase _ _ hU_mem, ← Finset.add_sum_erase _ _ hV_mem,
        Finset.sum_eq_zero fun w hw => by rw [hW_zero w hw, map_zero, zero_mul], add_zero]
    rw [hsum1, hsum2, sub_eq_zero, ← hNU, interNU, hNV i] at hcol
    have hQ_fac : interQ m hm ver q omitOpt skipCross x =
        (Polynomial.X + Polynomial.C (x (.B i))) *
        ((Polynomial.X + Polynomial.C (x (.C i))) *
          (interP m hm ver q omitOpt skipCross x *
            ∏ j ∈ Finset.univ.erase i, interQi m hm ver q omitOpt skipCross x j)) := by
      unfold interQ
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), interQi]
      ring
    have hYi_eq : interY m hm ver q omitOpt skipCross x i =
        x .h * (rateOf M r (witnessW m q i) (witnessV m q i) *
          rateOf M r (witnessV m q i) (witnessO m q) * aInv) := by
      unfold interY
      split_ifs with hi
      · rfl
      · have hnot : (witnessV m q i, witnessO m q) ∉ M.edges := fun hm' =>
          hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, hm'⟩)
        simp [rateOf, hnot]
    have hlin : Polynomial.C (x .a) * interL m hm ver q omitOpt skipCross x i =
        Polynomial.C (rateOf M r (witnessW m q i) (witnessU m q) * x .a) *
          (Polynomial.X + Polynomial.C (x (.C i))) +
        Polynomial.C (rateOf M r (witnessW m q i) (witnessV m q i)) *
          (Polynomial.C (x .a * x (.C i)) +
            Polynomial.C (rateOf M r (witnessV m q i) (witnessO m q)) *
              (Polynomial.X + Polynomial.C (x .h))) := by
      unfold interL
      rw [hYi_eq]
      have hBdef : x (.B i) = rateOf M r (witnessW m q i) (witnessU m q) +
          rateOf M r (witnessW m q i) (witnessV m q i) := rfl
      have hMdef : x (.Mv i) = rateOf M r (witnessW m q i) (witnessU m q) +
          rateOf M r (witnessW m q i) (witnessV m q i) *
          rateOf M r (witnessV m q i) (witnessO m q) * aInv := rfl
      rw [hBdef, hMdef]
      have hcoeffX : x .a * (rateOf M r (witnessW m q i) (witnessU m q) +
          rateOf M r (witnessW m q i) (witnessV m q i) *
          rateOf M r (witnessV m q i) (witnessO m q) * aInv) =
          rateOf M r (witnessW m q i) (witnessU m q) * x .a +
          rateOf M r (witnessW m q i) (witnessV m q i) *
          rateOf M r (witnessV m q i) (witnessO m q) := by
        calc _ = rateOf M r (witnessW m q i) (witnessU m q) * x .a +
              rateOf M r (witnessW m q i) (witnessV m q i) *
              rateOf M r (witnessV m q i) (witnessO m q) * (x .a * aInv) := by ring
          _ = _ := by rw [show x .a * aInv = 1 from ha, mul_one]
      have hcoeff0 : x .a * ((rateOf M r (witnessW m q i) (witnessU m q) +
          rateOf M r (witnessW m q i) (witnessV m q i)) * x (.C i) +
          x .h * (rateOf M r (witnessW m q i) (witnessV m q i) *
            rateOf M r (witnessV m q i) (witnessO m q) * aInv)) =
          rateOf M r (witnessW m q i) (witnessU m q) * x .a * x (.C i) +
          rateOf M r (witnessW m q i) (witnessV m q i) * (x .a * x (.C i)) +
          rateOf M r (witnessW m q i) (witnessV m q i) *
          rateOf M r (witnessV m q i) (witnessO m q) * x .h := by
        calc _ = rateOf M r (witnessW m q i) (witnessU m q) * x .a * x (.C i) +
              rateOf M r (witnessW m q i) (witnessV m q i) * (x .a * x (.C i)) +
              rateOf M r (witnessW m q i) (witnessV m q i) *
              rateOf M r (witnessV m q i) (witnessO m q) * x .h * (x .a * aInv) := by ring
          _ = _ := by rw [show x .a * aInv = 1 from ha, mul_one]
      calc Polynomial.C (x .a) * (Polynomial.C (rateOf M r (witnessW m q i) (witnessU m q) +
              rateOf M r (witnessW m q i) (witnessV m q i) *
              rateOf M r (witnessV m q i) (witnessO m q) * aInv) * Polynomial.X +
            Polynomial.C ((rateOf M r (witnessW m q i) (witnessU m q) +
              rateOf M r (witnessW m q i) (witnessV m q i)) * x (.C i) +
              x .h * (rateOf M r (witnessW m q i) (witnessV m q i) *
                rateOf M r (witnessV m q i) (witnessO m q) * aInv)))
          = Polynomial.C (x .a * (rateOf M r (witnessW m q i) (witnessU m q) +
              rateOf M r (witnessW m q i) (witnessV m q i) *
              rateOf M r (witnessV m q i) (witnessO m q) * aInv)) * Polynomial.X +
            Polynomial.C (x .a * ((rateOf M r (witnessW m q i) (witnessU m q) +
              rateOf M r (witnessW m q i) (witnessV m q i)) * x (.C i) +
              x .h * (rateOf M r (witnessW m q i) (witnessV m q i) *
                rateOf M r (witnessV m q i) (witnessO m q) * aInv))) := by
              simp only [mul_add, ← mul_assoc, ← map_mul]
        _ = _ := by rw [hcoeffX, hcoeff0]; simp only [map_add, map_mul]; ring
    apply (Polynomial.monic_X_add_C (x (.B i))).isRegular.left
    dsimp only
    rw [hcol, hQ_fac]
    unfold interNW
    rw [hlin]
    simp only [map_mul]
    ring
  -- 5. Chain propagation `numPoly M r (branchStart) = P(0) * a * L_0 * ∏_{j ≠ 0} Q_j`
  have hbr : numPoly M r (branchStart m hm q) =
      Polynomial.C (x .a * (interP m hm ver q omitOpt skipCross x).eval 0) *
        interL m hm ver q omitOpt skipCross x ⟨0, hm⟩ *
        (∏ j ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m), interQi m hm ver q omitOpt skipCross x j) := by
    have hP_eval0 : (interP m hm ver q omitOpt skipCross x).eval 0 = ∏ ℓ : Fin q, x (.rho ℓ) := by
      unfold interP; rw [Polynomial.eval_prod]
      refine Finset.prod_congr rfl fun ℓ _ => by simp
    cases q with
    | zero =>
      dsimp only [branchStart]
      rw [← hNW ⟨0, hm⟩]
      unfold interNW interP
      simp
    | succ q' =>
      have hchain : ∀ (d : ℕ) (ℓ : Fin (q' + 1)), q' - ℓ.1 = d →
          numPoly M r (witnessP m (q' + 1) ℓ) =
            Polynomial.C (x .a * ∏ k ∈ Finset.univ.filter (fun k : Fin (q' + 1) => ℓ.1 ≤ k.1),
              x (.rho k)) *
            interL m hm ver (q' + 1) omitOpt skipCross x ⟨0, hm⟩ *
            ((∏ k ∈ Finset.univ.filter (fun k : Fin (q' + 1) => k.1 < ℓ.1),
              (Polynomial.X + Polynomial.C (x (.rho k)))) *
             ∏ j ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m),
              interQi m hm ver (q' + 1) omitOpt skipCross x j) := by
        intro d
        induction d with
        | zero =>
          intro ℓ hℓ
          have hcol := col_eq_adjugate M hloop r (witnessP m (q' + 1) ℓ)
          rw [show M.output = witnessO m (q' + 1) from rfl,
            ite_eq_right (witnessO_ne_P m (q' + 1) ℓ).symm,
            show M.leak = witnessU m (q' + 1) from rfl,
            ite_eq_right (witnessU_ne_P m (q' + 1) ℓ).symm, add_zero] at hcol
          have hnext_eq : chainNext m hm (q' + 1) ℓ = witnessW m (q' + 1) ⟨0, hm⟩ := by
            unfold chainNext; rw [dite_eq_right (by omega)]
          have hsum1 : ∑ w ∈ Finset.univ.erase (witnessP m (q' + 1) ℓ),
              rateOf M r (witnessP m (q' + 1) ℓ) w = x (.rho ℓ) := by
            rw [Finset.sum_eq_single (chainNext m hm (q' + 1) ℓ)]
            · rfl
            · intro w _ hne
              have hnot : (witnessP m (q' + 1) ℓ, w) ∉ M.edges := by rw [witness_mem_edges_P]; exact hne
              simp [rateOf, hnot]
            · intro hnot; exfalso; apply hnot
              refine Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩
              rw [hnext_eq]; exact witnessW_ne_P m (q' + 1) ⟨0, hm⟩ ℓ
          have hsum2 : ∑ w ∈ Finset.univ.erase (witnessP m (q' + 1) ℓ),
              Polynomial.C (rateOf M r (witnessP m (q' + 1) ℓ) w) * numPoly M r w =
              Polynomial.C (x (.rho ℓ)) * numPoly M r (witnessW m (q' + 1) ⟨0, hm⟩) := by
            rw [Finset.sum_eq_single (chainNext m hm (q' + 1) ℓ)]
            · rw [hnext_eq]; dsimp only [x, coordMapWithInv]; rw [hnext_eq]
            · intro w _ hne
              have hnot : (witnessP m (q' + 1) ℓ, w) ∉ M.edges := by rw [witness_mem_edges_P]; exact hne
              simp [rateOf, hnot]
            · intro hnot; exfalso; apply hnot
              refine Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩
              rw [hnext_eq]; exact witnessW_ne_P m (q' + 1) ⟨0, hm⟩ ℓ
          rw [hsum1, hsum2, sub_eq_zero, ← hNW ⟨0, hm⟩] at hcol
          have hge : Finset.univ.filter (fun k : Fin (q' + 1) => ℓ.1 ≤ k.1) = {ℓ} := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.ext_iff]; omega
          have hlt_eq : Finset.univ.filter (fun k : Fin (q' + 1) => k.1 < ℓ.1) =
              Finset.univ.erase ℓ := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
              and_true, ne_eq, Fin.ext_iff]; omega
          rw [hge, Finset.prod_singleton, hlt_eq]
          apply (Polynomial.monic_X_add_C (x (.rho ℓ))).isRegular.left
          dsimp only
          rw [hcol]
          unfold interNW interP
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ℓ), map_mul]
          ring
        | succ d ih =>
          intro ℓ hℓ
          have hlt : ℓ.1 + 1 < q' + 1 := by omega
          let ℓ' : Fin (q' + 1) := ⟨ℓ.1 + 1, hlt⟩
          have hcol := col_eq_adjugate M hloop r (witnessP m (q' + 1) ℓ)
          rw [show M.output = witnessO m (q' + 1) from rfl,
            ite_eq_right (witnessO_ne_P m (q' + 1) ℓ).symm,
            show M.leak = witnessU m (q' + 1) from rfl,
            ite_eq_right (witnessU_ne_P m (q' + 1) ℓ).symm, add_zero] at hcol
          have hnext_eq : chainNext m hm (q' + 1) ℓ = witnessP m (q' + 1) ℓ' := by
            unfold chainNext; rw [dite_eq_left hlt]
          have hne_next : witnessP m (q' + 1) ℓ' ≠ witnessP m (q' + 1) ℓ := fun h => by
            have := congrArg Fin.val (witnessP_inj m (q' + 1) h); dsimp [ℓ'] at this; omega
          have hsum1 : ∑ w ∈ Finset.univ.erase (witnessP m (q' + 1) ℓ),
              rateOf M r (witnessP m (q' + 1) ℓ) w = x (.rho ℓ) := by
            rw [Finset.sum_eq_single (chainNext m hm (q' + 1) ℓ)]
            · rfl
            · intro w _ hne
              have hnot : (witnessP m (q' + 1) ℓ, w) ∉ M.edges := by rw [witness_mem_edges_P]; exact hne
              simp [rateOf, hnot]
            · intro hnot; exfalso; apply hnot
              refine Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩
              rw [hnext_eq]; exact hne_next
          have hsum2 : ∑ w ∈ Finset.univ.erase (witnessP m (q' + 1) ℓ),
              Polynomial.C (rateOf M r (witnessP m (q' + 1) ℓ) w) * numPoly M r w =
              Polynomial.C (x (.rho ℓ)) * numPoly M r (witnessP m (q' + 1) ℓ') := by
            rw [Finset.sum_eq_single (chainNext m hm (q' + 1) ℓ)]
            · rw [hnext_eq]; dsimp only [x, coordMapWithInv]; rw [hnext_eq]
            · intro w _ hne
              have hnot : (witnessP m (q' + 1) ℓ, w) ∉ M.edges := by rw [witness_mem_edges_P]; exact hne
              simp [rateOf, hnot]
            · intro hnot; exfalso; apply hnot
              refine Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩
              rw [hnext_eq]; exact hne_next
          rw [hsum1, hsum2, sub_eq_zero, ih ℓ' (by dsimp [ℓ']; omega)] at hcol
          have hge_ins : Finset.univ.filter (fun k : Fin (q' + 1) => ℓ.1 ≤ k.1) =
              insert ℓ (Finset.univ.filter (fun k : Fin (q' + 1) => ℓ'.1 ≤ k.1)) := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, ℓ']; omega
          have hnot_ge : ℓ ∉ Finset.univ.filter (fun k : Fin (q' + 1) => ℓ'.1 ≤ k.1) := by
            simp [ℓ']
          have hlt_ins : Finset.univ.filter (fun k : Fin (q' + 1) => k.1 < ℓ'.1) =
              insert ℓ (Finset.univ.filter (fun k : Fin (q' + 1) => k.1 < ℓ.1)) := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, ℓ']; omega
          have hnot_lt : ℓ ∉ Finset.univ.filter (fun k : Fin (q' + 1) => k.1 < ℓ.1) := by
            simp
          apply (Polynomial.monic_X_add_C (x (.rho ℓ))).isRegular.left
          dsimp only
          rw [hcol, hge_ins, Finset.prod_insert hnot_ge, hlt_ins, Finset.prod_insert hnot_lt]
          simp only [map_mul]
          ring
      have h0 := hchain q' ⟨0, Nat.zero_lt_succ q'⟩ (by simp)
      dsimp only [branchStart]
      rw [h0, hP_eval0]
      have hall : Finset.univ.filter (fun k : Fin (q' + 1) => 0 ≤ k.1) = Finset.univ := by
        ext k; simp
      have hemp : Finset.univ.filter (fun k : Fin (q' + 1) => k.1 < 0) = ∅ := by
        ext k; simp
      rw [hall, hemp, Finset.prod_empty, one_mul]
  -- 6. Column `O` gives `D(z) = interD x`
  have hD : interD m hm ver q omitOpt skipCross x = denomPoly M r := by
    have hcol := col_eq_adjugate M hloop r (witnessO m q)
    rw [show M.output = witnessO m q from rfl, ite_eq_left rfl,
      show M.leak = witnessU m q from rfl, ite_eq_right (witnessU_ne_O m q).symm, add_zero] at hcol
    have hO_sum : ∀ (f : Fin (2 * m + 2 + q) → Polynomial R),
        (∀ w, rateOf M r (witnessO m q) w = 0 → f w = 0) →
        ∑ w ∈ Finset.univ.erase (witnessO m q), f w =
          (match ver with | .A => 0 | .B => f (witnessU m q)) +
          f (branchStart m hm q) +
          ∑ i ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m), f (witnessW m q i) := by
      intro f hf
      let sWpos : Finset (Fin (2 * m + 2 + q)) :=
        (Finset.univ.erase (⟨0, hm⟩ : Fin m)).image (witnessW m q)
      have hnot_br_sW : branchStart m hm q ∉ sWpos := by
        simp only [sWpos, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
        rintro ⟨i, hi, heq⟩
        have hipos : 0 < i.1 := by
          have : i.1 ≠ 0 := fun h0 => hi (Fin.ext h0); omega
        exact branchStart_ne_W_pos m hm q i hipos heq.symm
      have hnot_U_ins : witnessU m q ∉ insert (branchStart m hm q) sWpos := by
        simp only [sWpos, Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ,
          and_true]
        rintro (h | ⟨i, -, heq⟩)
        · exact branchStart_ne_U m hm q h.symm
        · exact witnessU_ne_W m q i heq.symm
      have hsub : insert (witnessU m q) (insert (branchStart m hm q) sWpos) ⊆
          Finset.univ.erase (witnessO m q) := by
        intro w hw
        refine Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩
        simp only [sWpos, Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ,
          and_true] at hw
        rcases hw with rfl | rfl | ⟨i, -, rfl⟩
        · exact witnessU_ne_O m q
        · cases q with
          | zero => exact (witnessO_ne_W m 0 ⟨0, hm⟩).symm
          | succ q' => exact (witnessO_ne_P m (q' + 1) ⟨0, Nat.zero_lt_succ q'⟩).symm
        · exact (witnessO_ne_W m q i).symm
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_insert hnot_U_ins, Finset.sum_insert hnot_br_sW,
          Finset.sum_image (fun a _ b _ h => witnessW_inj m q h)]
        cases ver with
        | A =>
          have hnot : (witnessO m q, witnessU m q) ∉ M.edges := by
            rw [witness_mem_edges_O]
            rintro (hbr | ⟨hA, _⟩ | ⟨i, -, hW⟩)
            · exact branchStart_ne_U m hm q hbr.symm
            · simp at hA
            · exact witnessU_ne_W m q i hW
          rw [hf (witnessU m q) (by simp [rateOf, hnot]), zero_add, zero_add]
        | B => rw [add_assoc]
      · intro w _ hnot
        apply hf
        have hnot_e : (witnessO m q, w) ∉ M.edges := by
          rw [witness_mem_edges_O]
          rintro (rfl | ⟨_, rfl⟩ | ⟨i, hi, rfl⟩)
          · exact hnot (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          · exact hnot (Finset.mem_insert_self _ _)
          · exact hnot (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_image.2 ⟨i, Finset.mem_erase.2 ⟨fun h0 => by
                have := congrArg Fin.val h0; dsimp at this; omega, Finset.mem_univ _⟩, rfl⟩)))
        simp [rateOf, hnot_e]
    have hsum1 : ∑ w ∈ Finset.univ.erase (witnessO m q), rateOf M r (witnessO m q) w =
        interR m hm ver q omitOpt skipCross x := by
      have := hO_sum (fun w => Polynomial.C (rateOf M r (witnessO m q) w)) (fun w hw => by simp [hw])
      have h0 := congrArg (fun p : Polynomial R => p.coeff 0) this
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_add, Polynomial.coeff_C_zero] at h0
      rw [h0]
      unfold interR interG
      rw [← Finset.add_sum_erase Finset.univ (fun i => x (.f i)) (Finset.mem_univ (⟨0, hm⟩ : Fin m))]
      have hf0 : x (.f ⟨0, hm⟩) = rateOf M r (witnessO m q) (branchStart m hm q) := by
        simp [x, coordMapWithInv, M]
      have hfi : ∑ i ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m), x (.f i) =
          ∑ i ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m), rateOf M r (witnessO m q) (witnessW m q i) :=
        Finset.sum_congr rfl fun i hi => by
          have hipos : 0 < i.1 := by
            have : i.1 ≠ 0 := fun h0 => (Finset.mem_erase.1 hi).1 (Fin.ext h0); omega
          simp [x, coordMapWithInv, hipos, M]
      rw [hf0, hfi]
      cases ver with
      | A => simp
      | B => dsimp only [x, coordMapWithInv, M]; simp [add_assoc]
    have hsum2 : ∑ w ∈ Finset.univ.erase (witnessO m q),
        Polynomial.C (rateOf M r (witnessO m q) w) * numPoly M r w =
        Polynomial.C (interG m hm ver q omitOpt skipCross x) * numPoly M r (witnessU m q) +
        Polynomial.C (x (.f ⟨0, hm⟩)) * numPoly M r (branchStart m hm q) +
        ∑ i ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m),
          Polynomial.C (x (.f i)) * numPoly M r (witnessW m q i) := by
      rw [hO_sum _ (fun w hw => by simp [hw])]
      have hf0 : x (.f ⟨0, hm⟩) = rateOf M r (witnessO m q) (branchStart m hm q) := by
        simp [x, coordMapWithInv, M]
      have hfi : ∑ i ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m),
            Polynomial.C (rateOf M r (witnessO m q) (witnessW m q i)) * numPoly M r (witnessW m q i) =
          ∑ i ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m),
            Polynomial.C (x (.f i)) * numPoly M r (witnessW m q i) :=
        Finset.sum_congr rfl fun i hi => by
          have hipos : 0 < i.1 := by
            have : i.1 ≠ 0 := fun h0 => (Finset.mem_erase.1 hi).1 (Fin.ext h0); omega
          simp [x, coordMapWithInv, hipos, M]
      rw [hf0, hfi]
      cases ver with
      | A => simp [interG]
      | B => dsimp only [interG, x, coordMapWithInv, M]
    rw [← hcol, hsum1, hsum2, hNO, ← hNU, interNU, hbr]
    unfold interD
    have hsumW : ∑ i ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m),
          Polynomial.C (x (.f i)) * numPoly M r (witnessW m q i) =
        ∑ i ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m),
          Polynomial.C (x .a * x (.f i)) * interL m hm ver q omitOpt skipCross x i *
            (interP m hm ver q omitOpt skipCross x *
              ∏ j ∈ Finset.univ.erase i, interQi m hm ver q omitOpt skipCross x j) :=
      Finset.sum_congr rfl fun i _ => by
        rw [← hNW i]; unfold interNW; rw [map_mul]; ring
    rw [hsumW]
    simp only [map_mul]
    ring
  exact ⟨hNU, hNW, hD⟩

/-- Field specialization of equation `(2)`: at any zero-cross rate vector `r : Option M.edges → K`
with `rateOf M r U O ≠ 0`, `interNU`, `interNW`, and `interD` at `coordMap r` equal `numPoly` and
`denomPoly`. -/
theorem inter_eq_parent_of_zeroCross {K : Type*} [Field K]
    (r : Option (witnessModel m hm ver q omitOpt skipCross).edges → K)
    (hzc : IsZeroCross m hm ver q omitOpt skipCross r)
    (ha : rateOf (witnessModel m hm ver q omitOpt skipCross) r (witnessU m q) (witnessO m q) ≠ 0) :
    let M := witnessModel m hm ver q omitOpt skipCross
    let x := coordMap m hm ver q omitOpt skipCross r
    interNU m hm ver q omitOpt skipCross x = numPoly M r (witnessU m q) ∧
    (∀ i : Fin m, interNW m hm ver q omitOpt skipCross x i = numPoly M r (witnessW m q i)) ∧
    interD m hm ver q omitOpt skipCross x = denomPoly M r :=
  inter_eq_parent_of_zeroCross_ring m hm ver q omitOpt skipCross r _ hzc (mul_inv_cancel₀ ha)

/-- Real specialization: `interMapReal (coordMap r) = parentMapReal M r` at every zero-cross real
rate vector `r` with `rateOf M r U O ≠ 0`. -/
theorem interMapReal_comp_coordMap
    (r : Option (witnessModel m hm ver q omitOpt skipCross).edges → ℝ)
    (hzc : IsZeroCross m hm ver q omitOpt skipCross r)
    (ha : rateOf (witnessModel m hm ver q omitOpt skipCross) r (witnessU m q) (witnessO m q) ≠ 0) :
    interMapReal m hm ver q omitOpt skipCross (coordMap m hm ver q omitOpt skipCross r) =
      parentMapReal (witnessModel m hm ver q omitOpt skipCross) r := by
  obtain ⟨hNU, hNW, hD⟩ := inter_eq_parent_of_zeroCross m hm ver q omitOpt skipCross r hzc ha
  funext ⟨α, hα⟩
  change MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) (coordMap m hm ver q omitOpt skipCross r)
      (interSlotPolyRaw m hm ver q omitOpt skipCross α) =
    MvPolynomial.aeval r (slotPoly (witnessModel m hm ver q omitOpt skipCross) α)
  rw [eval₂Hom_interSlotPolyRaw]
  rcases α with ⟨o, k⟩
  cases o with
  | none =>
    dsimp only
    rw [hD, slotPoly, ← AlgHom.coe_toRingHom, ← Polynomial.coeff_map, denomPoly_map]
    exact congrArg (fun f => (denomPoly (witnessModel m hm ver q omitOpt skipCross) f).coeff k.1)
      (funext fun v => by simp)
  | some u =>
    dsimp only
    rw [slotPoly, ← AlgHom.coe_toRingHom, ← Polynomial.coeff_map, numPoly_map]
    split_ifs with hu
    · rw [hNU, hu]
      exact congrArg (fun f => (numPoly (witnessModel m hm ver q omitOpt skipCross) f (witnessU m q)).coeff k.1)
        (funext fun v => by simp)
    · rw [hNW, (inputBranchIdx_spec m hm ver q omitOpt skipCross u hu).2]
      exact congrArg (fun f => (numPoly (witnessModel m hm ver q omitOpt skipCross) f u.1).coeff k.1)
        (funext fun v => by simp)

/-! ### 5. Exact Jacobian of `coordMap`, block-diagonal factorization, and determinant `h^k ∏ (r_i / a)` -/

section CoordJac

variable {K : Type*} [Field K]

/-- Explicit Jacobian matrix `coordJac r : Matrix InterVar InterVar K` of `coordMap` with respect
to the non-cross original parameters indexed by `nonCrossParam`. -/
noncomputable def coordJac
    (r : Option (witnessModel m hm ver q omitOpt skipCross).edges → K) :
    Matrix (InterVar m hm ver q omitOpt skipCross)
      (InterVar m hm ver q omitOpt skipCross) K :=
  let M := witnessModel m hm ver q omitOpt skipCross
  let a := rateOf M r (witnessU m q) (witnessO m q)
  let h := r none
  fun u v =>
    match u, v with
    | .a, .a => 1
    | .h, .h => 1
    | .g i, .g j => if i = j then 1 else 0
    | .rho ℓ, .rho ℓ' => if ℓ = ℓ' then 1 else 0
    | .f i, .f j => if i = j then 1 else 0
    | .B i, .B j => if i = j then 1 else 0
    | .B i, .Mv j => if i = j then 1 else 0
    | .C i, .C j => if i = j then 1 else 0
    | .C i, .Y j => if i = j.1 then 1 else 0
    | .Mv i, .B j => if i = j then 1 else 0
    | .Mv i, .Mv j => if i = j then rateOf M r (witnessV m q i) (witnessO m q) / a else 0
    | .Mv i, .Y j => if i = j.1 then rateOf M r (witnessW m q i) (witnessV m q i) / a else 0
    | .Mv i, .a => -(rateOf M r (witnessW m q i) (witnessV m q i) *
        rateOf M r (witnessV m q i) (witnessO m q) / (a * a))
    | .Y i, .h => rateOf M r (witnessW m q i.1) (witnessV m q i.1) *
        rateOf M r (witnessV m q i.1) (witnessO m q) / a
    | .Y i, .Mv j => if i.1 = j then h * rateOf M r (witnessV m q i.1) (witnessO m q) / a else 0
    | .Y i, .Y j => if i = j then h * rateOf M r (witnessW m q i.1) (witnessV m q i.1) / a else 0
    | .Y i, .a => -(h * rateOf M r (witnessW m q i.1) (witnessV m q i.1) *
        rateOf M r (witnessV m q i.1) (witnessO m q) / (a * a))
    | _, _ => 0

/-- Header (non-branch) variables of `InterVar`: `a, h, g?, rho, f`. -/
inductive HeaderVar where
  | a
  | h
  | g (idx : Fin (verGDim ver))
  | rho (ℓ : Fin q)
  | f (i : Fin m)
  deriving DecidableEq

/-- Branch dimension (`4` when `i ∈ witOptSet`, `3` otherwise). -/
noncomputable def branchDim (i : Fin m) : ℕ :=
  if i ∈ witOptSet m hm ver q omitOpt skipCross then 4 else 3

/-- Per-branch variables of `InterVar` on branch `i : Fin m`:
`3` variables `(B, C, Mv)` when `i ∉ witOptSet`, and `4` variables `(B, C, Mv, Y)` when
`i ∈ witOptSet`. -/
abbrev BranchSlot (i : Fin m) : Type :=
  Fin (branchDim m hm ver q omitOpt skipCross i)

noncomputable instance : Fintype (HeaderVar m ver q) :=
  Fintype.ofEquiv ((Unit ⊕ Unit) ⊕ (Fin (verGDim ver) ⊕ Fin q) ⊕ Fin m)
    { toFun := fun
        | Sum.inl (Sum.inl ()) => .a
        | Sum.inl (Sum.inr ()) => .h
        | Sum.inr (Sum.inl (Sum.inl idx)) => .g idx
        | Sum.inr (Sum.inl (Sum.inr ℓ)) => .rho ℓ
        | Sum.inr (Sum.inr i) => .f i
      invFun := fun
        | .a => Sum.inl (Sum.inl ())
        | .h => Sum.inl (Sum.inr ())
        | .g idx => Sum.inr (Sum.inl (Sum.inl idx))
        | .rho ℓ => Sum.inr (Sum.inl (Sum.inr ℓ))
        | .f i => Sum.inr (Sum.inr i)
      left_inv := fun v => by rcases v with (⟨⟩ | ⟨⟩) | (idx | ℓ) | i <;> rfl
      right_inv := fun v => by cases v <;> rfl }

/-- Split `InterVar` into `HeaderVar ⊕ (Σ i : Fin m, BranchSlot i)` to expose the exact
block-triangular structure of `coordJac`. -/
noncomputable def interVarBlockEquiv :
    (HeaderVar m ver q ⊕ Σ i : Fin m, BranchSlot m hm ver q omitOpt skipCross i) ≃
      InterVar m hm ver q omitOpt skipCross where
  toFun
    | Sum.inl .a => .a
    | Sum.inl .h => .h
    | Sum.inl (.g idx) => .g idx
    | Sum.inl (.rho ℓ) => .rho ℓ
    | Sum.inl (.f i) => .f i
    | Sum.inr ⟨i, s⟩ =>
        if h0 : s.1 = 0 then .B i
        else if h1 : s.1 = 1 then .C i
        else if h2 : s.1 = 2 then .Mv i
        else
          have hi : i ∈ witOptSet m hm ver q omitOpt skipCross := by
            by_contra hnot
            have hlt : s.1 < branchDim m hm ver q omitOpt skipCross i := s.isLt
            have hdim : branchDim m hm ver q omitOpt skipCross i = 3 := by
              unfold branchDim; exact ite_eq_right hnot
            omega
          .Y ⟨i, hi⟩
  invFun
    | .a => Sum.inl .a
    | .h => Sum.inl .h
    | .g idx => Sum.inl (.g idx)
    | .rho ℓ => Sum.inl (.rho ℓ)
    | .f i => Sum.inl (.f i)
    | .B i => Sum.inr ⟨i, ⟨0, by unfold branchDim; split_ifs <;> omega⟩⟩
    | .C i => Sum.inr ⟨i, ⟨1, by unfold branchDim; split_ifs <;> omega⟩⟩
    | .Mv i => Sum.inr ⟨i, ⟨2, by unfold branchDim; split_ifs <;> omega⟩⟩
    | .Y ⟨i, hi⟩ => Sum.inr ⟨i, ⟨3, by unfold branchDim; rw [ite_eq_left hi]; omega⟩⟩
  left_inv x := by
    rcases x with u | ⟨i, s⟩
    · cases u <;> rfl
    · dsimp only
      split_ifs with h0 h1 h2
      · have hs : (⟨0, by unfold branchDim; split_ifs <;> omega⟩ :
            BranchSlot m hm ver q omitOpt skipCross i) = s := Fin.ext h0.symm
        exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq hs))
      · have hs : (⟨1, by unfold branchDim; split_ifs <;> omega⟩ :
            BranchSlot m hm ver q omitOpt skipCross i) = s := Fin.ext h1.symm
        exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq hs))
      · have hs : (⟨2, by unfold branchDim; split_ifs <;> omega⟩ :
            BranchSlot m hm ver q omitOpt skipCross i) = s := Fin.ext h2.symm
        exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq hs))
      · have hlt : s.1 < branchDim m hm ver q omitOpt skipCross i := s.isLt
        have h3 : s.1 = 3 := by
          have : branchDim m hm ver q omitOpt skipCross i ≤ 4 := by
            unfold branchDim; split_ifs <;> omega
          omega
        have hs : (⟨3, by
            unfold branchDim
            rw [ite_eq_left (by
              by_contra hnot
              have hdim : branchDim m hm ver q omitOpt skipCross i = 3 := by
                unfold branchDim; exact ite_eq_right hnot
              omega)]
            omega⟩ : BranchSlot m hm ver q omitOpt skipCross i) = s := Fin.ext h3.symm
        exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq hs))
  right_inv x := by
    cases x with
    | a | h | g _ | rho _ | f _ => rfl
    | B i | C i | Mv i => dsimp only; simp
    | Y i => rcases i with ⟨i, hi⟩; dsimp only; simp

private theorem det_blockDiagonal'_fin {S : Type*} [CommRing S] :
    ∀ (n : ℕ) (α : Fin n → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
      (M : ∀ i, Matrix (α i) (α i) S),
      (Matrix.blockDiagonal' M).det = ∏ i : Fin n, (M i).det
  | 0, α, _, _, _ => by
      have : IsEmpty (Σ i : Fin 0, α i) := ⟨fun x => Fin.elim0 x.1⟩
      simp [Matrix.det_isEmpty]
  | n + 1, α, _, _, M => by
      let e : (α 0 ⊕ Σ i : Fin n, α i.succ) ≃ Σ i : Fin (n + 1), α i :=
        { toFun := Sum.elim (fun a => ⟨0, a⟩) (fun ⟨i, a⟩ => ⟨i.succ, a⟩)
          invFun := fun ⟨i, a⟩ =>
            Fin.cases (motive := fun k => α k → α 0 ⊕ Σ j : Fin n, α j.succ)
              (fun a => Sum.inl a) (fun j a => Sum.inr ⟨j, a⟩) i a
          left_inv := fun x => by rcases x with a | ⟨i, a⟩ <;> rfl
          right_inv := fun ⟨i, a⟩ =>
            Fin.cases (motive := fun k => ∀ x : α k,
              Sum.elim (fun a => (⟨0, a⟩ : Σ j : Fin (n + 1), α j)) (fun ⟨j, a⟩ => ⟨j.succ, a⟩)
                (Fin.cases (motive := fun k => α k → α 0 ⊕ Σ j : Fin n, α j.succ)
                  (fun a => Sum.inl a) (fun j a => Sum.inr ⟨j, a⟩) k x) = ⟨k, x⟩)
              (fun _ => rfl) (fun _ _ => rfl) i a }
      rw [← Matrix.det_submatrix_equiv_self e]
      have he_inr : ∀ (i : Fin n) (a : α i.succ), e (Sum.inr ⟨i, a⟩) = ⟨i.succ, a⟩ :=
        fun _ _ => rfl
      have hblk : (Matrix.blockDiagonal' M).submatrix e e =
          Matrix.fromBlocks (M 0) 0 0 (Matrix.blockDiagonal' (fun i : Fin n => M i.succ)) := by
        apply Matrix.ext; intro r c
        rcases r with a | ⟨i, a⟩ <;> rcases c with b | ⟨j, b⟩
        · simp [e, Matrix.blockDiagonal'_apply]
        · simp [e, Matrix.blockDiagonal'_apply, (Fin.succ_ne_zero j).symm]
        · simp [e, Matrix.blockDiagonal'_apply, Fin.succ_ne_zero i]
        · simp only [Matrix.submatrix_apply, he_inr, Matrix.fromBlocks_apply₂₂,
            Matrix.blockDiagonal'_apply]
          by_cases hij : i = j
          · subst hij
            split_ifs with h1 h2
            · rfl
            · exact absurd rfl h2
            · exact absurd rfl h1
            · rfl
          · have hne : i.succ ≠ j.succ := fun h => hij (Fin.succ_injective _ h)
            simp [hij, hne]
      rw [hblk, Matrix.det_fromBlocks_zero₁₂, Fin.prod_univ_succ,
        det_blockDiagonal'_fin n (fun i => α i.succ) (fun i => M i.succ)]

/-- Exact 4×4 determinant of the optional-branch coordinate-change block. -/
private theorem det_4x4_branch {S : Type*} [CommRing S] (x y u v : S) :
    (!![(1 : S), 0, 1, 0;
        0, 1, 0, 1;
        1, 0, x, y;
        0, 0, u, v]).det = x * v - y * u - v := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Fin.succAbove, Fin.lt_def]
  ring

/-- The diagonal branch block of `coordJac r` on branch `i : Fin m`. -/
private noncomputable def coordJacBranchBlock
    (r : Option (witnessModel m hm ver q omitOpt skipCross).edges → K) (i : Fin m) :
    Matrix (BranchSlot m hm ver q omitOpt skipCross i)
      (BranchSlot m hm ver q omitOpt skipCross i) K :=
  Matrix.of fun a b =>
    coordJac m hm ver q omitOpt skipCross r
      (interVarBlockEquiv m hm ver q omitOpt skipCross (Sum.inr ⟨i, a⟩))
      (interVarBlockEquiv m hm ver q omitOpt skipCross (Sum.inr ⟨i, b⟩))

private theorem coordJacBranchBlock_det_opt
    (r : Option (witnessModel m hm ver q omitOpt skipCross).edges → K)
    (i : Fin m) (hi : i ∈ witOptSet m hm ver q omitOpt skipCross) :
    (coordJacBranchBlock m hm ver q omitOpt skipCross r i).det =
      (-1 : K) * (r none *
        (rateOf (witnessModel m hm ver q omitOpt skipCross) r (witnessW m q i) (witnessV m q i) /
         rateOf (witnessModel m hm ver q omitOpt skipCross) r (witnessU m q) (witnessO m q))) := by
  have hdim : branchDim m hm ver q omitOpt skipCross i = 4 := by
    unfold branchDim; rw [ite_eq_left hi]
  let eqv : Fin 4 ≃ BranchSlot m hm ver q omitOpt skipCross i := finCongr hdim.symm
  rw [← Matrix.det_submatrix_equiv_self eqv]
  have he_val : ∀ k : Fin 4,
      interVarBlockEquiv m hm ver q omitOpt skipCross (Sum.inr ⟨i, eqv k⟩) =
        match k with
        | 0 => .B i
        | 1 => .C i
        | 2 => .Mv i
        | 3 => .Y ⟨i, hi⟩ := by
    intro k
    fin_cases k <;> simp [interVarBlockEquiv, eqv]
  have hmat : (coordJacBranchBlock m hm ver q omitOpt skipCross r i).submatrix eqv eqv =
      !![1, 0, 1, 0;
         0, 1, 0, 1;
         1, 0, rateOf (witnessModel m hm ver q omitOpt skipCross) r (witnessV m q i) (witnessO m q) /
            rateOf (witnessModel m hm ver q omitOpt skipCross) r (witnessU m q) (witnessO m q),
          rateOf (witnessModel m hm ver q omitOpt skipCross) r (witnessW m q i) (witnessV m q i) /
            rateOf (witnessModel m hm ver q omitOpt skipCross) r (witnessU m q) (witnessO m q);
         0, 0, r none * rateOf (witnessModel m hm ver q omitOpt skipCross) r (witnessV m q i) (witnessO m q) /
            rateOf (witnessModel m hm ver q omitOpt skipCross) r (witnessU m q) (witnessO m q),
          r none * rateOf (witnessModel m hm ver q omitOpt skipCross) r (witnessW m q i) (witnessV m q i) /
            rateOf (witnessModel m hm ver q omitOpt skipCross) r (witnessU m q) (witnessO m q)] := by
    apply Matrix.ext; intro a b
    fin_cases a <;> fin_cases b <;>
      simp [coordJacBranchBlock, he_val, coordJac]
  rw [hmat, det_4x4_branch]
  ring

private theorem coordJacBranchBlock_det_nonopt
    (r : Option (witnessModel m hm ver q omitOpt skipCross).edges → K)
    (i : Fin m) (hi : i ∉ witOptSet m hm ver q omitOpt skipCross) :
    (coordJacBranchBlock m hm ver q omitOpt skipCross r i).det = -1 := by
  have hdim : branchDim m hm ver q omitOpt skipCross i = 3 := by
    unfold branchDim; rw [ite_eq_right hi]
  let eqv : Fin 3 ≃ BranchSlot m hm ver q omitOpt skipCross i := finCongr hdim.symm
  rw [← Matrix.det_submatrix_equiv_self eqv]
  have he_val : ∀ k : Fin 3,
      interVarBlockEquiv m hm ver q omitOpt skipCross (Sum.inr ⟨i, eqv k⟩) =
        match k with
        | 0 => .B i
        | 1 => .C i
        | 2 => .Mv i := by
    intro k
    fin_cases k <;> simp [interVarBlockEquiv, eqv]
  have hnot : (witnessV m q i, witnessO m q) ∉
      (witnessModel m hm ver q omitOpt skipCross).edges := fun hmem =>
    hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, hmem⟩)
  have hvo_zero : rateOf (witnessModel m hm ver q omitOpt skipCross) r
      (witnessV m q i) (witnessO m q) = 0 := by
    simp [rateOf, hnot]
  have hmat : (coordJacBranchBlock m hm ver q omitOpt skipCross r i).submatrix eqv eqv =
      !![1, 0, 1;
         0, 1, 0;
         1, 0, 0] := by
    apply Matrix.ext; intro a b
    fin_cases a <;> fin_cases b <;>
      simp [coordJacBranchBlock, he_val, coordJac, hvo_zero]
  rw [hmat, Matrix.det_fin_three]
  simp

/-- **Exact determinant of the coordinate-change Jacobian `coordJac r`:**
`det (coordJac r) = (-1)^m * h^k * ∏_{i ∈ witOptSet} (r_i / a)` (`k = |witOptSet|`).
In particular, at any zero-cross point with `a ≠ 0` and `∀ i ∈ witOptSet, r_i ≠ 0`, `det (coordJac r)`
vanishes to exact order `k` in `h`. -/
theorem coordJac_det
    (r : Option (witnessModel m hm ver q omitOpt skipCross).edges → K) :
    (coordJac m hm ver q omitOpt skipCross r).det =
      (-1 : K) ^ m * (r none) ^ (witOptSet m hm ver q omitOpt skipCross).card *
        ∏ i ∈ witOptSet m hm ver q omitOpt skipCross,
          (rateOf (witnessModel m hm ver q omitOpt skipCross) r (witnessW m q i) (witnessV m q i) /
           rateOf (witnessModel m hm ver q omitOpt skipCross) r (witnessU m q) (witnessO m q)) := by
  let e := interVarBlockEquiv m hm ver q omitOpt skipCross
  rw [← Matrix.det_submatrix_equiv_self e]
  let A := (coordJac m hm ver q omitOpt skipCross r).submatrix e e
  have hA_eq : A = Matrix.fromBlocks (1 : Matrix (HeaderVar m ver q) (HeaderVar m ver q) K) 0
      (Matrix.toBlocks₂₁ A)
      (Matrix.blockDiagonal' (coordJacBranchBlock m hm ver q omitOpt skipCross r)) := by
    apply Matrix.ext; intro row col
    rcases row with u | ⟨i, a⟩ <;> rcases col with v | ⟨j, b⟩
    · change coordJac m hm ver q omitOpt skipCross r (e (Sum.inl u)) (e (Sum.inl v)) =
        (1 : Matrix _ _ K) u v
      cases u <;> cases v <;> simp [e, interVarBlockEquiv, coordJac, Matrix.one_apply]
    · change coordJac m hm ver q omitOpt skipCross r (e (Sum.inl u)) (e (Sum.inr ⟨j, b⟩)) = 0
      dsimp only [e, interVarBlockEquiv, Equiv.coe_fn_mk]
      split_ifs <;> cases u <;> simp [coordJac]
    · rfl
    · simp only [Matrix.fromBlocks_apply₂₂, Matrix.blockDiagonal'_apply]
      by_cases hij : i = j
      · subst hij
        split_ifs with h
        · rfl
        · exact absurd rfl h
      · simp only [dite_eq_right hij]
        change coordJac m hm ver q omitOpt skipCross r (e (Sum.inr ⟨i, a⟩)) (e (Sum.inr ⟨j, b⟩)) = 0
        dsimp only [e, interVarBlockEquiv, Equiv.coe_fn_mk]
        split_ifs <;> simp [coordJac, hij]
  change A.det = _
  rw [hA_eq, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, det_blockDiagonal'_fin]
  have hblock : ∀ i : Fin m, (coordJacBranchBlock m hm ver q omitOpt skipCross r i).det =
      (-1 : K) * (if i ∈ witOptSet m hm ver q omitOpt skipCross then
        r none * (rateOf (witnessModel m hm ver q omitOpt skipCross) r (witnessW m q i) (witnessV m q i) /
          rateOf (witnessModel m hm ver q omitOpt skipCross) r (witnessU m q) (witnessO m q))
      else 1) := by
    intro i
    by_cases hi : i ∈ witOptSet m hm ver q omitOpt skipCross
    · rw [ite_eq_left hi]; exact coordJacBranchBlock_det_opt m hm ver q omitOpt skipCross r i hi
    · rw [ite_eq_right hi, mul_one]
      exact coordJacBranchBlock_det_nonopt m hm ver q omitOpt skipCross r i hi
  simp_rw [hblock]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_ite, Finset.prod_const_one, mul_one,
    show Finset.univ.filter (fun i : Fin m => i ∈ witOptSet m hm ver q omitOpt skipCross) =
      witOptSet m hm ver q omitOpt skipCross by ext i; simp,
    Finset.prod_mul_distrib, Finset.prod_const, ← mul_assoc]

/-- Dual-number perturbation `a + ε v` over any field `K`. -/
def dualVecK {σ : Type*} (a v : σ → K) : σ → DualNumber K :=
  fun x => TrivSqZeroExt.inl (a x) + TrivSqZeroExt.inr (v x)

theorem fst_eval_dualVecK {σ : Type*} [Algebra ℚ K] (a v : σ → K) (P : MvPolynomial σ ℚ) :
    TrivSqZeroExt.fst (MvPolynomial.eval₂Hom
      ((TrivSqZeroExt.inlHom K K).comp (algebraMap ℚ K)) (dualVecK a v) P) =
      MvPolynomial.aeval a P := by
  have h : (TrivSqZeroExt.fstHom K K K).toRingHom.comp
      (MvPolynomial.eval₂Hom ((TrivSqZeroExt.inlHom K K).comp (algebraMap ℚ K))
        (dualVecK a v)) = (MvPolynomial.aeval a).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro x; simp [dualVecK]
  exact RingHom.congr_fun h P

theorem snd_eval_dualVecK {σ : Type*} [Fintype σ] [Algebra ℚ K] (a v : σ → K)
    (P : MvPolynomial σ ℚ) :
    TrivSqZeroExt.snd (MvPolynomial.eval₂Hom
      ((TrivSqZeroExt.inlHom K K).comp (algebraMap ℚ K)) (dualVecK a v) P) =
      ∑ x : σ, MvPolynomial.aeval a (MvPolynomial.pderiv x P) * v x := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    simp only [map_add, TrivSqZeroExt.snd_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p y hp =>
    simp only [map_mul, eval₂Hom_X', DualNumber.snd_mul, dualVecK, TrivSqZeroExt.fst_add,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.snd_add,
      TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add, fst_eval_dualVecK, hp,
      MvPolynomial.pderiv_mul, map_add, map_mul, aeval_X, add_mul, Finset.sum_add_distrib,
      Finset.sum_mul]
    have h1 : (∑ x : σ, MvPolynomial.aeval a p *
        MvPolynomial.aeval a (MvPolynomial.pderiv x (X y : MvPolynomial σ ℚ)) * v x) =
        MvPolynomial.aeval a p * v y := by
      rw [Finset.sum_eq_single y]
      · simp
      · intro x _ hxy
        rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hxy)]
        simp
      · intro h; exact absurd (Finset.mem_univ y) h
    rw [h1, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun x _ => by ring

/-- Augmented intermediate Jacobian at a zero-cross rate vector `r : Option M.edges → K` (`a ≠ 0`):
- left block (`Sum.inl v`): intermediate Jacobian `(∂ interSlotPoly α / ∂ v)` at `coordMap r`;
- right block (`Sum.inr e`): actual cross-edge derivative `(∂ slotPoly α / ∂ e)` at `r`. -/
noncomputable def augInterJac [Algebra ℚ K]
    (r : Option (witnessModel m hm ver q omitOpt skipCross).edges → K) :
    Matrix (parentSlots (witnessModel m hm ver q omitOpt skipCross))
      (InterVar m hm ver q omitOpt skipCross ⊕ WitCrossEdge m hm ver q omitOpt skipCross) K :=
  fun α c =>
    match c with
    | Sum.inl v =>
      MvPolynomial.aeval (coordMap m hm ver q omitOpt skipCross r)
        (MvPolynomial.pderiv v (interSlotPoly m hm ver q omitOpt skipCross α))
    | Sum.inr e =>
      MvPolynomial.aeval r
        (MvPolynomial.pderiv (some e.1)
          (slotPoly (witnessModel m hm ver q omitOpt skipCross) α.1))

/-- Helper: first-order dual-number evaluation of `coordMapWithInv` along a single non-cross
coordinate `v` equals `dualVecK (coordMap r) (coordJac r · v)`. -/
private theorem coordMapWithInv_dualVecK_eq
    (r : Option (witnessModel m hm ver q omitOpt skipCross).edges → K)
    (v : InterVar m hm ver q omitOpt skipCross) :
    let M := witnessModel m hm ver q omitOpt skipCross
    let p_v : Option M.edges := nonCrossParam m hm ver q omitOpt skipCross v
    let w : Option M.edges → K := Pi.single p_v 1
    let rD : Option M.edges → DualNumber K := dualVecK r w
    let a0 := rateOf M r (witnessU m q) (witnessO m q)
    let a1 := rateOf M w (witnessU m q) (witnessO m q)
    let aInvD : DualNumber K := TrivSqZeroExt.inl a0⁻¹ + TrivSqZeroExt.inr (-(a1 / (a0 * a0)))
    coordMapWithInv m hm ver q omitOpt skipCross rD aInvD =
      dualVecK (coordMap m hm ver q omitOpt skipCross r)
        (fun u => coordJac m hm ver q omitOpt skipCross r u v) := by
  intro M p_v w rD a0 a1 aInvD
  have hrD_rate : ∀ u₁ u₂, rateOf (witnessModel m hm ver q omitOpt skipCross) rD u₁ u₂ =
      TrivSqZeroExt.inl (rateOf (witnessModel m hm ver q omitOpt skipCross) r u₁ u₂) +
      TrivSqZeroExt.inr (rateOf (witnessModel m hm ver q omitOpt skipCross) w u₁ u₂) := by
    intro u₁ u₂; unfold rateOf; split_ifs <;> simp [rD, dualVecK]
  funext u
  have hrate_w : ∀ u₁ u₂ (hmem : (u₁, u₂) ∈ (witnessModel m hm ver q omitOpt skipCross).edges),
      rateOf (witnessModel m hm ver q omitOpt skipCross) w u₁ u₂ =
        if some ⟨(u₁, u₂), hmem⟩ = p_v then 1 else 0 := by
    intro u₁ u₂ hmem
    simp [rateOf, hmem, w, Pi.single_apply]
  have hnc_eq : ∀ u' : InterVar m hm ver q omitOpt skipCross,
      (nonCrossParam m hm ver q omitOpt skipCross u' = p_v) ↔ u' = v := fun u' =>
    ⟨fun h => Sum.inl.inj ((paramEquiv m hm ver q omitOpt skipCross).injective
      (by simpa [paramEquiv_inl, p_v] using h)),
     fun h => congrArg _ h⟩
  have hrate_w_opt : ∀ i : Fin m,
      rateOf (witnessModel m hm ver q omitOpt skipCross) w (witnessV m q i) (witnessO m q) =
        if hi : i ∈ witOptSet m hm ver q omitOpt skipCross then
          if v = .Y ⟨i, hi⟩ then 1 else 0
        else 0 := by
    intro i
    by_cases hi : i ∈ witOptSet m hm ver q omitOpt skipCross
    · have hmem : (witnessV m q i, witnessO m q) ∈ (witnessModel m hm ver q omitOpt skipCross).edges :=
        (Finset.mem_filter.1 hi).2
      rw [dite_eq_left hi, hrate_w _ _ hmem]
      have hiff : (some ⟨(witnessV m q i, witnessO m q), hmem⟩ : Option _) = p_v ↔
          v = .Y ⟨i, hi⟩ := by
        simpa [nonCrossParam, eq_comm] using hnc_eq (.Y ⟨i, hi⟩)
      simp [hiff]
    · have hnot : (witnessV m q i, witnessO m q) ∉ (witnessModel m hm ver q omitOpt skipCross).edges :=
        fun hmem => hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, hmem⟩)
      simp [dite_eq_right hi, rateOf, hnot]
  have h_none : w none = if v = .h then 1 else 0 := by
    simp only [w, Pi.single_apply]
    have : (none : Option _) = p_v ↔ v = .h := by
      simpa [nonCrossParam, eq_comm] using hnc_eq .h
    simp [this]
  have h_a : rateOf (witnessModel m hm ver q omitOpt skipCross) w (witnessU m q) (witnessO m q) =
      if v = .a then 1 else 0 := by
    have hmem : (witnessU m q, witnessO m q) ∈ (witnessModel m hm ver q omitOpt skipCross).edges :=
      (witness_mem_edges_U m hm ver q omitOpt skipCross _).2 rfl
    rw [hrate_w _ _ hmem]
    have : (some ⟨(witnessU m q, witnessO m q), hmem⟩ : Option _) = p_v ↔ v = .a := by
      simpa [nonCrossParam, eq_comm] using hnc_eq .a
    simp [this]
  have h_g : ∀ idx : Fin (verGDim ver),
      rateOf (witnessModel m hm ver q omitOpt skipCross) w (witnessO m q) (witnessU m q) =
        if v = .g idx then 1 else 0 := by
    intro idx
    cases ver with
    | A => exact Fin.elim0 idx
    | B =>
      have hmem : (witnessO m q, witnessU m q) ∈ (witnessModel m hm .B q omitOpt skipCross).edges :=
        (witness_mem_edges_O m hm .B q omitOpt skipCross _).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
      rw [hrate_w _ _ hmem]
      have : (some ⟨(witnessO m q, witnessU m q), hmem⟩ : Option _) = p_v ↔ v = .g idx := by
        simpa [nonCrossParam, eq_comm] using hnc_eq (.g idx)
      simp [this]
  have h_rho : ∀ ℓ : Fin q,
      rateOf (witnessModel m hm ver q omitOpt skipCross) w (witnessP m q ℓ) (chainNext m hm q ℓ) =
        if v = .rho ℓ then 1 else 0 := by
    intro ℓ
    have hmem : (witnessP m q ℓ, chainNext m hm q ℓ) ∈ (witnessModel m hm ver q omitOpt skipCross).edges :=
      (witness_mem_edges_P m hm ver q omitOpt skipCross ℓ _).2 rfl
    rw [hrate_w _ _ hmem]
    have : (some ⟨(witnessP m q ℓ, chainNext m hm q ℓ), hmem⟩ : Option _) = p_v ↔ v = .rho ℓ := by
      simpa [nonCrossParam, eq_comm] using hnc_eq (.rho ℓ)
    simp [this]
  have h_f : ∀ i : Fin m,
      (if 0 < i.1 then rateOf (witnessModel m hm ver q omitOpt skipCross) w (witnessO m q) (witnessW m q i)
       else rateOf (witnessModel m hm ver q omitOpt skipCross) w (witnessO m q) (branchStart m hm q)) =
        if v = .f i then 1 else 0 := by
    intro i
    by_cases hi : 0 < i.1
    · rw [ite_eq_left hi]
      have hmem : (witnessO m q, witnessW m q i) ∈ (witnessModel m hm ver q omitOpt skipCross).edges :=
        (witness_mem_edges_O m hm ver q omitOpt skipCross _).2 (Or.inr (Or.inr ⟨i, hi, rfl⟩))
      rw [hrate_w _ _ hmem]
      have : (some ⟨(witnessO m q, witnessW m q i), hmem⟩ : Option _) = p_v ↔ v = .f i := by
        simpa [nonCrossParam, hi, eq_comm] using hnc_eq (.f i)
      simp [this]
    · rw [ite_eq_right hi]
      have hmem : (witnessO m q, branchStart m hm q) ∈ (witnessModel m hm ver q omitOpt skipCross).edges :=
        (witness_mem_edges_O m hm ver q omitOpt skipCross _).2 (Or.inl rfl)
      rw [hrate_w _ _ hmem]
      have : (some ⟨(witnessO m q, branchStart m hm q), hmem⟩ : Option _) = p_v ↔ v = .f i := by
        simpa [nonCrossParam, hi, eq_comm] using hnc_eq (.f i)
      simp [this]
  have h_b : ∀ i : Fin m,
      rateOf (witnessModel m hm ver q omitOpt skipCross) w (witnessW m q i) (witnessU m q) =
        if v = .B i then 1 else 0 := by
    intro i
    have hmem : (witnessW m q i, witnessU m q) ∈ (witnessModel m hm ver q omitOpt skipCross).edges := by
      by_cases hi : 0 < i.1
      · exact (witness_mem_edges_Wi m hm ver q omitOpt skipCross i hi _).2 (Or.inl rfl)
      · have hi0 : i = ⟨0, hm⟩ := Fin.ext (by show i.1 = 0; omega)
        rw [hi0]; exact (witness_mem_edges_W0 m hm ver q omitOpt skipCross _).2 (Or.inl rfl)
    rw [hrate_w _ _ hmem]
    have : (some ⟨(witnessW m q i, witnessU m q), hmem⟩ : Option _) = p_v ↔ v = .B i := by
      simpa [nonCrossParam, eq_comm] using hnc_eq (.B i)
    simp [this]
  have h_u : ∀ i : Fin m,
      rateOf (witnessModel m hm ver q omitOpt skipCross) w (witnessV m q i) (witnessU m q) =
        if v = .C i then 1 else 0 := by
    intro i
    have hmem : (witnessV m q i, witnessU m q) ∈ (witnessModel m hm ver q omitOpt skipCross).edges :=
      (witness_mem_edges_V m hm ver q omitOpt skipCross i _).2 (Or.inl rfl)
    rw [hrate_w _ _ hmem]
    have : (some ⟨(witnessV m q i, witnessU m q), hmem⟩ : Option _) = p_v ↔ v = .C i := by
      simpa [nonCrossParam, eq_comm] using hnc_eq (.C i)
    simp [this]
  have h_r : ∀ i : Fin m,
      rateOf (witnessModel m hm ver q omitOpt skipCross) w (witnessW m q i) (witnessV m q i) =
        if v = .Mv i then 1 else 0 := by
    intro i
    have hmem : (witnessW m q i, witnessV m q i) ∈ (witnessModel m hm ver q omitOpt skipCross).edges := by
      by_cases hi : 0 < i.1
      · exact (witness_mem_edges_Wi m hm ver q omitOpt skipCross i hi _).2 (Or.inr (Or.inl rfl))
      · have hi0 : i = ⟨0, hm⟩ := Fin.ext (by show i.1 = 0; omega)
        rw [hi0]; exact (witness_mem_edges_W0 m hm ver q omitOpt skipCross _).2 (Or.inr ⟨_, rfl⟩)
    rw [hrate_w _ _ hmem]
    have : (some ⟨(witnessW m q i, witnessV m q i), hmem⟩ : Option _) = p_v ↔ v = .Mv i := by
      simpa [nonCrossParam, witREdge, eq_comm] using hnc_eq (.Mv i)
    simp [this]
  apply TrivSqZeroExt.ext
  · cases u with
    | a => simp only [coordMapWithInv, coordMap, dualVecK, hrD_rate,
        TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
    | h => simp only [coordMapWithInv, coordMap, dualVecK, rD,
        TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
    | g _ => simp only [coordMapWithInv, coordMap, dualVecK, hrD_rate,
        TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
    | rho _ => simp only [coordMapWithInv, coordMap, dualVecK, hrD_rate,
        TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
    | f _ =>
      dsimp only [coordMapWithInv, coordMap, dualVecK]
      split_ifs <;> simp only [hrD_rate, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, add_zero]
    | B i => simp only [coordMapWithInv, coordMap, dualVecK, hrD_rate,
        TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
    | C i => simp only [coordMapWithInv, coordMap, dualVecK, hrD_rate,
        TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
    | Mv i => simp only [coordMapWithInv, coordMap, dualVecK, hrD_rate, aInvD, a0, M,
        TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, add_zero]
    | Y i => simp only [coordMapWithInv, coordMap, dualVecK, rD, hrD_rate, aInvD, a0, M,
        TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, add_zero]
  · cases u with
    | a =>
      simp only [coordMapWithInv, dualVecK, hrD_rate, TrivSqZeroExt.snd_add,
        TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add, h_a]
      cases v <;> simp only [coordJac, reduceCtorEq, ite_true, ite_false]
    | h =>
      simp only [coordMapWithInv, dualVecK, rD, TrivSqZeroExt.snd_add,
        TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add, h_none]
      cases v <;> simp only [coordJac, reduceCtorEq, ite_true, ite_false]
    | g idx =>
      simp only [coordMapWithInv, dualVecK, hrD_rate, TrivSqZeroExt.snd_add,
        TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add, h_g idx]
      cases v with
      | g j => simp only [coordJac, InterVar.g.injEq, eq_comm]
      | _ => simp only [coordJac, reduceCtorEq, ite_false]
    | rho ℓ =>
      simp only [coordMapWithInv, dualVecK, hrD_rate, TrivSqZeroExt.snd_add,
        TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add, h_rho ℓ]
      cases v with
      | rho ℓ' => simp only [coordJac, InterVar.rho.injEq, eq_comm]
      | _ => simp only [coordJac, reduceCtorEq, ite_false]
    | f i =>
      dsimp only [coordMapWithInv, dualVecK]
      by_cases hi : 0 < i.1
      · rw [ite_eq_left hi, hrD_rate]
        simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
        have hf' := h_f i; rw [ite_eq_left hi] at hf'; rw [hf']
        cases v with
        | f j => simp only [coordJac, InterVar.f.injEq, eq_comm]
        | _ => simp only [coordJac, reduceCtorEq, ite_false]
      · rw [ite_eq_right hi, hrD_rate]
        simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
        have hf' := h_f i; rw [ite_eq_right hi] at hf'; rw [hf']
        cases v with
        | f j => simp only [coordJac, InterVar.f.injEq, eq_comm]
        | _ => simp only [coordJac, reduceCtorEq, ite_false]
    | B i =>
      simp only [coordMapWithInv, dualVecK, hrD_rate, TrivSqZeroExt.snd_add,
        TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add, h_b i, h_r i]
      cases v with
      | B j => simp only [coordJac, InterVar.B.injEq, reduceCtorEq, ite_false, add_zero, eq_comm]
      | Mv j => simp only [coordJac, InterVar.Mv.injEq, reduceCtorEq, ite_false, zero_add, eq_comm]
      | _ => simp only [coordJac, reduceCtorEq, ite_false, add_zero]
    | C i =>
      simp only [coordMapWithInv, dualVecK, hrD_rate, TrivSqZeroExt.snd_add,
        TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add, h_u i, hrate_w_opt i]
      cases v with
      | C j =>
        by_cases hi : i ∈ witOptSet m hm ver q omitOpt skipCross
        · rw [dite_eq_left hi]; simp only [coordJac, InterVar.C.injEq, reduceCtorEq, ite_false, add_zero, eq_comm]
        · rw [dite_eq_right hi]; simp only [coordJac, InterVar.C.injEq, add_zero, eq_comm]
      | Y j =>
        by_cases hi : i ∈ witOptSet m hm ver q omitOpt skipCross
        · rw [dite_eq_left hi]
          have : (InterVar.Y j = InterVar.Y ⟨i, hi⟩) ↔ i = j.1 := by
            simp only [InterVar.Y.injEq, Subtype.ext_iff, eq_comm]
          simp only [coordJac, reduceCtorEq, ite_false, zero_add, this]
        · rw [dite_eq_right hi]
          have hne : i ≠ j.1 := fun h => hi (h ▸ j.2)
          simp only [coordJac, reduceCtorEq, ite_false, add_zero, hne]
      | _ =>
        by_cases hi : i ∈ witOptSet m hm ver q omitOpt skipCross
        · rw [dite_eq_left hi]; simp only [coordJac, reduceCtorEq, ite_false, add_zero]
        · rw [dite_eq_right hi]; simp only [coordJac, reduceCtorEq, ite_false, add_zero]
    | Mv i =>
      simp only [coordMapWithInv, dualVecK, hrD_rate, aInvD, TrivSqZeroExt.snd_add,
        TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add, DualNumber.snd_mul,
        TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
        TrivSqZeroExt.fst_mul, h_b i, h_r i, hrate_w_opt i]
      have ha1' : a1 = if v = .a then 1 else 0 := h_a
      rw [ha1']
      cases v with
      | a =>
        by_cases hi : i ∈ witOptSet m hm ver q omitOpt skipCross
        · rw [dite_eq_left hi]
          simp only [coordJac, a0, reduceCtorEq, ite_true, ite_false, zero_mul, mul_zero,
            add_zero, zero_add, div_eq_mul_inv]; ring
        · rw [dite_eq_right hi]
          simp only [coordJac, a0, reduceCtorEq, ite_true, ite_false, zero_mul, mul_zero,
            add_zero, zero_add, div_eq_mul_inv]; ring
      | B j =>
        by_cases hi : i ∈ witOptSet m hm ver q omitOpt skipCross
        · rw [dite_eq_left hi]
          simp only [coordJac, InterVar.B.injEq, reduceCtorEq, ite_false, zero_mul, mul_zero,
            add_zero, zero_div, neg_zero, eq_comm]
        · rw [dite_eq_right hi]
          simp only [coordJac, InterVar.B.injEq, reduceCtorEq, ite_false, zero_mul, mul_zero,
            add_zero, zero_div, neg_zero, eq_comm]
      | Mv j =>
        by_cases hi : i ∈ witOptSet m hm ver q omitOpt skipCross
        · rw [dite_eq_left hi]
          simp only [coordJac, a0, InterVar.Mv.injEq, reduceCtorEq, ite_false, zero_mul,
            mul_zero, zero_add, neg_zero, div_eq_mul_inv, eq_comm]
          split_ifs <;> ring
        · rw [dite_eq_right hi]
          simp only [coordJac, a0, InterVar.Mv.injEq, reduceCtorEq, ite_false, zero_mul,
            mul_zero, zero_add, neg_zero, div_eq_mul_inv, eq_comm]
          split_ifs <;> ring
      | Y j =>
        by_cases hi : i ∈ witOptSet m hm ver q omitOpt skipCross
        · rw [dite_eq_left hi]
          have : (InterVar.Y j = InterVar.Y ⟨i, hi⟩) ↔ i = j.1 := by
            simp only [InterVar.Y.injEq, Subtype.ext_iff, eq_comm]
          simp only [this, coordJac, a0, reduceCtorEq, ite_false, zero_mul, mul_zero,
            add_zero, zero_add, neg_zero, div_eq_mul_inv]
          split_ifs <;> ring
        · rw [dite_eq_right hi]
          have hne : i ≠ j.1 := fun h => hi (h ▸ j.2)
          simp only [coordJac, reduceCtorEq, ite_false, zero_mul, mul_zero, add_zero,
            zero_div, neg_zero, hne]
      | _ =>
        by_cases hi : i ∈ witOptSet m hm ver q omitOpt skipCross
        · rw [dite_eq_left hi]
          simp only [coordJac, reduceCtorEq, ite_false, zero_mul, mul_zero, add_zero,
            zero_div, neg_zero]
        · rw [dite_eq_right hi]
          simp only [coordJac, reduceCtorEq, ite_false, zero_mul, mul_zero, add_zero,
            zero_div, neg_zero]
    | Y i =>
      simp only [coordMapWithInv, dualVecK, rD, hrD_rate, aInvD, TrivSqZeroExt.snd_add,
        TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add, DualNumber.snd_mul,
        TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
        TrivSqZeroExt.fst_mul, h_none, h_r i.1, hrate_w_opt i.1, dite_eq_left i.2]
      have ha1' : a1 = if v = .a then 1 else 0 := h_a
      rw [ha1']
      cases v with
      | a =>
        simp only [coordJac, a0, reduceCtorEq, ite_true, ite_false, zero_mul, mul_zero,
          add_zero, div_eq_mul_inv]; ring
      | h =>
        simp only [coordJac, a0, reduceCtorEq, ite_true, ite_false, zero_mul, mul_zero,
          add_zero, zero_add, neg_zero, div_eq_mul_inv]; ring
      | Mv j =>
        simp only [coordJac, a0, M, InterVar.Mv.injEq, reduceCtorEq, ite_false, zero_mul,
          mul_zero, add_zero, zero_add, neg_zero, div_eq_mul_inv]
        by_cases hij : i.1 = j
        · rw [ite_eq_left hij, ite_eq_left hij.symm]; ring
        · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij)]; ring
      | Y j =>
        have hiff : (InterVar.Y j = InterVar.Y i) ↔ i = j := by
          simp only [InterVar.Y.injEq, eq_comm]
        simp only [hiff, coordJac, a0, M, reduceCtorEq, ite_false, zero_mul, mul_zero,
          add_zero, zero_add, neg_zero, div_eq_mul_inv]
        by_cases hij : i = j
        · simp only [hij, ite_true]; ring
        · simp only [hij, ite_false]; ring
      | _ =>
        simp only [coordJac, reduceCtorEq, ite_false, zero_mul, mul_zero, add_zero,
          zero_div, neg_zero]

/-- **Block-diagonal Jacobian factorization of `sources/proof.md` §5:**
at any zero-cross rate vector `r : Option M.edges → K` with `a ≠ 0` (and arbitrary `h`), the
parent Jacobian reindexed by `paramEquiv` equals `augInterJac r` multiplied on the right by the
block-diagonal coordinate Jacobian `fromBlocks (coordJac r) 0 0 1`. -/
theorem parentJacobian_zeroCross_factorization [Algebra ℚ K]
    (r : Option (witnessModel m hm ver q omitOpt skipCross).edges → K)
    (hzc : IsZeroCross m hm ver q omitOpt skipCross r)
    (ha : rateOf (witnessModel m hm ver q omitOpt skipCross) r (witnessU m q) (witnessO m q) ≠ 0) :
    ((parentJacobian (witnessModel m hm ver q omitOpt skipCross)).map (MvPolynomial.aeval r)).submatrix
        id (paramEquiv m hm ver q omitOpt skipCross) =
      augInterJac m hm ver q omitOpt skipCross r *
        Matrix.fromBlocks (coordJac m hm ver q omitOpt skipCross r) 0 0 1 := by
  let M := witnessModel m hm ver q omitOpt skipCross
  apply Matrix.ext; intro α col
  rcases col with v | e
  · let p_v : Option M.edges := nonCrossParam m hm ver q omitOpt skipCross v
    let w : Option M.edges → K := Pi.single p_v 1
    let rD : Option M.edges → DualNumber K := dualVecK r w
    have hzcD : IsZeroCross m hm ver q omitOpt skipCross rD := by
      intro e'
      have hne : some e'.1 ≠ p_v := by
        intro heq
        have hpe : paramEquiv m hm ver q omitOpt skipCross (Sum.inr e') =
            paramEquiv m hm ver q omitOpt skipCross (Sum.inl v) := by
          simpa [paramEquiv_inr, paramEquiv_inl, p_v] using heq
        exact Sum.inr_ne_inl ((paramEquiv m hm ver q omitOpt skipCross).injective hpe)
      simp only [rD, dualVecK, w, Pi.single_eq_of_ne hne, hzc e', TrivSqZeroExt.inl_zero,
        TrivSqZeroExt.inr_zero, add_zero]
    let a0 := rateOf (witnessModel m hm ver q omitOpt skipCross) r (witnessU m q) (witnessO m q)
    let a1 := rateOf (witnessModel m hm ver q omitOpt skipCross) w (witnessU m q) (witnessO m q)
    let aInvD : DualNumber K := TrivSqZeroExt.inl a0⁻¹ + TrivSqZeroExt.inr (-(a1 / (a0 * a0)))
    have hrD_rate : ∀ u₁ u₂, rateOf (witnessModel m hm ver q omitOpt skipCross) rD u₁ u₂ =
        TrivSqZeroExt.inl (rateOf (witnessModel m hm ver q omitOpt skipCross) r u₁ u₂) +
        TrivSqZeroExt.inr (rateOf (witnessModel m hm ver q omitOpt skipCross) w u₁ u₂) := by
      intro u₁ u₂; unfold rateOf; split_ifs <;> simp [rD, dualVecK]
    have haD : rateOf (witnessModel m hm ver q omitOpt skipCross) rD (witnessU m q) (witnessO m q) * aInvD = 1 := by
      rw [hrD_rate]
      apply TrivSqZeroExt.ext
      · simp only [TrivSqZeroExt.fst_mul, aInvD, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
          TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.fst_one, a0]
        exact mul_inv_cancel₀ ha
      · simp only [DualNumber.snd_mul, aInvD, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
          TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
          TrivSqZeroExt.snd_inr, zero_add, TrivSqZeroExt.snd_one, a0, a1]
        field_simp [ha]
        ring
    let xD := coordMapWithInv m hm ver q omitOpt skipCross rD aInvD
    have hxD_eq : xD = dualVecK (coordMap m hm ver q omitOpt skipCross r)
        (fun u => coordJac m hm ver q omitOpt skipCross r u v) :=
      coordMapWithInv_dualVecK_eq m hm ver q omitOpt skipCross r v
    obtain ⟨hNU_D, hNW_D, hD_D⟩ :=
      inter_eq_parent_of_zeroCross_ring m hm ver q omitOpt skipCross rD aInvD hzcD haD
    let φK : ℚ →+* DualNumber K := (TrivSqZeroExt.inlHom K K).comp (algebraMap ℚ K)
    have hslot_eq :
        MvPolynomial.eval₂Hom φK xD (interSlotPoly m hm ver q omitOpt skipCross α) =
          MvPolynomial.eval₂Hom φK rD (slotPoly M α.1) := by
      unfold interSlotPoly
      rw [eval₂Hom_interSlotPolyRaw]
      rcases α with ⟨⟨o, k⟩, _⟩
      cases o with
      | none =>
        dsimp only
        rw [hD_D, slotPoly, ← Polynomial.coeff_map, denomPoly_map]
        have hcomp : (fun z => MvPolynomial.eval₂Hom φK rD (MvPolynomial.X z)) = rD := by
          funext z; simp
        rw [hcomp]
      | some u =>
        dsimp only
        rw [slotPoly, ← Polynomial.coeff_map, numPoly_map]
        have hcomp : (fun z => MvPolynomial.eval₂Hom φK rD (MvPolynomial.X z)) = rD := by
          funext z; simp
        rw [hcomp]
        split_ifs with hu
        · rw [hNU_D, hu]
        · rw [hNW_D, (inputBranchIdx_spec m hm ver q omitOpt skipCross u hu).2]
    have hsnd := congrArg TrivSqZeroExt.snd hslot_eq
    rw [hxD_eq, snd_eval_dualVecK, snd_eval_dualVecK] at hsnd
    have hrhs : (∑ z : Option M.edges, MvPolynomial.aeval r (MvPolynomial.pderiv z (slotPoly M α.1)) *
        w z) = MvPolynomial.aeval r (MvPolynomial.pderiv p_v (slotPoly M α.1)) := by
      rw [Finset.sum_eq_single p_v]
      · simp [w]
      · intro z _ hne; simp [w, Pi.single_eq_of_ne hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hrhs] at hsnd
    change MvPolynomial.aeval r (MvPolynomial.pderiv (paramEquiv m hm ver q omitOpt skipCross (Sum.inl v))
      (slotPoly M α.1)) =
      ∑ c, augInterJac m hm ver q omitOpt skipCross r α c *
        Matrix.fromBlocks (coordJac m hm ver q omitOpt skipCross r) 0 0 1 c (Sum.inl v)
    rw [paramEquiv_inl, Fintype.sum_sum_type]
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
      mul_zero, Finset.sum_const_zero, add_zero]
    exact hsnd.symm
  · change MvPolynomial.aeval r
        (MvPolynomial.pderiv (paramEquiv m hm ver q omitOpt skipCross (Sum.inr e)) (slotPoly M α.1)) =
      ∑ c, augInterJac m hm ver q omitOpt skipCross r α c *
        Matrix.fromBlocks (coordJac m hm ver q omitOpt skipCross r) 0 0 1 c (Sum.inr e)
    rw [paramEquiv_inr, Fintype.sum_sum_type]
    simp only [Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
      mul_zero, Finset.sum_const_zero, zero_add, Matrix.one_apply]
    rw [Finset.sum_eq_single e]
    · simp [augInterJac, M]
    · intro e' _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h

end CoordJac

/-! ### 6. Basis identification of `augInterJac` with `witK0` at `witBase 0` (`h = 0, Y = 0`) -/

/-- Rational base point `interBase : InterVar → ℚ` corresponding to `witBase 0` (`h = 0, Y = 0`). -/
noncomputable def interBase : InterVar m hm ver q omitOpt skipCross → ℚ :=
  coordMap m hm ver q omitOpt skipCross (witBase m hm ver q omitOpt skipCross 0)

/-- The non-`(h, Y)` base coordinates of `interBase` (all strictly positive!). -/
noncomputable def interBaseSlice : InterBaseVar m ver q → ℚ
  | .a => interBase m hm ver q omitOpt skipCross .a
  | .g idx => interBase m hm ver q omitOpt skipCross (.g idx)
  | .rho ℓ => interBase m hm ver q omitOpt skipCross (.rho ℓ)
  | .f i => interBase m hm ver q omitOpt skipCross (.f i)
  | .B i => interBase m hm ver q omitOpt skipCross (.B i)
  | .C i => interBase m hm ver q omitOpt skipCross (.C i)
  | .Mv i => interBase m hm ver q omitOpt skipCross (.Mv i)

theorem witBase_isZeroCross (h : ℚ) :
    IsZeroCross m hm ver q omitOpt skipCross (witBase m hm ver q omitOpt skipCross h) := by
  intro ⟨⟨⟨u, v⟩, he⟩, hcr⟩
  rcases hcr with h1 | ⟨j, hj, hpair⟩
  · rcases witnessCrossEdges_cases h1 with
      ⟨i, j, hi, hne, hpair⟩ | ⟨i, j, hi, hne, hpair⟩
    · rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      have hrate := rateOf_witBase_W_other m hm ver q omitOpt skipCross h i (witnessW m q j)
        (witnessU_ne_W m q j).symm (witnessW_ne_V m q j i)
      simpa [rateOf, he] using hrate
    · rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      have hrate := rateOf_witBase_W_other m hm ver q omitOpt skipCross h i (witnessV m q j)
        (witnessU_ne_V m q j).symm (fun hV => hne (witnessV_inj m q hV).symm)
      simpa [rateOf, he] using hrate
  · rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    have hrate := rateOf_witBase_W_other m hm ver q omitOpt skipCross h ⟨0, hm⟩ (witnessV m q j)
      (witnessU_ne_V m q j).symm
      (fun hV => by have := congrArg Fin.val (witnessV_inj m q hV); dsimp at this; omega)
    simpa [rateOf, he] using hrate

theorem interBase_eq_embedZeroHY :
    interBase m hm ver q omitOpt skipCross =
      embedZeroHY m hm ver q omitOpt skipCross (interBaseSlice m hm ver q omitOpt skipCross) := by
  funext v
  cases v with
  | h => simp [interBase, coordMap, coordMapWithInv, witBase, embedZeroHY]
  | Y i => simp [interBase, coordMap, coordMapWithInv, witBase, embedZeroHY]
  | _ => rfl

theorem interBaseSlice_pos (u : InterBaseVar m ver q) :
    0 < interBaseSlice m hm ver q omitOpt skipCross u := by
  cases u with
  | a =>
    change 0 < rateOf _ (witBase m hm ver q omitOpt skipCross 0) (witnessU m q) (witnessO m q)
    rw [rateOf_witBase_UO]; norm_num
  | g idx =>
    cases ver with
    | A => exact Fin.elim0 idx
    | B =>
      change 0 < rateOf _ (witBase m hm .B q omitOpt skipCross 0) (witnessO m q) (witnessU m q)
      rw [rateOf_witBase_OU]; norm_num
  | rho ℓ =>
    change 0 < rateOf _ (witBase m hm ver q omitOpt skipCross 0) (witnessP m q ℓ) (chainNext m hm q ℓ)
    rw [rateOf_witBase_P]; positivity
  | f i =>
    change 0 < if 0 < i.1 then
      rateOf _ (witBase m hm ver q omitOpt skipCross 0) (witnessO m q) (witnessW m q i)
      else rateOf _ (witBase m hm ver q omitOpt skipCross 0) (witnessO m q) (branchStart m hm q)
    split_ifs with hi
    · rw [rateOf_witBase_O_Wi m hm ver q omitOpt skipCross 0 i hi]; norm_num
    · rw [rateOf_witBase_O_branchStart]; norm_num
  | B i =>
    change 0 < rateOf _ (witBase m hm ver q omitOpt skipCross 0) (witnessW m q i) (witnessU m q) +
      rateOf _ (witBase m hm ver q omitOpt skipCross 0) (witnessW m q i) (witnessV m q i)
    rw [rateOf_witBase_W_U, rateOf_witBase_W_Vi]; positivity
  | C i =>
    change 0 < rateOf _ (witBase m hm ver q omitOpt skipCross 0) (witnessV m q i) (witnessU m q) +
      rateOf _ (witBase m hm ver q omitOpt skipCross 0) (witnessV m q i) (witnessO m q)
    rw [rateOf_witBase_V_sum]; positivity
  | Mv i =>
    change 0 < rateOf _ (witBase m hm ver q omitOpt skipCross 0) (witnessW m q i) (witnessU m q) +
      rateOf _ (witBase m hm ver q omitOpt skipCross 0) (witnessW m q i) (witnessV m q i) *
      rateOf _ (witBase m hm ver q omitOpt skipCross 0) (witnessV m q i) (witnessO m q) *
      (rateOf _ (witBase m hm ver q omitOpt skipCross 0) (witnessU m q) (witnessO m q))⁻¹
    rw [rateOf_witBase_W_U, rateOf_witBase_W_Vi, rateOf_witBase_V_O, rateOf_witBase_UO]
    split_ifs <;> positivity

/-- Direct computation of the independent-`Y_i` partial derivative of `interSlotPoly` at `interBase`:
`(2i + 2)` times column `Sum.inl (.Y i)` of `augInterJac (witBase 0)` equals column `witREdge i`
of `witK0` (which is `witJ1 *ᵥ witXi i`). -/
theorem augInterJac_base_Y_col (i : witOptSet m hm ver q omitOpt skipCross)
    (α : parentSlots (witnessModel m hm ver q omitOpt skipCross)) :
    augInterJac m hm ver q omitOpt skipCross (witBase m hm ver q omitOpt skipCross 0) α
        (Sum.inl (.Y i)) * ((2 * i.1.1 + 2 : ℕ) : ℚ) =
      (witJ1 m hm ver q omitOpt skipCross).mulVec
        (witXi m hm ver q omitOpt skipCross i.1) α := by
  let M := witnessModel m hm ver q omitOpt skipCross
  -- Compute LHS via `DualNumber ℚ` perturbation in the single coordinate `.Y i`
  let eY : InterVar m hm ver q omitOpt skipCross → ℚ := Pi.single (.Y i) 1
  have hLHS : augInterJac m hm ver q omitOpt skipCross (witBase m hm ver q omitOpt skipCross 0) α
      (Sum.inl (.Y i)) =
      TrivSqZeroExt.snd (MvPolynomial.eval₂Hom (TrivSqZeroExt.inlHom ℚ ℚ)
        (dualVec (interBase m hm ver q omitOpt skipCross) eY)
        (interSlotPoly m hm ver q omitOpt skipCross α)) := by
    rw [snd_eval_dualVec, Finset.sum_eq_single (.Y i)]
    · simp [eY, augInterJac, interBase]
    · intro u _ hne; simp [eY, Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Evaluate `interBase` polynomials directly
  have hP_base : interP m hm ver q omitOpt skipCross (interBase m hm ver q omitOpt skipCross) =
      witP0 m q := by
    unfold interP witP0
    refine Finset.prod_congr rfl fun ℓ _ => ?_
    change Polynomial.X + Polynomial.C (rateOf M (witBase m hm ver q omitOpt skipCross 0)
      (witnessP m q ℓ) (chainNext m hm q ℓ)) = _
    rw [rateOf_witBase_P]
  have hQi_base : ∀ j : Fin m,
      interQi m hm ver q omitOpt skipCross (interBase m hm ver q omitOpt skipCross) j =
      (Polynomial.X + Polynomial.C ((2 * j.1 + 3 : ℕ) : ℚ)) *
      (Polynomial.X + Polynomial.C ((2 * j.1 + 4 : ℕ) : ℚ)) := by
    intro j
    unfold interQi
    change (Polynomial.X + Polynomial.C (rateOf M (witBase m hm ver q omitOpt skipCross 0)
        (witnessW m q j) (witnessU m q) +
      rateOf M (witBase m hm ver q omitOpt skipCross 0)
        (witnessW m q j) (witnessV m q j))) *
      (Polynomial.X + Polynomial.C (rateOf M (witBase m hm ver q omitOpt skipCross 0)
        (witnessV m q j) (witnessU m q) +
      rateOf M (witBase m hm ver q omitOpt skipCross 0)
        (witnessV m q j) (witnessO m q))) = _
    rw [rateOf_witBase_W_U, rateOf_witBase_W_Vi, rateOf_witBase_V_sum]
    have hB : (1 : ℚ) + ((2 * j.1 + 2 : ℕ) : ℚ) = ((2 * j.1 + 3 : ℕ) : ℚ) := by push_cast; ring
    rw [hB]
  have hprodQi_erase : ∀ j : Fin m,
      (∏ k ∈ Finset.univ.erase j,
        interQi m hm ver q omitOpt skipCross (interBase m hm ver q omitOpt skipCross) k) =
      witQBEx m j * witQCEx m j := by
    intro j
    simp_rw [hQi_base]
    rw [Finset.prod_mul_distrib]; rfl
  have h_a_base : interBase m hm ver q omitOpt skipCross .a = 1 := by
    change rateOf M (witBase m hm ver q omitOpt skipCross 0) (witnessU m q) (witnessO m q) = 1
    exact rateOf_witBase_UO m hm ver q omitOpt skipCross 0
  have h_f_base : ∀ j : Fin m, interBase m hm ver q omitOpt skipCross (.f j) = 2 := by
    intro j
    change (if 0 < j.1 then
      rateOf M (witBase m hm ver q omitOpt skipCross 0) (witnessO m q) (witnessW m q j)
      else rateOf M (witBase m hm ver q omitOpt skipCross 0) (witnessO m q) (branchStart m hm q)) = 2
    split_ifs with hj
    · exact rateOf_witBase_O_Wi m hm ver q omitOpt skipCross 0 j hj
    · exact rateOf_witBase_O_branchStart m hm ver q omitOpt skipCross 0
  let xD := dualVec (interBase m hm ver q omitOpt skipCross) eY
  have hxD_nonY : ∀ v : InterVar m hm ver q omitOpt skipCross, v ≠ .Y i →
      xD v = TrivSqZeroExt.inl (interBase m hm ver q omitOpt skipCross v) := by
    intro v hv; simp [xD, dualVec, eY, Pi.single_eq_of_ne hv]
  have hP_D : interP m hm ver q omitOpt skipCross xD =
      (witP0 m q).map (TrivSqZeroExt.inlHom ℚ ℚ) := by
    rw [← hP_base, interP_map]
    unfold interP; refine Finset.prod_congr rfl fun ℓ _ => ?_
    rw [hxD_nonY (.rho ℓ) (by simp)]; rfl
  have hQi_D : ∀ j : Fin m, interQi m hm ver q omitOpt skipCross xD j =
      (interQi m hm ver q omitOpt skipCross (interBase m hm ver q omitOpt skipCross) j).map
        (TrivSqZeroExt.inlHom ℚ ℚ) := by
    intro j; rw [interQi_map]; unfold interQi
    rw [hxD_nonY (.B j) (by simp), hxD_nonY (.C j) (by simp)]; rfl
  have hQ_D : interQ m hm ver q omitOpt skipCross xD =
      (interQ m hm ver q omitOpt skipCross (interBase m hm ver q omitOpt skipCross)).map
        (TrivSqZeroExt.inlHom ℚ ℚ) := by
    rw [interQ_map]; unfold interQ
    rw [hP_D, ← hP_base, interP_map]; congr 1
    refine Finset.prod_congr rfl fun j _ => by rw [hQi_D j, interQi_map]
  have hL_D : ∀ j : Fin m,
      polySnd (interL m hm ver q omitOpt skipCross xD j) = if j = i.1 then 1 else 0 := by
    intro j
    unfold interL interY
    rw [hxD_nonY (.Mv j) (by simp), hxD_nonY (.B j) (by simp), hxD_nonY (.C j) (by simp)]
    rw [map_add, polySnd_mul, polySnd_X, mul_zero, zero_add, polySnd_C,
      TrivSqZeroExt.snd_inl, map_zero, zero_mul, zero_add, polySnd_C]
    split_ifs with hj1 hj2 hj2
    · subst hj2
      simp only [TrivSqZeroExt.snd_add, DualNumber.snd_mul, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.snd_inl, mul_zero, zero_mul, add_zero, zero_add]
      have : xD (.Y ⟨i.1, hj1⟩) = TrivSqZeroExt.inl (interBase m hm ver q omitOpt skipCross (.Y i)) +
          TrivSqZeroExt.inr 1 := by simp [xD, dualVec, eY]
      rw [this]; simp
    · simp only [TrivSqZeroExt.snd_add, DualNumber.snd_mul, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.snd_inl, mul_zero, zero_mul, add_zero, zero_add]
      have hne : (InterVar.Y ⟨j, hj1⟩ : InterVar m hm ver q omitOpt skipCross) ≠ .Y i := fun h =>
        hj2 (congrArg Subtype.val (InterVar.Y.inj h))
      rw [hxD_nonY _ hne, TrivSqZeroExt.snd_inl, map_zero]
    · exact absurd (hj2 ▸ i.2) hj1
    · simp
  have hpolySnd_inl : ∀ p : Polynomial ℚ,
      polySnd (p.map (TrivSqZeroExt.inlHom ℚ ℚ)) = 0 := by
    intro p; apply Polynomial.ext; intro k; simp [Polynomial.coeff_map]
  have hpolyFst_inl : ∀ p : Polynomial ℚ,
      polyFst (p.map (TrivSqZeroExt.inlHom ℚ ℚ)) = p := by
    intro p; apply Polynomial.ext; intro k; simp [Polynomial.coeff_map]
  -- Evaluate `polySnd` of `interNU`, `interNW`, `interD` at `xD`
  have hNU_snd : polySnd (interNU m hm ver q omitOpt skipCross xD) = 0 := by
    have : interNU m hm ver q omitOpt skipCross xD =
        (interNU m hm ver q omitOpt skipCross (interBase m hm ver q omitOpt skipCross)).map
          (TrivSqZeroExt.inlHom ℚ ℚ) := by
      rw [interNU_map]; unfold interNU
      rw [hxD_nonY .a (by simp), hQ_D, interQ_map]; rfl
    rw [this, hpolySnd_inl]
  have hNW_snd : ∀ j : Fin m, polySnd (interNW m hm ver q omitOpt skipCross xD j) =
      if j = i.1 then witQ0ExBC m q j else 0 := by
    intro j
    unfold interNW
    have hrest : interP m hm ver q omitOpt skipCross xD *
        ∏ k ∈ Finset.univ.erase j, interQi m hm ver q omitOpt skipCross xD k =
        (witQ0ExBC m q j).map (TrivSqZeroExt.inlHom ℚ ℚ) := by
      have hpr : (∏ k ∈ Finset.univ.erase j, interQi m hm ver q omitOpt skipCross xD k) =
          (∏ k ∈ Finset.univ.erase j, interQi m hm ver q omitOpt skipCross
            (interBase m hm ver q omitOpt skipCross) k).map (TrivSqZeroExt.inlHom ℚ ℚ) := by
        rw [← Polynomial.coe_mapRingHom, map_prod]
        exact Finset.prod_congr rfl fun k _ => hQi_D k
      rw [hP_D, hpr, hprodQi_erase j, ← Polynomial.map_mul]; unfold witQ0ExBC; rw [mul_assoc]
    rw [hxD_nonY .a (by simp), h_a_base, hrest, TrivSqZeroExt.inl_one, map_one, one_mul,
      polySnd_mul, hpolySnd_inl, mul_zero, zero_add, hpolyFst_inl, hL_D j]
    split_ifs <;> simp
  have hD_snd : polySnd (interD m hm ver q omitOpt skipCross xD) =
      if i.1.1 = 0 then
        -Polynomial.C (2 * (witP0 m q).eval 0) * (witQBEx m ⟨0, hm⟩ * witQCEx m ⟨0, hm⟩)
      else
        -Polynomial.C 2 * witQ0ExBC m q i.1 := by
    unfold interD
    rw [map_sub, map_sub]
    have ht1 : polySnd (((Polynomial.X + Polynomial.C (xD .a + xD .h)) *
        (Polynomial.X + Polynomial.C (interR m hm ver q omitOpt skipCross xD)) -
        Polynomial.C (xD .a * interG m hm ver q omitOpt skipCross xD)) *
        interQ m hm ver q omitOpt skipCross xD) = 0 := by
      have hG : interG m hm ver q omitOpt skipCross xD =
          TrivSqZeroExt.inl (interG m hm ver q omitOpt skipCross
            (interBase m hm ver q omitOpt skipCross)) := by
        cases ver with
        | A => simp [interG]
        | B => exact hxD_nonY (.g ⟨0, Nat.zero_lt_one⟩) (by simp)
      have hR : interR m hm ver q omitOpt skipCross xD =
          TrivSqZeroExt.inl (interR m hm ver q omitOpt skipCross
            (interBase m hm ver q omitOpt skipCross)) := by
        unfold interR; rw [hG, TrivSqZeroExt.inl_add]
        congr 1
        rw [← TrivSqZeroExt.inlHom_apply, map_sum]
        exact Finset.sum_congr rfl fun j _ => hxD_nonY (.f j) (by simp)
      rw [hxD_nonY .a (by simp), hxD_nonY .h (by simp), hG, hR, hQ_D]
      have : ((Polynomial.X + Polynomial.C (TrivSqZeroExt.inl (interBase m hm ver q omitOpt skipCross .a) +
          TrivSqZeroExt.inl (interBase m hm ver q omitOpt skipCross .h))) *
          (Polynomial.X + Polynomial.C (TrivSqZeroExt.inl (interR m hm ver q omitOpt skipCross
            (interBase m hm ver q omitOpt skipCross)))) -
          Polynomial.C (TrivSqZeroExt.inl (interBase m hm ver q omitOpt skipCross .a) *
            TrivSqZeroExt.inl (interG m hm ver q omitOpt skipCross
              (interBase m hm ver q omitOpt skipCross)))) *
          (interQ m hm ver q omitOpt skipCross (interBase m hm ver q omitOpt skipCross)).map
            (TrivSqZeroExt.inlHom ℚ ℚ) =
          (((Polynomial.X + Polynomial.C (interBase m hm ver q omitOpt skipCross .a +
            interBase m hm ver q omitOpt skipCross .h)) *
            (Polynomial.X + Polynomial.C (interR m hm ver q omitOpt skipCross
              (interBase m hm ver q omitOpt skipCross))) -
            Polynomial.C (interBase m hm ver q omitOpt skipCross .a *
              interG m hm ver q omitOpt skipCross (interBase m hm ver q omitOpt skipCross))) *
            interQ m hm ver q omitOpt skipCross (interBase m hm ver q omitOpt skipCross)).map
            (TrivSqZeroExt.inlHom ℚ ℚ) := by
        simp [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add]
      rw [this, hpolySnd_inl]
    have ht2 : polySnd (Polynomial.C (xD .a * xD (.f ⟨0, hm⟩) *
          (interP m hm ver q omitOpt skipCross xD).eval 0) *
        interL m hm ver q omitOpt skipCross xD ⟨0, hm⟩ *
        ∏ j ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m), interQi m hm ver q omitOpt skipCross xD j) =
        if i.1.1 = 0 then
          Polynomial.C (2 * (witP0 m q).eval 0) * (witQBEx m ⟨0, hm⟩ * witQCEx m ⟨0, hm⟩)
        else 0 := by
      have hpr : (∏ j ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m),
            interQi m hm ver q omitOpt skipCross xD j) =
          (witQBEx m ⟨0, hm⟩ * witQCEx m ⟨0, hm⟩).map (TrivSqZeroExt.inlHom ℚ ℚ) := by
        rw [← hprodQi_erase ⟨0, hm⟩, ← Polynomial.coe_mapRingHom, map_prod]
        exact Finset.prod_congr rfl fun j _ => hQi_D j
      have hc : xD .a * xD (.f ⟨0, hm⟩) * (interP m hm ver q omitOpt skipCross xD).eval 0 =
          TrivSqZeroExt.inl (2 * (witP0 m q).eval 0) := by
        rw [hxD_nonY .a (by simp), hxD_nonY (.f ⟨0, hm⟩) (by simp), h_a_base, h_f_base, hP_D]
        have hev0 : Polynomial.eval (0 : DualNumber ℚ) ((witP0 m q).map (TrivSqZeroExt.inlHom ℚ ℚ)) =
            TrivSqZeroExt.inl ((witP0 m q).eval 0) := by
          rw [← map_zero (TrivSqZeroExt.inlHom ℚ ℚ), Polynomial.eval_map_apply]
          rfl
        rw [hev0, TrivSqZeroExt.inl_one, one_mul, ← TrivSqZeroExt.inlHom_apply,
          ← TrivSqZeroExt.inlHom_apply, ← map_mul, TrivSqZeroExt.inlHom_apply]
      rw [hc, hpr, mul_assoc, polySnd_mul, polySnd_C, TrivSqZeroExt.snd_inl, map_zero, zero_mul,
        add_zero, polyFst_C, TrivSqZeroExt.fst_inl, polySnd_mul, hpolySnd_inl, mul_zero, zero_add,
        hpolyFst_inl, hL_D ⟨0, hm⟩]
      by_cases hi0 : i.1.1 = 0
      · have heq : (⟨0, hm⟩ : Fin m) = i.1 := Fin.ext hi0.symm
        simp [hi0, heq]
      · have hne : (⟨0, hm⟩ : Fin m) ≠ i.1 := fun h => hi0 (congrArg Fin.val h).symm
        simp [hi0, hne]
    have ht3 : polySnd (∑ j ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m),
        Polynomial.C (xD .a * xD (.f j)) * interL m hm ver q omitOpt skipCross xD j *
        (interP m hm ver q omitOpt skipCross xD *
          ∏ k ∈ Finset.univ.erase j, interQi m hm ver q omitOpt skipCross xD k)) =
        if i.1.1 = 0 then 0 else Polynomial.C 2 * witQ0ExBC m q i.1 := by
      rw [polySnd_finset_sum]
      have hterm : ∀ j ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m),
          polySnd (Polynomial.C (xD .a * xD (.f j)) * interL m hm ver q omitOpt skipCross xD j *
            (interP m hm ver q omitOpt skipCross xD *
              ∏ k ∈ Finset.univ.erase j, interQi m hm ver q omitOpt skipCross xD k)) =
          if j = i.1 then Polynomial.C 2 * witQ0ExBC m q j else 0 := by
        intro j _
        have hrest : interP m hm ver q omitOpt skipCross xD *
            ∏ k ∈ Finset.univ.erase j, interQi m hm ver q omitOpt skipCross xD k =
            (witQ0ExBC m q j).map (TrivSqZeroExt.inlHom ℚ ℚ) := by
          have hpr : (∏ k ∈ Finset.univ.erase j, interQi m hm ver q omitOpt skipCross xD k) =
              (∏ k ∈ Finset.univ.erase j, interQi m hm ver q omitOpt skipCross
                (interBase m hm ver q omitOpt skipCross) k).map (TrivSqZeroExt.inlHom ℚ ℚ) := by
            rw [← Polynomial.coe_mapRingHom, map_prod]
            exact Finset.prod_congr rfl fun k _ => hQi_D k
          rw [hP_D, hpr, hprodQi_erase j, ← Polynomial.map_mul]; unfold witQ0ExBC; rw [mul_assoc]
        have hc : xD .a * xD (.f j) = TrivSqZeroExt.inl 2 := by
          rw [hxD_nonY .a (by simp), hxD_nonY (.f j) (by simp), h_a_base, h_f_base,
            TrivSqZeroExt.inl_one, one_mul]
        rw [hc, hrest, mul_assoc, polySnd_mul, polySnd_C, TrivSqZeroExt.snd_inl, map_zero,
          zero_mul, add_zero, polyFst_C, TrivSqZeroExt.fst_inl, polySnd_mul, hpolySnd_inl,
          mul_zero, zero_add, hpolyFst_inl, hL_D j]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl hterm]
      by_cases hi0 : i.1.1 = 0
      · rw [ite_eq_left hi0]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjne : j ≠ i.1 := fun heq => (Finset.mem_erase.1 hj).1 (heq.trans (Fin.ext hi0))
        rw [ite_eq_right hjne]
      · rw [ite_eq_right hi0, Finset.sum_eq_single i.1]
        · rw [ite_eq_left rfl]
        · intro j _ hjne; rw [ite_eq_right hjne]
        · intro hnot; exfalso; apply hnot
          exact Finset.mem_erase.2 ⟨fun h0 => hi0 (congrArg Fin.val h0), Finset.mem_univ _⟩
    rw [ht1, ht2, ht3]
    split_ifs <;> ring
  -- Compare with `witJ1 *ᵥ witXi i.1` using `witJ0_mulVec_witXi` and `polySnd_witXi` at `h = 1`
  have hRHS : (witJ1 m hm ver q omitOpt skipCross).mulVec
      (witXi m hm ver q omitOpt skipCross i.1) α =
      ∑ v : Option M.edges, MvPolynomial.eval (witBase m hm ver q omitOpt skipCross 1)
        (MvPolynomial.pderiv v (slotPoly M α.1)) * witXi m hm ver q omitOpt skipCross i.1 v := by
    rw [witJ1, Matrix.sub_mulVec, Pi.sub_apply,
      witJ0_mulVec_witXi m hm ver q omitOpt skipCross i.1 i.2, Pi.zero_apply, sub_zero]
    rfl
  obtain ⟨hNU_xi, hNW_xi, hD_xi⟩ := polySnd_witXi m hm ver q omitOpt skipCross i.1 i.2 1
  rw [hLHS, hRHS]
  unfold interSlotPoly
  rw [eval₂Hom_interSlotPolyRaw]
  rcases α with ⟨⟨o, k⟩, hα⟩
  cases o with
  | none =>
    dsimp only
    rw [← polySnd_coeff, hD_snd, ← polySnd_denomPoly_coeff M (witBase m hm ver q omitOpt skipCross 1)
      (witXi m hm ver q omitOpt skipCross i.1) k, hD_xi]
    split_ifs with hi0
    · simp only [hi0, mul_zero, zero_add, Nat.cast_ofNat, mul_one, neg_mul,
        Polynomial.coeff_neg, Polynomial.coeff_C_mul]
      ring
    · simp only [mul_one, neg_mul, Polynomial.coeff_neg, Polynomial.coeff_C_mul]
      ring
  | some u =>
    dsimp only
    rw [← polySnd_numPoly_coeff M (witBase m hm ver q omitOpt skipCross 1)
      (witXi m hm ver q omitOpt skipCross i.1) u k]
    split_ifs with hu
    · rw [← polySnd_coeff, hNU_snd, hu, hNU_xi]; simp
    · let j := inputBranchIdx m hm ver q omitOpt skipCross u hu
      have hj_eq : witnessW m q j = u.1 :=
        (inputBranchIdx_spec m hm ver q omitOpt skipCross u hu).2
      rw [← polySnd_coeff, hNW_snd j, ← hj_eq, hNW_xi j]
      split_ifs with hji
      · rw [hji]; simp only [one_mul, Polynomial.coeff_C_mul]; ring
      · simp

/-- Explicit square change-of-basis matrix `witCoordTrans : Matrix (InterVar ⊕ WitCrossEdge)
(Option M.edges) ℚ` connecting `augInterJac (witBase 0)` to `witK0`:
on every column `v ∉ witOptCols` it agrees with `fromBlocks (coordJac (witBase 0)) 0 0 1`, while on
column `witREdge i` (`i ∈ witOptSet`) it places `(2i + 2)` in row `Sum.inl (.Y i)`. -/
noncomputable def witCoordTrans :
    Matrix (InterVar m hm ver q omitOpt skipCross ⊕ WitCrossEdge m hm ver q omitOpt skipCross)
      (Option (witnessModel m hm ver q omitOpt skipCross).edges) ℚ :=
  fun r c =>
    if hc : ∃ i ∈ witOptSet m hm ver q omitOpt skipCross, c = witREdge m hm ver q omitOpt skipCross i
    then
      if r = Sum.inl (.Y ⟨Classical.choose hc, (Classical.choose_spec hc).1⟩) then
        ((2 * (Classical.choose hc).1 + 2 : ℕ) : ℚ)
      else 0
    else
      Matrix.fromBlocks (coordJac m hm ver q omitOpt skipCross
        (witBase m hm ver q omitOpt skipCross 0)) 0 0 1
        r ((paramEquiv m hm ver q omitOpt skipCross).symm c)

/-- **Exact identification `augInterJac (witBase 0) * witCoordTrans = witK0`:**
every non-`witOptCols` column of `witK0` is the chain-rule image of `augInterJac (witBase 0)`
through `fromBlocks (coordJac (witBase 0)) 0 0 1`, and every `witREdge i` column (`i ∈ witOptSet`)
of `witK0` is `(2i + 2)` times the independent-`Y_i` column of `augInterJac (witBase 0)`. -/
theorem witK0_eq_augInterJac_mul_witCoordTrans :
    augInterJac m hm ver q omitOpt skipCross (witBase m hm ver q omitOpt skipCross 0) *
      witCoordTrans m hm ver q omitOpt skipCross =
    witK0 m hm ver q omitOpt skipCross := by
  have hfac := parentJacobian_zeroCross_factorization m hm ver q omitOpt skipCross
    (witBase m hm ver q omitOpt skipCross 0)
    (witBase_isZeroCross m hm ver q omitOpt skipCross 0)
    (by rw [rateOf_witBase_UO]; exact one_ne_zero)
  apply Matrix.ext; intro α c
  by_cases hc : ∃ i ∈ witOptSet m hm ver q omitOpt skipCross,
      c = witREdge m hm ver q omitOpt skipCross i
  · let i₀ : witOptSet m hm ver q omitOpt skipCross :=
      ⟨Classical.choose hc, (Classical.choose_spec hc).1⟩
    have hc_val : (witK0 m hm ver q omitOpt skipCross) α c =
        (witJ1 m hm ver q omitOpt skipCross).mulVec
          (witXi m hm ver q omitOpt skipCross i₀.1) α := by
      unfold witK0; rw [dite_eq_left hc]
    rw [hc_val, Matrix.mul_apply]
    rw [Finset.sum_eq_single (Sum.inl (.Y i₀))]
    · simp only [witCoordTrans, dite_eq_left hc, i₀, ite_true]
      exact augInterJac_base_Y_col m hm ver q omitOpt skipCross i₀ α
    · intro r _ hne
      dsimp only [i₀] at hne
      simp only [witCoordTrans, dite_eq_left hc, ite_eq_right hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hc_val : (witK0 m hm ver q omitOpt skipCross) α c =
        witJ0 m hm ver q omitOpt skipCross α c := by
      unfold witK0; rw [dite_eq_right hc]
    rw [hc_val, Matrix.mul_apply]
    have hsum : (∑ r, augInterJac m hm ver q omitOpt skipCross
          (witBase m hm ver q omitOpt skipCross 0) α r *
          witCoordTrans m hm ver q omitOpt skipCross r c) =
        (augInterJac m hm ver q omitOpt skipCross (witBase m hm ver q omitOpt skipCross 0) *
          Matrix.fromBlocks (coordJac m hm ver q omitOpt skipCross
            (witBase m hm ver q omitOpt skipCross 0)) 0 0
            (1 : Matrix (WitCrossEdge m hm ver q omitOpt skipCross)
              (WitCrossEdge m hm ver q omitOpt skipCross) ℚ))
          α ((paramEquiv m hm ver q omitOpt skipCross).symm c) := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [witCoordTrans, dite_eq_right hc]
    rw [hsum, ← hfac]
    simp only [Matrix.submatrix_apply, id_eq, Equiv.apply_symm_apply, Matrix.map_apply,
      witJ0, MvPolynomial.aeval_eq_eval]

/-- **Injectivity of the augmented intermediate differential at `(h = 0, Y = 0)`:**
both the intermediate independent-`Y` columns of equation `(2)` and the appended actual cross-edge
derivative columns at `witBase 0` are jointly linearly independent (full column rank `p`), and the
basis-change matrix `witCoordTrans` is invertible. -/
theorem augInterJac_base_mulVec_inj :
    (∀ v, (augInterJac m hm ver q omitOpt skipCross
      (witBase m hm ver q omitOpt skipCross 0)).mulVec v = 0 → v = 0) ∧
    (∀ w, (witCoordTrans m hm ver q omitOpt skipCross).mulVec w = 0 → w = 0) := by
  let A := augInterJac m hm ver q omitOpt skipCross (witBase m hm ver q omitOpt skipCross 0)
  let T := witCoordTrans m hm ver q omitOpt skipCross
  have hAT : A * T = witK0 m hm ver q omitOpt skipCross :=
    witK0_eq_augInterJac_mul_witCoordTrans m hm ver q omitOpt skipCross
  have hT_inj : ∀ w, T.mulVec w = 0 → w = 0 := by
    intro w hw
    apply witK0_mulVec_inj m hm ver q omitOpt skipCross w
    rw [← hAT, ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_zero]
  have hfin : Module.finrank ℚ (Option (witnessModel m hm ver q omitOpt skipCross).edges → ℚ) =
      Module.finrank ℚ ((InterVar m hm ver q omitOpt skipCross ⊕
        WitCrossEdge m hm ver q omitOpt skipCross) → ℚ) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_congr (paramEquiv m hm ver q omitOpt skipCross)]
  have hkerT : LinearMap.ker (Matrix.toLin' T) = ⊥ :=
    LinearMap.ker_eq_bot'.mpr hT_inj
  have hrngT : LinearMap.range (Matrix.toLin' T) = ⊤ :=
    (LinearMap.ker_eq_bot_iff_range_eq_top_of_finrank_eq_finrank hfin).1 hkerT
  refine ⟨fun v hv => ?_, hT_inj⟩
  have hv_mem : v ∈ LinearMap.range (Matrix.toLin' T) := hrngT ▸ Submodule.mem_top
  obtain ⟨w, hw⟩ := hv_mem
  have hw0 : w = 0 := by
    apply witK0_mulVec_inj m hm ver q omitOpt skipCross w
    rw [← hAT, ← Matrix.mulVec_mulVec]
    change A.mulVec (Matrix.toLin' T w) = 0
    rw [hw, hv]
  rw [← hw, hw0, map_zero]

/-- **Injectivity of the intermediate differential alone at `interBase` (`h = 0, Y = 0`):**
the Jacobian matrix of `interSlotPoly` evaluated at `interBase` has trivial right kernel, hence
full column rank `Fintype.card (InterVar ...)`. -/
theorem interJac_base_rank :
    ((polyJac (interSlotPoly m hm ver q omitOpt skipCross)).map
      (MvPolynomial.eval (interBase m hm ver q omitOpt skipCross))).rank =
    Fintype.card (InterVar m hm ver q omitOpt skipCross) := by
  let J := (polyJac (interSlotPoly m hm ver q omitOpt skipCross)).map
    (MvPolynomial.eval (interBase m hm ver q omitOpt skipCross))
  have hker : ∀ v : InterVar m hm ver q omitOpt skipCross → ℚ, J.mulVec v = 0 → v = 0 := by
    intro v hv
    let v' : InterVar m hm ver q omitOpt skipCross ⊕ WitCrossEdge m hm ver q omitOpt skipCross → ℚ :=
      Sum.elim v 0
    have hv' : (augInterJac m hm ver q omitOpt skipCross
        (witBase m hm ver q omitOpt skipCross 0)).mulVec v' = 0 := by
      funext α
      have hα := congrFun hv α
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, v', Sum.elim_inl, Sum.elim_inr,
        Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
      simpa only [Matrix.mulVec, dotProduct, J, Matrix.map_apply, polyJac, augInterJac,
        interBase, MvPolynomial.aeval_eq_eval, Pi.zero_apply] using hα
    have hv'0 := (augInterJac_base_mulVec_inj m hm ver q omitOpt skipCross).1 v' hv'
    funext u
    exact congrFun hv'0 (Sum.inl u)
  have hkerbot : LinearMap.ker (Matrix.toLin' J) = ⊥ := LinearMap.ker_eq_bot'.mpr hker
  rw [Matrix.rank]
  change Module.finrank ℚ (LinearMap.range (Matrix.toLin' J)) = _
  have h := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' J)
  rw [hkerbot, finrank_bot, add_zero, Module.finrank_fintype_fun_eq_card] at h
  exact h

/-! ### 7. Generic open-dense differential injectivity and local real-analytic recovery at `(h = 0, Y = 0)` -/

/-- **Generic differential injectivity and local real-analytic recovery of the independent-`Y` map
(`sources/proof.md` §4):**
on an open dense subset `U` of the strictly positive base orthant `PosOrthant (InterBaseVar ...)`,
at every point `x₀ = embedZeroHY z` (`h = 0`, `Y = 0`, all remaining coordinates positive):
1. The differential `fderiv ℝ (interMapReal ...) x₀` is injective (full column rank `|InterVar|`).
2. `interMapReal` admits a real-analytic local left inverse `R` at `interMapReal x₀` satisfying
   `∀ᶠ x in 𝓝 x₀, R (interMapReal x) = x`. -/
theorem interMapReal_generic_local_analytic_recovery :
    ∃ U : Set (InterBaseVar m ver q → ℝ),
      IsOpen U ∧
      U ⊆ PosOrthant (InterBaseVar m ver q) ∧
      PosOrthant (InterBaseVar m ver q) ⊆ closure U ∧
      ∀ z ∈ U,
        let x₀ := embedZeroHY m hm ver q omitOpt skipCross z
        ((polyJac (interSlotPoly m hm ver q omitOpt skipCross)).map
          (MvPolynomial.aeval x₀)).rank =
          Fintype.card (InterVar m hm ver q omitOpt skipCross) ∧
        LinearMap.ker (fderiv ℝ (interMapReal m hm ver q omitOpt skipCross) x₀).toLinearMap = ⊥ ∧
        ∃ R : (parentSlots (witnessModel m hm ver q omitOpt skipCross) → ℝ) →
            (InterVar m hm ver q omitOpt skipCross → ℝ),
          AnalyticAt ℝ R (interMapReal m hm ver q omitOpt skipCross x₀) ∧
          ∀ᶠ x in 𝓝 x₀, R (interMapReal m hm ver q omitOpt skipCross x) = x := by
  let F := interSlotPoly m hm ver q omitOpt skipCross
  let JQ := (polyJac F).map (MvPolynomial.eval (interBase m hm ver q omitOpt skipCross))
  have hrankQ : JQ.rank = Fintype.card (InterVar m hm ver q omitOpt skipCross) :=
    interJac_base_rank m hm ver q omitOpt skipCross
  -- Extract a square `|InterVar| × |InterVar|` minor of `polyJac F` nonvanishing at `interBase`
  obtain ⟨rs, cs, hdetQ⟩ := matrix_exists_submatrix_det_ne_zero_of_rank_eq hrankQ
  have hcs_inj : Function.Injective cs := by
    intro a b hab
    by_contra hne
    exact hdetQ (Matrix.det_zero_of_column_eq hne fun k => by
      simp only [Matrix.submatrix_apply, hab])
  have hcs_surj : Function.Surjective cs :=
    (Finite.injective_iff_surjective_of_equiv
      (Fintype.equivOfCardEq (Fintype.card_fin _))).mp hcs_inj
  let eCol : Fin (Fintype.card (InterVar m hm ver q omitOpt skipCross)) ≃
      InterVar m hm ver q omitOpt skipCross := Equiv.ofBijective cs ⟨hcs_inj, hcs_surj⟩
  let Pfull : MvPolynomial (InterVar m hm ver q omitOpt skipCross) ℚ :=
    ((polyJac F).submatrix rs cs).det
  -- Restrict `Pfull` to the `(h = 0, Y = 0)` slice `InterBaseVar`
  let sliceHom : MvPolynomial (InterVar m hm ver q omitOpt skipCross) ℚ →+*
      MvPolynomial (InterBaseVar m ver q) ℚ :=
    MvPolynomial.eval₂Hom MvPolynomial.C
      (embedZeroHY m hm ver q omitOpt skipCross MvPolynomial.X)
  let Pslice : MvPolynomial (InterBaseVar m ver q) ℚ := sliceHom Pfull
  have hslice_eval : ∀ (z : InterBaseVar m ver q → ℚ),
      MvPolynomial.eval z Pslice =
        MvPolynomial.eval (embedZeroHY m hm ver q omitOpt skipCross z) Pfull := by
    intro z
    have hc : (MvPolynomial.eval z).comp sliceHom =
        MvPolynomial.eval (embedZeroHY m hm ver q omitOpt skipCross z) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [sliceHom]
      · intro v; cases v <;> simp [sliceHom, embedZeroHY]
    exact RingHom.congr_fun hc Pfull
  have hslice_aeval : ∀ (z : InterBaseVar m ver q → ℝ),
      MvPolynomial.aeval z Pslice =
        MvPolynomial.aeval (embedZeroHY m hm ver q omitOpt skipCross z) Pfull := by
    intro z
    have hc : (MvPolynomial.aeval z).toRingHom.comp sliceHom =
        (MvPolynomial.aeval (embedZeroHY m hm ver q omitOpt skipCross z)).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [sliceHom]
      · intro v; cases v <;> simp [sliceHom, embedZeroHY]
    exact RingHom.congr_fun hc Pfull
  have hPslice_ne : Pslice ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval (interBaseSlice m hm ver q omitOpt skipCross)) h0
    rw [map_zero, hslice_eval, ← interBase_eq_embedZeroHY] at hev
    have hdet_eq : MvPolynomial.eval (interBase m hm ver q omitOpt skipCross) Pfull =
        (JQ.submatrix rs cs).det := by
      change (MvPolynomial.eval (interBase m hm ver q omitOpt skipCross))
        (((polyJac F).submatrix rs cs).det) = _
      rw [RingHom.map_det]
      congr 1
    exact hdetQ (hdet_eq ▸ hev)
  let U : Set (InterBaseVar m ver q → ℝ) :=
    { z ∈ PosOrthant (InterBaseVar m ver q) | MvPolynomial.aeval z Pslice ≠ 0 }
  refine ⟨U, ?_, fun _ hz => hz.1, ?_, ?_⟩
  · exact isOpen_posOrthant.inter
      (isOpen_ne_fun (continuous_aeval Pslice) continuous_const)
  · exact subset_closure_aeval_ne_zero hPslice_ne isOpen_posOrthant
  · intro z hz
    let x₀ := embedZeroHY m hm ver q omitOpt skipCross z
    have hdet_z : (((polyJac F).map (MvPolynomial.aeval x₀)).submatrix rs cs).det ≠ 0 := by
      have heq : (((polyJac F).map (MvPolynomial.aeval x₀)).submatrix rs cs).det =
          MvPolynomial.aeval z Pslice := by
        rw [hslice_aeval z]
        change _ = (MvPolynomial.aeval x₀).toRingHom (((polyJac F).submatrix rs cs).det)
        rw [RingHom.map_det]
        congr 1
      rw [heq]; exact hz.2
    have hrank_z : ((polyJac F).map (MvPolynomial.aeval x₀)).rank =
        Fintype.card (InterVar m hm ver q omitOpt skipCross) := by
      have hle : ((polyJac F).map (MvPolynomial.aeval x₀)).rank ≤
          Fintype.card (InterVar m hm ver q omitOpt skipCross) := by
        rw [Matrix.rank]
        exact (LinearMap.finrank_range_le _).trans (by rw [Module.finrank_fintype_fun_eq_card])
      have hge : Fintype.card (InterVar m hm ver q omitOpt skipCross) ≤
          ((polyJac F).map (MvPolynomial.aeval x₀)).rank := by
        simpa [Fintype.card_fin] using
          matrix_card_le_rank_of_det_ne_zero ((polyJac F).map (MvPolynomial.aeval x₀)) rs cs hdet_z
      omega
    obtain ⟨hker, R, hRan, hRinv⟩ := exists_analytic_left_inverse F x₀ hrank_z
    exact ⟨hrank_z, hker, R, hRan, hRinv⟩

end InterY

end LeakRemovalRange
