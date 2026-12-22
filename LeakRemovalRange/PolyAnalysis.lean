/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LeakRemovalRange.Defs
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Real evaluation of rational polynomial maps

Continuity, real-analyticity and strict differentiability of `x ↦ aeval x P` for
`P : MvPolynomial σ ℚ` on `σ → ℝ`; nonvanishing of nonzero polynomials on open sets;
and polynomial divided differences.
-/

@[expose] public section

open scoped Topology

namespace LeakRemovalRange

variable {σ ι : Type*}

/-- Real evaluation of a finite vector of rational polynomials. -/
noncomputable def polyMap (F : ι → MvPolynomial σ ℚ) (x : σ → ℝ) : ι → ℝ :=
  fun i => MvPolynomial.aeval x (F i)

/-- Symbolic Jacobian `(i, v) ↦ ∂ F_i / ∂ v` of a vector of rational polynomials. -/
noncomputable def polyJac [DecidableEq σ] (F : ι → MvPolynomial σ ℚ) :
    Matrix ι σ (MvPolynomial σ ℚ) :=
  fun i v => MvPolynomial.pderiv v (F i)

theorem parentMapReal_eq_polyMap {n : ℕ} (M : LCM n) :
    parentMapReal M = polyMap (fun α : parentSlots M => slotPoly M α.1) :=
  rfl

theorem leaklessMapReal_eq_polyMap {n : ℕ} (M : LCM n) :
    leaklessMapReal M = polyMap (fun α : parentSlots M => setLeakZero M (slotPoly M α.1)) :=
  rfl

theorem parentJacobian_eq_polyJac {n : ℕ} (M : LCM n) :
    parentJacobian M = polyJac (fun α : parentSlots M => slotPoly M α.1) :=
  rfl

theorem leaklessJacobian_eq_polyJac {n : ℕ} (M : LCM n) :
    leaklessJacobian M = polyJac (fun α : parentSlots M => setLeakZero M (slotPoly M α.1)) :=
  rfl

variable [Fintype σ]

theorem isOpen_posOrthant : IsOpen (PosOrthant σ) := by
  have heq : PosOrthant σ = ⋂ i : σ, {x : σ → ℝ | 0 < x i} := by
    ext x; simp [PosOrthant]
  rw [heq]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)

theorem continuous_aeval (P : MvPolynomial σ ℚ) :
    Continuous fun x : σ → ℝ => MvPolynomial.aeval x P := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  exact (AnalyticAt.aeval_mvPolynomial (f := id)
    (fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ => ℝ) i).analyticAt x)
    P).continuousAt

theorem analyticAt_aeval (P : MvPolynomial σ ℚ) (x : σ → ℝ) :
    AnalyticAt ℝ (fun y : σ → ℝ => MvPolynomial.aeval y P) x := by
  exact AnalyticAt.aeval_mvPolynomial (f := id)
    (fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ => ℝ) i).analyticAt x) P

theorem hasStrictFDerivAt_aeval [DecidableEq σ] (P : MvPolynomial σ ℚ) (x : σ → ℝ) :
    HasStrictFDerivAt (fun y : σ → ℝ => MvPolynomial.aeval y P)
      (∑ v : σ, MvPolynomial.aeval x (MvPolynomial.pderiv v P) •
        (ContinuousLinearMap.proj v : (σ → ℝ) →L[ℝ] ℝ)) x := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have hzero : (∑ i : σ, MvPolynomial.aeval x (MvPolynomial.pderiv i (MvPolynomial.C a)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ => ℝ) i) = 0 := by
      simp
    rw [hzero]
    simpa [MvPolynomial.aeval_C] using
      (hasStrictFDerivAt_const (algebraMap ℚ ℝ a) x : HasStrictFDerivAt
        (fun _ : σ → ℝ => algebraMap ℚ ℝ a) (0 : (σ → ℝ) →L[ℝ] ℝ) x)
  | add p q hp hq =>
    have hadd : (∑ i : σ, MvPolynomial.aeval x (MvPolynomial.pderiv i (p + q)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ => ℝ) i) =
      (∑ i : σ, MvPolynomial.aeval x (MvPolynomial.pderiv i p) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ => ℝ) i) +
      (∑ i : σ, MvPolynomial.aeval x (MvPolynomial.pderiv i q) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ => ℝ) i) := by
      simp only [map_add, add_smul, Finset.sum_add_distrib]
    have hfn : (fun y : σ → ℝ => MvPolynomial.aeval y (p + q)) =
        (fun y => MvPolynomial.aeval y p) + (fun y => MvPolynomial.aeval y q) :=
      funext fun y => map_add (MvPolynomial.aeval y) p q
    rw [hadd, hfn]
    exact hp.add hq
  | mul_X p j hp =>
    have hX : HasStrictFDerivAt (fun y : σ → ℝ => y j)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ => ℝ) j) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ => ℝ) j).hasStrictFDerivAt
    have hmul := HasStrictFDerivAt.mul hp hX
    have heq : (MvPolynomial.aeval x p •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ => ℝ) j +
        x j • ∑ i : σ, MvPolynomial.aeval x (MvPolynomial.pderiv i p) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ => ℝ) i) =
      ∑ i : σ, MvPolynomial.aeval x (MvPolynomial.pderiv i (p * MvPolynomial.X j)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ => ℝ) i := by
      refine ContinuousLinearMap.ext fun w => ?_
      simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
        MvPolynomial.pderiv_mul, map_add, map_mul, MvPolynomial.aeval_X, add_mul,
        Finset.sum_add_distrib, Finset.mul_sum]
      have h1 : (∑ i : σ, MvPolynomial.aeval x p *
          MvPolynomial.aeval x (MvPolynomial.pderiv i (MvPolynomial.X j : MvPolynomial σ ℚ)) *
            w i) = MvPolynomial.aeval x p * w j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij
          rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hij)]
          simp
        · intro h; exact (h (Finset.mem_univ j)).elim
      rw [h1, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hfn : (fun y : σ → ℝ => MvPolynomial.aeval y (p * MvPolynomial.X j)) =
        (fun y => MvPolynomial.aeval y p) * (fun y => y j) :=
      funext fun y => by simp [map_mul, MvPolynomial.aeval_X]
    rw [← heq, hfn]
    exact hmul

variable [Fintype ι]

omit [Fintype ι] in
theorem continuous_polyMap (F : ι → MvPolynomial σ ℚ) : Continuous (polyMap F) := by
  unfold polyMap
  exact continuous_pi fun i => continuous_aeval (F i)

theorem analyticAt_polyMap (F : ι → MvPolynomial σ ℚ) (x : σ → ℝ) :
    AnalyticAt ℝ (polyMap F) x := by
  unfold polyMap
  exact AnalyticAt.pi (f := fun i (y : σ → ℝ) => MvPolynomial.aeval y (F i))
    fun i => analyticAt_aeval (F i) x

omit [Fintype ι] in
theorem hasStrictFDerivAt_polyMap [DecidableEq σ] (F : ι → MvPolynomial σ ℚ) (x : σ → ℝ) :
    HasStrictFDerivAt (polyMap F)
      (LinearMap.toContinuousLinearMap
        (Matrix.toLin' ((polyJac F).map (MvPolynomial.aeval x)))) x := by
  refine hasStrictFDerivAt_pi'.2 fun i => ?_
  have hc : (ContinuousLinearMap.proj i).comp (LinearMap.toContinuousLinearMap
        (Matrix.toLin' ((polyJac F).map (MvPolynomial.aeval x)))) =
      ∑ v : σ, MvPolynomial.aeval x (MvPolynomial.pderiv v (F i)) •
        (ContinuousLinearMap.proj v : (σ → ℝ) →L[ℝ] ℝ) := by
    refine ContinuousLinearMap.ext fun w => ?_
    simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, polyJac]
  rw [hc]
  exact hasStrictFDerivAt_aeval (F i) x

/-- A nonzero rational polynomial does not vanish identically on a nonempty open set. -/
theorem exists_aeval_ne_zero_of_isOpen {P : MvPolynomial σ ℚ} (hP : P ≠ 0)
    {U : Set (σ → ℝ)} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ x ∈ U, MvPolynomial.aeval x P ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨x₀, hx₀⟩ := hne
  have han : AnalyticOnNhd ℝ (fun y : σ → ℝ => MvPolynomial.aeval y P) Set.univ :=
    fun y _ => analyticAt_aeval P y
  have hev : (fun y : σ → ℝ => MvPolynomial.aeval y P) =ᶠ[𝓝 x₀] 0 := by
    filter_upwards [hU.mem_nhds hx₀] with y hy
    exact hcon y hy
  have hall := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero han isPreconnected_univ
    (Set.mem_univ x₀) hev
  have : Infinite ℝ := Infinite.of_injective ((↑) : ℕ → ℝ) Nat.cast_injective
  apply hP
  apply MvPolynomial.map_injective (f := algebraMap ℚ ℝ) (algebraMap ℚ ℝ).injective
  rw [map_zero]
  apply MvPolynomial.funext
  intro y
  rw [MvPolynomial.eval_map, map_zero, ← MvPolynomial.aeval_def]
  simpa using hall (Set.mem_univ y)

/-- The nonvanishing locus of a nonzero rational polynomial is dense in every open set. -/
theorem subset_closure_aeval_ne_zero {P : MvPolynomial σ ℚ} (hP : P ≠ 0)
    {U : Set (σ → ℝ)} (hU : IsOpen U) :
    U ⊆ closure {x ∈ U | MvPolynomial.aeval x P ≠ 0} := by
  intro x hx
  rw [mem_closure_iff]
  intro o ho hxo
  obtain ⟨y, hy, hy'⟩ := exists_aeval_ne_zero_of_isOpen hP (ho.inter hU) ⟨x, hxo, hx⟩
  exact ⟨y, hy.1, hy.2, hy'⟩

/-- Polynomial divided differences: `P(y) - P(z) = ∑ⱼ (yⱼ - zⱼ) Qⱼ(y, z)` with
`Qⱼ(z, z) = ∂ⱼ P(z)`. -/
theorem exists_dividedDiff [DecidableEq σ] (P : MvPolynomial σ ℚ) :
    ∃ Q : σ → MvPolynomial (σ ⊕ σ) ℚ,
      (∀ y z : σ → ℝ, MvPolynomial.aeval y P - MvPolynomial.aeval z P =
        ∑ j, (y j - z j) * MvPolynomial.aeval (Sum.elim y z) (Q j)) ∧
      (∀ (z : σ → ℝ) (j : σ), MvPolynomial.aeval (Sum.elim z z) (Q j) =
        MvPolynomial.aeval z (MvPolynomial.pderiv j P)) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨fun _ => 0, fun y z => ?_, fun z j => ?_⟩
    · simp
    · simp
  | add p q hp hq =>
    obtain ⟨Qp, hp1, hp2⟩ := hp
    obtain ⟨Qq, hq1, hq2⟩ := hq
    refine ⟨fun j => Qp j + Qq j, fun y z => ?_, fun z j => ?_⟩
    · rw [map_add, map_add, add_sub_add_comm, hp1, hq1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_add, mul_add]
    · rw [map_add, hp2, hq2, map_add, map_add]
  | mul_X p k hp =>
    obtain ⟨Qp, hp1, hp2⟩ := hp
    have hr : ∀ y z : σ → ℝ, MvPolynomial.aeval (Sum.elim y z)
        (MvPolynomial.rename Sum.inr p) = MvPolynomial.aeval z p := fun y z => by
      rw [MvPolynomial.aeval_rename, Sum.elim_comp_inr]
    refine ⟨fun j => Qp j * MvPolynomial.X (Sum.inl k) +
      if j = k then MvPolynomial.rename Sum.inr p else 0, fun y z => ?_, fun z j => ?_⟩
    · have hs : ∀ j, (y j - z j) * MvPolynomial.aeval (Sum.elim y z)
          (Qp j * MvPolynomial.X (Sum.inl k) +
            if j = k then MvPolynomial.rename Sum.inr p else 0) =
          (y j - z j) * MvPolynomial.aeval (Sum.elim y z) (Qp j) * y k +
            if j = k then (y k - z k) * MvPolynomial.aeval z p else 0 := by
        intro j
        by_cases hjk : j = k
        · subst hjk
          rw [ite_eq_left rfl, ite_eq_left rfl]
          simp only [map_add, map_mul, MvPolynomial.aeval_X, Sum.elim_inl, hr]
          ring
        · rw [ite_eq_right hjk, ite_eq_right hjk]
          simp only [map_mul, MvPolynomial.aeval_X, Sum.elim_inl, add_zero]
          ring
      rw [Finset.sum_congr rfl fun j _ => hs j, Finset.sum_add_distrib, ← Finset.sum_mul,
        ← hp1, Finset.sum_ite_eq' Finset.univ k, ite_eq_left (Finset.mem_univ k)]
      simp only [map_mul, MvPolynomial.aeval_X]
      ring
    · dsimp only
      rw [MvPolynomial.pderiv_mul]
      by_cases hjk : j = k
      · subst hjk
        rw [ite_eq_left rfl]
        simp only [map_add, map_mul, MvPolynomial.aeval_X, Sum.elim_inl, hp2, hr,
          MvPolynomial.pderiv_X_self, mul_one]
      · rw [ite_eq_right hjk, MvPolynomial.pderiv_X_of_ne (Ne.symm hjk)]
        simp only [map_mul, MvPolynomial.aeval_X, Sum.elim_inl, hp2, mul_zero, add_zero]

end LeakRemovalRange
