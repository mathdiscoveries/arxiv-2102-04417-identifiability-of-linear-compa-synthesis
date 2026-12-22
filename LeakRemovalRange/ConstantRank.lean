/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LeakRemovalRange.GenericRank
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# Analytic fiber charts at points of generic rank

At a real point where a rational polynomial map attains its generic rank `r`, there is a
local real-analytic chart `Φ = (Φ₁, Φ₂) : ℝ^σ → ℝ^r × ℝ^d` (`r + d = |σ|`) centered at the
point whose first component cuts out the local fiber.
-/

@[expose] public section

open scoped Topology

namespace LeakRemovalRange

/-- If a real matrix has rank at most `r` and the rows `rs` carry a nonzero `r × r` minor,
then a vector killed by those rows is killed by every row. -/
theorem matrix_mulVec_eq_zero_of_rows {m n : Type*} [Fintype m] [Fintype n] {r : ℕ}
    (M : Matrix m n ℝ) (hM : M.rank ≤ r) (rs : Fin r → m) (cs : Fin r → n)
    (hdet : (M.submatrix rs cs).det ≠ 0) (u : n → ℝ)
    (hu : ∀ a, M.mulVec u (rs a) = 0) : M.mulVec u = 0 := by
  have h0 := Matrix.linearIndependent_rows_of_det_ne_zero hdet
  have hli : LinearIndependent ℝ (fun a => M.row (rs a)) := by
    refine LinearIndependent.of_comp (LinearMap.funLeft ℝ ℝ cs) ?_
    have heq : (⇑(LinearMap.funLeft ℝ ℝ cs) ∘ fun a => M.row (rs a)) =
        fun i => M.submatrix rs cs i := by
      funext a j
      rfl
    rw [heq]
    exact h0
  have hspan : Submodule.span ℝ (Set.range fun a => M.row (rs a)) =
      Submodule.span ℝ (Set.range M.row) := by
    refine Submodule.eq_of_le_of_finrank_le (Submodule.span_mono ?_) ?_
    · rintro _ ⟨a, rfl⟩
      exact ⟨rs a, rfl⟩
    · rw [← M.rank_eq_finrank_span_row, finrank_span_eq_card hli, Fintype.card_fin]
      exact hM
  have hzero : ∀ v ∈ Submodule.span ℝ (Set.range M.row), dotProduct v u = 0 := by
    intro v hv
    rw [← hspan] at hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      exact hu a
    | zero => exact zero_dotProduct u
    | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
    | smul c x _ hx => rw [smul_dotProduct, hx, smul_zero]
  funext i
  rw [Pi.zero_apply]
  exact hzero (M.row i) (Submodule.subset_span ⟨i, rfl⟩)

theorem matrix_exists_submatrix_det_ne_zero_of_rank_eq {K : Type*} [Field K] {m n : Type*}
    [Fintype m] [Fintype n] {A : Matrix m n K} {r : ℕ} (h : A.rank = r) :
    ∃ (rs : Fin r → m) (cs : Fin r → n), (A.submatrix rs cs).det ≠ 0 := by
  subst h
  exact matrix_exists_submatrix_det_ne_zero A

/-- The complement of the image of an injective `cs : Fin r → n` is enumerated by `Fin d`
when `r + d = |n|`. -/
theorem exists_fin_compl_cover {n : Type*} [Fintype n] [DecidableEq n] {r d : ℕ}
    (cs : Fin r → n) (hcs : Function.Injective cs) (hd : r + d = Fintype.card n) :
    ∃ t : Fin d → n, ∀ v, (∃ a, cs a = v) ∨ ∃ b, t b = v := by
  have hcard : ((Finset.univ.image cs)ᶜ).card = d := by
    rw [Finset.card_compl, Finset.card_image_of_injective _ hcs, Finset.card_univ,
      Fintype.card_fin]
    omega
  let e := ((Finset.univ.image cs)ᶜ).equivFin.trans (finCongr hcard)
  refine ⟨fun b => (e.symm b).1, fun v => ?_⟩
  by_cases hv : v ∈ (Finset.univ.image cs)ᶜ
  · right
    exact ⟨e ⟨v, hv⟩, by simp⟩
  · left
    simpa using hv

/-- A vector killed by the rows `rs` of `M` and vanishing on the complement `t` of the
columns `cs` of a nonzero minor is zero. -/
theorem matrix_mulVec_inj_of_minor {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {r d : ℕ} (M : Matrix m n ℝ) (rs : Fin r → m) (cs : Fin r → n)
    (hcs : Function.Injective cs) (hdet : (M.submatrix rs cs).det ≠ 0) (t : Fin d → n)
    (ht : ∀ v, (∃ a, cs a = v) ∨ ∃ b, t b = v) (w : n → ℝ)
    (h1 : ∀ a, M.mulVec w (rs a) = 0) (h2 : ∀ b, w (t b) = 0) : w = 0 := by
  have hsupp : ∀ v, v ∉ Set.range cs → w v = 0 := by
    intro v hv
    rcases ht v with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact absurd ⟨a, rfl⟩ hv
    · exact h2 b
  have hzero : (M.submatrix rs cs).mulVec (w ∘ cs) = 0 := by
    funext a
    rw [Pi.zero_apply]
    refine Eq.trans ?_ (h1 a)
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
    exact Fintype.sum_of_injective cs hcs _ _
      (fun v hv => by simp only [hsupp v hv, mul_zero]) (fun _ => rfl)
  have hwc : w ∘ cs = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hzero
  funext v
  rcases ht v with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · exact congrFun hwc a
  · exact h2 b

variable {σ ι : Type*} [Fintype σ] [Fintype ι]

/-- Constant rank theorem for polynomial maps at a point of generic rank. -/
theorem exists_analytic_fiber_chart [DecidableEq σ] (F : ι → MvPolynomial σ ℚ) {r d : ℕ}
    (hr : genRank (polyJac F) = r) (hd : r + d = Fintype.card σ) (x₀ : σ → ℝ)
    (hx₀ : ((polyJac F).map (MvPolynomial.aeval x₀)).rank = r) :
    ∃ Φ : OpenPartialHomeomorph (σ → ℝ) ((Fin r → ℝ) × (Fin d → ℝ)),
      IsAnalyticChartAt Φ x₀ ∧
        ∀ᶠ x in 𝓝 x₀, polyMap F x = polyMap F x₀ ↔ (Φ x).1 = 0 := by
  -- rank bound everywhere, a nonzero `r × r` minor at `x₀`, and complementary columns
  have hrank_le : ∀ z : σ → ℝ, ((polyJac F).map (MvPolynomial.aeval z)).rank ≤ r :=
    fun z => (rank_map_aeval_le_genRank (polyJac F) z).trans hr.le
  obtain ⟨rs, cs, hdet₀⟩ := matrix_exists_submatrix_det_ne_zero_of_rank_eq hx₀
  have hcs : Function.Injective cs := by
    intro i j hij
    by_contra hne
    exact hdet₀ (Matrix.det_zero_of_column_eq hne fun k => by
      simp only [Matrix.submatrix_apply, hij])
  obtain ⟨t, ht⟩ := exists_fin_compl_cover cs hcs hd
  -- coordinate projections and Jacobians
  obtain ⟨Pr, hPr⟩ : ∃ Pr : (ι → ℝ) →L[ℝ] (Fin r → ℝ), ∀ y a, Pr y a = y (rs a) :=
    ⟨ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj (rs a), fun _ _ => rfl⟩
  obtain ⟨Pt, hPt⟩ : ∃ Pt : (σ → ℝ) →L[ℝ] (Fin d → ℝ), ∀ y b, Pt y b = y (t b) :=
    ⟨ContinuousLinearMap.pi fun b => ContinuousLinearMap.proj (t b), fun _ _ => rfl⟩
  obtain ⟨J, hJd, hJ⟩ : ∃ J : (σ → ℝ) → ((σ → ℝ) →L[ℝ] (ι → ℝ)),
      (∀ z, HasStrictFDerivAt (polyMap F) (J z) z) ∧
        ∀ z w, J z w = ((polyJac F).map (MvPolynomial.aeval z)).mulVec w :=
    ⟨fun z => LinearMap.toContinuousLinearMap
        (Matrix.toLin' ((polyJac F).map (MvPolynomial.aeval z))),
      fun z => hasStrictFDerivAt_polyMap F z, fun _ _ => rfl⟩
  -- the chart map `Ψ x = (Pr (f x - f x₀), Pt x - Pt x₀)` and its derivative at `x₀`
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : (σ → ℝ) → (Fin r → ℝ) × (Fin d → ℝ),
      ∀ x, Ψ x = (Pr (polyMap F x - polyMap F x₀), Pt x - Pt x₀) := ⟨_, fun _ => rfl⟩
  have h1 : HasStrictFDerivAt (fun x => Pr (polyMap F x - polyMap F x₀))
      (Pr.comp (J x₀)) x₀ :=
    HasStrictFDerivAt.comp x₀ (ContinuousLinearMap.hasStrictFDerivAt Pr)
      (HasStrictFDerivAt.sub_const (polyMap F x₀) (hJd x₀))
  have h2 : HasStrictFDerivAt (fun x => Pt x - Pt x₀) Pt x₀ :=
    HasStrictFDerivAt.sub_const (Pt x₀) (ContinuousLinearMap.hasStrictFDerivAt Pt)
  have hΨd : HasStrictFDerivAt Ψ ((Pr.comp (J x₀)).prod Pt) x₀ := by
    rw [show Ψ = fun x => (Pr (polyMap F x - polyMap F x₀), Pt x - Pt x₀) from funext hΨ]
    exact HasStrictFDerivAt.prodMk h1 h2
  have hker : ∀ w, ((Pr.comp (J x₀)).prod Pt) w = 0 → w = 0 := by
    intro w hw
    refine matrix_mulVec_inj_of_minor ((polyJac F).map (MvPolynomial.aeval x₀)) rs cs hcs
      hdet₀ t ht w (fun a => ?_) (fun b => ?_)
    · have h := congrArg (fun p : (Fin r → ℝ) × (Fin d → ℝ) => p.1 a) hw
      simpa only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply, hPr, hJ,
        Prod.fst_zero, Pi.zero_apply] using h
    · have h := congrArg (fun p : (Fin r → ℝ) × (Fin d → ℝ) => p.2 b) hw
      simpa only [ContinuousLinearMap.prod_apply, hPt, Prod.snd_zero, Pi.zero_apply] using h
  have hfr : Module.finrank ℝ (σ → ℝ) =
      Module.finrank ℝ ((Fin r → ℝ) × (Fin d → ℝ)) := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun,
      Module.finrank_fintype_fun_eq_card, hd]
  have hkerbot : LinearMap.ker ((Pr.comp (J x₀)).prod Pt).toLinearMap = ⊥ :=
    LinearMap.ker_eq_bot'.mpr hker
  have hrangetop : LinearMap.range ((Pr.comp (J x₀)).prod Pt).toLinearMap = ⊤ :=
    (LinearMap.ker_eq_bot_iff_range_eq_top_of_finrank_eq_finrank hfr).1 hkerbot
  obtain ⟨Lequiv, hLcoe⟩ : ∃ Lequiv : (σ → ℝ) ≃L[ℝ] ((Fin r → ℝ) × (Fin d → ℝ)),
      (Lequiv : (σ → ℝ) →L[ℝ] ((Fin r → ℝ) × (Fin d → ℝ))) = (Pr.comp (J x₀)).prod Pt :=
    ⟨ContinuousLinearEquiv.ofBijective _ hkerbot hrangetop,
      ContinuousLinearEquiv.coe_ofBijective _ _ _⟩
  have hΨ' : HasStrictFDerivAt Ψ
      (Lequiv : (σ → ℝ) →L[ℝ] ((Fin r → ℝ) × (Fin d → ℝ))) x₀ := by
    rw [hLcoe]
    exact hΨd
  -- the inverse function theorem chart
  obtain ⟨Φ, hΦΨ, hx₀s⟩ : ∃ Φ : OpenPartialHomeomorph (σ → ℝ) ((Fin r → ℝ) × (Fin d → ℝ)),
      (∀ x, Φ x = Ψ x) ∧ x₀ ∈ Φ.source :=
    ⟨HasStrictFDerivAt.toOpenPartialHomeomorph Ψ hΨ', fun _ => rfl,
      HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source hΨ'⟩
  have hΦfun : ⇑Φ = Ψ := funext hΦΨ
  have hΨ0 : Ψ x₀ = 0 := by
    simp only [hΨ, sub_self, map_zero, Prod.mk_zero_zero]
  have hΦ0 : Φ x₀ = 0 := by
    rw [hΦΨ]
    exact hΨ0
  have hΨan : ∀ x, AnalyticAt ℝ Ψ x := by
    intro x
    have ha1 : AnalyticAt ℝ (⇑Pr ∘ (polyMap F - fun _ : σ → ℝ => polyMap F x₀)) x :=
      AnalyticAt.comp (ContinuousLinearMap.analyticAt Pr _)
        (AnalyticAt.sub (analyticAt_polyMap F x) analyticAt_const)
    have ha2 : AnalyticAt ℝ (⇑Pt - fun _ : σ → ℝ => Pt x₀) x :=
      AnalyticAt.sub (ContinuousLinearMap.analyticAt Pt x) analyticAt_const
    have hfun : Ψ = fun y => ((⇑Pr ∘ (polyMap F - fun _ : σ → ℝ => polyMap F x₀)) y,
        (⇑Pt - fun _ : σ → ℝ => Pt x₀) y) := by
      funext y
      simp only [hΨ, Function.comp_apply, Pi.sub_apply]
    rw [hfun]
    exact AnalyticAt.prod ha1 ha2
  have hΦan : AnalyticAt ℝ Φ x₀ := by
    rw [hΦfun]
    exact hΨan x₀
  have h0t : (0 : (Fin r → ℝ) × (Fin d → ℝ)) ∈ Φ.target := by
    rw [← hΦ0]
    exact Φ.map_source hx₀s
  have hsymm0 : Φ.symm 0 = x₀ := by
    rw [← hΦ0]
    exact Φ.left_inv hx₀s
  have hfd : fderiv ℝ Φ x₀ = (Lequiv : (σ → ℝ) →L[ℝ] ((Fin r → ℝ) × (Fin d → ℝ))) := by
    rw [hΦfun]
    exact HasFDerivAt.fderiv (HasStrictFDerivAt.hasFDerivAt hΨ')
  have hsymman : AnalyticAt ℝ Φ.symm 0 := by
    have := OpenPartialHomeomorph.analyticAt_symm' Φ hx₀s hΦan hfd
    rwa [hΦ0] at this
  -- near `0`, the inverse stays in the target, is analytic, and keeps the minor nonzero
  have hMc : Continuous fun x : σ → ℝ => (polyJac F).map (MvPolynomial.aeval x) :=
    continuous_matrix fun i j => by
      simpa only [Matrix.map_apply] using continuous_aeval ((polyJac F) i j)
  have hdc : Continuous fun x : σ → ℝ =>
      (((polyJac F).map (MvPolynomial.aeval x)).submatrix rs cs).det :=
    (hMc.matrix_submatrix rs cs).matrix_det
  have hdetev : ∀ᶠ y in 𝓝 (0 : (Fin r → ℝ) × (Fin d → ℝ)),
      (((polyJac F).map (MvPolynomial.aeval (Φ.symm y))).submatrix rs cs).det ≠ 0 := by
    have hca : ContinuousAt (fun y => (((polyJac F).map
        (MvPolynomial.aeval (Φ.symm y))).submatrix rs cs).det) 0 := by
      have := ContinuousAt.comp (hdc.continuousAt (x := Φ.symm 0)) (Φ.continuousAt_symm h0t)
      exact this
    exact ContinuousAt.eventually_ne hca (by simpa only [hsymm0] using hdet₀)
  have hev := (Φ.open_target.eventually_mem h0t).and
    ((AnalyticAt.eventually_analyticAt hsymman).and hdetev)
  -- pull back along `w ↦ (0, w)` to a ball in `ℝ^d`
  obtain ⟨ι₂, hι₂⟩ : ∃ ι₂ : (Fin d → ℝ) →L[ℝ] (Fin r → ℝ) × (Fin d → ℝ),
      ∀ w, ι₂ w = (0, w) :=
    ⟨ContinuousLinearMap.inr ℝ _ _, fun _ => rfl⟩
  have hι₂1 : ∀ w, (ι₂ w).1 = 0 := fun w => congrArg Prod.fst (hι₂ w)
  have hι₂2 : ∀ w, (ι₂ w).2 = w := fun w => congrArg Prod.snd (hι₂ w)
  have hι₂0 : Filter.Tendsto ι₂ (𝓝 0) (𝓝 0) := ι₂.continuous.tendsto' 0 0 (map_zero ι₂)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hι₂0.eventually hev)
  -- the slice `w ↦ Φ⁻¹ (0, w)` lies in the cut-out set `Pr (f - f x₀) = 0`
  have hfib : ∀ w ∈ Metric.ball (0 : Fin d → ℝ) ε,
      Pr (polyMap F (Φ.symm (ι₂ w)) - polyMap F x₀) = 0 := by
    intro w hw
    have h3 := congrArg Prod.fst (Φ.right_inv (hball w hw).1)
    rw [hΦΨ, hΨ, hι₂1] at h3
    exact h3
  -- along the slice the full map has zero derivative, by the rank bound
  have hderiv0 : ∀ w ∈ Metric.ball (0 : Fin d → ℝ) ε,
      HasFDerivAt (fun w => polyMap F (Φ.symm (ι₂ w)))
        (0 : (Fin d → ℝ) →L[ℝ] (ι → ℝ)) w := by
    intro w hw
    have hw' := hball w hw
    obtain ⟨L, hL⟩ : ∃ L : ((Fin r → ℝ) × (Fin d → ℝ)) →L[ℝ] (σ → ℝ),
        HasFDerivAt Φ.symm L (ι₂ w) :=
      ⟨_, DifferentiableAt.hasFDerivAt (AnalyticAt.differentiableAt hw'.2.1)⟩
    have hsym : HasFDerivAt (fun w => Φ.symm (ι₂ w)) (L.comp ι₂) w :=
      HasFDerivAt.comp w hL (ContinuousLinearMap.hasFDerivAt ι₂)
    have hG : HasFDerivAt (fun w => polyMap F (Φ.symm (ι₂ w)))
        ((J (Φ.symm (ι₂ w))).comp (L.comp ι₂)) w :=
      HasFDerivAt.comp (g := polyMap F) (f := fun w => Φ.symm (ι₂ w)) w
        (HasStrictFDerivAt.hasFDerivAt (hJd (Φ.symm (ι₂ w)))) hsym
    have hH : HasFDerivAt (fun w => Pr (polyMap F (Φ.symm (ι₂ w)) - polyMap F x₀))
        (Pr.comp ((J (Φ.symm (ι₂ w))).comp (L.comp ι₂))) w :=
      HasFDerivAt.comp w (ContinuousLinearMap.hasFDerivAt Pr)
        (HasFDerivAt.sub_const (polyMap F x₀) hG)
    have hH0 : HasFDerivAt (fun w => Pr (polyMap F (Φ.symm (ι₂ w)) - polyMap F x₀))
        (0 : (Fin d → ℝ) →L[ℝ] (Fin r → ℝ)) w := by
      refine HasFDerivAt.congr_of_eventuallyEq (hasFDerivAt_const (0 : Fin r → ℝ) w) ?_
      filter_upwards [Metric.isOpen_ball.eventually_mem hw] with w' hw'
      exact hfib w' hw'
    have hD0 := HasFDerivAt.unique hH hH0
    have hGd0 : (J (Φ.symm (ι₂ w))).comp (L.comp ι₂) = 0 := by
      refine ContinuousLinearMap.ext fun u => ?_
      have hu : ∀ a, ((polyJac F).map (MvPolynomial.aeval (Φ.symm (ι₂ w)))).mulVec
          ((L.comp ι₂) u) (rs a) = 0 := by
        intro a
        have h := congrArg (fun T : (Fin d → ℝ) →L[ℝ] (Fin r → ℝ) => T u a) hD0
        simpa only [ContinuousLinearMap.comp_apply, hPr, hJ,
          zero_apply, Pi.zero_apply] using h
      have hmv := matrix_mulVec_eq_zero_of_rows
        ((polyJac F).map (MvPolynomial.aeval (Φ.symm (ι₂ w)))) (hrank_le _) rs cs hw'.2.2 _ hu
      rw [zero_apply, ContinuousLinearMap.comp_apply, hJ, hmv]
    exact HasFDerivAt.congr_fderiv hG hGd0
  -- hence the full map is constant on the slice
  have hconst : ∀ w ∈ Metric.ball (0 : Fin d → ℝ) ε,
      polyMap F (Φ.symm (ι₂ w)) = polyMap F x₀ := by
    intro w hw
    have hmv : ‖polyMap F (Φ.symm (ι₂ w)) - polyMap F (Φ.symm (ι₂ 0))‖ ≤ 0 * ‖w - 0‖ :=
      Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := fun w => polyMap F (Φ.symm (ι₂ w)))
        (f' := fun _ => (0 : (Fin d → ℝ) →L[ℝ] (ι → ℝ))) (C := 0)
        (s := Metric.ball 0 ε) (x := 0) (y := w)
        (fun v hv => HasFDerivAt.hasFDerivWithinAt (hderiv0 v hv)) (fun _ _ => by simp)
        (convex_ball 0 ε) (Metric.mem_ball_self hε) hw
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hmv
    rw [hmv, map_zero, hsymm0]
  -- assemble
  refine ⟨Φ, ⟨hx₀s, hΦ0, hΦan, hsymman⟩, ?_⟩
  have hm : Metric.ball (0 : Fin d → ℝ) ε ∈ 𝓝 ((Φ x₀).2) := by
    rw [hΦ0, Prod.snd_zero]
    exact Metric.ball_mem_nhds 0 hε
  have hsnd : ∀ᶠ x in 𝓝 x₀, (Φ x).2 ∈ Metric.ball (0 : Fin d → ℝ) ε :=
    ((Φ.continuousAt hx₀s).snd).eventually_mem hm
  filter_upwards [Φ.open_source.eventually_mem hx₀s, hsnd] with x hx hxs
  constructor
  · intro h
    rw [hΦΨ, hΨ]
    show Pr (polyMap F x - polyMap F x₀) = 0
    rw [h, sub_self, map_zero]
  · intro h
    have hx' : ι₂ (Φ x).2 = Φ x :=
      Prod.ext (by rw [hι₂1]; exact h.symm) (hι₂2 _)
    have hxe : Φ.symm (ι₂ (Φ x).2) = x := by
      rw [hx']
      exact Φ.left_inv hx
    have hc := hconst _ hxs
    rwa [hxe] at hc

end LeakRemovalRange
