import SqrtDiffusion.Posterior.RetainedTrajectory.CCControl
import SqrtDiffusion.Posterior.RetainedTrajectory.ComplexDomain

/-!
# Analytic domain of the retained hull with a computed cache (N3c', part 3)

The retained analogues of `ActualHullConvergence/Analytic/Moments` and `ComplexDomain` for the hull
statistics with a *general tilt direction* `r` (`r = r̂_s = z - m̂` for the computed cache).  The
fixed exponent `1/32` of the exact-cache chain is replaced by a parameter `θ`
(`θ = 1/48` for the computed statistic `Θ̂`, which is controlled by the genuine exponent `1/32` of
`PositiveTrajectoryTested` through `eulerTiltStatistic_young`).

* `retainedTrajCCSlab θ`, the open convergence slab; `retainedTrajCCDom`, the open slab with non-zero
  partition function (nothing is assumed non-vanishing);
* holomorphy of the normalized hull moments on `retainedTrajCCDom`;
* the identification of the normalized moments with the integral against the likelihood;
* `retainedTrajCCOpen`, its preimage under the entire coefficient map `retainedTrajCCoeff`, and the
  inclusion of the filled ellipse `E_ρ(I_ι)` (`panelEllipse_subset_retainedTrajCCOpen`).
-/

noncomputable section
set_option linter.unusedSectionVars false

open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace Topology

namespace SqrtDiffusion.Posterior

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {κ : Type*} [Fintype κ]

/-! ### Measurability and the convergence slab -/

omit [Fintype κ] in
theorem measurable_retainedTrajCCStat (s : ℝ) (z r : EuclideanSpace ℝ ι) (u : κ → ℝ)
    (x : κ → EuclideanSpace ℝ ι) (i : Option κ) :
    Measurable (retainedTrajCCStat prior s z r u x i) := by
  cases i with
  | none =>
    exact (continuous_const.inner continuous_id).measurable.comp
      (measurable_posteriorFluctuation (prior := prior) s z)
  | some i => exact measurable_trajStat prior s z u x (some i)

/-- The open convergence slab with the exponent `θ`: positive real parts of the tested weights,
total `2 ∑ Re σ_i < 1`, and `2 |c| < θ` for the Euler-offset coefficient. -/
def retainedTrajCCSlab (θ : ℝ) : Set (Option κ → ℂ) :=
  {a | (∀ i, 0 < (a (some i)).re) ∧ 2 * ∑ i, (a (some i)).re < 1 ∧ 2 * ‖a none‖ < θ}

theorem isOpen_retainedTrajCCSlab (θ : ℝ) : IsOpen (retainedTrajCCSlab (κ := κ) θ) := by
  have h1 : IsOpen {a : Option κ → ℂ | ∀ i, 0 < (a (some i)).re} := by
    simpa only [ofPred_forall, Function.comp_def] using isOpen_iInter_of_finite
      (fun i : κ => isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_apply (some i))))
  have h2 : IsOpen {a : Option κ → ℂ | 2 * ∑ i, (a (some i)).re < 1} :=
    isOpen_lt (continuous_const.mul (continuous_finsetSum _ (fun i _ =>
      Complex.continuous_re.comp (continuous_apply (some i))))) continuous_const
  have h3 : IsOpen {a : Option κ → ℂ | 2 * ‖a none‖ < θ} :=
    isOpen_lt (continuous_const.mul ((continuous_apply none).norm)) continuous_const
  exact h1.inter (h2.inter h3)

variable (s : ℝ) (z r : EuclideanSpace ℝ ι) (u : κ → ℝ) (x : κ → EuclideanSpace ℝ ι)

/-- Weighted convergence on the whole slab, from the exponential moment of `Θ(r)` at the starting
posterior and the actual tested laws. -/
theorem retainedTrajCCSlab_hullDomain {E : Type*} [NormedAddCommGroup E] {θ : ℝ}
    (hexp : Integrable (fun y => Real.exp (θ * eulerTiltStatistic r
      (Channel.posteriorFluctuation prior s z y))) (Channel.posterior prior s z))
    {V : EuclideanSpace ℝ ι → E} (hV : AEStronglyMeasurable V (Channel.posterior prior s z))
    (hbound : ∀ y, ‖V y‖ ≤ 1 + eulerTiltStatistic r (Channel.posteriorFluctuation prior s z y))
    {a : Option κ → ℂ} (ha : a ∈ retainedTrajCCSlab θ) :
    (fun i => (a i).re) ∈ interior
      (hullDomain (Channel.posterior prior s z) V (retainedTrajCCStat prior s z r u x)) := by
  have hU := measurable_posteriorFluctuation (prior := prior) s z
  have hstat : retainedTrajCCStat prior s z r u x =
      optionHullStatistics (fun i => trajStat prior s z u x (some i))
        (fun y => ⟪r, Channel.posteriorFluctuation prior s z y⟫) := by
    funext i
    cases i <;> rfl
  rw [hstat]
  have hgΘ (y : EuclideanSpace ℝ ι) :
      |⟪r, Channel.posteriorFluctuation prior s z y⟫| ≤
        eulerTiltStatistic r (Channel.posteriorFluctuation prior s z y) := by
    unfold eulerTiltStatistic
    nlinarith [sq_nonneg ‖Channel.posteriorFluctuation prior s z y‖]
  have ht : 2 * |(a none).re| < θ := (mul_le_mul_of_nonneg_left
    (Complex.abs_re_le_norm (a none)) (by norm_num : (0 : ℝ) ≤ 2)).trans_lt ha.2.2
  exact mem_interior_hullDomain_option_of_exp hV
    (fun i => measurable_trajStat prior s z u x (some i))
    (integrable_exp_trajStat_some prior s z u x)
    ((continuous_const.inner continuous_id).measurable.comp hU)
    (measurable_eulerTiltStatistic r hU) (fun y => eulerTiltStatistic_nonneg r _)
    hgΘ hbound hexp _ (fun i => ha.1 i) (by simpa using ha.2.1) ht

/-- The open domain of the hull integrals with tilt direction `r`: the convergence slab where the
partition function does not vanish (no non-vanishing premise is hidden). -/
def retainedTrajCCDom (θ : ℝ) : Set (Option κ → ℂ) :=
  retainedTrajCCSlab θ ∩
    (hullIntegral (Channel.posterior prior s z) (fun _ => (1 : ℂ))
      (retainedTrajCCStat prior s z r u x)) ⁻¹' {0}ᶜ

/-- The partition function is holomorphic on the whole convergence slab. -/
theorem differentiableOn_retainedTrajCCPartition {θ : ℝ}
    (hexp : Integrable (fun y => Real.exp (θ * eulerTiltStatistic r
      (Channel.posteriorFluctuation prior s z y))) (Channel.posterior prior s z)) :
    DifferentiableOn ℂ (hullIntegral (Channel.posterior prior s z) (fun _ => (1 : ℂ))
      (retainedTrajCCStat prior s z r u x)) (retainedTrajCCSlab θ) :=
  differentiableOn_hullIntegral aestronglyMeasurable_const
    (measurable_retainedTrajCCStat prior s z r u x) (isOpen_retainedTrajCCSlab θ)
    (fun i => (differentiable_apply i).differentiableOn)
    (fun _ ha => retainedTrajCCSlab_hullDomain prior s z r u x hexp aestronglyMeasurable_const
      (fun y => by simpa using eulerTiltStatistic_nonneg r _) ha)

theorem isOpen_retainedTrajCCDom {θ : ℝ}
    (hexp : Integrable (fun y => Real.exp (θ * eulerTiltStatistic r
      (Channel.posteriorFluctuation prior s z y))) (Channel.posterior prior s z)) :
    IsOpen (retainedTrajCCDom prior s z r u x θ) :=
  (differentiableOn_retainedTrajCCPartition prior s z r u x hexp).continuousOn.isOpen_inter_preimage
    (isOpen_retainedTrajCCSlab θ) isClosed_singleton.isOpen_compl

/-- Normalized hull moments are holomorphic on the derived open domain. -/
theorem differentiableOn_retainedTrajCCMoment {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {θ : ℝ}
    (hexp : Integrable (fun y => Real.exp (θ * eulerTiltStatistic r
      (Channel.posteriorFluctuation prior s z y))) (Channel.posterior prior s z))
    {V : EuclideanSpace ℝ ι → E} (hV : AEStronglyMeasurable V (Channel.posterior prior s z))
    (hbound : ∀ y, ‖V y‖ ≤ 1 + eulerTiltStatistic r (Channel.posteriorFluctuation prior s z y)) :
    DifferentiableOn ℂ
      (normalizedHullIntegral (Channel.posterior prior s z) V (retainedTrajCCStat prior s z r u x))
      (retainedTrajCCDom prior s z r u x θ) := by
  apply differentiableOn_normalizedHullIntegral hV (measurable_retainedTrajCCStat prior s z r u x)
    (isOpen_retainedTrajCCDom prior s z r u x hexp)
    (fun i => (differentiable_apply i).differentiableOn)
  · intro a ha
    exact retainedTrajCCSlab_hullDomain prior s z r u x hexp aestronglyMeasurable_const
      (fun y => by simpa using eulerTiltStatistic_nonneg r _) ha.1
  · intro a ha
    exact retainedTrajCCSlab_hullDomain prior s z r u x hexp hV hbound ha.1
  · intro a ha
    exact ha.2

/-! ### The normalized moment is the integral against the likelihood -/

/-- On the slab the normalized hull moment is the actual integral against the likelihood
`retainedTrajCCLikelihood`, with integrability. -/
theorem retainedTrajCCMoment_eq_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {θ : ℝ}
    (hexp : Integrable (fun y => Real.exp (θ * eulerTiltStatistic r
      (Channel.posteriorFluctuation prior s z y))) (Channel.posterior prior s z))
    {V : EuclideanSpace ℝ ι → E} (hV : AEStronglyMeasurable V (Channel.posterior prior s z))
    (hbound : ∀ y, ‖V y‖ ≤ 1 + eulerTiltStatistic r (Channel.posteriorFluctuation prior s z y))
    {σ : κ → ℂ} {c : ℂ} (ha : trajCoeff σ c ∈ retainedTrajCCSlab θ) :
    Integrable (fun y => retainedTrajCCLikelihood prior s z r u x σ c y • V y)
      (Channel.posterior prior s z) ∧
    normalizedHullIntegral (Channel.posterior prior s z) V (retainedTrajCCStat prior s z r u x)
      (trajCoeff σ c) = ∫ y, retainedTrajCCLikelihood prior s z r u x σ c y • V y
        ∂Channel.posterior prior s z := by
  have hdom := retainedTrajCCSlab_hullDomain prior s z r u x hexp hV hbound ha
  have hi := integrable_hull_of_mem_domain hV (measurable_retainedTrajCCStat prior s z r u x)
    (interior_subset hdom)
  refine ⟨integrable_normalizedDensity_smul hi, ?_⟩
  rw [retainedTrajCCLikelihood, integral_normalizedDensity_smul]
  simp only [normalizedHullIntegral, hullIntegral, partition, smul_eq_mul, mul_one]

/-- The statistic bound used for the fluctuation `U`. -/
theorem norm_fluctuation_le_one_add_eulerTiltStatistic (s : ℝ) (z r y : EuclideanSpace ℝ ι) :
    ‖Channel.posteriorFluctuation prior s z y‖ ≤
      1 + eulerTiltStatistic r (Channel.posteriorFluctuation prior s z y) := by
  unfold eulerTiltStatistic
  nlinarith [sq_nonneg (‖Channel.posteriorFluctuation prior s z y‖ - 1),
    norm_nonneg (Channel.posteriorFluctuation prior s z y),
    abs_nonneg ⟪r, Channel.posteriorFluctuation prior s z y⟫]

theorem norm_fluctuation_product_le_one_add_eulerTiltStatistic (s : ℝ)
    (z r y : EuclideanSpace ℝ ι) (i j : ι) :
    ‖((Channel.posteriorFluctuation prior s z y i *
      Channel.posteriorFluctuation prior s z y j : ℝ) : ℂ)‖ ≤
      1 + eulerTiltStatistic r (Channel.posteriorFluctuation prior s z y) := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
  have hi : |Channel.posteriorFluctuation prior s z y i| ≤
      ‖Channel.posteriorFluctuation prior s z y‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (Channel.posteriorFluctuation prior s z y) i
  have hj : |Channel.posteriorFluctuation prior s z y j| ≤
      ‖Channel.posteriorFluctuation prior s z y‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (Channel.posteriorFluctuation prior s z y) j
  have hm := mul_le_mul hi hj (abs_nonneg _) (norm_nonneg _)
  unfold eulerTiltStatistic
  nlinarith [abs_nonneg ⟪r, Channel.posteriorFluctuation prior s z y⟫]

/-- Coordinate projection recovers the complex weighted mean of the likelihood. -/
theorem retainedTrajCCMoment_apply {θ : ℝ}
    (hexp : Integrable (fun y => Real.exp (θ * eulerTiltStatistic r
      (Channel.posteriorFluctuation prior s z y))) (Channel.posterior prior s z))
    {σ : κ → ℂ} {c : ℂ} (ha : trajCoeff σ c ∈ retainedTrajCCSlab θ) (i : ι) :
    normalizedHullIntegral (Channel.posterior prior s z)
      (fun y => realEuclideanComplexification (Channel.posteriorFluctuation prior s z y))
      (retainedTrajCCStat prior s z r u x) (trajCoeff σ c) i =
    complexWeightedMean (Channel.posterior prior s z) (retainedTrajCCLikelihood prior s z r u x σ c)
      (Channel.posteriorFluctuation prior s z) i := by
  have hm : AEStronglyMeasurable (fun y => realEuclideanComplexification
      (Channel.posteriorFluctuation prior s z y)) (Channel.posterior prior s z) :=
    realEuclideanComplexification.continuous.comp_aestronglyMeasurable
    (measurable_posteriorFluctuation (prior := prior) s z).aestronglyMeasurable
  have h := retainedTrajCCMoment_eq_integral prior s z r u x hexp hm
    (fun y => by simpa only [LinearIsometry.norm_map] using
      norm_fluctuation_le_one_add_eulerTiltStatistic prior s z r y) ha
  rw [h.2]
  have he := (EuclideanSpace.proj (𝕜 := ℂ) i).integral_comp_comm h.1
  exact he.symm

/-! ### The open set in the time variable and the filled ellipse -/

section Time

variable (N : ℕ) (h Cstar ρ a b : ℝ) (mhat : EuclideanSpace ℝ ι)
  (g : Fin (N + 1) → EuclideanSpace ℝ ι)

/-- The open domain in the time variable (computed cache `m̂`, update `g`, slab exponent `θ`): the
preimage of `retainedTrajCCDom` under the entire coefficient map `retainedTrajCCoeff`. -/
def retainedTrajCCOpen (θ : ℝ) : Set ℂ :=
  retainedTrajCCoeff N s h Cstar ρ a b ⁻¹'
    retainedTrajCCDom prior s z (z - mhat) (hullTestedTime s h)
      (retainedTrajCCAuxPoint h Cstar ρ z mhat g) θ

theorem isOpen_retainedTrajCCOpen {θ : ℝ}
    (hexp : Integrable (fun y => Real.exp (θ * eulerTiltStatistic (z - mhat)
      (Channel.posteriorFluctuation prior s z y))) (Channel.posterior prior s z)) :
    IsOpen (retainedTrajCCOpen prior s z N h Cstar ρ a b mhat g θ) :=
  (isOpen_retainedTrajCCDom prior s z (z - mhat) (hullTestedTime s h)
    (retainedTrajCCAuxPoint h Cstar ρ z mhat g) hexp).preimage
    (differentiable_retainedTrajCCoeff N s h Cstar ρ a b).continuous

end Time

section Ellipse

variable {N M : ℕ} {s h Cstar ρ : ℝ} {x : Fin (M + 1) → ℝ} (hm : Predictor.RetainedMeshHyp s h x)
variable {z mhat : EuclideanSpace ℝ ι} {g : Fin (N + 1) → EuclideanSpace ℝ ι} {L D Q δ Ec : ℝ}

include hm in
/-- **The tilt guard on the ellipse (computed form).**  The guard with the constant `18 h²` (the bound
of `‖c_u‖` on `E_ρ(I_ι)`) and the computed budget `B̂` is the `hc` hypothesis of
`retainedTrajCC_hull_control` at every point of the ellipse. -/
theorem retainedTrajCC_point_tilt_small (hh : 0 < h) (h3 : 3 * h ≤ Real.log 2) (hρ : 1 ≤ ρ)
    (hρ' : ρ ≤ 21 / 20) (hC : 4 ≤ Cstar) (i : Fin M) {u : ℂ}
    (hu : u ∈ Predictor.panelEllipse (x i.castSucc) (x i.succ) ρ)
    {κ : Type*} [Fintype κ] {ut : κ → ℝ} {xt : κ → EuclideanSpace ℝ ι}
    {prior : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure prior]
    (hT : PositiveTrajectoryTested prior s z ut xt L D Q δ)
    (hc : 64 * (18 * h ^ 2) * (retainedTrajCCBudget L D Q δ Ec +
      Real.log (16 / ((1 / 120) * min 1 L))) ≤ 1 / 120) :
    64 * ‖Predictor.hullEulerOffset s h u‖ * (retainedTrajCCBudget L D Q δ Ec +
      Real.log (16 / ((1 / 120) * min 1 L))) ≤ 1 / 120 := by
  obtain ⟨-, -, -, -, -, hnorm, -⟩ := retainedTrajC_ellipse_facts (N := 0) (Cstar := Cstar) hm hh h3
    hρ hρ' hC i hu
  have he : 0 < min 1 L := lt_min (by norm_num) hT.scale_pos
  have hden : (1 / 120 : ℝ) * min 1 L ≤ 1 / 120 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (min_le_left 1 L)
      (by norm_num : (0 : ℝ) ≤ 1 / 120)
  have hlog : 0 ≤ Real.log (16 / ((1 / 120) * min 1 L)) := Real.log_nonneg (by
    rw [le_div_iff₀ (by positivity)]; linarith)
  have hB := one_le_retainedTrajCCBudget (Ec := Ec) hT
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm (by norm_num))
    (by linarith)).trans hc

include hm in
/-- **The filled ellipse `E_ρ(I_ι)` is contained in the open domain of the computed hull** (computed
cache, slab exponent `1/48`): derived from the tested posteriors, the cache error and the tilt guard. -/
theorem panelEllipse_subset_retainedTrajCCOpen (hh : 0 < h) (h3 : 3 * h ≤ Real.log 2)
    (hρ : 1 ≤ ρ) (hρ' : ρ ≤ 21 / 20) (hC : 4 ≤ Cstar) (i : Fin M)
    {prior : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure prior]
    (hT : PositiveTrajectoryTested prior s z (hullTestedTime s h)
      (retainedTrajCCAuxPoint h Cstar ρ z mhat g) L D Q δ)
    (hmhat : ‖mhat - Channel.posteriorMean prior s z‖ ≤ Ec)
    (hc : 64 * (18 * h ^ 2) * (retainedTrajCCBudget L D Q δ Ec +
      Real.log (16 / ((1 / 120) * min 1 L))) ≤ 1 / 120) :
    Predictor.panelEllipse (x i.castSucc) (x i.succ) ρ ⊆
      retainedTrajCCOpen prior s z N h Cstar ρ (x i.castSucc) (x i.succ) mhat g (1 / 48) := by
  intro u hu
  obtain ⟨-, -, -, hpos, hσ, -, -⟩ := retainedTrajC_ellipse_facts (N := N) (Cstar := Cstar) hm hh h3
    hρ hρ' hC i hu
  have hc' := retainedTrajCC_point_tilt_small hm hh h3 hρ hρ' hC i hu hT hc
  have hcontrol := retainedTrajCC_hull_control hT hmhat hσ hc'
  have hB := one_le_retainedTrajCCBudget (Ec := Ec) hT
  have hlog : 0 ≤ Real.log (16 / ((1 / 120) * min 1 L)) := by
    have he : 0 < min 1 L := lt_min (by norm_num) hT.scale_pos
    exact Real.log_nonneg (by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [min_le_left 1 L])
  have hcn : 2 * ‖Predictor.hullEulerOffset s h u‖ < 1 / 48 := by
    have h1 : 64 * ‖Predictor.hullEulerOffset s h u‖ * 1 ≤ 1 / 120 := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hc'
      linarith
    nlinarith [norm_nonneg (Predictor.hullEulerOffset s h u)]
  change retainedTrajCCoeff N s h Cstar ρ (x i.castSucc) (x i.succ) u ∈
    retainedTrajCCDom prior s z (z - mhat) _ _ _
  rw [retainedTrajCCoeff_eq]
  refine ⟨⟨?_, ?_, hcn⟩, ?_⟩
  · intro k
    exact hpos k
  · change 2 * ∑ k, (retainedHullWeightsAt N s h Cstar ρ (x i.castSucc) (x i.succ) u k).re < 1
    linarith [hσ.sum_re_le]
  · change hullIntegral _ (fun _ => (1 : ℂ)) _ _ ≠ 0
    simpa only [hullIntegral, smul_eq_mul, mul_one, partition] using hcontrol.1.2

end Ellipse

end SqrtDiffusion.Posterior
