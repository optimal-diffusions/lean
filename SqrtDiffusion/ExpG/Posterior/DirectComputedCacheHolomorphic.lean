import SqrtDiffusion.Posterior.DirectComputedCacheHolomorphic
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryScale
import SqrtDiffusion.ExpG.Posterior.DirectComputedCacheControl
import SqrtDiffusion.ExpG.Posterior.RetainedTrajectory.CCControl
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullL2Budget
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveTested
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.SharpCommonBudget

/-! Holomorphic direct computed-cache field on a derived open domain.
The ellipse parameter is arbitrary in [1,21/20], including the source rho_J.
Only conditional deterministic posterior control is claimed; executed acceptance
and ordered propagation remain separate obligations.
-/
noncomputable section
open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace Topology
namespace SqrtDiffusion.RhoJ.ExpG
open SqrtDiffusion.Posterior
variable {ϑ : ℝ}
open Predictor
variable {ι : Type*} [Fintype ι]

variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (J : ℕ) (s h Cstar ρ : ℝ) (z mhat : EuclideanSpace ℝ ι)
  (d : Fin J → Fin J → EuclideanSpace ℝ ι) (q : Fin J)

variable (ϑ) in
def directComputedOpen : Set ℂ :=
  directComputedCoeff J s h Cstar ρ q ⁻¹'
    retainedTrajCCDom prior s z (z-mhat) (hullTestedTime s h)
      (directComputedAuxPoint J h Cstar ρ z mhat d) ((2*ϑ/3))

omit J h Cstar ρ d q in
/-- Starting exact-centre moment gives computed-centre integrability with exponent(2*ϑ/3).
No cache-error bound is needed for this integrability-only assertion. -/
theorem directComputed_start_integrable {D : ℝ} (hϑ : 0 ≤ ϑ)
    (hexp : PosteriorExpMoment prior s z (ϑ) D) :
    Integrable (fun y => Real.exp (((2*ϑ/3))*eulerTiltStatistic (z-mhat)
      (Channel.posteriorFluctuation prior s z y))) (Channel.posterior prior s z) := by
  exact (integrable_and_integral_exp_statistic_young
    (Channel.posteriorFluctuation prior s z)
    (measurable_posteriorFluctuation (prior:=prior) s z)
    (z-Channel.posteriorMean prior s z) (z-mhat)
    (by positivity) (by linarith)
    hexp.1 hexp.2).1

theorem isOpen_directComputedOpen {D : ℝ} (hϑ : 0 ≤ ϑ)
    (hexp : PosteriorExpMoment prior s z (ϑ) D) :
    IsOpen (directComputedOpen ϑ prior J s h Cstar ρ z mhat d q) :=
  (isOpen_retainedTrajCCDom prior s z (z-mhat) (hullTestedTime s h)
    (directComputedAuxPoint J h Cstar ρ z mhat d)
    (directComputed_start_integrable prior s z mhat hϑ hexp)).preimage
    (differentiable_directComputedCoeff J s h Cstar ρ q).continuous

theorem differentiableOn_directComputedMeanOffset {D : ℝ} (hϑ : 0 ≤ ϑ)
    (hexp : PosteriorExpMoment prior s z (ϑ) D) :
    DifferentiableOn ℂ (directComputedMeanOffset prior J s h Cstar ρ z mhat d q)
      (directComputedOpen ϑ prior J s h Cstar ρ z mhat d q) := by
  have hm : AEStronglyMeasurable (fun y => realEuclideanComplexification
      (Channel.posteriorFluctuation prior s z y)) (Channel.posterior prior s z) :=
    realEuclideanComplexification.continuous.comp_aestronglyMeasurable
      (measurable_posteriorFluctuation (prior:=prior) s z).aestronglyMeasurable
  exact (differentiableOn_retainedTrajCCMoment prior s z (z-mhat) (hullTestedTime s h)
    (directComputedAuxPoint J h Cstar ρ z mhat d)
    (directComputed_start_integrable prior s z mhat hϑ hexp) hm
    (fun y => by simpa only [LinearIsometry.norm_map] using
      norm_fluctuation_le_one_add_eulerTiltStatistic prior s z (z-mhat) y)).comp
    (differentiable_directComputedCoeff J s h Cstar ρ q).differentiableOn (fun _ ha => ha)

theorem differentiableOn_directComputedField {D : ℝ} (hϑ : 0 ≤ ϑ)
    (hexp : PosteriorExpMoment prior s z (ϑ) D) :
    DifferentiableOn ℂ (directComputedField prior J s h Cstar ρ z mhat d q)
      (directComputedOpen ϑ prior J s h Cstar ρ z mhat d q) :=
  ((Complex.differentiable_exp.comp (differentiable_id.sub_const (s:ℂ))).differentiableOn).smul
    (differentiableOn_directComputedMeanOffset prior J s h Cstar ρ z mhat d q hϑ hexp)

theorem differentiableOn_directComputedFieldHat {D : ℝ} (hϑ : 0 ≤ ϑ)
    (hexp : PosteriorExpMoment prior s z (ϑ) D) :
    DifferentiableOn ℂ (directComputedFieldHat prior J s h Cstar ρ z mhat d q)
      (directComputedOpen ϑ prior J s h Cstar ρ z mhat d q) :=
  (differentiableOn_directComputedField prior J s h Cstar ρ z mhat d q hϑ hexp).sub
    (((Complex.differentiable_exp.comp (differentiable_id.sub_const (s:ℂ))).differentiableOn).smul
      (differentiableOn_const _))

/-- A uniform scalar margin implies the required pointwise tilt guard on each ellipse. -/
theorem directComputed_point_tilt_small (hJ : J≠0) (hh : 0<h) (h3 : 3*h≤Real.log 2)
    (hC : 32≤Cstar) (hρ : 1≤ρ) (hρ' : ρ≤21/20) {L D Q δ Ec : ℝ}
    (hT : PositiveTrajectoryTested ϑ prior s z (hullTestedTime s h)
      (directComputedAuxPoint J h Cstar ρ z mhat d) L D Q δ)
    (hc : 64*(34*h^2)*(retainedTrajCCBudget ϑ L D Q δ Ec +
      Real.log (16/(((4*ϑ/15))*min 1 L)))≤(4*ϑ/15)) {u : ℂ}
    (hu : u ∈ panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) ρ) :
    64*‖Predictor.hullEulerOffset s h u‖*(retainedTrajCCBudget ϑ L D Q δ Ec +
      Real.log (16/(((4*ϑ/15))*min 1 L)))≤(4*ϑ/15) := by
  obtain ⟨_,_,_,_,_,_,hcu⟩ := hull_coefficients_on_ellipse hJ s hh h3 hρ hρ' hC q hu
  obtain ⟨_,_,_,_,_,_,hus,_⟩ := hullTotalWeight_on_ellipse s hh h3 hρ hρ' q hu
  have hnorm : ‖Predictor.hullEulerOffset s h u‖≤34*h^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hus hh.le]
  have he : 0<min 1 L := lt_min (by norm_num) hT.scale_pos
  have hϑp := hT.theta_pos
  have hϑ1 := hT.theta_le
  have hden : ((4*ϑ/15):ℝ)*min 1 L≤(4*ϑ/15) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (min_le_left 1 L)
      (by have := hT.theta_pos; positivity)
  have hlog : 0≤Real.log (16/(((4*ϑ/15))*min 1 L)) := Real.log_nonneg (by
    rw [le_div_iff₀ (by positivity)]; linarith)
  have hB := one_le_retainedTrajCCBudget (Ec:=Ec) hT
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm (by norm_num))
    (by linarith)).trans hc

/-- The complete closed direct ellipse is contained in the open nonzero-partition domain.
The domain inclusion is derived; no holomorphy, slab or nonvanishing premise is assumed. -/
theorem panelEllipse_subset_directComputedOpen (hJ : J≠0) (hh : 0<h)
    (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (hρ : 1≤ρ) (hρ' : ρ≤21/20)
    {L D Q δ Ec : ℝ}
    (hT : PositiveTrajectoryTested ϑ prior s z (hullTestedTime s h)
      (directComputedAuxPoint J h Cstar ρ z mhat d) L D Q δ)
    (hmhat : ‖mhat-Channel.posteriorMean prior s z‖≤Ec)
    (hc : 64*(34*h^2)*(retainedTrajCCBudget ϑ L D Q δ Ec +
      Real.log (16/(((4*ϑ/15))*min 1 L)))≤(4*ϑ/15)) :
    panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) ρ ⊆
      directComputedOpen ϑ prior J s h Cstar ρ z mhat d q := by
  intro u hu
  obtain ⟨_,hς,_,hσ⟩ := hullCoefficients_on_ellipse hJ s hh h3 hρ hρ' hC q hu
  have hc' := directComputed_point_tilt_small prior J s h Cstar ρ z mhat d q
    hJ hh h3 hC hρ hρ' hT hc hu
  have hcontrol := retainedTrajCC_hull_control hT hmhat hσ hc'
  have hsector := (hull_coefficients_on_ellipse hJ s hh h3 hρ hρ' hC q hu).2.2.2.1
  have hB := one_le_retainedTrajCCBudget (Ec:=Ec) hT
  have hlog : 0≤Real.log (16/(((4*ϑ/15))*min 1 L)) := by
    have he : 0<min 1 L := lt_min (by norm_num) hT.scale_pos
    have hϑp := hT.theta_pos
    have hϑ1 := hT.theta_le
    exact Real.log_nonneg (by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [min_le_left 1 L])
  have hcn : 2*‖Predictor.hullEulerOffset s h u‖<(2*ϑ/3) := by
    have h1 : 64*‖Predictor.hullEulerOffset s h u‖*1≤(4*ϑ/15) := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hc'
      linarith
    nlinarith [norm_nonneg (Predictor.hullEulerOffset s h u)]
  change directComputedCoeff J s h Cstar ρ q u ∈
    retainedTrajCCDom prior s z (z-mhat) _ _ _
  rw [directComputedCoeff_eq hς]
  refine ⟨⟨?_,?_,hcn⟩,?_⟩
  · intro k
    exact (hsector k.1.1 k.1.2 k.2).1
  · change 2*∑ k, (hullWeightsAt J s h Cstar ρ q u k).re<1
    linarith [hσ.sum_re_le]
  · change hullIntegral _ (fun _ => (1:ℂ)) _ _ ≠0
    simpa only [hullIntegral,smul_eq_mul,mul_one,partition] using hcontrol.1.2

end SqrtDiffusion.RhoJ.ExpG

