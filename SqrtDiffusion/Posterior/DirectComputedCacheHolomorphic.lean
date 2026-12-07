import SqrtDiffusion.Posterior.DirectComputedCacheControl
import SqrtDiffusion.Posterior.RetainedTrajectory.CCDomain

/-! Holomorphic direct computed-cache field on a derived open domain.
The ellipse parameter is arbitrary in [1,21/20], including the source rho_J.
Only conditional deterministic posterior control is claimed; executed acceptance
and ordered propagation remain separate obligations.
-/
noncomputable section
open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace Topology
namespace SqrtDiffusion.Posterior
open Predictor
variable {ι : Type*} [Fintype ι]

/-- Entire direct hull coefficients, without the removable total-weight denominator. -/
def directComputedCoeff (J : ℕ) (s h Cstar ρ : ℝ) (q : Fin J) (u : ℂ) :
    Option (HullIndex J) → ℂ
  | none => Predictor.hullEulerOffset s h u
  | some k => directHullWeightEntire J s h Cstar ρ q k.1.1 k.1.2 k.2 u

theorem differentiable_directComputedCoeff (J : ℕ) (s h Cstar ρ : ℝ) (q : Fin J) :
    Differentiable ℂ (directComputedCoeff J s h Cstar ρ q) := by
  apply differentiable_pi.mpr
  intro i
  cases i with
  | none =>
    change Differentiable ℂ (Predictor.hullEulerOffset s h)
    unfold Predictor.hullEulerOffset
    exact (((differentiable_hullScale s).sub_const 1).mul
      (differentiable_const _ |>.sub (differentiable_hullScale s))).div_const _
  | some k => exact differentiable_directHullWeightEntire J s h Cstar ρ q k.1.1 k.1.2 k.2

theorem directComputedCoeff_eq {J : ℕ} {s h Cstar ρ : ℝ} {q : Fin J} {u : ℂ}
    (hς : Predictor.hullTotalWeight s h u≠0) :
    directComputedCoeff J s h Cstar ρ q u =
      trajCoeff (hullWeightsAt J s h Cstar ρ q u) (Predictor.hullEulerOffset s h u) := by
  funext i
  cases i with
  | none => rfl
  | some k => exact (directHullWeight_eq_entire hς).symm

/-- The earlier fixed-wide-ellipse coefficient map is exactly the rho=26/25 case. -/
theorem directComputedCoeff_wide (J : ℕ) (s h Cstar : ℝ) (q : Fin J) :
    directComputedCoeff J s h Cstar (26/25) q = coarseHullCoeff J s h Cstar q := rfl

variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (J : ℕ) (s h Cstar ρ : ℝ) (z mhat : EuclideanSpace ℝ ι)
  (d : Fin J → Fin J → EuclideanSpace ℝ ι) (q : Fin J)

def directComputedOpen : Set ℂ :=
  directComputedCoeff J s h Cstar ρ q ⁻¹'
    retainedTrajCCDom prior s z (z-mhat) (hullTestedTime s h)
      (directComputedAuxPoint J h Cstar ρ z mhat d) (1/48)

def directComputedMeanOffset (u : ℂ) : EuclideanSpace ℂ ι :=
  normalizedHullIntegral (Channel.posterior prior s z)
    (fun y => realEuclideanComplexification (Channel.posteriorFluctuation prior s z y))
    (retainedTrajCCStat prior s z (z-mhat) (hullTestedTime s h)
      (directComputedAuxPoint J h Cstar ρ z mhat d))
    (directComputedCoeff J s h Cstar ρ q u)

/-- Mean offset relative to the exact starting posterior mean. -/
def directComputedField (u : ℂ) : EuclideanSpace ℂ ι :=
  Complex.exp (u-(s:ℂ)) • directComputedMeanOffset prior J s h Cstar ρ z mhat d q u

/-- Mean offset relative to the computed cache. -/
def directComputedFieldHat (u : ℂ) : EuclideanSpace ℂ ι :=
  directComputedField prior J s h Cstar ρ z mhat d q u -
    Complex.exp (u-(s:ℂ)) • realEuclideanComplexification (mhat-Channel.posteriorMean prior s z)

omit J h Cstar ρ d q in
/-- Starting exact-centre moment gives computed-centre integrability with exponent1/48.
No cache-error bound is needed for this integrability-only assertion. -/
theorem directComputed_start_integrable {D : ℝ}
    (hexp : PosteriorExpMoment prior s z (1/32) D) :
    Integrable (fun y => Real.exp ((1/48)*eulerTiltStatistic (z-mhat)
      (Channel.posteriorFluctuation prior s z y))) (Channel.posterior prior s z) := by
  exact (integrable_and_integral_exp_statistic_young
    (Channel.posteriorFluctuation prior s z)
    (measurable_posteriorFluctuation (prior:=prior) s z)
    (z-Channel.posteriorMean prior s z) (z-mhat)
    (by norm_num : (0:ℝ)≤1/48) (by norm_num : (3/2:ℝ)*(1/48)≤1/32)
    hexp.1 hexp.2).1

theorem isOpen_directComputedOpen {D : ℝ}
    (hexp : PosteriorExpMoment prior s z (1/32) D) :
    IsOpen (directComputedOpen prior J s h Cstar ρ z mhat d q) :=
  (isOpen_retainedTrajCCDom prior s z (z-mhat) (hullTestedTime s h)
    (directComputedAuxPoint J h Cstar ρ z mhat d)
    (directComputed_start_integrable prior s z mhat hexp)).preimage
    (differentiable_directComputedCoeff J s h Cstar ρ q).continuous

theorem differentiableOn_directComputedMeanOffset {D : ℝ}
    (hexp : PosteriorExpMoment prior s z (1/32) D) :
    DifferentiableOn ℂ (directComputedMeanOffset prior J s h Cstar ρ z mhat d q)
      (directComputedOpen prior J s h Cstar ρ z mhat d q) := by
  have hm : AEStronglyMeasurable (fun y => realEuclideanComplexification
      (Channel.posteriorFluctuation prior s z y)) (Channel.posterior prior s z) :=
    realEuclideanComplexification.continuous.comp_aestronglyMeasurable
      (measurable_posteriorFluctuation (prior:=prior) s z).aestronglyMeasurable
  exact (differentiableOn_retainedTrajCCMoment prior s z (z-mhat) (hullTestedTime s h)
    (directComputedAuxPoint J h Cstar ρ z mhat d)
    (directComputed_start_integrable prior s z mhat hexp) hm
    (fun y => by simpa only [LinearIsometry.norm_map] using
      norm_fluctuation_le_one_add_eulerTiltStatistic prior s z (z-mhat) y)).comp
    (differentiable_directComputedCoeff J s h Cstar ρ q).differentiableOn (fun _ ha => ha)

theorem differentiableOn_directComputedField {D : ℝ}
    (hexp : PosteriorExpMoment prior s z (1/32) D) :
    DifferentiableOn ℂ (directComputedField prior J s h Cstar ρ z mhat d q)
      (directComputedOpen prior J s h Cstar ρ z mhat d q) :=
  ((Complex.differentiable_exp.comp (differentiable_id.sub_const (s:ℂ))).differentiableOn).smul
    (differentiableOn_directComputedMeanOffset prior J s h Cstar ρ z mhat d q hexp)

theorem differentiableOn_directComputedFieldHat {D : ℝ}
    (hexp : PosteriorExpMoment prior s z (1/32) D) :
    DifferentiableOn ℂ (directComputedFieldHat prior J s h Cstar ρ z mhat d q)
      (directComputedOpen prior J s h Cstar ρ z mhat d q) :=
  (differentiableOn_directComputedField prior J s h Cstar ρ z mhat d q hexp).sub
    (((Complex.differentiable_exp.comp (differentiable_id.sub_const (s:ℂ))).differentiableOn).smul
      (differentiableOn_const _))

/-- The continuation is the actual complex channel moment, not an unrelated analytic field. -/
theorem directComputedMeanOffset_eq_channel (hJ : J≠0) (hh : 0<h)
    (hC : 0<Cstar) (hρ : 0<ρ) (u : ℂ) (hς : Predictor.hullTotalWeight s h u≠0) :
    directComputedMeanOffset prior J s h Cstar ρ z mhat d q u =
      channelComplexTiltCenteredMean prior s z
        (u-(s:ℂ),directComputedDisplacement J s h q d (mhat-Channel.posteriorMean prior s z) u) := by
  unfold directComputedMeanOffset
  rw [directComputedCoeff_eq hς]
  have he := (directComputedDensity_eq_likelihood prior hJ s hh hC hρ q u hς z mhat d).symm
  have hi := congrArg (fun H => ∫ y, H y •
    realEuclideanComplexification (Channel.posteriorFluctuation prior s z y)
    ∂Channel.posterior prior s z) he
  simpa only [directComputedDensity,retainedTrajCCLikelihood,channelComplexTiltDensity,
    integral_normalizedDensity_smul,normalizedHullIntegral,hullIntegral,partition,
    smul_eq_mul,mul_one,channelComplexTiltCenteredMean,eulerTiltNormalizedMoment,
    eulerTiltWeightedIntegral,eulerTiltPartitionIntegral,channelComplexTiltExponent] using hi

/-- Real restriction of the direct candidate's complex displacement. -/
theorem directComputed_param_real (t : ℝ) :
    ((t:ℂ)-(s:ℂ),directComputedDisplacement J s h q d
      (mhat-Channel.posteriorMean prior s z) (t:ℂ)) =
    channelComplexRealParameter (t-s)
      (directEulerCurve s z mhat t + hullRealDisplacement J s h d q t -
        directEulerCurve s z (Channel.posteriorMean prior s z) t) := by
  unfold channelComplexRealParameter directComputedDisplacement
  rw [Complex.ofReal_sub]
  congr 1
  rw [hullDisplacement_real]
  have e : Complex.exp ((t:ℂ)-(s:ℂ))-1 = ((Real.exp (t-s)-1:ℝ):ℂ) := by
    push_cast
    ring
  rw [e,Complex.coe_smul,←map_smul,←map_add]
  congr 1
  unfold directEulerCurve
  module

/-- The holomorphic field restricts to the actual posterior mean offset on the real curve. -/
theorem directComputedField_real (hJ : J≠0) (hh : 0<h) (hC : 0<Cstar) (hρ : 0<ρ)
    (t : ℝ) (hς : Predictor.hullTotalWeight s h (t:ℂ)≠0) :
    directComputedField prior J s h Cstar ρ z mhat d q (t:ℂ) =
      realEuclideanComplexification
        (Channel.posteriorMean prior t (directEulerCurve s z mhat t + hullRealDisplacement J s h d q t) -
          Real.exp (t-s) • Channel.posteriorMean prior s z) := by
  have he := directComputedMeanOffset_eq_channel prior J s h Cstar ρ z mhat d q
    hJ hh hC hρ (t:ℂ) hς
  have hp := directComputed_param_real prior J s h z mhat d q t
  have hmean := channelComplexTiltMean_real prior s (t-s) z
    (directEulerCurve s z mhat t + hullRealDisplacement J s h d q t -
      directEulerCurve s z (Channel.posteriorMean prior s z) t)
  have hpt : channelEulerPoint prior s (t-s) z
      (directEulerCurve s z mhat t + hullRealDisplacement J s h d q t -
        directEulerCurve s z (Channel.posteriorMean prior s z) t) =
      directEulerCurve s z mhat t + hullRealDisplacement J s h d q t := by
    unfold channelEulerPoint directEulerCurve
    module
  rw [hpt,show s+(t-s)=t by ring] at hmean
  rw [directComputedField,he,hp]
  rw [map_sub,map_smul,←hmean]
  unfold channelComplexTiltMean channelComplexRealParameter
  simp only [Complex.ofReal_sub,smul_add]
  have heR : Complex.exp ((t:ℂ)-(s:ℂ)) • realEuclideanComplexification (Channel.posteriorMean prior s z) =
      Real.exp (t-s) • realEuclideanComplexification (Channel.posteriorMean prior s z) := by
    rw [←Complex.ofReal_sub,←Complex.ofReal_exp]
    ext i
    simp
  rw [heR]
  module

/-- Real restriction with the computed cache as the centering term. -/
theorem directComputedFieldHat_real (hJ : J≠0) (hh : 0<h) (hC : 0<Cstar) (hρ : 0<ρ)
    (t : ℝ) (hς : Predictor.hullTotalWeight s h (t:ℂ)≠0) :
    directComputedFieldHat prior J s h Cstar ρ z mhat d q (t:ℂ) =
      realEuclideanComplexification
        (Channel.posteriorMean prior t (directEulerCurve s z mhat t + hullRealDisplacement J s h d q t) -
          Real.exp (t-s) • mhat) := by
  unfold directComputedFieldHat
  rw [directComputedField_real prior J s h Cstar ρ z mhat d q hJ hh hC hρ t hς]
  rw [←Complex.ofReal_sub,←Complex.ofReal_exp,Complex.coe_smul]
  simp only [map_sub,map_smul]
  module

/-- A uniform scalar margin implies the required pointwise tilt guard on each ellipse. -/
theorem directComputed_point_tilt_small (hJ : J≠0) (hh : 0<h) (h3 : 3*h≤Real.log 2)
    (hC : 32≤Cstar) (hρ : 1≤ρ) (hρ' : ρ≤21/20) {L D Q δ Ec : ℝ}
    (hT : PositiveTrajectoryTested prior s z (hullTestedTime s h)
      (directComputedAuxPoint J h Cstar ρ z mhat d) L D Q δ)
    (hc : 64*(34*h^2)*(retainedTrajCCBudget L D Q δ Ec +
      Real.log (16/((1/120)*min 1 L)))≤1/120) {u : ℂ}
    (hu : u ∈ panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) ρ) :
    64*‖Predictor.hullEulerOffset s h u‖*(retainedTrajCCBudget L D Q δ Ec +
      Real.log (16/((1/120)*min 1 L)))≤1/120 := by
  obtain ⟨_,_,_,_,_,_,hcu⟩ := hull_coefficients_on_ellipse hJ s hh h3 hρ hρ' hC q hu
  obtain ⟨_,_,_,_,_,_,hus,_⟩ := hullTotalWeight_on_ellipse s hh h3 hρ hρ' q hu
  have hnorm : ‖Predictor.hullEulerOffset s h u‖≤34*h^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hus hh.le]
  have he : 0<min 1 L := lt_min (by norm_num) hT.scale_pos
  have hden : (1/120:ℝ)*min 1 L≤1/120 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (min_le_left 1 L)
      (by norm_num : (0:ℝ)≤1/120)
  have hlog : 0≤Real.log (16/((1/120)*min 1 L)) := Real.log_nonneg (by
    rw [le_div_iff₀ (by positivity)]; linarith)
  have hB := one_le_retainedTrajCCBudget (Ec:=Ec) hT
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm (by norm_num))
    (by linarith)).trans hc

/-- The complete closed direct ellipse is contained in the open nonzero-partition domain.
The domain inclusion is derived; no holomorphy, slab or nonvanishing premise is assumed. -/
theorem panelEllipse_subset_directComputedOpen (hJ : J≠0) (hh : 0<h)
    (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (hρ : 1≤ρ) (hρ' : ρ≤21/20)
    {L D Q δ Ec : ℝ}
    (hT : PositiveTrajectoryTested prior s z (hullTestedTime s h)
      (directComputedAuxPoint J h Cstar ρ z mhat d) L D Q δ)
    (hmhat : ‖mhat-Channel.posteriorMean prior s z‖≤Ec)
    (hc : 64*(34*h^2)*(retainedTrajCCBudget L D Q δ Ec +
      Real.log (16/((1/120)*min 1 L)))≤1/120) :
    panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) ρ ⊆
      directComputedOpen prior J s h Cstar ρ z mhat d q := by
  intro u hu
  obtain ⟨_,hς,_,hσ⟩ := hullCoefficients_on_ellipse hJ s hh h3 hρ hρ' hC q hu
  have hc' := directComputed_point_tilt_small prior J s h Cstar ρ z mhat d q
    hJ hh h3 hC hρ hρ' hT hc hu
  have hcontrol := retainedTrajCC_hull_control hT hmhat hσ hc'
  have hsector := (hull_coefficients_on_ellipse hJ s hh h3 hρ hρ' hC q hu).2.2.2.1
  have hB := one_le_retainedTrajCCBudget (Ec:=Ec) hT
  have hlog : 0≤Real.log (16/((1/120)*min 1 L)) := by
    have he : 0<min 1 L := lt_min (by norm_num) hT.scale_pos
    exact Real.log_nonneg (by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [min_le_left 1 L])
  have hcn : 2*‖Predictor.hullEulerOffset s h u‖<1/48 := by
    have h1 : 64*‖Predictor.hullEulerOffset s h u‖*1≤1/120 := by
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

/-- Source-facing conditional holomorphic neighborhood of the direct cached field. -/
theorem directComputed_holomorphic_neighborhood (hJ : J≠0) (hh : 0<h)
    (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (hρ : 1≤ρ) (hρ' : ρ≤21/20)
    {L D Q δ Ec : ℝ}
    (hT : PositiveTrajectoryTested prior s z (hullTestedTime s h)
      (directComputedAuxPoint J h Cstar ρ z mhat d) L D Q δ)
    (hmhat : ‖mhat-Channel.posteriorMean prior s z‖≤Ec)
    (hc : 64*(34*h^2)*(retainedTrajCCBudget L D Q δ Ec +
      Real.log (16/((1/120)*min 1 L)))≤1/120) :
    IsOpen (directComputedOpen prior J s h Cstar ρ z mhat d q) ∧
    panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) ρ ⊆
      directComputedOpen prior J s h Cstar ρ z mhat d q ∧
    DifferentiableOn ℂ (directComputedFieldHat prior J s h Cstar ρ z mhat d q)
      (directComputedOpen prior J s h Cstar ρ z mhat d q) :=
  ⟨isOpen_directComputedOpen prior J s h Cstar ρ z mhat d q hT.exp_start,
   panelEllipse_subset_directComputedOpen prior J s h Cstar ρ z mhat d q
     hJ hh h3 hC hρ hρ' hT hmhat hc,
   differentiableOn_directComputedFieldHat prior J s h Cstar ρ z mhat d q hT.exp_start⟩

end SqrtDiffusion.Posterior
