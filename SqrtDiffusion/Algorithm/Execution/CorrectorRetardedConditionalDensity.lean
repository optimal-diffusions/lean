import SqrtDiffusion.Algorithm.Execution.CorrectorRetardedTilt
import SqrtDiffusion.Algorithm.Execution.CorrectorSignedConditionalDensity
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution.CorrectorV3
open MeasureTheory ProbabilityTheory Set ScoreProgram Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Diffusion.ProgressiveAverage
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H]
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta R : ℝ)
variable (z m : H → EuclideanSpace ℝ ι) (stored : H → CorrectorStored J ι)
variable (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
local notation "E" => EuclideanSpace ℝ ι

/-- The literal v3 reply is a deterministic field of the retained label, time and state. -/
def stateDrift (label : H) (u : ℝ) (x : E) : E :=
  (run score (driftProgram hJ s h eta R (z label) (m label) (stored label) u x)).1

theorem measurable_stateDrift (hz : Measurable z) (hm : Measurable m)
    (hp : Measurable stored) (hscore : Measurable (Function.uncurry score)) :
    Measurable (fun p : (H × ℝ) × E => stateDrift hJ s h eta R z m stored score p.1.1 p.1.2 p.2) :=
  measurable_driftProgram_result hJ s h eta R
    (hz.comp (measurable_fst.comp measurable_fst))
    (hm.comp (measurable_fst.comp measurable_fst)) measurable_snd
    (hp.comp (measurable_fst.comp measurable_fst))
    (measurable_snd.comp measurable_fst) score hscore

omit [MeasurableSpace H] in
theorem norm_stateDrift_le (heta : 0 < eta) (hR : 0 ≤ R) (label : H) (u : ℝ) (x : E) :
    ‖stateDrift hJ s h eta R z m stored score label u x‖ ≤ R :=
  norm_run_driftProgram_le hJ s h eta R heta hR score (z label) (m label) (stored label) u x

omit [MeasurableSpace H] in
theorem stateDrift_offDomain (label : H) (u : ℝ)
    (hu : u ∉ Icc 0 (correctorClock eta h)) (x : E) :
    stateDrift hJ s h eta R z m stored score label u x = 0 := by
  simp [stateDrift, run_driftProgram, hu]

variable (heta : 0 < eta) (hh : 0 ≤ h) (hR : 0 ≤ R)
variable (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored)
variable (hscore : Measurable (Function.uncurry score))
variable (μ : Measure H) [IsProbabilityMeasure μ]
local notation "horizon" => correctorClock_nonneg heta hh
local notation "Ω" => H × VectorPath 0 (correctorClock eta h) ι
local notation "Θ" => brownianCoefficient hJ s h eta R z m stored score
local notation "hprog" => isProgressive_brownianCoefficient hJ s h eta R z m stored score heta hh hz hm hp hscore
local notation "hK" => div_nonneg hR (Real.sqrt_nonneg (2 * eta))
local notation "hbound" => norm_brownianCoefficient_le hJ s h eta R z m stored score heta hR
local notation "Q" => auxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ
local instance : IsProbabilityMeasure Q :=
  isProbabilityMeasure_auxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ
local notation "κ" => condDistrib (Prod.snd : Ω → VectorPath 0 (correctorClock eta h) ι) Prod.fst Q
local notation "Y" => correctorBrownianBaseline (H := H) (ι := ι) h eta
local notation "D" => stateDrift hJ s h eta R z m stored score

omit [MeasurableSpace H] in
/-- Exact state-field recovery even on the literal time-zero extension. -/
theorem baselineDrift_intervalZero_eq (u : ℝ) (ω : Ω) :
    intervalZero (baselineDrift hJ s h eta R z m stored score) u ω =
      D ω.1 u (brownianScaledExtendedValue horizon (Real.sqrt (2 * eta)) u ω) := by
  by_cases hu : u ∈ Icc 0 (correctorClock eta h)
  · rw [intervalZero_of_mem _ ⟨u, hu⟩ ω]
    simp only [baselineDrift, labelledDrift, stateDrift, correctorBrownianBaseline,
      brownianValue, brownianScaledExtendedValue, projIcc_of_mem horizon hu]
  · rw [intervalZero_of_not_mem _ hu]
    exact (stateDrift_offDomain hJ s h eta R z m stored score ω.1 u hu _).symm

/-- Jointly measurable real RN density of the actual v3 conditional state law. -/
def stateDensity (q : H × Icc 0 (correctorClock eta h)) (x : E) : ℝ :=
  brownianConditionalStateDensityReal horizon μ Θ hprog hK hbound 1 (Real.sqrt (2 * eta)) q x

theorem measurable_stateDensity :
    Measurable (Function.uncurry (stateDensity hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ)) :=
  measurable_brownianConditionalStateDensityReal horizon μ Θ hprog hK hbound 1 (Real.sqrt (2 * eta))

local notation "ρ" => stateDensity hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ

/-- One common good-label set supplies true L1 densities at every positive time. -/
theorem stateDensity_properties :
    ∀ᵐ label ∂μ, ∀ t : Icc 0 (correctorClock eta h), 0 < t.val →
      Integrable (ρ (label,t)) volume ∧ (∫ x, ρ (label,t) x) = 1 ∧
      (∀ x, 0 ≤ ρ (label,t) x) ∧
      (volume : Measure E).withDensity (fun x => ENNReal.ofReal (ρ (label,t) x)) =
        (κ label).map (fun p => Real.sqrt (2 * eta) • p t) :=
  brownianConditionalStateDensityReal_properties horizon μ Θ hprog hK hbound 1
    (Real.sqrt (2 * eta)) (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))

/-- The weak residual uses the actual retained-label/time/state field, not a substituted path functional. -/
def mildResidual (f : E → ℝ) (r t : Icc 0 (correctorClock eta h)) (ω : Ω) : ℝ :=
  f (Y t ω) - Channel.heatCompactTest f (eta * (t.val-r.val)) (Y r ω) -
    ∫ p : ℝ × E,
      fderiv ℝ f (brownianScaledExtendedValue horizon (Real.sqrt (2 * eta)) p.1 ω +
        Real.sqrt (2 * (eta * (t.val-p.1))) • p.2)
        (D ω.1 p.1 (brownianScaledExtendedValue horizon (Real.sqrt (2 * eta)) p.1 ω))
      ∂(volume.restrict (Icc r.val t.val)).prod (stdGaussian E)

omit [MeasurableSpace H] in
theorem mildResidual_eq (f : E → ℝ) (r t : Icc 0 (correctorClock eta h)) (ω : Ω) :
    mildResidual hJ s h eta R z m stored score heta hh f r t ω =
      boundedDuhamelResidual horizon Θ 1 (Real.sqrt (2 * eta)) f r t ω := by
  have hs : Real.sqrt (2 * eta)^2 / 2 = eta := by rw [Real.sq_sqrt (by positivity)]; ring
  simp only [mildResidual, boundedDuhamelResidual, hs, brownianTiltedDriftOnTime, mul_one,
    correctorBrownianBaseline, ← baselineDrift_zeroExtension hJ s h eta R z m stored score heta,
    baselineDrift_intervalZero_eq hJ s h eta R z m stored score heta hh]

/-- The actual new Q supplies all compact-C2 tests and all ordered times on one label-full set. -/
theorem conditional_mildResidual_all_times_tests :
    ∀ᵐ label ∂μ, ∀ r t : Icc 0 (correctorClock eta h), r ≤ t → ∀ f : E → ℝ,
      ContDiff ℝ 2 f → HasCompactSupport f →
      (∫ p, mildResidual hJ s h eta R z m stored score heta hh f r t (label,p) ∂κ label) = 0 := by
  simpa only [mildResidual_eq hJ s h eta R z m stored score heta hh, auxiliaryTilt] using
    conditional_boundedDuhamelResidual_all_times_tests horizon μ Θ hprog hK hbound 1 (Real.sqrt (2 * eta))

end SqrtDiffusion.Algorithm.Execution.CorrectorV3
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution.CorrectorV3
open MeasureTheory ProbabilityTheory Set ScoreProgram Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Diffusion.ProgressiveAverage
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H]
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta R : ℝ)
variable (z m : H → EuclideanSpace ℝ ι) (stored : H → CorrectorStored J ι)
variable (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
variable (heta : 0 < eta) (hh : 0 ≤ h) (hR : 0 ≤ R)
variable (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored)
variable (hscore : Measurable (Function.uncurry score))
variable (μ : Measure H) [IsProbabilityMeasure μ]
local notation "E" => EuclideanSpace ℝ ι
local notation "horizon" => correctorClock_nonneg heta hh
local notation "Ω" => H × VectorPath 0 (correctorClock eta h) ι
local notation "Θ" => brownianCoefficient hJ s h eta R z m stored score
local notation "hprog" => isProgressive_brownianCoefficient hJ s h eta R z m stored score heta hh hz hm hp hscore
local notation "hK" => div_nonneg hR (Real.sqrt_nonneg (2 * eta))
local notation "hbound" => norm_brownianCoefficient_le hJ s h eta R z m stored score heta hR
local notation "Q" => auxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ
local instance : IsProbabilityMeasure Q :=
  isProbabilityMeasure_auxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ
local notation "κ" => condDistrib (Prod.snd : Ω → VectorPath 0 (correctorClock eta h) ι) Prod.fst Q
local notation "Y" => correctorBrownianBaseline (H := H) (ι := ι) h eta
local notation "D" => stateDrift hJ s h eta R z m stored score
local notation "ρ" => stateDensity hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ

def heatDriftAverage (f : E → ℝ) (label : H) (t u : ℝ) (x : E) : ℝ :=
  ∫ g : E, fderiv ℝ f (x + Real.sqrt (2*(eta*(t-u))) • g) (D label u x) ∂stdGaussian E

include hz hm hp hscore in
theorem measurable_heatDriftAverage {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (label : H) (t : ℝ) :
    Measurable (fun q : ℝ × E => heatDriftAverage hJ s h eta R z m stored score f label t q.1 q.2) := by
  have hD : Measurable (fun q : ℝ × E => D label q.1 q.2) :=
    (measurable_stateDrift hJ s h eta R z m stored score hz hm hp hscore).comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hpos : Measurable (fun q : (ℝ × E) × E =>
      q.1.2 + Real.sqrt (2*(eta*(t-q.1.1))) • q.2) := by fun_prop
  have happ : Continuous (fun p : (E →L[ℝ] ℝ) × E => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hmF : Measurable (fun q : (ℝ × E) × E =>
      fderiv ℝ f (q.1.2 + Real.sqrt (2*(eta*(t-q.1.1))) • q.2) (D label q.1.1 q.1.2)) :=
    happ.measurable.comp (((Channel.continuous_compactTest_fderiv hf).measurable.comp hpos).prodMk
      (hD.comp measurable_fst))
  exact hmF.stronglyMeasurable.integral_prod_right'.measurable

include heta hR in
omit [MeasurableSpace H] in
theorem norm_heatDriftAverage_le {f : E → ℝ} {C : ℝ}
    (hC : ∀ x, ‖fderiv ℝ f x‖ ≤ C) (hC0 : 0 ≤ C)
    (label : H) (t u : ℝ) (x : E) :
    ‖heatDriftAverage hJ s h eta R z m stored score f label t u x‖ ≤ C * R := by
  apply (norm_integral_le_of_norm_le_const (μ := stdGaussian E) (C := C*R) ?_).trans_eq (by simp)
  exact Eventually.of_forall fun g =>
    ((fderiv ℝ f (x + Real.sqrt (2*(eta*(t-u))) • g)).le_opNorm _).trans
      (mul_le_mul (hC _) (norm_stateDrift_le hJ s h eta R z m stored score heta hR label u x)
        (norm_nonneg _) hC0)

/-- Bounded measurable tests of the literal field transfer under the actual state RN density. -/
theorem heatDriftAverage_state_transport :
    ∀ᵐ label ∂μ, ∀ u : Icc 0 (correctorClock eta h), 0 < u.val → ∀ t : ℝ,
      ∀ f : E → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
      Integrable (fun p => heatDriftAverage hJ s h eta R z m stored score f label t u (Y u (label,p))) (κ label) ∧
      Integrable (fun x => ρ (label,u) x * heatDriftAverage hJ s h eta R z m stored score f label t u x) volume ∧
      (∫ p, heatDriftAverage hJ s h eta R z m stored score f label t u (Y u (label,p)) ∂κ label) =
        ∫ x, ρ (label,u) x * heatDriftAverage hJ s h eta R z m stored score f label t u x := by
  filter_upwards [brownianConditionalStateDensityReal_integral horizon μ Θ hprog hK hbound 1
    (Real.sqrt (2*eta)) (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))] with label hlabel
  intro u hu t f hf hc
  obtain ⟨C₀,C₁,C₂,h₀,h₁,h₂,b₀,b₁,b₂⟩ := Channel.compactTest_bounds hf hc
  have hmA : Measurable (fun x : E => heatDriftAverage hJ s h eta R z m stored score f label t u x) :=
    (measurable_heatDriftAverage hJ s h eta R z m stored score hz hm hp hscore hf label t).comp
      (measurable_const.prodMk measurable_id)
  exact hlabel u hu _ hmA (C₁*R)
    (fun x => norm_heatDriftAverage_le hJ s h eta R z m stored score heta hR b₁ h₁ label t u x)

end SqrtDiffusion.Algorithm.Execution.CorrectorV3
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution.CorrectorV3
open MeasureTheory ProbabilityTheory Set ScoreProgram Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Diffusion.ProgressiveAverage
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H]
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta R : ℝ)
variable (z m : H → EuclideanSpace ℝ ι) (stored : H → CorrectorStored J ι)
variable (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
variable (heta : 0 < eta) (hh : 0 ≤ h) (hR : 0 ≤ R)
variable (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored)
variable (hscore : Measurable (Function.uncurry score))
variable (μ : Measure H) [IsProbabilityMeasure μ]
local notation "E" => EuclideanSpace ℝ ι
local notation "horizon" => correctorClock_nonneg heta hh
local notation "Ω" => H × VectorPath 0 (correctorClock eta h) ι
local notation "Θ" => brownianCoefficient hJ s h eta R z m stored score
local notation "hprog" => isProgressive_brownianCoefficient hJ s h eta R z m stored score heta hh hz hm hp hscore
local notation "hK" => div_nonneg hR (Real.sqrt_nonneg (2 * eta))
local notation "hbound" => norm_brownianCoefficient_le hJ s h eta R z m stored score heta hR
local notation "Q" => auxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ
local instance : IsProbabilityMeasure Q :=
  isProbabilityMeasure_auxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ
local notation "κ" => condDistrib (Prod.snd : Ω → VectorPath 0 (correctorClock eta h) ι) Prod.fst Q
local notation "Y" => correctorBrownianBaseline (H := H) (ι := ι) h eta
local notation "D" => stateDrift hJ s h eta R z m stored score
local notation "ρ" => stateDensity hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ

include heta hR hz hm hp hscore in
private theorem integrable_heatDriftAverage_time_path {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (label : H)
    (t : Icc 0 (correctorClock eta h)) :
    Integrable (fun q : ℝ × VectorPath 0 (correctorClock eta h) ι =>
      heatDriftAverage hJ s h eta R z m stored score f label t q.1
        (brownianScaledExtendedValue horizon (Real.sqrt (2*eta)) q.1 (label,q.2)))
      ((volume.restrict (Icc (0:ℝ) t.val)).prod (κ label)) := by
  obtain ⟨C₀,C₁,C₂,h₀,h₁,h₂,b₀,b₁,b₂⟩ := Channel.compactTest_bounds hf hc
  have hX : Measurable (fun q : ℝ × VectorPath 0 (correctorClock eta h) ι =>
      brownianScaledExtendedValue horizon (Real.sqrt (2*eta)) q.1 (label,q.2)) :=
    (measurable_brownianScaledExtendedValue horizon (Real.sqrt (2*eta))).comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  exact (integrable_const (C₁*R)).mono'
    (((measurable_heatDriftAverage hJ s h eta R z m stored score hz hm hp hscore hf label t).comp
      (measurable_fst.prodMk hX)).aestronglyMeasurable)
    (Eventually.of_forall fun q => norm_heatDriftAverage_le hJ s h eta R z m stored score heta hR b₁ h₁ label t q.1 _)

include heta hR hz hm hp hscore in
/-- Genuine time/Gaussian Fubini in the actual weak residual. -/
theorem mildResidual_eq_time_average {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (t : Icc 0 (correctorClock eta h)) (ω : Ω) :
    mildResidual hJ s h eta R z m stored score heta hh f ⟨0,le_rfl,horizon⟩ t ω =
      f (Y t ω) - Channel.heatCompactTest f (eta*t.val) (Y ⟨0,le_rfl,horizon⟩ ω) -
        ∫ u in Icc (0:ℝ) t.val, heatDriftAverage hJ s h eta R z m stored score f ω.1 t u
          (brownianScaledExtendedValue horizon (Real.sqrt (2*eta)) u ω) := by
  obtain ⟨C₀,C₁,C₂,h₀,h₁,h₂,b₀,b₁,b₂⟩ := Channel.compactTest_bounds hf hc
  let X : ℝ → E := fun u => brownianScaledExtendedValue horizon (Real.sqrt (2*eta)) u ω
  have hX : Measurable X := (continuous_brownianScaledExtendedValue horizon (Real.sqrt (2*eta)) ω).measurable
  have hD : Measurable (fun q : ℝ × E => D ω.1 q.1 (X q.1)) :=
    (measurable_stateDrift hJ s h eta R z m stored score hz hm hp hscore).comp
      ((measurable_const.prodMk measurable_fst).prodMk (hX.comp measurable_fst))
  have hpos : Measurable (fun q : ℝ × E => X q.1 + Real.sqrt (2*(eta*(t.val-q.1))) • q.2) := by
    fun_prop
  have happ : Continuous (fun p : (E →L[ℝ] ℝ) × E => p.1 p.2) := continuous_fst.clm_apply continuous_snd
  have hF : Measurable (fun q : ℝ × E =>
      fderiv ℝ f (X q.1 + Real.sqrt (2*(eta*(t.val-q.1))) • q.2) (D ω.1 q.1 (X q.1))) :=
    happ.measurable.comp (((Channel.continuous_compactTest_fderiv hf).measurable.comp hpos).prodMk hD)
  have hi : Integrable (fun q : ℝ × E =>
      fderiv ℝ f (X q.1 + Real.sqrt (2*(eta*(t.val-q.1))) • q.2) (D ω.1 q.1 (X q.1)))
      ((volume.restrict (Icc (0:ℝ) t.val)).prod (stdGaussian E)) := by
    apply (integrable_const (C₁*R)).mono' hF.aestronglyMeasurable
    exact Eventually.of_forall fun q =>
      ((fderiv ℝ f _).le_opNorm _).trans
        (mul_le_mul (b₁ _) (norm_stateDrift_le hJ s h eta R z m stored score heta hR _ _ _)
          (norm_nonneg _) h₁)
  unfold mildResidual heatDriftAverage
  simp only [sub_zero]
  rw [integral_prod _ hi]

/-- Actual disintegration, rather than label independence of the coordinate, gives zero start. -/
theorem conditional_initial_zero :
    ∀ᵐ label ∂μ, ∀ᵐ p ∂κ label, Y ⟨0,le_rfl,horizon⟩ (label,p) = 0 := by
  have hd : μ ⊗ₘ κ = Q :=
    brownianEndpointTiltedMeasure_rawPath_disintegration horizon μ Θ hprog hK hbound 1
  have hz0 := brownianBaseline_initial_ae hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ
  rw [← hd] at hz0
  exact Measure.ae_ae_of_ae_compProd hz0

/-- Actual v3 weak density evolution, with one common label set and exact eta diffusivity. -/
theorem stateDensity_weak_mild :
    ∀ᵐ label ∂μ, ∀ t : Icc 0 (correctorClock eta h), 0 < t.val → ∀ f : E → ℝ,
      ContDiff ℝ 2 f → HasCompactSupport f →
      (∫ x, ρ (label,t) x * f x) = Channel.heatCompactTest f (eta*t.val) 0 +
        ∫ u in Ioo (0:ℝ) t.val, ∫ x,
          ρ (label,projIcc 0 (correctorClock eta h) horizon u) x *
            heatDriftAverage hJ s h eta R z m stored score f label t u x := by
  filter_upwards [conditional_mildResidual_all_times_tests hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ,
    conditional_initial_zero hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ,
    heatDriftAverage_state_transport hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ,
    brownianConditionalStateDensityReal_integral horizon μ Θ hprog hK hbound 1
      (Real.sqrt (2*eta)) (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))]
    with label hres hz0 htrans hrho
  intro t ht f hf hc
  obtain ⟨C₀,C₁,C₂,h₀,h₁,h₂,b₀,b₁,b₂⟩ := Channel.compactTest_bounds hf hc
  let r : Icc 0 (correctorClock eta h) := ⟨0,le_rfl,horizon⟩
  let A : ℝ → VectorPath 0 (correctorClock eta h) ι → ℝ := fun u p =>
    heatDriftAverage hJ s h eta R z m stored score f label t u
      (brownianScaledExtendedValue horizon (Real.sqrt (2*eta)) u (label,p))
  have hiA : Integrable (Function.uncurry A) ((volume.restrict (Icc (0:ℝ) t.val)).prod (κ label)) :=
    integrable_heatDriftAverage_time_path hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ hf hc label t
  have hiF : Integrable (fun p => f (Y t (label,p))) (κ label) :=
    (integrable_const C₀).mono'
      (hf.continuous.measurable.comp ((ContinuousMap.measurable_eval t).const_smul (Real.sqrt (2*eta)))).aestronglyMeasurable
      (Eventually.of_forall fun _ => b₀ _)
  have hzero : (fun p => Channel.heatCompactTest f (eta*t.val) (Y r (label,p))) =ᵐ[κ label]
      (fun _ => Channel.heatCompactTest f (eta*t.val) 0) := by
    filter_upwards [hz0] with p hp0
    simp only [r,hp0]
  have hiH : Integrable (fun p => Channel.heatCompactTest f (eta*t.val) (Y r (label,p))) (κ label) :=
    (integrable_const _).congr hzero.symm
  have H := hres r t t.property.1 f hf hc
  dsimp only [r] at H
  simp_rw [mildResidual_eq_time_average hJ s h eta R z m stored score heta hh hR hz hm hp hscore hf hc] at H
  change (∫ p, f (Y t (label,p)) - Channel.heatCompactTest f (eta*t.val) (Y r (label,p)) -
    (∫ u in Icc (0:ℝ) t.val, A u p) ∂κ label) = 0 at H
  have hiFH : Integrable (fun p => f (Y t (label,p)) - Channel.heatCompactTest f (eta*t.val) (Y r (label,p))) (κ label) := hiF.sub hiH
  have hiM : Integrable (fun p => ∫ u in Icc (0:ℝ) t.val, A u p) (κ label) := hiA.integral_prod_right
  rw [integral_sub hiFH hiM,integral_sub hiF hiH,
    integral_congr_ae hzero] at H
  simp only [integral_const,probReal_univ,one_smul] at H
  have hswap := integral_integral_swap hiA
  have hstate : (∫ u in Icc (0:ℝ) t.val, ∫ p, A u p ∂κ label) =
      ∫ u in Ioo (0:ℝ) t.val, ∫ x,
        ρ (label,projIcc 0 (correctorClock eta h) horizon u) x *
          heatDriftAverage hJ s h eta R z m stored score f label t u x := by
    rw [integral_Icc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro u hu
    have hU : u ∈ Icc (0:ℝ) (correctorClock eta h) := ⟨hu.1.le,hu.2.le.trans t.property.2⟩
    simpa only [A,correctorBrownianBaseline,brownianValue,brownianScaledExtendedValue,
      projIcc_of_mem horizon hU] using (htrans ⟨u,hU⟩ hu.1 t f hf hc).2.2
  have htest := (hrho t ht f hf.continuous.measurable C₀ b₀).2.2
  change (∫ p, f (Y t (label,p)) ∂κ label) = ∫ x, ρ (label,t) x * f x at htest
  rw [htest] at H
  rw [← hswap, hstate] at H
  linarith


end SqrtDiffusion.Algorithm.Execution.CorrectorV3
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution.CorrectorV3
open MeasureTheory ProbabilityTheory Set ScoreProgram Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
variable {d : ℕ} {L : Type*} [MeasurableSpace L]
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta R : ℝ)
variable (z m : L → EuclideanSpace ℝ (Fin d)) (stored : L → CorrectorStored J (Fin d))
variable (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
variable (heta : 0 < eta) (hh : 0 ≤ h) (hR : 0 ≤ R)
variable (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored)
variable (hscore : Measurable (Function.uncurry score))
variable (μ : Measure L) [IsProbabilityMeasure μ]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Θ" => brownianCoefficient hJ s h eta R z m stored score
local notation "horizon" => correctorClock_nonneg heta hh
local notation "hprog" => isProgressive_brownianCoefficient hJ s h eta R z m stored score heta hh hz hm hp hscore
local notation "hK" => div_nonneg hR (Real.sqrt_nonneg (2 * eta))
local notation "hbound" => norm_brownianCoefficient_le hJ s h eta R z m stored score heta hR
local notation "D" => stateDrift hJ s h eta R z m stored score

/-- Actual corrector conditional density in the original unit-diffusivity clock. -/
def forwardStateDensity (label : L) (u : ℝ) (x : E) : ℝ :=
  conditionalRescaledStateDensity horizon μ Θ hprog hK hbound 1 (Real.sqrt (2*eta)) eta label u x

/-- Full triple integrability for the literal clipped program, with all original
labels and stored coordinates fixed. No density evolution equation is an input. -/
theorem forwardStateDensity_triple :
    ∀ᵐ label ∂μ, ∀ t ∈ Ioc (0:ℝ) (correctorClock eta h),
      Integrable (fun q : ℝ × (E × E) =>
        forwardStateDensity hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ label q.1 q.2.1 *
        Simulation.driftForwardKernel d (fun u x => eta⁻¹ • D label (u/eta) x)
          (eta*t) q.1 q.2.1 q.2.2) (volume.prod (volume.prod volume)) ∧
      (∫ q : ℝ × (E × E),
        |forwardStateDensity hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ label q.1 q.2.1 *
        Simulation.driftForwardKernel d (fun u x => eta⁻¹ • D label (u/eta) x)
          (eta*t) q.1 q.2.1 q.2.2| ∂(volume.prod (volume.prod volume))) ≤
        (R/eta)*Real.sqrt (2*(eta*t)) := by
  exact conditionalRescaledStateDensity_forward_triple horizon μ Θ hprog hK hbound 1
    (Real.sqrt (2*eta)) (ne_of_gt (Real.sqrt_pos.mpr (by positivity))) heta hR D
    (fun label => by
      have hmeas := measurable_stateDrift hJ s h eta R z m stored score hz hm hp hscore
      exact Measurable.comp (g := fun p : (L × ℝ) × E => D p.1.1 p.1.2 p.2)
        (f := fun q : ℝ × E => ((label,q.1),q.2)) hmeas
        ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
    (fun label u _ x => norm_stateDrift_le hJ s h eta R z m stored score heta hR label u x)
end SqrtDiffusion.Algorithm.Execution.CorrectorV3

namespace SqrtDiffusion.Algorithm.Execution.CorrectorV3
open MeasureTheory ProbabilityTheory Set ScoreProgram Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
variable {d : ℕ} {L : Type*} [MeasurableSpace L]
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta R : ℝ)
variable (z m : L → EuclideanSpace ℝ (Fin d)) (stored : L → CorrectorStored J (Fin d))
variable (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
variable (heta : 0 < eta) (hh : 0 ≤ h) (hR : 0 ≤ R)
variable (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored)
variable (hscore : Measurable (Function.uncurry score))
variable (μ : Measure L) [IsProbabilityMeasure μ]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Θ" => brownianCoefficient hJ s h eta R z m stored score
local notation "horizon" => correctorClock_nonneg heta hh
local notation "hprog" => isProgressive_brownianCoefficient hJ s h eta R z m stored score heta hh hz hm hp hscore
local notation "hK" => div_nonneg hR (Real.sqrt_nonneg (2 * eta))
local notation "hbound" => norm_brownianCoefficient_le hJ s h eta R z m stored score heta hR
local notation "D" => stateDrift hJ s h eta R z m stored score

/-- The literal forward operator pairs with the actual Gaussian directional
average, using the unchanged stored-label drift and genuine Fubini. -/
theorem forwardStateDensity_pairing :
    ∀ᵐ label ∂μ, ∀ t ∈ Ioc (0:ℝ) (correctorClock eta h), ∀ (f : E → ℝ),
      ContDiff ℝ 2 f → HasCompactSupport f →
      (∫ y, f y * Simulation.driftForwardOperator d
        (fun u x => eta⁻¹ • D label (u/eta) x)
        (forwardStateDensity hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ label)
        (eta*t) y) =
      ∫ q : ℝ × E,
        forwardStateDensity hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ label q.1 q.2 *
        (if q.1 ∈ Ioo (0:ℝ) (eta*t) then
          ∫ g : E, fderiv ℝ f (q.2 + Real.sqrt (2*(eta*t-q.1)) • g)
            (eta⁻¹ • D label (q.1/eta) q.2) ∂stdGaussian E else 0) ∂(volume.prod volume) := by
  filter_upwards [forwardStateDensity_triple hJ s h eta R z m stored score
    heta hh hR hz hm hp hscore μ] with label hlabel
  intro t ht f hf hc
  rw [Simulation.driftForwardOperator_pairing_of_integrable _ _ _ (hlabel t ht).1 hf hc]
  apply integral_congr_ae
  exact Eventually.of_forall fun q => by
    by_cases hu : q.1 ∈ Ioo (0:ℝ) (eta*t)
    · simp only [Simulation.driftForwardKernel,hu,ite_true]
      rw [← (Simulation.compactTest_heatForwardFactor hf hc (sub_pos.mpr hu.2)
        (eta⁻¹ • D label (q.1/eta) q.2) q.2).2]
    · simp only [Simulation.driftForwardKernel,hu,ite_false,mul_zero,integral_zero]
end SqrtDiffusion.Algorithm.Execution.CorrectorV3

noncomputable section
namespace SqrtDiffusion.Simulation
open MeasureTheory ProbabilityTheory Filter
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem v3_integrable_forwardTest_pairing
    (D : DriftFunction d) (r : ℝ → E → ℝ) (t : ℝ)
    (hi : Integrable (fun q : ℝ × (E × E) =>
      r q.1 q.2.1 * driftForwardKernel d D t q.1 q.2.1 q.2.2)
      (volume.prod (volume.prod volume)))
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    Integrable (fun q : ℝ × E => r q.1 q.2 *
      (∫ y, f y * driftForwardKernel d D t q.1 q.2 y)) (volume.prod volume) := by
  obtain ⟨C₀,C₁,C₂,h₀,h₁,h₂,b₀,b₁,b₂⟩ := Channel.compactTest_bounds hf hc
  have hassoc := measurePreserving_prodAssoc (volume : Measure ℝ)
    (volume : Measure E) (volume : Measure E)
  have hiA : Integrable (fun q : (ℝ × E) × E =>
      r q.1.1 q.1.2 * driftForwardKernel d D t q.1.1 q.1.2 q.2)
      ((volume.prod volume).prod volume) := hassoc.integrable_comp_of_integrable hi
  have hiF : Integrable (fun q : (ℝ × E) × E =>
      f q.2 * (r q.1.1 q.1.2 * driftForwardKernel d D t q.1.1 q.1.2 q.2))
      ((volume.prod volume).prod volume) := by
    apply (hiA.norm.const_mul C₀).mono'
      ((hf.continuous.measurable.comp measurable_snd).aestronglyMeasurable.mul hiA.aestronglyMeasurable)
    exact Eventually.of_forall fun q => by
      change ‖f q.2 * (r q.1.1 q.1.2 * driftForwardKernel d D t q.1.1 q.1.2 q.2)‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (b₀ _) (norm_nonneg _)
  apply hiF.integral_prod_left.congr
  exact Eventually.of_forall fun q => by
    change (∫ y : E, f y * (r q.1 q.2 * driftForwardKernel d D t q.1 q.2 y)) =
      r q.1 q.2 * (∫ y : E, f y * driftForwardKernel d D t q.1 q.2 y)
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by ring

private theorem v3_integrable_forwardOperator_of_triple
    (D : DriftFunction d) (r : ℝ → E → ℝ) (t : ℝ)
    (hi : Integrable (fun q : ℝ × (E × E) =>
      r q.1 q.2.1 * driftForwardKernel d D t q.1 q.2.1 q.2.2)
      (volume.prod (volume.prod volume))) :
    Integrable (driftForwardOperator d D r t) volume :=
  ((measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure E)
    (volume : Measure E)).integrable_comp_of_integrable hi).integral_prod_right
end SqrtDiffusion.Simulation
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution.CorrectorV3
open MeasureTheory ProbabilityTheory Set ScoreProgram Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
variable {d : ℕ} {L : Type*} [MeasurableSpace L]
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta R : ℝ)
variable (z m : L → EuclideanSpace ℝ (Fin d)) (stored : L → CorrectorStored J (Fin d))
variable (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
variable (heta : 0 < eta) (hh : 0 ≤ h) (hR : 0 ≤ R)
variable (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored)
variable (hscore : Measurable (Function.uncurry score))
variable (μ : Measure L) [IsProbabilityMeasure μ]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Θ" => brownianCoefficient hJ s h eta R z m stored score
local notation "horizon" => correctorClock_nonneg heta hh
local notation "hprog" => isProgressive_brownianCoefficient hJ s h eta R z m stored score heta hh hz hm hp hscore
local notation "hK" => div_nonneg hR (Real.sqrt_nonneg (2 * eta))
local notation "hbound" => norm_brownianCoefficient_le hJ s h eta R z m stored score heta hR
local notation "D" => stateDrift hJ s h eta R z m stored score

local notation "Q" => auxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ
local instance : IsProbabilityMeasure Q := isProbabilityMeasure_auxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ
local notation "κ" => condDistrib (Prod.snd : L × VectorPath 0 (correctorClock eta h) (Fin d) → VectorPath 0 (correctorClock eta h) (Fin d)) Prod.fst Q
local notation "Y" => correctorBrownianBaseline (H := L) (ι := Fin d) h eta
/-- The exact already-integrated Gaussian test in the source's normalized clock. -/
def forwardTestIntegrand (f : E → ℝ) (label : L) (t : ℝ) (q : ℝ × E) : ℝ :=
  forwardStateDensity hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ label q.1 q.2 *
    (if q.1 ∈ Ioo (0:ℝ) (eta*t) then
      ∫ g : E, fderiv ℝ f (q.2 + Real.sqrt (2*(eta*t-q.1)) • g)
        (eta⁻¹ • D label (q.1/eta) q.2) ∂stdGaussian E else 0)

/-- Exact clock conversion, including its Jacobian, before any integration. -/
theorem forwardTestIntegrand_time_change (f : E → ℝ) (label : L) (t u : ℝ) (x : E) :
    eta * forwardTestIntegrand hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ f label t (eta*u,x) =
      if u ∈ Ioo (0:ℝ) t then
        stateDensity hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ (label, projIcc 0 (correctorClock eta h) horizon u) x *
        heatDriftAverage hJ s h eta R z m stored score f label t u x else 0 := by
  have he : eta*u ∈ Ioo (0:ℝ) (eta*t) ↔ u ∈ Ioo (0:ℝ) t := by
    constructor
    · intro hu; exact ⟨(mul_pos_iff_of_pos_left heta).mp hu.1,(mul_lt_mul_iff_right₀ heta).mp hu.2⟩
    · intro hu; exact ⟨mul_pos heta hu.1,mul_lt_mul_of_pos_left hu.2 heta⟩
  by_cases hu : u ∈ Ioo (0:ℝ) t
  · simp only [forwardTestIntegrand,he,hu,ite_true,
      forwardStateDensity,conditionalRescaledStateDensity,
      mul_div_cancel_left₀ _ heta.ne',stateDensity,heatDriftAverage,
      ← mul_sub, map_smul,smul_eq_mul,integral_const_mul]
    field_simp [heta.ne']
  · simp only [forwardTestIntegrand,he,hu,ite_false,mul_zero]

/-- The preceding exact Jacobian identity transports the full forward pairing. -/
theorem forwardTestIntegrand_integral_time_change
    (f : E → ℝ) (label : L) (t : ℝ)
    (hi : Integrable (forwardTestIntegrand hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ f label t)
      (volume.prod volume)) :
    (∫ q : ℝ × E, forwardTestIntegrand hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ f label t q ∂(volume.prod volume)) =
      ∫ u in Ioo (0:ℝ) t, ∫ x,
        stateDensity hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ (label, projIcc 0 (correctorClock eta h) horizon u) x *
        heatDriftAverage hJ s h eta R z m stored score f label t u x := by
  let F := forwardTestIntegrand hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ f label t
  have hchange : (∫ u : ℝ, ∫ x : E, F (u,x)) = ∫ u : ℝ, eta * (∫ x : E, F (eta*u,x)) := by
    have he := Measure.integral_comp_mul_left (fun u : ℝ => ∫ x : E, F (u,x)) eta
    simp only [abs_of_pos (inv_pos.mpr heta),smul_eq_mul] at he
    rw [integral_const_mul]
    calc
      _ = eta * (eta⁻¹ * (∫ u : ℝ, ∫ x : E, F (u,x))) := by
        rw [← mul_assoc,mul_inv_cancel₀ heta.ne',one_mul]
      _ = _ := congrArg (fun v => eta*v) he.symm
  rw [integral_prod _ hi,hchange]
  rw [← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  exact Eventually.of_forall fun u => by
    change eta * (∫ x : E, F (eta*u,x)) = _
    rw [← integral_const_mul]
    simp_rw [show ∀ x, eta * F (eta*u,x) = _ from fun x =>
      forwardTestIntegrand_time_change hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ f label t u x]
    by_cases hu : u ∈ Ioo (0:ℝ) t <;> simp [hu]
end SqrtDiffusion.Algorithm.Execution.CorrectorV3
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution.CorrectorV3
open MeasureTheory ProbabilityTheory Set ScoreProgram Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
variable {d : ℕ} {L : Type*} [MeasurableSpace L]
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta R : ℝ)
variable (z m : L → EuclideanSpace ℝ (Fin d)) (stored : L → CorrectorStored J (Fin d))
variable (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
variable (heta : 0 < eta) (hh : 0 ≤ h) (hR : 0 ≤ R)
variable (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored)
variable (hscore : Measurable (Function.uncurry score))
variable (μ : Measure L) [IsProbabilityMeasure μ]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Θ" => brownianCoefficient hJ s h eta R z m stored score
local notation "horizon" => correctorClock_nonneg heta hh
local notation "hprog" => isProgressive_brownianCoefficient hJ s h eta R z m stored score heta hh hz hm hp hscore
local notation "hK" => div_nonneg hR (Real.sqrt_nonneg (2 * eta))
local notation "hbound" => norm_brownianCoefficient_le hJ s h eta R z m stored score heta hR
local notation "D" => stateDrift hJ s h eta R z m stored score

local notation "Q" => auxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ
local instance : IsProbabilityMeasure Q := isProbabilityMeasure_auxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ
local notation "κ" => condDistrib (Prod.snd : L × VectorPath 0 (correctorClock eta h) (Fin d) → VectorPath 0 (correctorClock eta h) (Fin d)) Prod.fst Q
local notation "Y" => correctorBrownianBaseline (H := L) (ι := Fin d) h eta
theorem forwardTestIntegrand_integrable :
    ∀ᵐ label ∂μ, ∀ t ∈ Ioc (0:ℝ) (correctorClock eta h), ∀ (f : E → ℝ),
      ContDiff ℝ 2 f → HasCompactSupport f →
      Integrable (forwardTestIntegrand hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ f label t)
        (volume.prod volume) := by
  filter_upwards [forwardStateDensity_triple hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ]
    with label hlabel
  intro t ht f hf hc
  apply (Simulation.v3_integrable_forwardTest_pairing _ _ _ (hlabel t ht).1 hf hc).congr
  exact Eventually.of_forall fun q => by
    unfold forwardTestIntegrand
    by_cases hu : q.1 ∈ Ioo (0:ℝ) (eta*t)
    · simp only [Simulation.driftForwardKernel,hu,ite_true]
      rw [← (Simulation.compactTest_heatForwardFactor hf hc (sub_pos.mpr hu.2)
        (eta⁻¹ • D label (q.1/eta) q.2) q.2).2]
    · simp only [Simulation.driftForwardKernel,hu,ite_false,mul_zero,integral_zero]

theorem forwardOperator_pairing_physical_time :
    ∀ᵐ label ∂μ, ∀ t ∈ Ioc (0:ℝ) (correctorClock eta h), ∀ (f : E → ℝ),
      ContDiff ℝ 2 f → HasCompactSupport f →
      (∫ y, f y * Simulation.driftForwardOperator d (fun u x => eta⁻¹ • D label (u/eta) x)
        (forwardStateDensity hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ label) (eta*t) y) =
      ∫ u in Ioo (0:ℝ) t, ∫ x,
        stateDensity hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ (label, projIcc 0 (correctorClock eta h) horizon u) x *
        heatDriftAverage hJ s h eta R z m stored score f label t u x := by
  filter_upwards [forwardStateDensity_pairing hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ,
    forwardTestIntegrand_integrable hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ]
    with label hpair hint
  intro t ht f hf hc
  rw [hpair t ht f hf hc]
  exact forwardTestIntegrand_integral_time_change hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ f label t
    (hint t ht f hf hc)

/-- Weak evolution expressed in the literal original forward operator after the
exact eta clock conversion. No Volterra uniqueness hypothesis is used. -/
theorem stateDensity_weak_forward_operator :
    ∀ᵐ label ∂μ, ∀ t : Icc 0 (correctorClock eta h), 0 < t.val → ∀ (f : E → ℝ),
      ContDiff ℝ 2 f → HasCompactSupport f →
      (∫ x, stateDensity hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ (label,t) x * f x) =
        Channel.heatCompactTest f (eta*t.val) 0 +
          ∫ y, f y * Simulation.driftForwardOperator d (fun u x => eta⁻¹ • D label (u/eta) x)
            (forwardStateDensity hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ label) (eta*t.val) y := by
  filter_upwards [stateDensity_weak_mild hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ,
    forwardOperator_pairing_physical_time hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ]
    with label hmild hpair
  intro t ht f hf hc
  rw [hmild t ht f hf hc, hpair t ⟨ht,t.property.2⟩ f hf hc]
end SqrtDiffusion.Algorithm.Execution.CorrectorV3

noncomputable section
namespace SqrtDiffusion.Simulation
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem v3_integrable_heatDensity {r : ℝ} (hr : 0 < r) :
    Integrable (heatDensity d r) volume := by
  have hm : Measurable (heatDensity d r) := (measurable_heatDensity d).of_uncurry_left
  have he := congrArg (fun ν : Measure E => ν Set.univ) (heatGaussian_eq_withDensity d hr)
  rw [Measure.map_apply (by fun_prop) MeasurableSet.univ,
    withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at he
  simp only [Set.preimage_univ,measure_univ] at he
  have hi := integrable_toReal_of_lintegral_ne_top hm.ennreal_ofReal.aemeasurable
    (show (∫⁻ x, ENNReal.ofReal (heatDensity d r x)) ≠ ⊤ by rw [← he]; exact ENNReal.one_ne_top)
  simpa only [ENNReal.toReal_ofReal (heatDensity_pos d hr _).le] using hi

private theorem v3_heatCompactTest_eq_heatDensity {f : E → ℝ} (hf : Measurable f)
    {r : ℝ} (hr : 0 < r) :
    Channel.heatCompactTest f r 0 = ∫ x, heatDensity d r x * f x := by
  have hm : Measurable (fun x => ENNReal.ofReal (heatDensity d r x)) :=
    (measurable_heatDensity d).of_uncurry_left.ennreal_ofReal
  calc
    _ = ∫ g : E, f (Real.sqrt (2*r) • g) ∂stdGaussian E := by
      simp only [Channel.heatCompactTest,Channel.gaussianScaleCompactTest,zero_add]
    _ = ∫ x, f x ∂(stdGaussian E).map (fun g => Real.sqrt (2*r) • g) :=
      (integral_map (by fun_prop) hf.aestronglyMeasurable).symm
    _ = ∫ x, f x ∂(volume : Measure E).withDensity (fun x => ENNReal.ofReal (heatDensity d r x)) := by
      rw [heatGaussian_eq_withDensity d hr]
    _ = _ := by
      rw [integral_withDensity_eq_integral_toReal_smul hm
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      simp only [ENNReal.toReal_ofReal (heatDensity_pos d hr _).le,smul_eq_mul]
end SqrtDiffusion.Simulation
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution.CorrectorV3
open MeasureTheory ProbabilityTheory Set ScoreProgram Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
variable {d : ℕ} {L : Type*} [MeasurableSpace L]
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta R : ℝ)
variable (z m : L → EuclideanSpace ℝ (Fin d)) (stored : L → CorrectorStored J (Fin d))
variable (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
variable (heta : 0 < eta) (hh : 0 ≤ h) (hR : 0 ≤ R)
variable (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored)
variable (hscore : Measurable (Function.uncurry score))
variable (μ : Measure L) [IsProbabilityMeasure μ]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Θ" => brownianCoefficient hJ s h eta R z m stored score
local notation "horizon" => correctorClock_nonneg heta hh
local notation "hprog" => isProgressive_brownianCoefficient hJ s h eta R z m stored score heta hh hz hm hp hscore
local notation "hK" => div_nonneg hR (Real.sqrt_nonneg (2 * eta))
local notation "hbound" => norm_brownianCoefficient_le hJ s h eta R z m stored score heta hR
local notation "D" => stateDrift hJ s h eta R z m stored score

local notation "Q" => auxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ
local instance : IsProbabilityMeasure Q := isProbabilityMeasure_auxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ
local notation "κ" => condDistrib (Prod.snd : L × VectorPath 0 (correctorClock eta h) (Fin d) → VectorPath 0 (correctorClock eta h) (Fin d)) Prod.fst Q
local notation "Y" => correctorBrownianBaseline (H := L) (ι := Fin d) h eta
 theorem forwardStateDensity_rescale (label : L)
    (t : Icc 0 (correctorClock eta h)) (x : E) :
    forwardStateDensity hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ label (eta*t.val) x =
      stateDensity hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ (label,t) x := by
  simp only [forwardStateDensity,conditionalRescaledStateDensity,stateDensity,
    mul_div_cancel_left₀ _ heta.ne',projIcc_of_mem horizon t.property]

/-- The actual retained-label density obeys the literal forward Volterra equation
in the eta-normalized clock. Smooth-test determination supplies spatial AE equality;
no mild-equation oracle or uniqueness hypothesis is present. -/
theorem forwardStateDensity_equation :
    ∀ᵐ label ∂μ, ∀ t : Icc 0 (correctorClock eta h), 0 < t.val → ∀ᵐ x ∂(volume : Measure E),
      forwardStateDensity hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ label (eta*t.val) x =
        Simulation.heatDensity d (eta*t.val) x +
          Simulation.driftForwardOperator d (fun u y => eta⁻¹ • D label (u/eta) y)
            (forwardStateDensity hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ label) (eta*t.val) x := by
  filter_upwards [stateDensity_weak_forward_operator hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ,
    brownianConditionalStateDensityReal_properties horizon μ Θ hprog hK hbound 1
      (Real.sqrt (2*eta)) (ne_of_gt (Real.sqrt_pos.mpr (by positivity))),
    forwardStateDensity_triple hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ]
    with label hweak hdensity htriple
  intro t ht
  simp only [forwardStateDensity_rescale hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ]
  let rho := stateDensity hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ (label,t)
  let O := Simulation.driftForwardOperator d (fun u y => eta⁻¹ • D label (u/eta) y)
    (forwardStateDensity hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ label) (eta*t.val)
  have hiρ : Integrable rho volume := (hdensity t ht).1
  have hiO : Integrable O volume := Simulation.v3_integrable_forwardOperator_of_triple _ _ _
    (htriple t ⟨ht,t.property.2⟩).1
  have hiH : Integrable (Simulation.heatDensity d (eta*t.val)) volume :=
    Simulation.v3_integrable_heatDensity (mul_pos heta ht)
  apply ae_eq_of_integral_contDiff_smul_eq hiρ.locallyIntegrable (hiH.add hiO).locallyIntegrable
  intro g hg hgc
  have hg2 : ContDiff ℝ 2 g := hg.of_le (by simp)
  obtain ⟨C₀,C₁,C₂,h₀,h₁,h₂,b₀,b₁,b₂⟩ := Channel.compactTest_bounds hg2 hgc
  have hiHg := hiH.bdd_mul hg2.continuous.aestronglyMeasurable (Eventually.of_forall b₀)
  have hiOg := hiO.bdd_mul hg2.continuous.aestronglyMeasurable (Eventually.of_forall b₀)
  change (∫ x, g x * rho x) = ∫ x, g x * (Simulation.heatDensity d (eta*t.val) x + O x)
  simp_rw [mul_add]
  rw [integral_add hiHg hiOg]
  have he := hweak t ht g hg2 hgc
  rw [Simulation.v3_heatCompactTest_eq_heatDensity hg2.continuous.measurable (mul_pos heta ht)] at he
  simpa only [rho,O,mul_comm] using he
end SqrtDiffusion.Algorithm.Execution.CorrectorV3


noncomputable section
namespace SqrtDiffusion.Algorithm.Execution.CorrectorV3
open MeasureTheory ProbabilityTheory Set ScoreProgram Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
variable {d : ℕ} {L : Type*} [MeasurableSpace L]
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta R : ℝ)
variable (z m : L → EuclideanSpace ℝ (Fin d)) (stored : L → CorrectorStored J (Fin d))
variable (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
variable (heta : 0 < eta) (hh : 0 ≤ h) (hR : 0 ≤ R)
variable (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored)
variable (hscore : Measurable (Function.uncurry score))
variable (μ : Measure L) [IsProbabilityMeasure μ]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Θ" => brownianCoefficient hJ s h eta R z m stored score
local notation "horizon" => correctorClock_nonneg heta hh
local notation "hprog" => isProgressive_brownianCoefficient hJ s h eta R z m stored score heta hh hz hm hp hscore
local notation "hK" => div_nonneg hR (Real.sqrt_nonneg (2 * eta))
local notation "hbound" => norm_brownianCoefficient_le hJ s h eta R z m stored score heta hR
local notation "D" => stateDrift hJ s h eta R z m stored score

local notation "Q" => auxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ
local instance : IsProbabilityMeasure Q := isProbabilityMeasure_auxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ
local notation "κ" => condDistrib (Prod.snd : L × VectorPath 0 (correctorClock eta h) (Fin d) → VectorPath 0 (correctorClock eta h) (Fin d)) Prod.fst Q
local notation "Y" => correctorBrownianBaseline (H := L) (ι := Fin d) h eta
include hz hm hp hscore in
 theorem measurable_normalizedDrift (label : L) :
    Measurable (fun q : ℝ × E => eta⁻¹ • D label (q.1/eta) q.2) := by
  have hmD := measurable_stateDrift hJ s h eta R z m stored score hz hm hp hscore
  exact (Measurable.comp (g := fun p : (L × ℝ) × E => D p.1.1 p.1.2 p.2)
    (f := fun q : ℝ × E => ((label,q.1/eta),q.2)) hmD
    ((measurable_const.prodMk (measurable_fst.div_const eta)).prodMk measurable_snd)).const_smul eta⁻¹

include heta hR in
omit [MeasurableSpace L] in
 theorem norm_normalizedDrift_le (label : L) (u : ℝ) (y : E) :
    ‖eta⁻¹ • D label (u/eta) y‖ ≤ R/eta := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr heta)]
  calc
    _ ≤ eta⁻¹ * R := mul_le_mul_of_nonneg_left
      (norm_stateDrift_le hJ s h eta R z m stored score heta hR label _ y)
      (inv_nonneg.mpr heta.le)
    _ = _ := by ring

set_option maxHeartbeats 800000 in
/-- The original signed L1 correction series at the exact normalized corrector clock. -/
def signedStateDensity (label : L) (t : Icc 0 (correctorClock eta h))
    (ht : 0 < t.val) : E → ℝ :=
  Simulation.driftSignedEndpointDensity d (fun u y => eta⁻¹ • D label (u/eta) y)
    (h := eta*t.val) (β := R/eta) (mul_pos heta ht) (div_nonneg hR heta.le)
    ((measurable_normalizedDrift hJ s h eta R z m stored score hz hm hp hscore label).comp
      (measurable_subtype_coe.comp measurable_fst |>.prodMk measurable_snd))
    (fun u _ y => norm_normalizedDrift_le hJ s h eta R z m stored score heta hR label u y) 0

/-- Actual retained-label conditional density equals the original signed parametrix
series. The smallness gate uses exactly R/eta and eta*correctorClock. -/
theorem stateDensity_eq_signed
    (hsmall : (R/eta)^2 * (eta * correctorClock eta h) * 2 ≤ 1/128) :
    ∀ᵐ label ∂μ, ∀ t : Icc 0 (correctorClock eta h), ∀ ht : 0 < t.val,
      stateDensity hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ (label,t) =ᵐ[volume]
        signedStateDensity hJ s h eta R z m stored score heta hR hz hm hp hscore label t ht := by
  filter_upwards [forwardStateDensity_equation hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ,
    brownianConditionalStateDensityReal_properties horizon μ Θ hprog hK hbound 1
      (Real.sqrt (2*eta)) (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))] with label heq hρ
  let r := forwardStateDensity hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ label
  have htime (u : ℝ) (hu : u ∈ Ioc (0:ℝ) (eta * correctorClock eta h)) :
      u/eta ∈ Ioc (0:ℝ) (correctorClock eta h) :=
    ⟨div_pos hu.1 heta, (div_le_iff₀ heta).mpr (by nlinarith [hu.2])⟩
  have hproj (u : ℝ) (hu : u ∈ Ioc (0:ℝ) (eta * correctorClock eta h)) :
      0 < (projIcc 0 (correctorClock eta h) horizon (u/eta)).val := by
    rw [projIcc_of_mem horizon ⟨(htime u hu).1.le,(htime u hu).2⟩]
    exact (htime u hu).1
  have hr : Measurable (Function.uncurry r) := by
    change Measurable (fun q : ℝ × E => brownianConditionalStateDensityReal horizon μ Θ hprog hK hbound 1
      (Real.sqrt (2*eta)) (label,projIcc 0 (correctorClock eta h) horizon (q.1/eta)) q.2)
    exact Measurable.comp (g := Function.uncurry
      (brownianConditionalStateDensityReal horizon μ Θ hprog hK hbound 1 (Real.sqrt (2*eta))))
      (f := fun q : ℝ × E => ((label,projIcc 0 (correctorClock eta h) horizon (q.1/eta)),q.2))
      (measurable_brownianConditionalStateDensityReal horizon μ Θ hprog hK hbound 1 (Real.sqrt (2*eta)))
      ((measurable_const.prodMk ((continuous_projIcc (h := horizon)).measurable.comp
        (measurable_fst.div_const eta))).prodMk measurable_snd)
  have hrf (u : ℝ) (hu : u ∈ Ioc (0:ℝ) (eta * correctorClock eta h)) :=
    hρ (projIcc 0 (correctorClock eta h) horizon (u/eta)) (hproj u hu)
  have he (u : ℝ) (hu : u ∈ Ioc (0:ℝ) (eta * correctorClock eta h)) :
      ∀ᵐ y ∂volume, r u y = Simulation.heatDensity d u (y-0) +
        Simulation.driftForwardOperator d (fun v y => eta⁻¹ • D label (v/eta) y) r u y := by
    have hEq := heq ⟨u/eta, (htime u hu).1.le,(htime u hu).2⟩ (htime u hu).1
    simpa only [mul_div_cancel₀ _ heta.ne',sub_zero] using hEq
  intro t ht
  have hid := Simulation.eq_driftSignedEndpointDensity_of_equation d
    (fun u y => eta⁻¹ • D label (u/eta) y) (div_nonneg hR heta.le)
    (measurable_normalizedDrift hJ s h eta R z m stored score hz hm hp hscore label)
    (fun u _ y => norm_normalizedDrift_le hJ s h eta R z m stored score heta hR label u y)
    hsmall 0 r hr (fun u hu => (hrf u hu).1)
    (fun u hu => by
      change (∫ y, |brownianConditionalStateDensityReal horizon μ Θ hprog hK hbound 1
        (Real.sqrt (2*eta)) (label,projIcc 0 (correctorClock eta h) horizon (u/eta)) y|) ≤ 1
      simp_rw [abs_of_nonneg ((hrf u hu).2.2.1 _)]
      exact (hrf u hu).2.1.le) he
    (t := eta*t.val) ⟨mul_pos heta ht,mul_le_mul_of_nonneg_left t.property.2 heta.le⟩
  filter_upwards [hid] with y hy
  simpa only [r,forwardStateDensity_rescale,signedStateDensity] using hy

end SqrtDiffusion.Algorithm.Execution.CorrectorV3

noncomputable section
namespace SqrtDiffusion.Algorithm.Execution.CorrectorV3
open MeasureTheory ProbabilityTheory Set ScoreProgram Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
variable {d : ℕ} {L : Type*} [MeasurableSpace L]
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta R : ℝ)
variable (z m : L → EuclideanSpace ℝ (Fin d)) (stored : L → CorrectorStored J (Fin d))
variable (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
variable (heta : 0 < eta) (hh : 0 ≤ h) (hR : 0 ≤ R)
variable (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored)
variable (hscore : Measurable (Function.uncurry score))
variable (μ : Measure L) [IsProbabilityMeasure μ]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Θ" => brownianCoefficient hJ s h eta R z m stored score
local notation "horizon" => correctorClock_nonneg heta hh
local notation "hprog" => isProgressive_brownianCoefficient hJ s h eta R z m stored score heta hh hz hm hp hscore
local notation "hK" => div_nonneg hR (Real.sqrt_nonneg (2 * eta))
local notation "hbound" => norm_brownianCoefficient_le hJ s h eta R z m stored score heta hR
local notation "D" => stateDrift hJ s h eta R z m stored score

local notation "Q" => auxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ
local instance : IsProbabilityMeasure Q := isProbabilityMeasure_auxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ
local notation "κ" => condDistrib (Prod.snd : L × VectorPath 0 (correctorClock eta h) (Fin d) → VectorPath 0 (correctorClock eta h) (Fin d)) Prod.fst Q
local notation "Y" => correctorBrownianBaseline (H := L) (ι := Fin d) h eta
/-- The signed series represents the actual conditional endpoint probability law
under the unchanged tilted law, with the entire initial label retained. -/
theorem signedStateDensity_properties
    (hsmall : (R/eta)^2 * (eta * correctorClock eta h) * 2 ≤ 1/128) :
    ∀ᵐ label ∂μ, ∀ t : Icc 0 (correctorClock eta h), ∀ ht : 0 < t.val,
      Integrable (signedStateDensity hJ s h eta R z m stored score
        heta hR hz hm hp hscore label t ht) volume ∧
      (∫ y, signedStateDensity hJ s h eta R z m stored score
        heta hR hz hm hp hscore label t ht y) = 1 ∧
      (∀ᵐ y ∂volume, 0 ≤ signedStateDensity hJ s h eta R z m stored score
        heta hR hz hm hp hscore label t ht y) ∧
      (volume : Measure E).withDensity
        (fun y => ENNReal.ofReal (signedStateDensity hJ s h eta R z m stored score
          heta hR hz hm hp hscore label t ht y)) =
        (κ label).map (fun p => Real.sqrt (2*eta) • p t) := by
  filter_upwards [stateDensity_eq_signed hJ s h eta R z m stored score
    heta hh hR hz hm hp hscore μ hsmall,
    brownianConditionalStateDensityReal_properties horizon μ Θ hprog hK hbound 1
      (Real.sqrt (2*eta)) (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))] with label he hρ
  intro t ht
  have ha := he t ht
  refine ⟨(hρ t ht).1.congr ha, (integral_congr_ae ha).symm.trans (hρ t ht).2.1, ?_, ?_⟩
  · filter_upwards [ha] with y hy
    rw [← hy]
    exact (hρ t ht).2.2.1 y
  calc
    _ = (volume : Measure E).withDensity
        (fun y => ENNReal.ofReal (stateDensity hJ s h eta R z m stored score
          heta hh hR hz hm hp hscore μ (label,t) y)) := by
      apply withDensity_congr_ae
      filter_upwards [he t ht] with y hy
      exact congrArg ENNReal.ofReal hy.symm
    _ = _ := (hρ t ht).2.2.2

end SqrtDiffusion.Algorithm.Execution.CorrectorV3

