import SqrtDiffusion.Diffusion.BrownianPrefixConditionalLaw
import SqrtDiffusion.Algorithm.Execution.CorrectorRetardedConditionalDensity

noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian Filter
open scoped ENNReal Topology BigOperators
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b K : ℝ}
variable (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]
variable (Theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
variable (hTheta : IsProgressive (brownianHistoryFiltration hab) Theta)
variable (hK : 0 ≤ K) (hbound : ∀ t ω, ‖Theta t ω‖ ≤ K) (lambda sigma : ℝ)
local notation "Q" => brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
local instance : IsProbabilityMeasure Q := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda

def prefixFutureTime (s : Icc a b) (t : Icc s.val b) : Icc a b :=
  ⟨t.val,s.property.1.trans t.property.1,t.property.2⟩

/-- The actual conditional state at the cut is the observed endpoint, not a
new zero-start label or an independent replacement. -/
theorem brownianEndpointTiltedMeasure_prefix_state_support (s : Icc a b) :
    ∀ᵐ z ∂(Q).map (prefixObservation s),
      ∀ᵐ p ∂condDistrib (Prod.snd : H × VectorPath a b ι → VectorPath a b ι) (prefixObservation s) Q z,
        p s = z.2 ⟨s.val,s.property.1,le_rfl⟩ := by
  filter_upwards [brownianEndpointTiltedMeasure_conditional_prefix_support hab μ Theta hTheta hK hbound lambda s] with z hz
  filter_upwards [hz] with p hp
  exact congrArg (fun q : VectorPath a s.val ι => q ⟨s.val,s.property.1,le_rfl⟩) hp

/-- Positive-time actual global state marginals also have densities, retaining
the genuine random current state through the original prefix. -/
theorem brownianEndpointTiltedMeasure_prefix_state_absolutelyContinuous_volume (s : Icc a b) :
    ∀ᵐ z ∂(Q).map (prefixObservation s), ∀ t : Icc s.val b, s.val < t.val →
      ∀ c : ℝ, c ≠ 0 →
      (condDistrib (Prod.snd : H × VectorPath a b ι → VectorPath a b ι) (prefixObservation s) Q z).map
        (fun p => c • p (prefixFutureTime s t)) ≪ (volume : Measure (EuclideanSpace ℝ ι)) := by
  filter_upwards [brownianEndpointTiltedMeasure_prefix_increment_absolutelyContinuous_volume hab μ Theta hTheta hK hbound lambda s,
    brownianEndpointTiltedMeasure_prefix_state_support hab μ Theta hTheta hK hbound lambda s] with z hz hsupp
  intro t ht c hc
  let x := c • z.2 ⟨s.val,s.property.1,le_rfl⟩
  have hmap := (hz t ht c hc).map (measurable_const.add measurable_id : Measurable (fun y : EuclideanSpace ℝ ι => x+y))
  change Measure.map (fun y : EuclideanSpace ℝ ι => x+y) _ ≪
    Measure.map (fun y : EuclideanSpace ℝ ι => x+y) volume at hmap
  rw [map_add_left_eq_self (volume : Measure (EuclideanSpace ℝ ι)) x] at hmap
  have hmadd : Measurable (fun y : EuclideanSpace ℝ ι => x+y) := measurable_const.add measurable_id
  have hminc : Measurable (fun p : VectorPath a b ι => c • vectorFuture s.property.1 s.property.2 p t) :=
    ((ContinuousMap.measurable_eval t).comp (measurable_vectorFuture s.property.1 s.property.2)).const_smul c
  rw [Measure.map_map hmadd hminc] at hmap
  have he : (fun p : VectorPath a b ι => c • p (prefixFutureTime s t)) =ᵐ[
      condDistrib (Prod.snd : H × VectorPath a b ι → VectorPath a b ι) (prefixObservation s) Q z]
      (fun p => x+c • vectorFuture s.property.1 s.property.2 p t) := by
    filter_upwards [hsupp] with p hp
    change c • p (prefixFutureTime s t) = x+c • (p (prefixFutureTime s t)-p s)
    dsimp [x]
    rw [← hp,smul_sub]
    abel
  rw [Measure.map_congr he]
  exact hmap
end SqrtDiffusion.Diffusion
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian Filter
open scoped ENNReal Topology BigOperators
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b K : ℝ}
variable (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]
variable (Theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
variable (hTheta : IsProgressive (brownianHistoryFiltration hab) Theta)
variable (hK : 0 ≤ K) (hbound : ∀ t ω, ‖Theta t ω‖ ≤ K) (lambda sigma : ℝ)
local notation "Q" => brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
local instance : IsProbabilityMeasure Q := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
local notation "G" => stdGaussian (EuclideanSpace ℝ ι)
local notation "Y" => brownianScaledExtendedValue hab sigma
local notation "D" => brownianTiltedDriftOnTime Theta sigma lambda
local notation "R" => boundedDuhamelResidual hab Theta lambda sigma
variable (s : Icc a b)
local notation "κ" => condDistrib (Prod.snd : H × VectorPath a b ι → VectorPath a b ι) (prefixObservation s) Q
private theorem measurable_prefixFutureTime : Measurable (prefixFutureTime s) := by
  unfold prefixFutureTime
  fun_prop

private theorem measurable_prefix_global_value_map :
    Measurable (fun p : ((H × VectorPath a s.val ι) × Icc s.val b) × VectorPath a b ι => sigma • p.2 (prefixFutureTime s p.1.2)) :=
  (continuous_eval.measurable.comp (measurable_snd.prodMk ((measurable_prefixFutureTime s).comp measurable_fst.snd))).const_smul sigma

/-- The actual evaluation kernel, retaining the original label and time as parameters. -/
def brownianPrefixGlobalValueKernel : Kernel ((H × VectorPath a s.val ι) × Icc s.val b) (EuclideanSpace ℝ ι) :=
  ((Kernel.id : Kernel ((H × VectorPath a s.val ι) × Icc s.val b) ((H × VectorPath a s.val ι) × Icc s.val b)).prod
    (Kernel.prodMkRight (Icc s.val b) κ)).map (fun p => sigma • p.2 (prefixFutureTime s p.1.2))

 theorem brownianPrefixGlobalValueKernel_apply (q : (H × VectorPath a s.val ι) × Icc s.val b) :
    brownianPrefixGlobalValueKernel hab μ Theta hTheta hK hbound lambda sigma s q =
      (κ q.1).map (fun p => sigma • p (prefixFutureTime s q.2)) := by
  rw [brownianPrefixGlobalValueKernel,Kernel.map_apply _ (measurable_prefix_global_value_map sigma s),
    Kernel.prod_apply,Kernel.id_apply,Kernel.prodMkRight_apply,Measure.dirac_prod,
    Measure.map_map (measurable_prefix_global_value_map sigma s) (show Measurable (Prod.mk q) from measurable_const.prodMk measurable_id)]
  rfl

instance isMarkovKernel_brownianPrefixGlobalValueKernel :
    IsMarkovKernel (brownianPrefixGlobalValueKernel hab μ Theta hTheta hK hbound lambda sigma s) :=
  Kernel.IsMarkovKernel.map _ (measurable_prefix_global_value_map sigma s)

private def prefixGlobalGaussianLebesgueWeight (x : EuclideanSpace ℝ ι) : ℝ≥0∞ :=
  ENNReal.ofReal (((Real.sqrt (2*Real.pi))⁻¹)^Fintype.card ι * Real.exp (-‖x‖^2/2))

private theorem measurable_prefixGlobalGaussianLebesgueWeight : Measurable (prefixGlobalGaussianLebesgueWeight (ι := ι)) := by
  unfold prefixGlobalGaussianLebesgueWeight; fun_prop

private theorem prefixGlobalGaussianLebesgueWeight_ne_zero (x : EuclideanSpace ℝ ι) : prefixGlobalGaussianLebesgueWeight x ≠ 0 := by
  apply ne_of_gt
  unfold prefixGlobalGaussianLebesgueWeight
  exact ENNReal.ofReal_pos.mpr (by positivity)

/-- Jointly measurable Lebesgue density candidate. Representation is asserted
only on the good label set at positive times and nonzero scale. -/
def brownianPrefixGlobalStateDensity (q : (H × VectorPath a s.val ι) × Icc s.val b) (x : EuclideanSpace ℝ ι) : ℝ≥0∞ :=
  prefixGlobalGaussianLebesgueWeight x *
    (brownianPrefixGlobalValueKernel hab μ Theta hTheta hK hbound lambda sigma s).rnDeriv
      (Kernel.const ((H × VectorPath a s.val ι) × Icc s.val b) G) q x

 theorem measurable_brownianPrefixGlobalStateDensity :
    Measurable (Function.uncurry (brownianPrefixGlobalStateDensity hab μ Theta hTheta hK hbound lambda sigma s)) :=
  (measurable_prefixGlobalGaussianLebesgueWeight.comp measurable_snd).mul (Kernel.measurable_rnDeriv _ _)

 theorem brownianPrefixGlobalStateDensity_represents (hsigma : sigma ≠ 0) :
    ∀ᵐ label ∂(Q).map (prefixObservation s), ∀ t : Icc s.val b, s.val < t.val →
      (volume : Measure (EuclideanSpace ℝ ι)).withDensity
        (brownianPrefixGlobalStateDensity hab μ Theta hTheta hK hbound lambda sigma s (label,t)) =
        (κ label).map (fun p => sigma • p (prefixFutureTime s t)) := by
  have hVG : (volume : Measure (EuclideanSpace ℝ ι)) ≪ G := by
    rw [Channel.stdGaussian_eq_withDensity]
    exact withDensity_absolutelyContinuous' measurable_prefixGlobalGaussianLebesgueWeight.aemeasurable
      (Eventually.of_forall prefixGlobalGaussianLebesgueWeight_ne_zero)
  filter_upwards [brownianEndpointTiltedMeasure_prefix_state_absolutelyContinuous_volume hab μ Theta hTheta hK hbound lambda s] with label hlabel
  intro t ht
  let V := brownianPrefixGlobalValueKernel hab μ Theta hTheta hK hbound lambda sigma s
  let N := Kernel.const ((H × VectorPath a s.val ι) × Icc s.val b) G
  have hac : V (label,t) ≪ N (label,t) := by
    rw [brownianPrefixGlobalValueKernel_apply]
    exact (hlabel t ht sigma hsigma).trans hVG
  have he := Kernel.withDensity_rnDeriv_eq («κ» := V) (η := N) (a := (label,t)) hac
  rw [Kernel.withDensity_apply _ (Kernel.measurable_rnDeriv _ _)] at he
  change (G).withDensity (V.rnDeriv N (label,t)) = V (label,t) at he
  rw [Channel.stdGaussian_eq_withDensity] at he
  change ((volume : Measure (EuclideanSpace ℝ ι)).withDensity (prefixGlobalGaussianLebesgueWeight (ι := ι))).withDensity
    (fun x => V.rnDeriv N (label,t) x) = V (label,t) at he
  rw [← withDensity_mul volume measurable_prefixGlobalGaussianLebesgueWeight
    (Kernel.measurable_rnDeriv_right V N (label,t))] at he
  exact he.trans (brownianPrefixGlobalValueKernel_apply hab μ Theta hTheta hK hbound lambda sigma s (label,t))

/-- Real-valued version for the forward L1 operator. -/
def brownianPrefixGlobalStateDensityReal (q : (H × VectorPath a s.val ι) × Icc s.val b) (x : EuclideanSpace ℝ ι) : ℝ :=
  (brownianPrefixGlobalStateDensity hab μ Theta hTheta hK hbound lambda sigma s q x).toReal

 theorem measurable_brownianPrefixGlobalStateDensityReal :
    Measurable (Function.uncurry (brownianPrefixGlobalStateDensityReal hab μ Theta hTheta hK hbound lambda sigma s)) := by
  change Measurable (fun p : ((H × VectorPath a s.val ι) × Icc s.val b) × EuclideanSpace ℝ ι =>
    (brownianPrefixGlobalStateDensity hab μ Theta hTheta hK hbound lambda sigma s p.1 p.2).toReal)
  exact (measurable_brownianPrefixGlobalStateDensity hab μ Theta hTheta hK hbound lambda sigma s).ennreal_toReal

/-- Every positive-time section on one good label set is genuinely L1, nonnegative,
and has integral one. No time-dependent exceptional label set is introduced. -/
 theorem brownianPrefixGlobalStateDensityReal_properties (hsigma : sigma ≠ 0) :
    ∀ᵐ label ∂(Q).map (prefixObservation s), ∀ t : Icc s.val b, s.val < t.val →
      Integrable (brownianPrefixGlobalStateDensityReal hab μ Theta hTheta hK hbound lambda sigma s (label,t)) volume ∧
      (∫ x, brownianPrefixGlobalStateDensityReal hab μ Theta hTheta hK hbound lambda sigma s (label,t) x) = 1 ∧
      (∀ x, 0 ≤ brownianPrefixGlobalStateDensityReal hab μ Theta hTheta hK hbound lambda sigma s (label,t) x) ∧
      (volume : Measure (EuclideanSpace ℝ ι)).withDensity
        (fun x => ENNReal.ofReal (brownianPrefixGlobalStateDensityReal hab μ Theta hTheta hK hbound lambda sigma s (label,t) x)) =
        (κ label).map (fun p => sigma • p (prefixFutureTime s t)) := by
  filter_upwards [brownianPrefixGlobalStateDensity_represents hab μ Theta hTheta hK hbound lambda sigma s hsigma] with label hlabel
  intro t ht
  let rho := brownianPrefixGlobalStateDensity hab μ Theta hTheta hK hbound lambda sigma s (label,t)
  have hm : Measurable rho :=
    (measurable_brownianPrefixGlobalStateDensity hab μ Theta hTheta hK hbound lambda sigma s).of_uncurry_left
  have hmass : ∫⁻ x, rho x = 1 := by
    have he := congrArg (fun nu : Measure (EuclideanSpace ℝ ι) => nu univ) (hlabel t ht)
    have hv : Measurable (fun p : VectorPath a b ι => sigma • p (prefixFutureTime s t)) := (ContinuousMap.measurable_eval (prefixFutureTime s t)).const_smul sigma
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      Measure.map_apply hv MeasurableSet.univ] at he
    simpa only [preimage_univ,measure_univ] using he
  have hfinite : ∫⁻ x, rho x ≠ ⊤ := by rw [hmass]; exact ENNReal.one_ne_top
  refine ⟨integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfinite,?_,(fun _ => ENNReal.toReal_nonneg),?_⟩
  · change (∫ x, (rho x).toReal) = 1
    rw [integral_toReal hm.aemeasurable (ae_lt_top hm hfinite),hmass,ENNReal.toReal_one]
  · calc
      _ = volume.withDensity rho := withDensity_congr_ae
        ((ae_lt_top hm hfinite).mono (fun x hx => ENNReal.ofReal_toReal hx.ne))
      _ = _ := hlabel t ht
local notation "E" => EuclideanSpace ℝ ι
local notation "ρ" => brownianPrefixGlobalStateDensityReal hab μ Theta hTheta hK hbound lambda sigma s
theorem brownianPrefixGlobalStateDensityReal_integral (hsigma : sigma ≠ 0) :
    ∀ᵐ label ∂(Q).map (prefixObservation s), ∀ t : Icc s.val b, s.val < t.val → ∀ (F : E → ℝ),
      Measurable F → ∀ C : ℝ, (∀ x, ‖F x‖ ≤ C) →
      Integrable (fun p : VectorPath a b ι => F (sigma • p (prefixFutureTime s t))) (κ label) ∧
      Integrable (fun x => ρ (label,t) x * F x) volume ∧
      (∫ p, F (sigma • p (prefixFutureTime s t)) ∂κ label) = ∫ x, ρ (label,t) x * F x := by
  filter_upwards [brownianPrefixGlobalStateDensityReal_properties hab μ Theta hTheta hK hbound lambda sigma s hsigma]
    with label hlabel
  intro t ht F hF C hC
  obtain ⟨hiρ,hmass,hpos,hrep⟩ := hlabel t ht
  have hval : Measurable (fun p : VectorPath a b ι => sigma • p (prefixFutureTime s t)) :=
    (ContinuousMap.measurable_eval (prefixFutureTime s t)).const_smul sigma
  have hiF : Integrable (fun p : VectorPath a b ι => F (sigma • p (prefixFutureTime s t))) (κ label) :=
    (integrable_const C).mono' (hF.comp hval).aestronglyMeasurable
      (Eventually.of_forall fun p => hC _)
  have hmρ : Measurable (ρ (label,t)) :=
    (measurable_brownianPrefixGlobalStateDensityReal hab μ Theta hTheta hK hbound lambda sigma s).of_uncurry_left
  have hiρF : Integrable (fun x => ρ (label,t) x * F x) volume := by
    apply (hiρ.norm.mul_const C).mono' (hmρ.mul hF).aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      change ‖ρ (label,t) x * F x‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)
  refine ⟨hiF,hiρF,?_⟩
  calc
    _ = ∫ x, F x ∂(κ label).map (fun p => sigma • p (prefixFutureTime s t)) :=
      (integral_map hval.aemeasurable hF.aestronglyMeasurable).symm
    _ = ∫ x, F x ∂(volume : Measure E).withDensity
        (fun x => ENNReal.ofReal (ρ (label,t) x)) := by rw [hrep]
    _ = ∫ x, (ENNReal.ofReal (ρ (label,t) x)).toReal • F x :=
      integral_withDensity_eq_integral_toReal_smul hmρ.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) F
    _ = _ := by simp only [ENNReal.toReal_ofReal (hpos _),smul_eq_mul]
end SqrtDiffusion.Diffusion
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
variable (cut : Icc 0 (correctorClock eta h))
local notation "κ" => condDistrib (Prod.snd : Ω → VectorPath 0 (correctorClock eta h) ι) (prefixObservation cut) Q
local notation "Y" => correctorBrownianBaseline (H := H) (ι := ι) h eta
local notation "D" => stateDrift hJ s h eta R z m stored score
local notation "ρ" => brownianPrefixGlobalStateDensityReal horizon μ Θ hprog hK hbound 1 (Real.sqrt (2*eta)) cut

include heta hR hz hm hp hscore in
/-- Genuine time/Gaussian Fubini in the actual weak residual. -/
private theorem prefix_mildResidual_eq_time_average {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (r t : Icc 0 (correctorClock eta h)) (ω : Ω) :
    mildResidual hJ s h eta R z m stored score heta hh f r t ω =
      f (Y t ω) - Channel.heatCompactTest f (eta*(t.val-r.val)) (Y r ω) -
        ∫ u in Icc r.val t.val, heatDriftAverage hJ s h eta R z m stored score f ω.1 t u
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
      ((volume.restrict (Icc r.val t.val)).prod (stdGaussian E)) := by
    apply (integrable_const (C₁*R)).mono' hF.aestronglyMeasurable
    exact Eventually.of_forall fun q =>
      ((fderiv ℝ f _).le_opNorm _).trans
        (mul_le_mul (b₁ _) (norm_stateDrift_le hJ s h eta R z m stored score heta hR _ _ _)
          (norm_nonneg _) h₁)
  unfold mildResidual heatDriftAverage
  rw [integral_prod _ hi]

/-- Actual prefix-conditional weak mild equation with the genuine observed
current state. Time and drift are still in the original corrector clock. -/
theorem prefixStateDensity_weak_mild :
    ∀ᵐ label ∂(Q).map (prefixObservation cut), ∀ t : Icc cut.val (correctorClock eta h), cut.val < t.val →
      ∀ f : E → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
      (∫ x, ρ (label,t) x * f x) =
        Channel.heatCompactTest f (eta*(t.val-cut.val))
          (Real.sqrt (2*eta) • label.2 ⟨cut.val,cut.property.1,le_rfl⟩) +
        ∫ u in Ioo cut.val t.val, ∫ x,
          ρ (label,projIcc cut.val (correctorClock eta h) cut.property.2 u) x *
            heatDriftAverage hJ s h eta R z m stored score f label.1 t.val u x := by
  filter_upwards [prefix_boundedDuhamelResidual_all_future_tests horizon μ Θ hprog hK hbound 1 (Real.sqrt (2*eta)) cut,
    brownianEndpointTiltedMeasure_prefix_state_support horizon μ Θ hprog hK hbound 1 cut,
    brownianPrefixGlobalStateDensityReal_integral horizon μ Θ hprog hK hbound 1
      (Real.sqrt (2*eta)) cut (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))]
    with label hres hsupp hrho
  intro t ht f hf hc
  let t' := prefixFutureTime cut t
  have hct : cut ≤ t' := t.property.1
  obtain ⟨C₀,C₁,C₂,h₀,h₁,h₂,b₀,b₁,b₂⟩ := Channel.compactTest_bounds hf hc
  let A : ℝ → VectorPath 0 (correctorClock eta h) ι → ℝ := fun u p =>
    heatDriftAverage hJ s h eta R z m stored score f label.1 t.val u
      (brownianScaledExtendedValue horizon (Real.sqrt (2*eta)) u (label.1,p))
  have hX : Measurable (fun q : ℝ × VectorPath 0 (correctorClock eta h) ι =>
      brownianScaledExtendedValue horizon (Real.sqrt (2*eta)) q.1 (label.1,q.2)) :=
    (measurable_brownianScaledExtendedValue horizon (Real.sqrt (2*eta))).comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hiA : Integrable (Function.uncurry A) ((volume.restrict (Icc cut.val t.val)).prod (κ label)) :=
    (integrable_const (C₁*R)).mono'
      (((measurable_heatDriftAverage hJ s h eta R z m stored score hz hm hp hscore hf label.1 t.val).comp
        (measurable_fst.prodMk hX)).aestronglyMeasurable)
      (Eventually.of_forall fun q => norm_heatDriftAverage_le hJ s h eta R z m stored score heta hR b₁ h₁ label.1 t.val q.1 _)
  have hiF : Integrable (fun p => f (Y t' (label.1,p))) (κ label) :=
    (integrable_const C₀).mono'
      (hf.continuous.measurable.comp ((ContinuousMap.measurable_eval t').const_smul (Real.sqrt (2*eta)))).aestronglyMeasurable
      (Eventually.of_forall fun _ => b₀ _)
  let x := Real.sqrt (2*eta) • label.2 ⟨cut.val,cut.property.1,le_rfl⟩
  have hstart : (fun p => Channel.heatCompactTest f (eta*(t.val-cut.val)) (Y cut (label.1,p))) =ᵐ[κ label]
      (fun _ => Channel.heatCompactTest f (eta*(t.val-cut.val)) x) := by
    filter_upwards [hsupp] with p hp0
    exact congrArg (Channel.heatCompactTest f (eta*(t.val-cut.val))) (congrArg (fun y => Real.sqrt (2*eta) • y) hp0)
  have hiH : Integrable (fun p => Channel.heatCompactTest f (eta*(t.val-cut.val)) (Y cut (label.1,p))) (κ label) :=
    (integrable_const _).congr hstart.symm
  have H := hres t' hct f hf hc
  simp_rw [← mildResidual_eq hJ s h eta R z m stored score heta hh] at H
  simp_rw [prefix_mildResidual_eq_time_average hJ s h eta R z m stored score heta hh hR hz hm hp hscore hf hc] at H
  change (∫ p, f (Y t' (label.1,p)) - Channel.heatCompactTest f (eta*(t.val-cut.val)) (Y cut (label.1,p)) -
    (∫ u in Icc cut.val t.val, A u p) ∂κ label) = 0 at H
  have hiFH : Integrable (fun p => f (Y t' (label.1,p)) -
      Channel.heatCompactTest f (eta*(t.val-cut.val)) (Y cut (label.1,p))) (κ label) := hiF.sub hiH
  have hiM : Integrable (fun p => ∫ u in Icc cut.val t.val, A u p) (κ label) := hiA.integral_prod_right
  rw [integral_sub hiFH hiM,integral_sub hiF hiH,integral_congr_ae hstart] at H
  simp only [integral_const,probReal_univ,one_smul] at H
  have hswap := integral_integral_swap hiA
  have hstate : (∫ u in Icc cut.val t.val, ∫ p, A u p ∂κ label) =
      ∫ u in Ioo cut.val t.val, ∫ x,
        ρ (label,projIcc cut.val (correctorClock eta h) cut.property.2 u) x *
          heatDriftAverage hJ s h eta R z m stored score f label.1 t.val u x := by
    rw [integral_Icc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro u hu
    have hU : u ∈ Icc cut.val (correctorClock eta h) := ⟨hu.1.le,hu.2.le.trans t.property.2⟩
    have hU0 : u ∈ Icc (0:ℝ) (correctorClock eta h) := ⟨cut.property.1.trans hu.1.le,hU.2⟩
    have hmA : Measurable (fun x : E => heatDriftAverage hJ s h eta R z m stored score f label.1 t.val u x) :=
      (measurable_heatDriftAverage hJ s h eta R z m stored score hz hm hp hscore hf label.1 t.val).comp
        (measurable_const.prodMk measurable_id)
    have hh := (hrho ⟨u,hU⟩ hu.1 _ hmA (C₁*R)
      (fun x => norm_heatDriftAverage_le hJ s h eta R z m stored score heta hR b₁ h₁ label.1 t.val u x)).2.2
    simpa only [auxiliaryTilt,A,correctorBrownianBaseline,brownianValue,brownianScaledExtendedValue,
      prefixFutureTime,projIcc_of_mem horizon hU0,projIcc_of_mem cut.property.2 hU] using hh
  have htest := (hrho t ht f hf.continuous.measurable C₀ b₀).2.2
  change (∫ p, f (Y t' (label.1,p)) ∂κ label) = ∫ x, ρ (label,t) x * f x at htest
  rw [htest] at H
  rw [← hswap,hstate] at H
  linarith
end SqrtDiffusion.Algorithm.Execution.CorrectorV3
noncomputable section
set_option maxHeartbeats 400000
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian Filter
variable {d : ℕ} {L : Type*} [MeasurableSpace L] {a b K : ℝ}
variable (hab : a ≤ b) (μ : Measure L) [IsProbabilityMeasure μ]
variable (Theta : Icc a b → L × VectorPath a b (Fin d) → EuclideanSpace ℝ (Fin d))
variable (hTheta : IsProgressive (brownianHistoryFiltration hab) Theta)
variable (hK : 0 ≤ K) (hbound : ∀ t ω, ‖Theta t ω‖ ≤ K) (lambda sigma : ℝ)
variable (cut : Icc a b) (eta : ℝ)
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "ρ" => brownianPrefixGlobalStateDensityReal hab μ Theta hTheta hK hbound lambda sigma cut
local notation "Q" => brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda

/-- Original state coordinates, with elapsed time measured from the retained
prefix and rescaled to the unit-diffusivity clock. -/
def prefixClockStateDensity (label : L × VectorPath a cut.val (Fin d)) (u : ℝ) (x : E) : ℝ :=
  ρ (label, projIcc cut.val b cut.property.2 (cut.val + u/eta)) x

 theorem measurable_prefixClockStateDensity :
    Measurable (fun q : ((L × VectorPath a cut.val (Fin d)) × ℝ) × E =>
      prefixClockStateDensity hab μ Theta hTheta hK hbound lambda sigma cut eta q.1.1 q.1.2 q.2) := by
  unfold prefixClockStateDensity
  apply Measurable.comp (g := Function.uncurry (brownianPrefixGlobalStateDensityReal hab μ Theta hTheta hK hbound lambda sigma cut))
    (f := fun q : ((L × VectorPath a cut.val (Fin d)) × ℝ) × E =>
      ((q.1.1, projIcc cut.val b cut.property.2 (cut.val+q.1.2/eta)), q.2))
    (measurable_brownianPrefixGlobalStateDensityReal hab μ Theta hTheta hK hbound lambda sigma cut)
  exact
    ((measurable_fst.fst.prodMk ((continuous_projIcc (h := cut.property.2)).measurable.comp
      (measurable_const.add (measurable_fst.snd.div_const eta)))).prodMk measurable_snd)

 theorem prefixClockStateDensity_properties (heta : 0 < eta) (hsigma : sigma ≠ 0) :
    ∀ᵐ label ∂(Q).map (prefixObservation cut), ∀ u ∈ Ioc (0:ℝ) (eta*(b-cut.val)),
      Integrable (prefixClockStateDensity hab μ Theta hTheta hK hbound lambda sigma cut eta label u) volume ∧
      (∫ x, prefixClockStateDensity hab μ Theta hTheta hK hbound lambda sigma cut eta label u x) = 1 ∧
      (∀ x, 0 ≤ prefixClockStateDensity hab μ Theta hTheta hK hbound lambda sigma cut eta label u x) := by
  filter_upwards [brownianPrefixGlobalStateDensityReal_properties hab μ Theta hTheta hK hbound lambda sigma cut hsigma]
    with label hlabel
  intro u hu
  have hp : cut.val + u/eta ∈ Icc cut.val b := by
    have hpos := div_pos hu.1 heta
    have hle : u/eta ≤ b-cut.val := (div_le_iff₀ heta).mpr (by nlinarith [hu.2])
    constructor <;> nlinarith
  have ht : cut.val < (projIcc cut.val b cut.property.2 (cut.val+u/eta)).val := by
    rw [projIcc_of_mem cut.property.2 hp]
    exact lt_add_of_pos_right _ (div_pos hu.1 heta)
  exact ⟨(hlabel _ ht).1,(hlabel _ ht).2.1,(hlabel _ ht).2.2.1⟩

/-- Genuine three-way integrability, paid by actual conditional probability
mass and the bounded shifted field. The current state is never reset to zero. -/
theorem prefixClockStateDensity_forward_triple
    (heta : 0 < eta) (hsigma : sigma ≠ 0) {β : ℝ} (hβ : 0 ≤ β)
    (f : (L × VectorPath a cut.val (Fin d)) → ℝ → E → E)
    (hf : ∀ label, Measurable (fun q : ℝ × E => f label q.1 q.2))
    (hb : ∀ label u x, ‖f label u x‖ ≤ β) :
    ∀ᵐ label ∂(Q).map (prefixObservation cut), ∀ t ∈ Ioc (0:ℝ) (eta*(b-cut.val)),
      Integrable (fun q : ℝ × (E × E) =>
        prefixClockStateDensity hab μ Theta hTheta hK hbound lambda sigma cut eta label q.1 q.2.1 *
          Simulation.driftForwardKernel d (f label) t q.1 q.2.1 q.2.2) (volume.prod (volume.prod volume)) ∧
      (∫ q : ℝ × (E × E),
        |prefixClockStateDensity hab μ Theta hTheta hK hbound lambda sigma cut eta label q.1 q.2.1 *
          Simulation.driftForwardKernel d (f label) t q.1 q.2.1 q.2.2| ∂(volume.prod (volume.prod volume))) ≤
        β*Real.sqrt (2*t) := by
  filter_upwards [prefixClockStateDensity_properties hab μ Theta hTheta hK hbound lambda sigma cut eta heta hsigma]
    with label hlabel
  intro t ht
  have hr : Measurable (Function.uncurry
      (prefixClockStateDensity hab μ Theta hTheta hK hbound lambda sigma cut eta label)) :=
    Measurable.comp (g := fun q : ((L × VectorPath a cut.val (Fin d)) × ℝ) × E =>
      prefixClockStateDensity hab μ Theta hTheta hK hbound lambda sigma cut eta q.1.1 q.1.2 q.2)
      (f := fun q : ℝ × E => ((label,q.1),q.2))
      (measurable_prefixClockStateDensity hab μ Theta hTheta hK hbound lambda sigma cut eta)
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have h := Simulation.integrable_driftForward_triple_bound d (f label)
    (H := eta*(b-cut.val)) (t := t) (β := β) (M := 1) ht.1 ht.2 hβ (by norm_num)
    ((hf label).comp (measurable_fst.subtype_val.prodMk measurable_snd))
    (fun u _ x => hb label u x)
    (prefixClockStateDensity hab μ Theta hTheta hK hbound lambda sigma cut eta label)
    hr.aestronglyMeasurable (fun u hu => (hlabel u hu).1) (fun u hu => ?_)
  · simpa only [one_mul] using h
  · simp_rw [abs_of_nonneg ((hlabel u hu).2.2 _)]
    exact (hlabel u hu).2.1.le
end SqrtDiffusion.Diffusion
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution.CorrectorV3
open MeasureTheory ProbabilityTheory Set ScoreProgram Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H]
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta R : ℝ)
variable (z m : H → EuclideanSpace ℝ ι) (stored : H → CorrectorStored J ι)
variable (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
local notation "E" => EuclideanSpace ℝ ι

/-- Literal time-translated actual v3 reply; the stored label and state argument
are unchanged. This field can start at the observed nonzero current state. -/
def cutStateDrift (cut : ℝ) (label : H) (u : ℝ) (x : E) : E :=
  stateDrift hJ s h eta R z m stored score label (cut+u) x

theorem measurable_cutStateDrift (hz : Measurable z) (hm : Measurable m)
    (hp : Measurable stored) (hscore : Measurable (Function.uncurry score)) :
    Measurable (fun p : ((ℝ × H) × ℝ) × E =>
      cutStateDrift hJ s h eta R z m stored score p.1.1.1 p.1.1.2 p.1.2 p.2) :=
  (measurable_stateDrift hJ s h eta R z m stored score hz hm hp hscore).comp
    ((measurable_fst.fst.snd.prodMk (measurable_fst.fst.fst.add measurable_fst.snd)).prodMk measurable_snd)

omit [MeasurableSpace H] in
theorem norm_cutStateDrift_le (heta : 0 < eta) (hR : 0 ≤ R)
    (cut : ℝ) (label : H) (u : ℝ) (x : E) :
    ‖cutStateDrift hJ s h eta R z m stored score cut label u x‖ ≤ R :=
  norm_stateDrift_le hJ s h eta R z m stored score heta hR label (cut+u) x

/-- The exact unit-diffusivity time/field conversion, retaining the cut. -/
def cutForwardDrift (cut : ℝ) (label : H) (u : ℝ) (x : E) : E :=
  eta⁻¹ • cutStateDrift hJ s h eta R z m stored score cut label (u/eta) x

theorem measurable_cutForwardDrift (hz : Measurable z) (hm : Measurable m)
    (hp : Measurable stored) (hscore : Measurable (Function.uncurry score)) :
    Measurable (fun p : ((ℝ × H) × ℝ) × E =>
      cutForwardDrift hJ s h eta R z m stored score p.1.1.1 p.1.1.2 p.1.2 p.2) :=
  ((measurable_cutStateDrift hJ s h eta R z m stored score hz hm hp hscore).comp
    ((measurable_fst.fst.prodMk (measurable_fst.snd.div_const eta)).prodMk measurable_snd)).const_smul eta⁻¹

omit [MeasurableSpace H] in
theorem norm_cutForwardDrift_le (heta : 0 < eta) (hR : 0 ≤ R)
    (cut : ℝ) (label : H) (u : ℝ) (x : E) :
    ‖cutForwardDrift hJ s h eta R z m stored score cut label u x‖ ≤ R/eta := by
  rw [cutForwardDrift,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr heta)]
  calc
    _ ≤ eta⁻¹*R := mul_le_mul_of_nonneg_left
      (norm_cutStateDrift_le hJ s h eta R z m stored score heta hR cut label (u/eta) x) (inv_nonneg.mpr heta.le)
    _ = R/eta := by ring

omit [MeasurableSpace H] in
theorem cutForwardDrift_clock (heta : eta ≠ 0) (cut : ℝ) (label : H) (u : ℝ) (x : E) :
    eta • cutForwardDrift hJ s h eta R z m stored score cut label (eta*u) x =
      stateDrift hJ s h eta R z m stored score label (cut+u) x := by
  simp only [cutForwardDrift,cutStateDrift,smul_smul,mul_inv_cancel₀ heta,one_smul,
    mul_div_cancel_left₀ u heta]
end SqrtDiffusion.Algorithm.Execution.CorrectorV3
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution.CorrectorV3
open MeasureTheory ProbabilityTheory Set ScoreProgram Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Diffusion.ProgressiveAverage
variable {d : ℕ} {H : Type*} [MeasurableSpace H]
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta R : ℝ)
variable (z m : H → EuclideanSpace ℝ (Fin d)) (stored : H → CorrectorStored J (Fin d))
variable (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
variable (heta : 0 < eta) (hh : 0 ≤ h) (hR : 0 ≤ R)
variable (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored)
variable (hscore : Measurable (Function.uncurry score))
variable (μ : Measure H) [IsProbabilityMeasure μ]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "horizon" => correctorClock_nonneg heta hh
local notation "Ω" => H × VectorPath 0 (correctorClock eta h) (Fin d)
local notation "Θ" => brownianCoefficient hJ s h eta R z m stored score
local notation "hprog" => isProgressive_brownianCoefficient hJ s h eta R z m stored score heta hh hz hm hp hscore
local notation "hK" => div_nonneg hR (Real.sqrt_nonneg (2 * eta))
local notation "hbound" => norm_brownianCoefficient_le hJ s h eta R z m stored score heta hR
local notation "Q" => auxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ
local instance : IsProbabilityMeasure Q :=
  isProbabilityMeasure_auxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ
variable (cut : Icc 0 (correctorClock eta h))
local notation "κ" => condDistrib (Prod.snd : Ω → VectorPath 0 (correctorClock eta h) (Fin d)) (prefixObservation cut) Q
local notation "Y" => correctorBrownianBaseline (H := H) (ι := (Fin d)) h eta
local notation "D" => stateDrift hJ s h eta R z m stored score
local notation "ρ" => brownianPrefixGlobalStateDensityReal horizon μ Θ hprog hK hbound 1 (Real.sqrt (2*eta)) cut

local notation "r" => prefixClockStateDensity horizon μ Θ hprog hK hbound 1 (Real.sqrt (2*eta)) cut eta

/-- Actual prefix-conditional density in the elapsed source clock. -/
theorem prefixForwardStateDensity_triple :
    ∀ᵐ label ∂(Q).map (prefixObservation cut), ∀ t ∈ Ioc (0:ℝ) (eta*(correctorClock eta h-cut.val)),
      Integrable (fun q : ℝ × (E × E) => r label q.1 q.2.1 *
        Simulation.driftForwardKernel d (cutForwardDrift hJ s h eta R z m stored score cut.val label.1)
          t q.1 q.2.1 q.2.2) (volume.prod (volume.prod volume)) ∧
      (∫ q : ℝ × (E × E), |r label q.1 q.2.1 *
        Simulation.driftForwardKernel d (cutForwardDrift hJ s h eta R z m stored score cut.val label.1)
          t q.1 q.2.1 q.2.2| ∂(volume.prod (volume.prod volume))) ≤ (R/eta)*Real.sqrt (2*t) := by
  apply prefixClockStateDensity_forward_triple horizon μ Θ hprog hK hbound 1
    (Real.sqrt (2*eta)) cut eta heta (ne_of_gt (Real.sqrt_pos.mpr (by positivity))) (div_nonneg hR heta.le)
  · intro label
    exact (measurable_cutForwardDrift hJ s h eta R z m stored score hz hm hp hscore).comp
      (((measurable_const.prodMk measurable_const).prodMk measurable_fst).prodMk measurable_snd)
  · intro label u x
    exact norm_cutForwardDrift_le hJ s h eta R z m stored score heta hR cut.val label.1 u x


/-- Gaussian test pairing in the elapsed unit-diffusivity clock. -/
def prefixForwardTestIntegrand (f : E → ℝ) (label : H × VectorPath 0 cut.val (Fin d))
    (t : ℝ) (q : ℝ × E) : ℝ :=
  r label q.1 q.2 * (if q.1 ∈ Ioo (0:ℝ) (eta*(t-cut.val)) then
    ∫ g : E, fderiv ℝ f (q.2 + Real.sqrt (2*(eta*(t-cut.val)-q.1)) • g)
      (cutForwardDrift hJ s h eta R z m stored score cut.val label.1 q.1 q.2) ∂stdGaussian E else 0)

/-- Exact affine time substitution, including the Jacobian eta. -/
theorem prefixForwardTestIntegrand_time_change (f : E → ℝ)
    (label : H × VectorPath 0 cut.val (Fin d)) (t u : ℝ) (x : E) :
    eta * prefixForwardTestIntegrand hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ cut f label t
      (eta*(u-cut.val),x) =
      if u ∈ Ioo cut.val t then
        ρ (label,projIcc cut.val (correctorClock eta h) cut.property.2 u) x *
        heatDriftAverage hJ s h eta R z m stored score f label.1 t u x else 0 := by
  have he : eta*(u-cut.val) ∈ Ioo (0:ℝ) (eta*(t-cut.val)) ↔ u ∈ Ioo cut.val t := by
    constructor
    · intro hu
      have h1 := (mul_pos_iff_of_pos_left heta).mp hu.1
      have h2 := (mul_lt_mul_iff_right₀ heta).mp hu.2
      constructor <;> linarith
    · intro hu
      exact ⟨mul_pos heta (sub_pos.mpr hu.1),mul_lt_mul_of_pos_left (by linarith [hu.2]) heta⟩
  have hc : cut.val + (u-cut.val) = u := by ring
  have ht : eta*(t-cut.val)-eta*(u-cut.val) = eta*(t-u) := by ring
  by_cases hu : u ∈ Ioo cut.val t
  · simp only [prefixForwardTestIntegrand,he,hu,ite_true,prefixClockStateDensity,
      cutForwardDrift,cutStateDrift,mul_div_cancel_left₀ _ heta.ne',hc,ht,
      heatDriftAverage,map_smul,smul_eq_mul,integral_const_mul]
    field_simp [heta.ne']
  · simp only [prefixForwardTestIntegrand,he,hu,ite_false,mul_zero]


 theorem prefixForwardTestIntegrand_integral_time_change (f : E → ℝ)
    (label : H × VectorPath 0 cut.val (Fin d)) (t : ℝ)
    (hi : Integrable (prefixForwardTestIntegrand hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ cut f label t)
      (volume.prod volume)) :
    (∫ q : ℝ × E, prefixForwardTestIntegrand hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ cut f label t q
      ∂(volume.prod volume)) =
      ∫ u in Ioo cut.val t, ∫ x,
        ρ (label,projIcc cut.val (correctorClock eta h) cut.property.2 u) x *
        heatDriftAverage hJ s h eta R z m stored score f label.1 t u x := by
  let F := prefixForwardTestIntegrand hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ cut f label t
  have hchange : (∫ u : ℝ, ∫ x : E, F (u,x)) =
      ∫ u : ℝ, eta * (∫ x : E, F (eta*(u-cut.val),x)) := by
    have he := Measure.integral_comp_mul_left (fun u : ℝ => ∫ x : E, F (u,x)) eta
    simp only [abs_of_pos (inv_pos.mpr heta),smul_eq_mul] at he
    have hs := integral_add_right_eq_self (μ := (volume : Measure ℝ))
      (fun u : ℝ => ∫ x : E, F (eta*u,x)) (-cut.val)
    simp only [← sub_eq_add_neg] at hs
    rw [integral_const_mul,hs,he]
    rw [← mul_assoc,mul_inv_cancel₀ heta.ne',one_mul]
  rw [integral_prod _ hi,hchange]
  rw [← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  exact Eventually.of_forall fun u => by
    change eta * (∫ x : E, F (eta*(u-cut.val),x)) = _
    rw [← integral_const_mul]
    simp_rw [show ∀ x, eta * F (eta*(u-cut.val),x) = _ from fun x =>
      prefixForwardTestIntegrand_time_change hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ cut f label t u x]
    by_cases hu : u ∈ Ioo cut.val t <;> simp [hu]
end SqrtDiffusion.Algorithm.Execution.CorrectorV3
noncomputable section
namespace SqrtDiffusion.Simulation
open MeasureTheory ProbabilityTheory Filter
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem prefix_integrable_forwardTest_pairing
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

private theorem prefix_integrable_forwardOperator_of_triple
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
open SqrtDiffusion.Diffusion.ProgressiveAverage
variable {d : ℕ} {H : Type*} [MeasurableSpace H]
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta R : ℝ)
variable (z m : H → EuclideanSpace ℝ (Fin d)) (stored : H → CorrectorStored J (Fin d))
variable (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
variable (heta : 0 < eta) (hh : 0 ≤ h) (hR : 0 ≤ R)
variable (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored)
variable (hscore : Measurable (Function.uncurry score))
variable (μ : Measure H) [IsProbabilityMeasure μ]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "horizon" => correctorClock_nonneg heta hh
local notation "Ω" => H × VectorPath 0 (correctorClock eta h) (Fin d)
local notation "Θ" => brownianCoefficient hJ s h eta R z m stored score
local notation "hprog" => isProgressive_brownianCoefficient hJ s h eta R z m stored score heta hh hz hm hp hscore
local notation "hK" => div_nonneg hR (Real.sqrt_nonneg (2 * eta))
local notation "hbound" => norm_brownianCoefficient_le hJ s h eta R z m stored score heta hR
local notation "Q" => auxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ
local instance : IsProbabilityMeasure Q :=
  isProbabilityMeasure_auxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ
variable (cut : Icc 0 (correctorClock eta h))
local notation "κ" => condDistrib (Prod.snd : Ω → VectorPath 0 (correctorClock eta h) (Fin d)) (prefixObservation cut) Q
local notation "Y" => correctorBrownianBaseline (H := H) (ι := (Fin d)) h eta
local notation "D" => stateDrift hJ s h eta R z m stored score
local notation "ρ" => brownianPrefixGlobalStateDensityReal horizon μ Θ hprog hK hbound 1 (Real.sqrt (2*eta)) cut

local notation "r" => prefixClockStateDensity horizon μ Θ hprog hK hbound 1 (Real.sqrt (2*eta)) cut eta

/-- Actual bounded triple integrability yields both the operator pairing and
its integrable Gaussian test representative. -/
theorem prefixForwardOperator_pairing :
    ∀ᵐ label ∂(Q).map (prefixObservation cut),
      ∀ t ∈ Ioc cut.val (correctorClock eta h), ∀ f : E → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
      Integrable (prefixForwardTestIntegrand hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ cut f label t)
        (volume.prod volume) ∧
      (∫ y, f y * Simulation.driftForwardOperator d
        (cutForwardDrift hJ s h eta R z m stored score cut.val label.1)
        (r label) (eta*(t-cut.val)) y) =
      ∫ u in Ioo cut.val t, ∫ x,
        ρ (label,projIcc cut.val (correctorClock eta h) cut.property.2 u) x *
        heatDriftAverage hJ s h eta R z m stored score f label.1 t u x := by
  filter_upwards [prefixForwardStateDensity_triple hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ cut]
    with label htriple
  intro t ht f hf hc
  have hclock : eta*(t-cut.val) ∈ Ioc (0:ℝ) (eta*(correctorClock eta h-cut.val)) :=
    ⟨mul_pos heta (sub_pos.mpr ht.1),mul_le_mul_of_nonneg_left (by linarith [ht.2]) heta.le⟩
  have hi := (htriple _ hclock).1
  let D' := cutForwardDrift hJ s h eta R z m stored score cut.val label.1
  have heq (q : ℝ × E) :
      r label q.1 q.2 * (∫ y, f y * Simulation.driftForwardKernel d D' (eta*(t-cut.val)) q.1 q.2 y) =
        prefixForwardTestIntegrand hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ cut f label t q := by
    unfold prefixForwardTestIntegrand
    by_cases hu : q.1 ∈ Ioo (0:ℝ) (eta*(t-cut.val))
    · simp only [Simulation.driftForwardKernel,hu,ite_true]
      rw [← (Simulation.compactTest_heatForwardFactor hf hc (sub_pos.mpr hu.2)
        (D' q.1 q.2) q.2).2]
    · simp only [Simulation.driftForwardKernel,hu,ite_false,mul_zero,integral_zero]
  have hiF := (Simulation.prefix_integrable_forwardTest_pairing D' (r label) _ hi hf hc).congr
    (Eventually.of_forall heq)
  refine ⟨hiF,?_⟩
  rw [Simulation.driftForwardOperator_pairing_of_integrable _ _ _ hi hf hc]
  trans (∫ q : ℝ × E, prefixForwardTestIntegrand hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ cut f label t q ∂(volume.prod volume))
  · exact integral_congr_ae (Eventually.of_forall heq)
  exact prefixForwardTestIntegrand_integral_time_change hJ s h eta R z m stored score
    heta hh hR hz hm hp hscore μ cut f label t hiF
end SqrtDiffusion.Algorithm.Execution.CorrectorV3
noncomputable section
namespace SqrtDiffusion.Simulation
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem prefix_integrable_heatDensity {r : ℝ} (hr : 0 < r) :
    Integrable (heatDensity d r) volume := by
  have hm : Measurable (heatDensity d r) := (measurable_heatDensity d).of_uncurry_left
  have he := congrArg (fun ν : Measure E => ν Set.univ) (heatGaussian_eq_withDensity d hr)
  rw [Measure.map_apply (by fun_prop) MeasurableSet.univ,
    withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at he
  simp only [Set.preimage_univ,measure_univ] at he
  have hi := integrable_toReal_of_lintegral_ne_top hm.ennreal_ofReal.aemeasurable
    (show (∫⁻ x, ENNReal.ofReal (heatDensity d r x)) ≠ ⊤ by rw [← he]; exact ENNReal.one_ne_top)
  simpa only [ENNReal.toReal_ofReal (heatDensity_pos d hr _).le] using hi

private theorem prefix_heatCompactTest_zero {f : E → ℝ} (hf : Measurable f)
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

private theorem prefix_heatCompactTest_shift {f : E → ℝ} (hf : Measurable f)
    {r : ℝ} (hr : 0 < r) (x₀ : E) :
    Channel.heatCompactTest f r x₀ = ∫ x, heatDensity d r (x-x₀) * f x := by
  have h0 := prefix_heatCompactTest_zero (f := fun x => f (x₀+x)) (hf.comp (measurable_const.add measurable_id)) hr
  have htrans := integral_add_left_eq_self (μ := (volume : Measure E))
    (fun x => heatDensity d r (x-x₀) * f x) x₀
  simp only [add_sub_cancel_left] at htrans
  calc
    _ = ∫ x, heatDensity d r x * f (x₀+x) := by
      simpa only [Channel.heatCompactTest,Channel.gaussianScaleCompactTest,zero_add] using h0
    _ = _ := htrans
end SqrtDiffusion.Simulation
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution.CorrectorV3
open MeasureTheory ProbabilityTheory Set ScoreProgram Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Diffusion.ProgressiveAverage
variable {d : ℕ} {H : Type*} [MeasurableSpace H]
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta R : ℝ)
variable (z m : H → EuclideanSpace ℝ (Fin d)) (stored : H → CorrectorStored J (Fin d))
variable (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
variable (heta : 0 < eta) (hh : 0 ≤ h) (hR : 0 ≤ R)
variable (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored)
variable (hscore : Measurable (Function.uncurry score))
variable (μ : Measure H) [IsProbabilityMeasure μ]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "horizon" => correctorClock_nonneg heta hh
local notation "Ω" => H × VectorPath 0 (correctorClock eta h) (Fin d)
local notation "Θ" => brownianCoefficient hJ s h eta R z m stored score
local notation "hprog" => isProgressive_brownianCoefficient hJ s h eta R z m stored score heta hh hz hm hp hscore
local notation "hK" => div_nonneg hR (Real.sqrt_nonneg (2 * eta))
local notation "hbound" => norm_brownianCoefficient_le hJ s h eta R z m stored score heta hR
local notation "Q" => auxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ
local instance : IsProbabilityMeasure Q :=
  isProbabilityMeasure_auxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ
variable (cut : Icc 0 (correctorClock eta h))
local notation "κ" => condDistrib (Prod.snd : Ω → VectorPath 0 (correctorClock eta h) (Fin d)) (prefixObservation cut) Q
local notation "Y" => correctorBrownianBaseline (H := H) (ι := (Fin d)) h eta
local notation "D" => stateDrift hJ s h eta R z m stored score
local notation "ρ" => brownianPrefixGlobalStateDensityReal horizon μ Θ hprog hK hbound 1 (Real.sqrt (2*eta)) cut

local notation "r" => prefixClockStateDensity horizon μ Θ hprog hK hbound 1 (Real.sqrt (2*eta)) cut eta

/-- The actual conditional state density satisfies the literal source Volterra
operator equation, with the observed current state as its initial point. -/
theorem prefixStateDensity_forward_equation :
    ∀ᵐ label ∂(Q).map (prefixObservation cut), ∀ t : Icc cut.val (correctorClock eta h), cut.val < t.val →
      ∀ᵐ x ∂(volume : Measure E),
        r label (eta*(t.val-cut.val)) x =
          Simulation.heatDensity d (eta*(t.val-cut.val))
            (x-Real.sqrt (2*eta) • label.2 ⟨cut.val,cut.property.1,le_rfl⟩) +
          Simulation.driftForwardOperator d
            (cutForwardDrift hJ s h eta R z m stored score cut.val label.1)
            (r label) (eta*(t.val-cut.val)) x := by
  filter_upwards [prefixStateDensity_weak_mild hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ cut,
    prefixForwardOperator_pairing hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ cut,
    prefixForwardStateDensity_triple hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ cut,
    brownianPrefixGlobalStateDensityReal_properties horizon μ Θ hprog hK hbound 1
      (Real.sqrt (2*eta)) cut (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))]
    with label hweak hpair htriple hdensity
  intro t ht
  let x₀ := Real.sqrt (2*eta) • label.2 ⟨cut.val,cut.property.1,le_rfl⟩
  have ht0 : 0 < eta*(t.val-cut.val) := mul_pos heta (sub_pos.mpr ht)
  have htC : eta*(t.val-cut.val) ≤ eta*(correctorClock eta h-cut.val) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right t.property.2 _) heta.le
  have hrescale : r label (eta*(t.val-cut.val)) = ρ (label,t) := by
    funext x
    simp only [prefixClockStateDensity,mul_div_cancel_left₀ _ heta.ne',add_sub_cancel,
      projIcc_of_mem cut.property.2 t.property]
  rw [hrescale]
  let O := Simulation.driftForwardOperator d
    (cutForwardDrift hJ s h eta R z m stored score cut.val label.1) (r label) (eta*(t.val-cut.val))
  have hiρ : Integrable (ρ (label,t)) volume := (hdensity t ht).1
  have hiO : Integrable O volume := Simulation.prefix_integrable_forwardOperator_of_triple _ _ _
    (htriple _ ⟨ht0,htC⟩).1
  have hiH : Integrable (fun x : E => Simulation.heatDensity d (eta*(t.val-cut.val)) (x-x₀)) volume := by
    simpa only [sub_eq_add_neg,Function.comp_def] using
      (measurePreserving_add_right (volume : Measure E) (-x₀)).integrable_comp_of_integrable
        (Simulation.prefix_integrable_heatDensity ht0)
  apply ae_eq_of_integral_contDiff_smul_eq hiρ.locallyIntegrable (hiH.add hiO).locallyIntegrable
  intro g hg hgc
  have hg2 : ContDiff ℝ 2 g := hg.of_le (by simp)
  obtain ⟨C₀,C₁,C₂,h₀,h₁,h₂,b₀,b₁,b₂⟩ := Channel.compactTest_bounds hg2 hgc
  have hiHg := hiH.bdd_mul hg2.continuous.aestronglyMeasurable (Eventually.of_forall b₀)
  have hiOg := hiO.bdd_mul hg2.continuous.aestronglyMeasurable (Eventually.of_forall b₀)
  change (∫ x, g x * ρ (label,t) x) =
    ∫ x, g x * (Simulation.heatDensity d (eta*(t.val-cut.val)) (x-x₀) + O x)
  simp_rw [mul_add]
  rw [integral_add hiHg hiOg]
  have he := hweak t ht g hg2 hgc
  rw [← (hpair t.val ⟨ht,t.property.2⟩ g hg2 hgc).2,
    Simulation.prefix_heatCompactTest_shift hg2.continuous.measurable ht0] at he
  have hswapρ : (∫ x, ρ (label,t) x * g x) = ∫ x, g x * ρ (label,t) x := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x => mul_comm _ _
  have hswapH : (∫ x, Simulation.heatDensity d (eta*(t.val-cut.val)) (x-x₀) * g x) =
      ∫ x, g x * Simulation.heatDensity d (eta*(t.val-cut.val)) (x-x₀) := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x => mul_comm _ _
  rw [hswapρ,hswapH] at he
  exact he
end SqrtDiffusion.Algorithm.Execution.CorrectorV3
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution.CorrectorV3
open MeasureTheory ProbabilityTheory Set ScoreProgram Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Diffusion.ProgressiveAverage
variable {d : ℕ} {H : Type*} [MeasurableSpace H]
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta R : ℝ)
variable (z m : H → EuclideanSpace ℝ (Fin d)) (stored : H → CorrectorStored J (Fin d))
variable (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
variable (heta : 0 < eta) (hh : 0 ≤ h) (hR : 0 ≤ R)
variable (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored)
variable (hscore : Measurable (Function.uncurry score))
variable (μ : Measure H) [IsProbabilityMeasure μ]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "horizon" => correctorClock_nonneg heta hh
local notation "Ω" => H × VectorPath 0 (correctorClock eta h) (Fin d)
local notation "Θ" => brownianCoefficient hJ s h eta R z m stored score
local notation "hprog" => isProgressive_brownianCoefficient hJ s h eta R z m stored score heta hh hz hm hp hscore
local notation "hK" => div_nonneg hR (Real.sqrt_nonneg (2 * eta))
local notation "hbound" => norm_brownianCoefficient_le hJ s h eta R z m stored score heta hR
local notation "Q" => auxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ
local instance : IsProbabilityMeasure Q :=
  isProbabilityMeasure_auxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ
variable (cut : Icc 0 (correctorClock eta h))
local notation "κ" => condDistrib (Prod.snd : Ω → VectorPath 0 (correctorClock eta h) (Fin d)) (prefixObservation cut) Q
local notation "Y" => correctorBrownianBaseline (H := H) (ι := (Fin d)) h eta
local notation "D" => stateDrift hJ s h eta R z m stored score
local notation "ρ" => brownianPrefixGlobalStateDensityReal horizon μ Θ hprog hK hbound 1 (Real.sqrt (2*eta)) cut

local notation "r" => prefixClockStateDensity horizon μ Θ hprog hK hbound 1 (Real.sqrt (2*eta)) cut eta

include hz hm hp hscore in
private theorem measurable_prefixCutDrift (label : H × VectorPath 0 cut.val (Fin d)) :
    Measurable (Function.uncurry (cutForwardDrift hJ s h eta R z m stored score cut.val label.1)) :=
  (measurable_cutForwardDrift hJ s h eta R z m stored score hz hm hp hscore).comp
    (((measurable_const.prodMk measurable_const).prodMk measurable_fst).prodMk measurable_snd)

/-- Literal signed transition at the genuine observed current state, retaining
all raw prefix information in the conditioning label. -/
def prefixSignedStateDensity (label : H × VectorPath 0 cut.val (Fin d))
    (t : Icc cut.val (correctorClock eta h)) (ht : cut.val < t.val) : E → ℝ :=
  Simulation.driftSignedEndpointDensity d
    (cutForwardDrift hJ s h eta R z m stored score cut.val label.1)
    (h := eta*(t.val-cut.val)) (β := R/eta) (mul_pos heta (sub_pos.mpr ht)) (div_nonneg hR heta.le)
    (Measurable.comp
      (g := Function.uncurry (cutForwardDrift hJ s h eta R z m stored score cut.val label.1))
      (f := fun q : Icc (0:ℝ) (eta*(t.val-cut.val)) × E => (q.1.val,q.2))
      (measurable_prefixCutDrift hJ s h eta R z m stored score hz hm hp hscore cut label)
      (measurable_fst.subtype_val.prodMk measurable_snd))
    (fun u _ y => norm_cutForwardDrift_le hJ s h eta R z m stored score heta hR cut.val label.1 u y)
    (Real.sqrt (2*eta) • label.2 ⟨cut.val,cut.property.1,le_rfl⟩)

/-- A local smallness gate suffices at each queried endpoint. There is no
smallness restriction on the entire remaining corrector horizon. -/
theorem prefixStateDensity_eq_signed :
    ∀ᵐ label ∂(Q).map (prefixObservation cut), ∀ t : Icc cut.val (correctorClock eta h),
      ∀ ht : cut.val < t.val, (R/eta)^2*(eta*(t.val-cut.val))*2 ≤ 1/128 →
      ρ (label,t) =ᵐ[volume]
        prefixSignedStateDensity hJ s h eta R z m stored score heta hR hz hm hp hscore cut label t ht := by
  filter_upwards [prefixStateDensity_forward_equation hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ cut,
    prefixClockStateDensity_properties horizon μ Θ hprog hK hbound 1 (Real.sqrt (2*eta)) cut eta heta
      (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))] with label heq hρ
  intro t ht hsmall
  have htime (u : ℝ) (hu : u ∈ Ioc (0:ℝ) (eta*(t.val-cut.val))) :
      cut.val+u/eta ∈ Ioc cut.val (correctorClock eta h) := by
    have hle : u/eta ≤ t.val-cut.val := (div_le_iff₀ heta).mpr (by nlinarith [hu.2])
    exact ⟨lt_add_of_pos_right _ (div_pos hu.1 heta),by linarith [t.property.2]⟩
  have hclock (u : ℝ) (hu : u ∈ Ioc (0:ℝ) (eta*(t.val-cut.val))) :
      u ∈ Ioc (0:ℝ) (eta*(correctorClock eta h-cut.val)) :=
    ⟨hu.1,hu.2.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right t.property.2 _) heta.le)⟩
  have hr : Measurable (Function.uncurry (r label)) :=
    Measurable.comp (g := fun q : ((H × VectorPath 0 cut.val (Fin d)) × ℝ) × E =>
      r q.1.1 q.1.2 q.2) (f := fun q : ℝ × E => ((label,q.1),q.2))
      (measurable_prefixClockStateDensity horizon μ Θ hprog hK hbound 1 (Real.sqrt (2*eta)) cut eta)
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hEq (u : ℝ) (hu : u ∈ Ioc (0:ℝ) (eta*(t.val-cut.val))) :
      ∀ᵐ y ∂volume, r label u y = Simulation.heatDensity d u
        (y-Real.sqrt (2*eta) • label.2 ⟨cut.val,cut.property.1,le_rfl⟩) +
        Simulation.driftForwardOperator d
          (cutForwardDrift hJ s h eta R z m stored score cut.val label.1) (r label) u y := by
    have he := heq ⟨cut.val+u/eta, (htime u hu).1.le,(htime u hu).2⟩ (htime u hu).1
    have hc : eta*(cut.val+u/eta-cut.val) = u := by field_simp [heta.ne']; ring
    simpa only [hc] using he
  have H := Simulation.eq_driftSignedEndpointDensity_of_equation d
    (cutForwardDrift hJ s h eta R z m stored score cut.val label.1)
    (H := eta*(t.val-cut.val)) (β := R/eta) (div_nonneg hR heta.le)
    (measurable_prefixCutDrift hJ s h eta R z m stored score hz hm hp hscore cut label)
    (fun u _ y => norm_cutForwardDrift_le hJ s h eta R z m stored score heta hR cut.val label.1 u y)
    hsmall (Real.sqrt (2*eta) • label.2 ⟨cut.val,cut.property.1,le_rfl⟩) (r label) hr
    (fun u hu => (hρ u (hclock u hu)).1) (fun u hu => ?_) hEq
    (t := eta*(t.val-cut.val)) ⟨mul_pos heta (sub_pos.mpr ht),le_rfl⟩
  · have hrescale : r label (eta*(t.val-cut.val)) = ρ (label,t) := by
      funext x
      simp only [prefixClockStateDensity,mul_div_cancel_left₀ _ heta.ne',add_sub_cancel,
        projIcc_of_mem cut.property.2 t.property]
    rw [hrescale] at H
    exact H
  · simp_rw [abs_of_nonneg ((hρ u (hclock u hu)).2.2 _)]
    exact (hρ u (hclock u hu)).2.1.le

/-- The literal signed transition represents the actual prefix-conditional
endpoint probability, with positivity and normalization derived from that law. -/
theorem prefixSignedStateDensity_properties :
    ∀ᵐ label ∂(Q).map (prefixObservation cut), ∀ t : Icc cut.val (correctorClock eta h),
      ∀ ht : cut.val < t.val, (R/eta)^2*(eta*(t.val-cut.val))*2 ≤ 1/128 →
      Integrable (prefixSignedStateDensity hJ s h eta R z m stored score heta hR hz hm hp hscore cut label t ht) volume ∧
      (∫ x, prefixSignedStateDensity hJ s h eta R z m stored score heta hR hz hm hp hscore cut label t ht x) = 1 ∧
      (∀ᵐ x ∂volume, 0 ≤ prefixSignedStateDensity hJ s h eta R z m stored score heta hR hz hm hp hscore cut label t ht x) ∧
      (volume : Measure E).withDensity (fun x => ENNReal.ofReal
        (prefixSignedStateDensity hJ s h eta R z m stored score heta hR hz hm hp hscore cut label t ht x)) =
        (κ label).map (fun p => Real.sqrt (2*eta) • p (prefixFutureTime cut t)) := by
  filter_upwards [prefixStateDensity_eq_signed hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ cut,
    brownianPrefixGlobalStateDensityReal_properties horizon μ Θ hprog hK hbound 1
      (Real.sqrt (2*eta)) cut (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))] with label he hρ
  intro t ht hsmall
  have ha := he t ht hsmall
  refine ⟨(hρ t ht).1.congr ha,(integral_congr_ae ha).symm.trans (hρ t ht).2.1,?_,?_⟩
  · filter_upwards [ha] with x hx
    rw [← hx]
    exact (hρ t ht).2.2.1 x
  calc
    _ = (volume : Measure E).withDensity (fun x => ENNReal.ofReal (ρ (label,t) x)) := by
      apply withDensity_congr_ae
      filter_upwards [ha] with x hx
      exact congrArg ENNReal.ofReal hx.symm
    _ = _ := (hρ t ht).2.2.2
end SqrtDiffusion.Algorithm.Execution.CorrectorV3
