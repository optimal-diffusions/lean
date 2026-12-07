import SqrtDiffusion.Algorithm.V3GeneralTilt
import SqrtDiffusion.Algorithm.Execution.CorrectorPrefixSignedDensity
import SqrtDiffusion.Simulation.NestedOneCoinRenyi

/-! # Density of the prefix-conditional law of the tilt for a general bounded drift

Port of the retarded-corrector density chain with the corrector program replaced by an
arbitrary bounded jointly measurable drift `D` and an arbitrary horizon `Hc`.
The local simulator's transition density is the signed parametrix series; the weak
(Duhamel) equation of the tilt is turned into the forward Volterra equation.
-/
noncomputable section
namespace SqrtDiffusion.Algorithm.V3General
open MeasureTheory ProbabilityTheory Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Diffusion.ProgressiveAverage
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H]
variable (eta Hc R : ℝ)
variable (D : H → ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
variable (heta : 0 < eta) (hHc : 0 ≤ Hc) (hR : 0 ≤ R)
variable (hDm : Measurable (fun p : (H × ℝ) × EuclideanSpace ℝ ι => D p.1.1 p.1.2 p.2))
variable (hDb : ∀ l u x, ‖D l u x‖ ≤ R)
variable (μ : Measure H) [IsProbabilityMeasure μ]
local notation "E" => EuclideanSpace ℝ ι
local notation "horizon" => hHc
local notation "Ω" => H × VectorPath 0 (Hc) ι
local notation "Θ" => brownianCoefficient eta Hc D
local notation "hprog" => isProgressive_brownianCoefficient eta Hc D hHc hDm
local notation "hK" => div_nonneg hR (Real.sqrt_nonneg (2 * eta))
local notation "hbound" => norm_brownianCoefficient_le eta Hc R D hDb
local notation "Q" => genTilt eta Hc R D hHc hR hDm hDb μ
local instance : IsProbabilityMeasure Q :=
  isProbabilityMeasure_genTilt eta Hc R D hHc hR hDm hDb μ
local notation "κ" => condDistrib (Prod.snd : Ω → VectorPath 0 (Hc) ι) Prod.fst Q
local notation "Y" => genBaseline (H := H) (ι := ι) eta Hc

def heatDriftAverage (f : E → ℝ) (label : H) (t u : ℝ) (x : E) : ℝ :=
  ∫ g : E, fderiv ℝ f (x + Real.sqrt (2*(eta*(t-u))) • g) (D label u x) ∂stdGaussian E

include hDm in
theorem measurable_heatDriftAverage {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (label : H) (t : ℝ) :
    Measurable (fun q : ℝ × E => heatDriftAverage eta D f label t q.1 q.2) := by
  have hD : Measurable (fun q : ℝ × E => D label q.1 q.2) :=
    (hDm).comp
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

omit [MeasurableSpace H] in
include hDb in
theorem norm_heatDriftAverage_le {f : E → ℝ} {C : ℝ}
    (hC : ∀ x, ‖fderiv ℝ f x‖ ≤ C) (hC0 : 0 ≤ C)
    (label : H) (t u : ℝ) (x : E) :
    ‖heatDriftAverage eta D f label t u x‖ ≤ C * R := by
  apply (norm_integral_le_of_norm_le_const (μ := stdGaussian E) (C := C*R) ?_).trans_eq (by simp)
  exact Eventually.of_forall fun g =>
    ((fderiv ℝ f (x + Real.sqrt (2*(eta*(t-u))) • g)).le_opNorm _).trans
      (mul_le_mul (hC _) (hDb label u x)
        (norm_nonneg _) hC0)

end SqrtDiffusion.Algorithm.V3General
noncomputable section
namespace SqrtDiffusion.Algorithm.V3General
open MeasureTheory ProbabilityTheory Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Diffusion.ProgressiveAverage
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H]
variable (eta Hc R : ℝ)
variable (D : H → ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
variable (heta : 0 < eta) (hHc : 0 ≤ Hc) (hR : 0 ≤ R)
variable (hDm : Measurable (fun p : (H × ℝ) × EuclideanSpace ℝ ι => D p.1.1 p.1.2 p.2))
variable (hDb : ∀ l u x, ‖D l u x‖ ≤ R)
local notation "E" => EuclideanSpace ℝ ι
local notation "Ω" => H × VectorPath 0 Hc ι
local notation "Θ" => brownianCoefficient eta Hc D
local notation "Y" => genBaseline (H := H) (ι := ι) eta Hc

/-- The weak (Duhamel) residual of the tilt, written with the drift `D` itself. -/
def mildResidual (f : E → ℝ) (r t : Icc 0 Hc) (ω : Ω) : ℝ :=
  f (Y t ω) - Channel.heatCompactTest f (eta * (t.val-r.val)) (Y r ω) -
    ∫ p : ℝ × E,
      fderiv ℝ f (brownianScaledExtendedValue hHc (Real.sqrt (2 * eta)) p.1 ω +
        Real.sqrt (2 * (eta * (t.val-p.1))) • p.2)
        (D ω.1 p.1 (brownianScaledExtendedValue hHc (Real.sqrt (2 * eta)) p.1 ω))
      ∂(volume.restrict (Icc r.val t.val)).prod (stdGaussian E)

omit [MeasurableSpace H] in
include heta in
theorem mildResidual_eq (f : E → ℝ) (r t : Icc 0 Hc) (ω : Ω) :
    mildResidual eta Hc D hHc f r t ω =
      boundedDuhamelResidual hHc (brownianCoefficient eta Hc D) 1 (Real.sqrt (2 * eta)) f r t ω := by
  have hs : Real.sqrt (2 * eta)^2 / 2 = eta := by rw [Real.sq_sqrt (by positivity)]; ring
  have hs0 : Real.sqrt (2 * eta) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  unfold mildResidual boundedDuhamelResidual
  simp only [hs, genBaseline]
  congr 1
  apply integral_congr_ae
  have hmem : ∀ᵐ p ∂(volume.restrict (Icc r.val t.val)).prod (stdGaussian E), p.1 ∈ Icc r.val t.val :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  filter_upwards [hmem] with p hp
  have hU : p.1 ∈ Icc (0:ℝ) Hc := ⟨r.property.1.trans hp.1, hp.2.trans t.property.2⟩
  have hd : brownianTiltedDriftOnTime (brownianCoefficient eta Hc D) (Real.sqrt (2 * eta)) 1 p.1 ω =
      D ω.1 p.1 (brownianScaledExtendedValue hHc (Real.sqrt (2 * eta)) p.1 ω) := by
    simp only [brownianTiltedDriftOnTime, mul_one]
    rw [show p.1 = (⟨p.1, hU⟩ : Icc 0 Hc).val from rfl, intervalZero_of_mem]
    simp only [brownianCoefficient, baselineDrift, genBaseline, smul_smul, mul_inv_cancel₀ hs0, one_smul,
      brownianScaledExtendedValue, projIcc_of_mem hHc hU, brownianValue]
  simp only [hd]

end SqrtDiffusion.Algorithm.V3General
noncomputable section
namespace SqrtDiffusion.Algorithm.V3General
open MeasureTheory ProbabilityTheory Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Diffusion.ProgressiveAverage
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H]
variable (eta Hc R : ℝ)
variable (D : H → ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
variable (heta : 0 < eta) (hHc : 0 ≤ Hc) (hR : 0 ≤ R)
variable (hDm : Measurable (fun p : (H × ℝ) × EuclideanSpace ℝ ι => D p.1.1 p.1.2 p.2))
variable (hDb : ∀ l u x, ‖D l u x‖ ≤ R)
include heta hHc hR hDm hDb
variable (μ : Measure H) [IsProbabilityMeasure μ]
local notation "E" => EuclideanSpace ℝ ι
local notation "horizon" => hHc
local notation "Ω" => H × VectorPath 0 (Hc) ι
local notation "Θ" => brownianCoefficient eta Hc D
local notation "hprog" => isProgressive_brownianCoefficient eta Hc D hHc hDm
local notation "hK" => div_nonneg hR (Real.sqrt_nonneg (2 * eta))
local notation "hbound" => norm_brownianCoefficient_le eta Hc R D hDb
local notation "Q" => genTilt eta Hc R D hHc hR hDm hDb μ
local instance : IsProbabilityMeasure Q :=
  isProbabilityMeasure_genTilt eta Hc R D hHc hR hDm hDb μ
variable (cut : Icc 0 (Hc))
local notation "κ" => condDistrib (Prod.snd : Ω → VectorPath 0 (Hc) ι) (prefixObservation cut) Q
local notation "Y" => genBaseline (H := H) (ι := ι) eta Hc
local notation "ρ" => brownianPrefixGlobalStateDensityReal horizon μ Θ hprog hK hbound 1 (Real.sqrt (2*eta)) cut

omit heta hR in
/-- Genuine time/Gaussian Fubini in the actual weak residual. -/
private theorem prefix_mildResidual_eq_time_average {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (r t : Icc 0 (Hc)) (ω : Ω) :
    mildResidual eta Hc D hHc f r t ω =
      f (Y t ω) - Channel.heatCompactTest f (eta*(t.val-r.val)) (Y r ω) -
        ∫ u in Icc r.val t.val, heatDriftAverage eta D f ω.1 t u
          (brownianScaledExtendedValue horizon (Real.sqrt (2*eta)) u ω) := by
  obtain ⟨C₀,C₁,C₂,h₀,h₁,h₂,b₀,b₁,b₂⟩ := Channel.compactTest_bounds hf hc
  let X : ℝ → E := fun u => brownianScaledExtendedValue horizon (Real.sqrt (2*eta)) u ω
  have hX : Measurable X := (continuous_brownianScaledExtendedValue horizon (Real.sqrt (2*eta)) ω).measurable
  have hD : Measurable (fun q : ℝ × E => D ω.1 q.1 (X q.1)) :=
    (hDm).comp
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
        (mul_le_mul (b₁ _) (hDb _ _ _)
          (norm_nonneg _) h₁)
  unfold mildResidual heatDriftAverage
  rw [integral_prod _ hi]

/-- Actual prefix-conditional weak mild equation with the genuine observed
current state. Time and drift are still in the original corrector clock. -/
theorem prefixStateDensity_weak_mild :
    ∀ᵐ label ∂(Q).map (prefixObservation cut), ∀ t : Icc cut.val (Hc), cut.val < t.val →
      ∀ f : E → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
      (∫ x, ρ (label,t) x * f x) =
        Channel.heatCompactTest f (eta*(t.val-cut.val))
          (Real.sqrt (2*eta) • label.2 ⟨cut.val,cut.property.1,le_rfl⟩) +
        ∫ u in Ioo cut.val t.val, ∫ x,
          ρ (label,projIcc cut.val (Hc) cut.property.2 u) x *
            heatDriftAverage eta D f label.1 t.val u x := by
  filter_upwards [prefix_boundedDuhamelResidual_all_future_tests horizon μ Θ hprog hK hbound 1 (Real.sqrt (2*eta)) cut,
    brownianEndpointTiltedMeasure_prefix_state_support horizon μ Θ hprog hK hbound 1 cut,
    brownianPrefixGlobalStateDensityReal_integral horizon μ Θ hprog hK hbound 1
      (Real.sqrt (2*eta)) cut (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))]
    with label hres hsupp hrho
  intro t ht f hf hc
  let t' := prefixFutureTime cut t
  have hct : cut ≤ t' := t.property.1
  obtain ⟨C₀,C₁,C₂,h₀,h₁,h₂,b₀,b₁,b₂⟩ := Channel.compactTest_bounds hf hc
  let A : ℝ → VectorPath 0 (Hc) ι → ℝ := fun u p =>
    heatDriftAverage eta D f label.1 t.val u
      (brownianScaledExtendedValue horizon (Real.sqrt (2*eta)) u (label.1,p))
  have hX : Measurable (fun q : ℝ × VectorPath 0 (Hc) ι =>
      brownianScaledExtendedValue horizon (Real.sqrt (2*eta)) q.1 (label.1,q.2)) :=
    (measurable_brownianScaledExtendedValue horizon (Real.sqrt (2*eta))).comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hiA : Integrable (Function.uncurry A) ((volume.restrict (Icc cut.val t.val)).prod (κ label)) :=
    (integrable_const (C₁*R)).mono'
      (((measurable_heatDriftAverage eta D hDm hf label.1 t.val).comp
        (measurable_fst.prodMk hX)).aestronglyMeasurable)
      (Eventually.of_forall fun q => norm_heatDriftAverage_le eta R D hDb b₁ h₁ label.1 t.val q.1 _)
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
  simp_rw [← mildResidual_eq eta Hc D heta hHc] at H
  simp_rw [prefix_mildResidual_eq_time_average eta Hc R D hHc hDm hDb hf hc] at H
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
        ρ (label,projIcc cut.val (Hc) cut.property.2 u) x *
          heatDriftAverage eta D f label.1 t.val u x := by
    rw [integral_Icc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro u hu
    have hU : u ∈ Icc cut.val (Hc) := ⟨hu.1.le,hu.2.le.trans t.property.2⟩
    have hU0 : u ∈ Icc (0:ℝ) (Hc) := ⟨cut.property.1.trans hu.1.le,hU.2⟩
    have hmA : Measurable (fun x : E => heatDriftAverage eta D f label.1 t.val u x) :=
      (measurable_heatDriftAverage eta D hDm hf label.1 t.val).comp
        (measurable_const.prodMk measurable_id)
    have hh := (hrho ⟨u,hU⟩ hu.1 _ hmA (C₁*R)
      (fun x => norm_heatDriftAverage_le eta R D hDb b₁ h₁ label.1 t.val u x)).2.2
    simpa only [genTilt,A,genBaseline,brownianValue,brownianScaledExtendedValue,
      prefixFutureTime,projIcc_of_mem horizon hU0,projIcc_of_mem cut.property.2 hU] using hh
  have htest := (hrho t ht f hf.continuous.measurable C₀ b₀).2.2
  change (∫ p, f (Y t' (label.1,p)) ∂κ label) = ∫ x, ρ (label,t) x * f x at htest
  rw [htest] at H
  rw [← hswap,hstate] at H
  linarith
end SqrtDiffusion.Algorithm.V3General
noncomputable section
namespace SqrtDiffusion.Algorithm.V3General
open MeasureTheory ProbabilityTheory Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Diffusion.ProgressiveAverage
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H]
variable (eta Hc R : ℝ)
variable (D : H → ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
variable (heta : 0 < eta) (hHc : 0 ≤ Hc) (hR : 0 ≤ R)
variable (hDm : Measurable (fun p : (H × ℝ) × EuclideanSpace ℝ ι => D p.1.1 p.1.2 p.2))
variable (hDb : ∀ l u x, ‖D l u x‖ ≤ R)
local notation "E" => EuclideanSpace ℝ ι

/-- Time-translated drift; the label and the state argument are unchanged.
This field can start at an observed non-zero current state. -/
def cutStateDrift (cut : ℝ) (label : H) (u : ℝ) (x : E) : E :=
  D label (cut+u) x

omit [Fintype ι] in
include hDm in
theorem measurable_cutStateDrift :
    Measurable (fun p : ((ℝ × H) × ℝ) × E =>
      cutStateDrift D p.1.1.1 p.1.1.2 p.1.2 p.2) :=
  hDm.comp ((measurable_fst.fst.snd.prodMk (measurable_fst.fst.fst.add measurable_fst.snd)).prodMk
    measurable_snd)

omit [MeasurableSpace H] in
include hDb in
theorem norm_cutStateDrift_le (cut : ℝ) (label : H) (u : ℝ) (x : E) :
    ‖cutStateDrift D cut label u x‖ ≤ R :=
  hDb label (cut+u) x

/-- The unit-diffusivity time/field conversion, retaining the cut. -/
def cutForwardDrift (cut : ℝ) (label : H) (u : ℝ) (x : E) : E :=
  eta⁻¹ • cutStateDrift D cut label (u/eta) x

include hDm in
theorem measurable_cutForwardDrift :
    Measurable (fun p : ((ℝ × H) × ℝ) × E =>
      cutForwardDrift eta D p.1.1.1 p.1.1.2 p.1.2 p.2) :=
  ((measurable_cutStateDrift D hDm).comp
    ((measurable_fst.fst.prodMk (measurable_fst.snd.div_const eta)).prodMk measurable_snd)).const_smul eta⁻¹

omit [MeasurableSpace H] in
include heta hDb in
theorem norm_cutForwardDrift_le
    (cut : ℝ) (label : H) (u : ℝ) (x : E) :
    ‖cutForwardDrift eta D cut label u x‖ ≤ R/eta := by
  rw [cutForwardDrift,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr heta)]
  calc
    _ ≤ eta⁻¹*R := mul_le_mul_of_nonneg_left
      (norm_cutStateDrift_le R D hDb cut label (u/eta) x) (inv_nonneg.mpr heta.le)
    _ = R/eta := by ring

omit [MeasurableSpace H] [Fintype ι] in
theorem cutForwardDrift_clock (heta : eta ≠ 0) (cut : ℝ) (label : H) (u : ℝ) (x : E) :
    eta • cutForwardDrift eta D cut label (eta*u) x = D label (cut+u) x := by
  simp only [cutForwardDrift,cutStateDrift,smul_smul,mul_inv_cancel₀ heta,one_smul,
    mul_div_cancel_left₀ u heta]
end SqrtDiffusion.Algorithm.V3General
noncomputable section
namespace SqrtDiffusion.Algorithm.V3General
open MeasureTheory ProbabilityTheory Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Diffusion.ProgressiveAverage
variable {d : ℕ} {H : Type*} [MeasurableSpace H]
variable (eta Hc R : ℝ)
variable (D : H → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
variable (heta : 0 < eta) (hHc : 0 ≤ Hc) (hR : 0 ≤ R)
variable (hDm : Measurable (fun p : (H × ℝ) × EuclideanSpace ℝ (Fin d) => D p.1.1 p.1.2 p.2))
variable (hDb : ∀ l u x, ‖D l u x‖ ≤ R)
include heta hHc hR hDm hDb
variable (μ : Measure H) [IsProbabilityMeasure μ]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "horizon" => hHc
local notation "Ω" => H × VectorPath 0 (Hc) (Fin d)
local notation "Θ" => brownianCoefficient eta Hc D
local notation "hprog" => isProgressive_brownianCoefficient eta Hc D hHc hDm
local notation "hK" => div_nonneg hR (Real.sqrt_nonneg (2 * eta))
local notation "hbound" => norm_brownianCoefficient_le eta Hc R D hDb
local notation "Q" => genTilt eta Hc R D hHc hR hDm hDb μ
local instance : IsProbabilityMeasure Q :=
  isProbabilityMeasure_genTilt eta Hc R D hHc hR hDm hDb μ
variable (cut : Icc 0 (Hc))
local notation "κ" => condDistrib (Prod.snd : Ω → VectorPath 0 (Hc) (Fin d)) (prefixObservation cut) Q
local notation "Y" => genBaseline (H := H) (ι := (Fin d)) eta Hc
local notation "ρ" => brownianPrefixGlobalStateDensityReal horizon μ Θ hprog hK hbound 1 (Real.sqrt (2*eta)) cut

local notation "r" => prefixClockStateDensity horizon μ Θ hprog hK hbound 1 (Real.sqrt (2*eta)) cut eta

/-- Actual prefix-conditional density in the elapsed source clock. -/
theorem prefixForwardStateDensity_triple :
    ∀ᵐ label ∂(Q).map (prefixObservation cut), ∀ t ∈ Ioc (0:ℝ) (eta*(Hc-cut.val)),
      Integrable (fun q : ℝ × (E × E) => r label q.1 q.2.1 *
        Simulation.driftForwardKernel d (cutForwardDrift eta D cut.val label.1)
          t q.1 q.2.1 q.2.2) (volume.prod (volume.prod volume)) ∧
      (∫ q : ℝ × (E × E), |r label q.1 q.2.1 *
        Simulation.driftForwardKernel d (cutForwardDrift eta D cut.val label.1)
          t q.1 q.2.1 q.2.2| ∂(volume.prod (volume.prod volume))) ≤ (R/eta)*Real.sqrt (2*t) := by
  apply prefixClockStateDensity_forward_triple horizon μ Θ hprog hK hbound 1
    (Real.sqrt (2*eta)) cut eta heta (ne_of_gt (Real.sqrt_pos.mpr (by positivity))) (div_nonneg hR heta.le)
  · intro label
    exact (measurable_cutForwardDrift eta D hDm).comp
      (((measurable_const.prodMk measurable_const).prodMk measurable_fst).prodMk measurable_snd)
  · intro label u x
    exact norm_cutForwardDrift_le eta R D heta hDb cut.val label.1 u x


/-- Gaussian test pairing in the elapsed unit-diffusivity clock. -/
def prefixForwardTestIntegrand (f : E → ℝ) (label : H × VectorPath 0 cut.val (Fin d))
    (t : ℝ) (q : ℝ × E) : ℝ :=
  r label q.1 q.2 * (if q.1 ∈ Ioo (0:ℝ) (eta*(t-cut.val)) then
    ∫ g : E, fderiv ℝ f (q.2 + Real.sqrt (2*(eta*(t-cut.val)-q.1)) • g)
      (cutForwardDrift eta D cut.val label.1 q.1 q.2) ∂stdGaussian E else 0)

/-- Exact affine time substitution, including the Jacobian eta. -/
theorem prefixForwardTestIntegrand_time_change (f : E → ℝ)
    (label : H × VectorPath 0 cut.val (Fin d)) (t u : ℝ) (x : E) :
    eta * prefixForwardTestIntegrand eta Hc R D hHc hR hDm hDb μ cut f label t
      (eta*(u-cut.val),x) =
      if u ∈ Ioo cut.val t then
        ρ (label,projIcc cut.val (Hc) cut.property.2 u) x *
        heatDriftAverage eta D f label.1 t u x else 0 := by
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
    (hi : Integrable (prefixForwardTestIntegrand eta Hc R D hHc hR hDm hDb μ cut f label t)
      (volume.prod volume)) :
    (∫ q : ℝ × E, prefixForwardTestIntegrand eta Hc R D hHc hR hDm hDb μ cut f label t q
      ∂(volume.prod volume)) =
      ∫ u in Ioo cut.val t, ∫ x,
        ρ (label,projIcc cut.val (Hc) cut.property.2 u) x *
        heatDriftAverage eta D f label.1 t u x := by
  let F := prefixForwardTestIntegrand eta Hc R D hHc hR hDm hDb μ cut f label t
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
      prefixForwardTestIntegrand_time_change eta Hc R D heta hHc hR hDm hDb μ cut f label t u x]
    by_cases hu : u ∈ Ioo cut.val t <;> simp [hu]
end SqrtDiffusion.Algorithm.V3General
noncomputable section
namespace SqrtDiffusion.Algorithm.V3General
open SqrtDiffusion.Simulation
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
end SqrtDiffusion.Algorithm.V3General
noncomputable section
namespace SqrtDiffusion.Algorithm.V3General
open MeasureTheory ProbabilityTheory Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Diffusion.ProgressiveAverage
variable {d : ℕ} {H : Type*} [MeasurableSpace H]
variable (eta Hc R : ℝ)
variable (D : H → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
variable (heta : 0 < eta) (hHc : 0 ≤ Hc) (hR : 0 ≤ R)
variable (hDm : Measurable (fun p : (H × ℝ) × EuclideanSpace ℝ (Fin d) => D p.1.1 p.1.2 p.2))
variable (hDb : ∀ l u x, ‖D l u x‖ ≤ R)
include heta hHc hR hDm hDb
variable (μ : Measure H) [IsProbabilityMeasure μ]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "horizon" => hHc
local notation "Ω" => H × VectorPath 0 (Hc) (Fin d)
local notation "Θ" => brownianCoefficient eta Hc D
local notation "hprog" => isProgressive_brownianCoefficient eta Hc D hHc hDm
local notation "hK" => div_nonneg hR (Real.sqrt_nonneg (2 * eta))
local notation "hbound" => norm_brownianCoefficient_le eta Hc R D hDb
local notation "Q" => genTilt eta Hc R D hHc hR hDm hDb μ
local instance : IsProbabilityMeasure Q :=
  isProbabilityMeasure_genTilt eta Hc R D hHc hR hDm hDb μ
variable (cut : Icc 0 (Hc))
local notation "κ" => condDistrib (Prod.snd : Ω → VectorPath 0 (Hc) (Fin d)) (prefixObservation cut) Q
local notation "Y" => genBaseline (H := H) (ι := (Fin d)) eta Hc
local notation "ρ" => brownianPrefixGlobalStateDensityReal horizon μ Θ hprog hK hbound 1 (Real.sqrt (2*eta)) cut

local notation "r" => prefixClockStateDensity horizon μ Θ hprog hK hbound 1 (Real.sqrt (2*eta)) cut eta

/-- Actual bounded triple integrability yields both the operator pairing and
its integrable Gaussian test representative. -/
theorem prefixForwardOperator_pairing :
    ∀ᵐ label ∂(Q).map (prefixObservation cut),
      ∀ t ∈ Ioc cut.val (Hc), ∀ f : E → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
      Integrable (prefixForwardTestIntegrand eta Hc R D hHc hR hDm hDb μ cut f label t)
        (volume.prod volume) ∧
      (∫ y, f y * Simulation.driftForwardOperator d
        (cutForwardDrift eta D cut.val label.1)
        (r label) (eta*(t-cut.val)) y) =
      ∫ u in Ioo cut.val t, ∫ x,
        ρ (label,projIcc cut.val (Hc) cut.property.2 u) x *
        heatDriftAverage eta D f label.1 t u x := by
  filter_upwards [prefixForwardStateDensity_triple eta Hc R D heta hHc hR hDm hDb μ cut]
    with label htriple
  intro t ht f hf hc
  have hclock : eta*(t-cut.val) ∈ Ioc (0:ℝ) (eta*(Hc-cut.val)) :=
    ⟨mul_pos heta (sub_pos.mpr ht.1),mul_le_mul_of_nonneg_left (by linarith [ht.2]) heta.le⟩
  have hi := (htriple _ hclock).1
  let D' := cutForwardDrift eta D cut.val label.1
  have heq (q : ℝ × E) :
      r label q.1 q.2 * (∫ y, f y * Simulation.driftForwardKernel d D' (eta*(t-cut.val)) q.1 q.2 y) =
        prefixForwardTestIntegrand eta Hc R D hHc hR hDm hDb μ cut f label t q := by
    unfold prefixForwardTestIntegrand
    by_cases hu : q.1 ∈ Ioo (0:ℝ) (eta*(t-cut.val))
    · simp only [Simulation.driftForwardKernel,hu,ite_true]
      rw [← (Simulation.compactTest_heatForwardFactor hf hc (sub_pos.mpr hu.2)
        (D' q.1 q.2) q.2).2]
    · simp only [Simulation.driftForwardKernel,hu,ite_false,mul_zero,integral_zero]
  have hiF := (prefix_integrable_forwardTest_pairing D' (r label) _ hi hf hc).congr
    (Eventually.of_forall heq)
  refine ⟨hiF,?_⟩
  rw [Simulation.driftForwardOperator_pairing_of_integrable _ _ _ hi hf hc]
  trans (∫ q : ℝ × E, prefixForwardTestIntegrand eta Hc R D hHc hR hDm hDb μ cut f label t q ∂(volume.prod volume))
  · exact integral_congr_ae (Eventually.of_forall heq)
  exact prefixForwardTestIntegrand_integral_time_change eta Hc R D heta hHc hR hDm hDb μ cut f label t hiF
end SqrtDiffusion.Algorithm.V3General
noncomputable section
namespace SqrtDiffusion.Algorithm.V3General
open SqrtDiffusion.Simulation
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
end SqrtDiffusion.Algorithm.V3General
noncomputable section
namespace SqrtDiffusion.Algorithm.V3General
open MeasureTheory ProbabilityTheory Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Diffusion.ProgressiveAverage
variable {d : ℕ} {H : Type*} [MeasurableSpace H]
variable (eta Hc R : ℝ)
variable (D : H → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
variable (heta : 0 < eta) (hHc : 0 ≤ Hc) (hR : 0 ≤ R)
variable (hDm : Measurable (fun p : (H × ℝ) × EuclideanSpace ℝ (Fin d) => D p.1.1 p.1.2 p.2))
variable (hDb : ∀ l u x, ‖D l u x‖ ≤ R)
include heta hHc hR hDm hDb
variable (μ : Measure H) [IsProbabilityMeasure μ]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "horizon" => hHc
local notation "Ω" => H × VectorPath 0 (Hc) (Fin d)
local notation "Θ" => brownianCoefficient eta Hc D
local notation "hprog" => isProgressive_brownianCoefficient eta Hc D hHc hDm
local notation "hK" => div_nonneg hR (Real.sqrt_nonneg (2 * eta))
local notation "hbound" => norm_brownianCoefficient_le eta Hc R D hDb
local notation "Q" => genTilt eta Hc R D hHc hR hDm hDb μ
local instance : IsProbabilityMeasure Q :=
  isProbabilityMeasure_genTilt eta Hc R D hHc hR hDm hDb μ
variable (cut : Icc 0 (Hc))
local notation "κ" => condDistrib (Prod.snd : Ω → VectorPath 0 (Hc) (Fin d)) (prefixObservation cut) Q
local notation "Y" => genBaseline (H := H) (ι := (Fin d)) eta Hc
local notation "ρ" => brownianPrefixGlobalStateDensityReal horizon μ Θ hprog hK hbound 1 (Real.sqrt (2*eta)) cut

local notation "r" => prefixClockStateDensity horizon μ Θ hprog hK hbound 1 (Real.sqrt (2*eta)) cut eta

/-- The actual conditional state density satisfies the literal source Volterra
operator equation, with the observed current state as its initial point. -/
theorem prefixStateDensity_forward_equation :
    ∀ᵐ label ∂(Q).map (prefixObservation cut), ∀ t : Icc cut.val (Hc), cut.val < t.val →
      ∀ᵐ x ∂(volume : Measure E),
        r label (eta*(t.val-cut.val)) x =
          Simulation.heatDensity d (eta*(t.val-cut.val))
            (x-Real.sqrt (2*eta) • label.2 ⟨cut.val,cut.property.1,le_rfl⟩) +
          Simulation.driftForwardOperator d
            (cutForwardDrift eta D cut.val label.1)
            (r label) (eta*(t.val-cut.val)) x := by
  filter_upwards [prefixStateDensity_weak_mild eta Hc R D heta hHc hR hDm hDb μ cut,
    prefixForwardOperator_pairing eta Hc R D heta hHc hR hDm hDb μ cut,
    prefixForwardStateDensity_triple eta Hc R D heta hHc hR hDm hDb μ cut,
    brownianPrefixGlobalStateDensityReal_properties horizon μ Θ hprog hK hbound 1
      (Real.sqrt (2*eta)) cut (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))]
    with label hweak hpair htriple hdensity
  intro t ht
  let x₀ := Real.sqrt (2*eta) • label.2 ⟨cut.val,cut.property.1,le_rfl⟩
  have ht0 : 0 < eta*(t.val-cut.val) := mul_pos heta (sub_pos.mpr ht)
  have htC : eta*(t.val-cut.val) ≤ eta*(Hc-cut.val) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right t.property.2 _) heta.le
  have hrescale : r label (eta*(t.val-cut.val)) = ρ (label,t) := by
    funext x
    simp only [prefixClockStateDensity,mul_div_cancel_left₀ _ heta.ne',add_sub_cancel,
      projIcc_of_mem cut.property.2 t.property]
  rw [hrescale]
  let O := Simulation.driftForwardOperator d
    (cutForwardDrift eta D cut.val label.1) (r label) (eta*(t.val-cut.val))
  have hiρ : Integrable (ρ (label,t)) volume := (hdensity t ht).1
  have hiO : Integrable O volume := prefix_integrable_forwardOperator_of_triple _ _ _
    (htriple _ ⟨ht0,htC⟩).1
  have hiH : Integrable (fun x : E => Simulation.heatDensity d (eta*(t.val-cut.val)) (x-x₀)) volume := by
    simpa only [sub_eq_add_neg,Function.comp_def] using
      (measurePreserving_add_right (volume : Measure E) (-x₀)).integrable_comp_of_integrable
        (prefix_integrable_heatDensity ht0)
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
    prefix_heatCompactTest_shift hg2.continuous.measurable ht0] at he
  have hswapρ : (∫ x, ρ (label,t) x * g x) = ∫ x, g x * ρ (label,t) x := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x => mul_comm _ _
  have hswapH : (∫ x, Simulation.heatDensity d (eta*(t.val-cut.val)) (x-x₀) * g x) =
      ∫ x, g x * Simulation.heatDensity d (eta*(t.val-cut.val)) (x-x₀) := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x => mul_comm _ _
  rw [hswapρ,hswapH] at he
  exact he
end SqrtDiffusion.Algorithm.V3General
