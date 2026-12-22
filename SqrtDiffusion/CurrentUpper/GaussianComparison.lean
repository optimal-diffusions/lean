import SqrtDiffusion.Oracle.EstimateQueryDomination
import SqrtDiffusion.Predictor.NovemberCausalGaussianTransfer
import SqrtDiffusion.Predictor.NovemberCausalPosteriorMargins

/-! Current `lem:gauss`. The finite history measure is the law restricted
to the pre-draw event; fresh noise is an independent product coordinate. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Oracle
open scoped ENNReal
variable {ι : Type} [Fintype ι] {H : Type*} [MeasurableSpace H]

def gaussianComparisonConstant (Cflat : ℝ) : ℝ := Real.exp (1+(5/2 : ℝ)*max 1 Cflat)
def gaussianComparisonRate (Cflat : ℝ) : ℝ := 1/(8*max 1 Cflat)

/-- Retained-law domination and the actual exceptional-noise probability,
with constants depending only on the source comparison constant. -/
theorem gaussian_comparison_retained (μ : Measure H) [IsFiniteMeasure μ]
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (u : ℝ) {a ell Cflat : ℝ} (ha : 0 < a) (hell : 1 ≤ ell)
    (barX Δ β : H → EuclideanSpace ℝ ι)
    (hx : Measurable barX) (hΔ : Measurable Δ) (hβ : Measurable β)
    (hdispl : ∀ᵐ h ∂μ, ell*(‖Δ h‖^2/a) ≤ Cflat)
    (hproxy : ∀ᵐ h ∂μ, ell*(a*‖β h-SqrtDiffusion.Channel.posteriorMean prior u (barX h)‖^2) ≤ Cflat)
    (htrace : ∀ᵐ h ∂μ, a*Matrix.trace (SqrtDiffusion.Posterior.channelCovarianceMatrix prior u (barX h)) ≤ Cflat)
    (hnom : μ.map barX ≤ SqrtDiffusion.Channel.outputLaw prior u) :
    ((μ.prod (stdGaussian (EuclideanSpace ℝ ι))).restrict
        (estimateQueryRetention prior u a barX Δ β)).map (displacedEstimateQuery a barX Δ β) ≤
      ENNReal.ofReal (gaussianComparisonConstant Cflat) •
        SqrtDiffusion.Channel.outputLaw prior (u+Real.log (queryScale a)) ∧
    (μ.prod (stdGaussian (EuclideanSpace ℝ ι)))
      (estimateQueryRetention prior u a barX Δ β)ᶜ ≤
        ENNReal.ofReal (Real.exp (-gaussianComparisonRate Cflat*ell)) := by
  let M := max 1 Cflat
  let c := 4*M
  have hM : 1 ≤ M := le_max_left _ _
  have hCM : Cflat ≤ M := le_max_right _ _
  have hell0 : 0 < ell := zero_lt_one.trans_le hell
  have hc : 0 < c := by dsimp [c]; linarith only [hM]
  have hsmall : ∀ᵐ h ∂μ, ‖estimateHistoryShift prior u a barX Δ β h‖^2 ≤ c/ell := by
    filter_upwards [hdispl,hproxy] with h hd hp
    apply (le_div_iff₀ hell0).2
    have hh := mul_le_mul_of_nonneg_right
      (SqrtDiffusion.Predictor.NovemberCausal.query_shift_from_separate_margins a ha (Δ h) (β h)
        (SqrtDiffusion.Channel.posteriorMean prior u (barX h))) hell0.le
    dsimp only [estimateHistoryShift]
    change ‖queryComparisonShift a (Δ h) (β h) (SqrtDiffusion.Channel.posteriorMean prior u (barX h))‖^2*ell ≤ c
    dsimp [c]
    nlinarith only [hh,hd,hp,hCM]
  have htr : ∀ᵐ h ∂μ, a*Matrix.trace (SqrtDiffusion.Posterior.channelCovarianceMatrix prior u (barX h)) ≤ M :=
    htrace.mono (fun _ hh => hh.trans hCM)
  have hpair := retained_estimate_pair_domination μ prior u a ell c 1 M ha hell0 hc
    (by norm_num) (by linarith only [hM]) barX Δ β hx hΔ hβ hsmall htr (by simpa using hnom)
  have hpairMeas := measurable_displacedEstimatePair a barX Δ β hx hΔ hβ
  have hmap := Measure.map_mono hpair measurable_snd
  rw [Measure.map_map measurable_snd hpairMeas, Measure.map_smul _ measurable_snd.aemeasurable,
    localizationCoupling_second_marginal prior u a ha] at hmap
  have hcoeff : Real.exp (1+c/(2*ell)+M/2) ≤ gaussianComparisonConstant Cflat := by
    apply Real.exp_le_exp.2
    have hh := div_le_div_of_nonneg_left hc.le (by norm_num : (0 : ℝ) < 2)
      (show (2 : ℝ) ≤ 2*ell by linarith)
    dsimp [gaussianComparisonConstant, c, M] at *
    linarith only [hh]
  have hmass : μ univ ≤ 1 := by
    have h := Measure.le_iff.1 hnom univ MeasurableSet.univ
    simpa [Measure.map_apply hx] using h
  constructor
  · apply Measure.le_iff.2
    intro S hS
    have hh := Measure.le_iff.1 hmap S hS
    simp only [Measure.smul_apply, smul_eq_mul, one_mul] at hh ⊢
    exact hh.trans (mul_le_mul (ENNReal.ofReal_le_ofReal hcoeff) le_rfl bot_le bot_le)
  · have hb := estimate_query_exception_mass μ prior u a ell c hell0 hc barX Δ β hx hΔ hβ hsmall
    have hh := hb.trans (mul_le_mul hmass le_rfl bot_le bot_le)
    have heq : -ell/(2*c) = -gaussianComparisonRate Cflat*ell := by
      dsimp [gaussianComparisonRate, c, M]
      ring
    simpa only [one_mul, heq] using hh


/-- Bounded nonnegative tests against the unrestricted actual query law. -/
theorem gaussian_comparison_lintegral (μ : Measure H) [IsFiniteMeasure μ]
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (u : ℝ) {a ell Cflat : ℝ} (ha : 0 < a) (hell : 1 ≤ ell)
    (barX Δ β : H → EuclideanSpace ℝ ι)
    (hx : Measurable barX) (hΔ : Measurable Δ) (hβ : Measurable β)
    (hdispl : ∀ᵐ h ∂μ, ell*(‖Δ h‖^2/a) ≤ Cflat)
    (hproxy : ∀ᵐ h ∂μ, ell*(a*‖β h-SqrtDiffusion.Channel.posteriorMean prior u (barX h)‖^2) ≤ Cflat)
    (htrace : ∀ᵐ h ∂μ, a*Matrix.trace (SqrtDiffusion.Posterior.channelCovarianceMatrix prior u (barX h)) ≤ Cflat)
    (hnom : μ.map barX ≤ SqrtDiffusion.Channel.outputLaw prior u)
    (ψ : EuclideanSpace ℝ ι → ℝ≥0∞) (hψ : Measurable ψ) (hψ1 : ∀ x, ψ x ≤ 1) :
    (∫⁻ p, ψ (displacedEstimateQuery a barX Δ β p) ∂μ.prod (stdGaussian (EuclideanSpace ℝ ι))) ≤
      ENNReal.ofReal (gaussianComparisonConstant Cflat)*
        (∫⁻ x, ψ x ∂SqrtDiffusion.Channel.outputLaw prior (u+Real.log (queryScale a)))+
          ENNReal.ofReal (Real.exp (-gaussianComparisonRate Cflat*ell)) := by
  have hcore := gaussian_comparison_retained μ prior u ha hell barX Δ β hx hΔ hβ hdispl hproxy htrace hnom
  let P := μ.prod (stdGaussian (EuclideanSpace ℝ ι))
  let A := estimateQueryRetention prior u a barX Δ β
  let Q := displacedEstimateQuery a barX Δ β
  have hA : MeasurableSet A := measurableSet_estimateQueryRetention prior u a barX Δ β hx hΔ hβ
  have hQ : Measurable Q := measurable_displacedEstimateQuery a barX Δ β hx hΔ hβ
  have hr : (∫⁻ p in A, ψ (Q p) ∂P) ≤ ENNReal.ofReal (gaussianComparisonConstant Cflat)*
      (∫⁻ x, ψ x ∂SqrtDiffusion.Channel.outputLaw prior (u+Real.log (queryScale a))) := by
    calc
      _ = ∫⁻ x, ψ x ∂(P.restrict A).map Q := (lintegral_map hψ hQ).symm
      _ ≤ ∫⁻ x, ψ x ∂(ENNReal.ofReal (gaussianComparisonConstant Cflat) •
          SqrtDiffusion.Channel.outputLaw prior (u+Real.log (queryScale a))) := lintegral_mono' hcore.1 le_rfl
      _ = _ := by rw [lintegral_smul_measure]; rfl
  have he : (∫⁻ p in Aᶜ, ψ (Q p) ∂P) ≤ ENNReal.ofReal (Real.exp (-gaussianComparisonRate Cflat*ell)) := by
    have h₁ : (∫⁻ p in Aᶜ, ψ (Q p) ∂P) ≤ P Aᶜ := by
      calc
        _ ≤ ∫⁻ _ in Aᶜ, (1 : ℝ≥0∞) ∂P := lintegral_mono (fun p => hψ1 (Q p))
        _ = _ := by simp
    exact h₁.trans hcore.2
  rw [← lintegral_add_compl (fun p => ψ (Q p)) hA]
  exact add_le_add hr he

/-- The ordinary-expectation version of the Gaussian comparison, with one
common source constant for the target expectation and exponential tail. -/
theorem gaussian_comparison_normalized (μ : Measure H) [IsFiniteMeasure μ]
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (u : ℝ) {a ell Cflat : ℝ} (ha : 0 < a) (hell : 1 ≤ ell)
    (barX Δ β : H → EuclideanSpace ℝ ι)
    (hx : Measurable barX) (hΔ : Measurable Δ) (hβ : Measurable β)
    (hdispl : ∀ᵐ h ∂μ, ell*(‖Δ h‖^2/a) ≤ Cflat)
    (hproxy : ∀ᵐ h ∂μ, ell*(a*‖β h-SqrtDiffusion.Channel.posteriorMean prior u (barX h)‖^2) ≤ Cflat)
    (htrace : ∀ᵐ h ∂μ, a*Matrix.trace (SqrtDiffusion.Posterior.channelCovarianceMatrix prior u (barX h)) ≤ Cflat)
    (hnom : μ.map barX ≤ SqrtDiffusion.Channel.outputLaw prior u)
    (ψ : EuclideanSpace ℝ ι → ℝ) (hψ : Measurable ψ) (hψ01 : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) :
    (∫ p, ψ (displacedEstimateQuery a barX Δ β p) ∂μ.prod (stdGaussian (EuclideanSpace ℝ ι))) ≤
      gaussianComparisonConstant Cflat*((∫ x, ψ x ∂SqrtDiffusion.Channel.outputLaw prior
        (u+Real.log (queryScale a)))+Real.exp (-gaussianComparisonRate Cflat*ell)) := by
  have hQ := measurable_displacedEstimateQuery a barX Δ β hx hΔ hβ
  have hI : Integrable (fun p => ψ (displacedEstimateQuery a barX Δ β p))
      (μ.prod (stdGaussian (EuclideanSpace ℝ ι))) := by
    apply (integrable_const (1 : ℝ)).mono' (hψ.comp hQ).aestronglyMeasurable
    exact .of_forall (fun p => by
      change ‖ψ (displacedEstimateQuery a barX Δ β p)‖ ≤ 1
      rw [Real.norm_of_nonneg (hψ01 _).1]
      exact (hψ01 _).2)
  have hJ : Integrable ψ (SqrtDiffusion.Channel.outputLaw prior (u+Real.log (queryScale a))) := by
    apply (integrable_const (1 : ℝ)).mono' hψ.aestronglyMeasurable
    exact .of_forall (fun x => by rw [Real.norm_of_nonneg (hψ01 x).1]; exact (hψ01 x).2)
  have hb := gaussian_comparison_lintegral μ prior u ha hell barX Δ β hx hΔ hβ hdispl hproxy htrace hnom
    (fun x => ENNReal.ofReal (ψ x)) hψ.ennreal_ofReal (fun x => by simpa using ENNReal.ofReal_le_ofReal (hψ01 x).2)
  rw [← ofReal_integral_eq_lintegral_ofReal hI (.of_forall (fun _ => (hψ01 _).1)),
    ← ofReal_integral_eq_lintegral_ofReal hJ (.of_forall (fun x => (hψ01 x).1))] at hb
  have hC0 : 0 ≤ gaussianComparisonConstant Cflat := (Real.exp_pos _).le
  have hC1 : 1 ≤ gaussianComparisonConstant Cflat := by
    unfold gaussianComparisonConstant
    apply Real.one_le_exp_iff.2
    have h := le_max_left (1 : ℝ) Cflat
    linarith
  have hJ0 : 0 ≤ ∫ x, ψ x ∂SqrtDiffusion.Channel.outputLaw prior (u+Real.log (queryScale a)) :=
    integral_nonneg (fun x => (hψ01 x).1)
  rw [← ENNReal.ofReal_mul hC0, ← ENNReal.ofReal_add (mul_nonneg hC0 hJ0) (Real.exp_pos _).le] at hb
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ gaussianComparisonConstant Cflat*
    (∫ x, ψ x ∂SqrtDiffusion.Channel.outputLaw prior (u+Real.log (queryScale a)))+
      Real.exp (-gaussianComparisonRate Cflat*ell))).1 hb
  have ht := mul_le_mul_of_nonneg_right hC1 (Real.exp_pos (-gaussianComparisonRate Cflat*ell)).le
  nlinarith only [hreal,ht]

/-- The natural observation has precision `exp u ^ 2`: its law is that of
`exp u ^ 2 • X + exp u • G`, with independent signal and unit noise. -/
def naturalObservationLaw (prior : Measure (EuclideanSpace ℝ ι)) (u : ℝ) :=
  (prior.prod (stdGaussian (EuclideanSpace ℝ ι))).map
    (fun p => (Real.exp u)^2 • p.1 + Real.exp u • p.2)

theorem naturalObservationLaw_eq_map (prior : Measure (EuclideanSpace ℝ ι)) (u : ℝ) :
    naturalObservationLaw prior u = (SqrtDiffusion.Channel.outputLaw prior u).map
      (fun x => Real.exp u • x) := by
  unfold naturalObservationLaw
  rw [SqrtDiffusion.Channel.outputLaw,SqrtDiffusion.Channel.scaledOutput,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext p
  simp [smul_add,smul_smul,pow_two]

/-- The posterior in the source lemma is the conditional law of the original
signal, not the normalized signal. -/
def naturalPosteriorMean (prior : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure prior]
    (u : ℝ) (x : EuclideanSpace ℝ ι) :=
  ∫ y, y ∂SqrtDiffusion.Channel.posterior prior u ((Real.exp u)⁻¹ • x)

theorem naturalPosteriorMean_scale (prior : Measure (EuclideanSpace ℝ ι))
    [IsFiniteMeasure prior] (u : ℝ) (x : EuclideanSpace ℝ ι) :
    Real.exp u • naturalPosteriorMean prior u x =
      SqrtDiffusion.Channel.posteriorMean prior u ((Real.exp u)⁻¹ • x) := by
  rw [SqrtDiffusion.Channel.posteriorMean_eq_smul_integral]
  rfl

/-- Actual conditional second moment about the original signal's mean. -/
def naturalPosteriorTrace (prior : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure prior]
    (u : ℝ) (x : EuclideanSpace ℝ ι) :=
  ∫ y, ‖y-naturalPosteriorMean prior u x‖^2
    ∂SqrtDiffusion.Channel.posterior prior u ((Real.exp u)⁻¹ • x)

theorem naturalPosteriorTrace_scale (prior : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure prior] (u : ℝ) (x : EuclideanSpace ℝ ι) :
    (Real.exp u)^2*naturalPosteriorTrace prior u x = Matrix.trace
      (SqrtDiffusion.Posterior.channelCovarianceMatrix prior u ((Real.exp u)⁻¹ • x)) := by
  rw [SqrtDiffusion.Predictor.NovemberCausal.posteriorTrace_eq_centered_secondMoment]
  unfold naturalPosteriorTrace SqrtDiffusion.Channel.posteriorFluctuation
  rw [← naturalPosteriorMean_scale prior u x,← integral_const_mul]
  apply integral_congr_ae
  exact .of_forall (fun y => by
    dsimp only
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,mul_pow])

/-- Literal natural-precision version of `lem:gauss`, parametrized by
`λ = exp u ^ 2 > 0` and `λ' = exp u ^ 2 * a > 0`. The history measure may
already be restricted to any pre-draw event, and the fresh Gaussian is the
independent product coordinate. -/
theorem gaussian_comparison_natural (μ : Measure H) [IsFiniteMeasure μ]
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (u : ℝ) {a ell Cflat : ℝ} (ha : 0 < a) (hell : 1 ≤ ell)
    (barY ξ β : H → EuclideanSpace ℝ ι)
    (hy : Measurable barY) (hξ : Measurable ξ) (hβ : Measurable β)
    (hdispl : ∀ᵐ h ∂μ, ell*(‖ξ h‖^2/((Real.exp u)^2*a)) ≤ Cflat)
    (hproxy : ∀ᵐ h ∂μ, ell*((Real.exp u)^2*a*
      ‖β h-naturalPosteriorMean prior u (barY h)‖^2) ≤ Cflat)
    (htrace : ∀ᵐ h ∂μ, (Real.exp u)^2*a*naturalPosteriorTrace prior u (barY h) ≤ Cflat)
    (hnom : μ.map barY ≤ naturalObservationLaw prior u)
    (ψ : EuclideanSpace ℝ ι → ℝ) (hψ : Measurable ψ)
    (hψ01 : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) :
    (∫ p, ψ (barY p.1+ξ p.1+((Real.exp u)^2*a) • β p.1+
      (Real.exp u*Real.sqrt a) • p.2) ∂μ.prod (stdGaussian (EuclideanSpace ℝ ι))) ≤
      gaussianComparisonConstant Cflat*((∫ x, ψ x ∂naturalObservationLaw prior
        (u+Real.log (queryScale a)))+Real.exp (-gaussianComparisonRate Cflat*ell)) := by
  let r := Real.exp u
  let b := queryScale a
  have hr : 0 < r := Real.exp_pos u
  have hb : 0 < b := queryScale_pos ha
  let barX := fun h => r⁻¹ • barY h
  let Δ := fun h => r⁻¹ • ξ h
  let B := fun h => r • β h
  have hx : Measurable barX := by fun_prop
  have hd : Measurable Δ := by fun_prop
  have hB : Measurable B := by fun_prop
  have hsmall : ∀ᵐ h ∂μ, ell*(‖Δ h‖^2/a) ≤ Cflat := by
    filter_upwards [hdispl] with h hh
    convert hh using 1
    dsimp [Δ,r]
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),mul_pow]
    field_simp
    dsimp [r]
    ring
  have hmean : ∀ᵐ h ∂μ, ell*(a*‖B h-SqrtDiffusion.Channel.posteriorMean prior u (barX h)‖^2) ≤ Cflat := by
    filter_upwards [hproxy] with h hh
    rw [show SqrtDiffusion.Channel.posteriorMean prior u (barX h) =
        r • naturalPosteriorMean prior u (barY h) from (naturalPosteriorMean_scale prior u (barY h)).symm]
    dsimp only [B]
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg hr.le,mul_pow]
    convert hh using 1
    ring
  have htr : ∀ᵐ h ∂μ, a*Matrix.trace (SqrtDiffusion.Posterior.channelCovarianceMatrix prior u (barX h)) ≤ Cflat := by
    filter_upwards [htrace] with h hh
    rw [← naturalPosteriorTrace_scale prior u (barY h)]
    convert hh using 1
    ring
  have hnomX : μ.map barX ≤ SqrtDiffusion.Channel.outputLaw prior u := by
    have h := Measure.map_mono hnom (show Measurable (fun x : EuclideanSpace ℝ ι => r⁻¹ • x) by fun_prop)
    rw [naturalObservationLaw_eq_map,Measure.map_map (by fun_prop) hy,
      Measure.map_map (by fun_prop) (by fun_prop)] at h
    simpa [barX,r,Function.comp_def,smul_smul] using h
  have hexp : Real.exp (u+Real.log b) = r*b := by rw [Real.exp_add,Real.exp_log hb]
  have htest : Measurable (fun x : EuclideanSpace ℝ ι => ψ ((r*b) • x)) := by fun_prop
  have hcore := gaussian_comparison_normalized μ prior u ha hell barX Δ B hx hd hB
    hsmall hmean htr hnomX (fun x => ψ ((r*b) • x)) htest (fun x => hψ01 _)
  have hquery : ∀ p : H × EuclideanSpace ℝ ι,
      (r*b) • displacedEstimateQuery a barX Δ B p =
        barY p.1+ξ p.1+(r^2*a) • β p.1+(r*Real.sqrt a) • p.2 := by
    intro p
    unfold displacedEstimateQuery estimateQuery
    dsimp only [barX,Δ,B]
    rw [smul_smul,show r*b*(queryScale a)⁻¹ = r by change r*b*b⁻¹ = r; field_simp]
    simp only [smul_add,smul_smul]
    simp only [mul_inv_cancel₀ hr.ne',one_smul]
    module
  simp_rw [hquery] at hcore
  have htarget : (∫ x, ψ ((r*b) • x) ∂SqrtDiffusion.Channel.outputLaw prior (u+Real.log b)) =
      ∫ x, ψ x ∂naturalObservationLaw prior (u+Real.log b) := by
    rw [naturalObservationLaw_eq_map,integral_map (by fun_prop) hψ.aestronglyMeasurable]
    rw [hexp]
  rw [htarget] at hcore
  exact hcore

end SqrtDiffusion.CurrentUpper
