import SqrtDiffusion.Diffusion.BrownianEndpointItoIsometry
import SqrtDiffusion.Diffusion.BrownianEnergyConvergence
import SqrtDiffusion.Diffusion.BrownianExponentialLimitConditional

/-! # Actual bounded terminal exponential and initial normalization

Finite sums converge to the constructed scalar terminal L2 integral on the same
labelled probability/path law. Literal finite energies converge to the genuine
pathwise energy. Continuity of the exponential gives convergence in measure;
uniform integrability then transfers mass and the original initial conditional
normalization. No terminal convergence or approximation existence is assumed
by the final theorem. This does not construct a process or change measure.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian Filter ProgressiveAverage
open scoped Topology

private theorem tendstoInMeasure_exp_pair {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsFiniteMeasure P] (f g : ℕ → X → ℝ) (F G : X → ℝ)
    (lambda : ℝ) (hf : ∀ n, AEStronglyMeasurable (f n) P)
    (hg : ∀ n, AEStronglyMeasurable (g n) P)
    (hF : TendstoInMeasure P f atTop F) (hG : TendstoInMeasure P g atTop G) :
    TendstoInMeasure P (fun n ω => Real.exp (lambda * f n ω - lambda ^ 2 / 2 * g n ω))
      atTop (fun ω => Real.exp (lambda * F ω - lambda ^ 2 / 2 * G ω)) := by
  apply (exists_seq_tendstoInMeasure_atTop_iff
    (fun n => Real.continuous_exp.comp_aestronglyMeasurable
      ((hf n).const_mul lambda |>.sub ((hg n).const_mul (lambda ^ 2 / 2))))).2
  intro ns hns
  obtain ⟨ms, hms, hfm⟩ := (hF.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨ks, hks, hgk⟩ :=
    (hG.comp (hns.comp hms).tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ms ∘ ks, hms.comp hks, ?_⟩
  filter_upwards [hfm, hgk] with ω hfω hgω
  exact Real.continuous_exp.continuousAt.tendsto.comp
    (((hfω.comp hks.tendsto_atTop).const_mul lambda).sub
      (hgω.const_mul (lambda ^ 2 / 2)))

private theorem tendstoInMeasure_of_integral_abs {X : Type*} [MeasurableSpace X]
    (P : Measure X) (f : ℕ → X → ℝ) (g : X → ℝ)
    (hf : ∀ n, Integrable (f n) P) (hg : Integrable g P)
    (hc : Tendsto (fun n => ∫ ω, |f n ω - g ω| ∂P) atTop (𝓝 (0 : ℝ))) :
    TendstoInMeasure P f atTop g := by
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
  have he (n : ℕ) : eLpNorm (f n - g) 1 P =
      ENNReal.ofReal (∫ ω, |f n ω - g ω| ∂P) := by
    rw [eLpNorm_one_eq_lintegral_enorm (hf n |>.sub hg).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm ((hf n).sub hg)]
    rfl
  simpa only [he, ENNReal.ofReal_zero, Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hc

variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b K : ℝ}
local notation "Ω" => H × VectorPath a b ι

/-- The exponential of the constructed scalar terminal integral and actual energy. -/
def brownianEndpointExponential (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]
    (Theta : Icc a b → Ω → EuclideanSpace ℝ ι)
    (hTheta : IsProgressive (brownianHistoryFiltration hab) Theta)
    (hK : 0 ≤ K) (hbound : ∀ t ω, ‖Theta t ω‖ ≤ K) (lambda : ℝ) (ω : Ω) : ℝ :=
  Real.exp (lambda * brownianEndpointIto hab μ Theta hTheta hK hbound ω -
    lambda ^ 2 / 2 * brownianFieldEnergy (intervalZero Theta) ω)

/-- Actual finite exponentials converge to the constructed terminal expression.
Only coefficient spacetime convergence is assumed; terminal convergence is derived. -/
theorem tendstoInMeasure_brownianEndpointExponential
    (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]
    (Theta : Icc a b → Ω → EuclideanSpace ℝ ι)
    (hTheta : IsProgressive (brownianHistoryFiltration hab) Theta)
    (hK : 0 ≤ K) (hbound : ∀ t ω, ‖Theta t ω‖ ≤ K)
    (N : ℕ → ℕ) (times : (n : ℕ) → Fin (N n + 1) → Icc a b)
    (htimes : ∀ n, Monotone (times n))
    (coeff : (n : ℕ) → Fin (N n) → Ω → EuclideanSpace ℝ ι)
    (hcoeff : ∀ n j, Measurable[brownianHistoryFiltration hab (times n j.castSucc)] (coeff n j))
    (hcoeffbound : ∀ n j ω, ‖coeff n j ω‖ ≤ K)
    (hL2 : Tendsto (fun n => ∫ p : ℝ × Ω,
      ‖brownianPredictableField (times n) (coeff n) p.1 p.2 -
        intervalZero Theta p.1 p.2‖ ^ 2
        ∂((volume.restrict (Icc a b)).prod (μ.prod (vectorPathLaw hab ι))))
      atTop (𝓝 (0 : ℝ))) (lambda : ℝ) :
    TendstoInMeasure (μ.prod (vectorPathLaw hab ι))
      (fun n => brownianPredictableExponential (times n) (coeff n) lambda (Fin.last (N n)))
      atTop (brownianEndpointExponential hab μ Theta hTheta hK hbound lambda) := by
  let P := μ.prod (vectorPathLaw hab ι)
  let D : ℕ → BrownianFiniteArray (H := H) (ι := ι) hab := fun n =>
    ⟨N n, times n, htimes n, coeff n, hcoeff n, K, hK, hcoeffbound n⟩
  have hfields : Tendsto (fun n => (D n).fieldLp μ) atTop
      (𝓝 (brownianProgressiveFieldLp hab μ Theta hTheta hK hbound)) :=
    brownian_tendsto_toLp_of_integral_sq _
      (fun n => memLp_brownianPredictableField_two hab μ (times n) (htimes n)
        (coeff n) (hcoeff n) K hK (hcoeffbound n))
      (memLp_brownianProgressiveField_two hab μ Theta hTheta hK hbound) hL2
  have hsum := tendstoInMeasure_of_tendsto_Lp
    (tendsto_brownianEndpointIto_of_fields hab μ Theta hTheta hK hbound D hfields)
  have hsum' : TendstoInMeasure P
      (fun n => brownianPredictableSum (times n) (coeff n) (Fin.last (N n))) atTop
      (brownianEndpointIto hab μ Theta hTheta hK hbound) := by
    apply hsum.congr_left
    intro n
    exact (memLp_brownianPredictableSum_two hab μ (times n) (coeff n) (hcoeff n)
      K hK (hcoeffbound n) (Fin.last (N n))).coeFn_toLp
  have he := tendsto_integral_abs_brownianPredictableEnergy_sub hab μ N times htimes
    coeff hcoeff (intervalZero Theta)
    (measurable_intervalZero Theta (measurable_process _ hab Theta hTheta)) K hK hcoeffbound
    (fun t _ ω => intervalZero_norm_le Theta hK hbound t ω) hL2
  have he' := tendstoInMeasure_of_integral_abs P _ _ he.2.1 he.1 he.2.2
  have h := tendstoInMeasure_exp_pair P _ _ _ _ lambda
    (fun n => (memLp_brownianPredictableSum_two hab μ (times n) (coeff n) (hcoeff n)
      K hK (hcoeffbound n) (Fin.last (N n))).aestronglyMeasurable)
    (fun n => (he.2.1 n).aestronglyMeasurable) hsum' he'
  change TendstoInMeasure P
    (fun n ω => Real.exp (lambda * brownianPredictableSum (times n) (coeff n) (Fin.last (N n)) ω -
      lambda ^ 2 * brownianPredictableEnergy (times n) (coeff n) (Fin.last (N n)) ω / 2))
    atTop (fun ω => Real.exp (lambda * brownianEndpointIto hab μ Theta hTheta hK hbound ω -
      lambda ^ 2 / 2 * brownianFieldEnergy (intervalZero Theta) ω))
  simpa only [div_mul_eq_mul_div] using h

/-- Bounded progressive terminal exponentials have genuine mass one and initial
raw-history conditional normalization, with no approximation or limit premise. -/
theorem brownianEndpointExponential_normalization
    (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]
    (Theta : Icc a b → Ω → EuclideanSpace ℝ ι)
    (hTheta : IsProgressive (brownianHistoryFiltration hab) Theta)
    (hK : 0 ≤ K) (hbound : ∀ t ω, ‖Theta t ω‖ ≤ K) (lambda : ℝ) :
    Integrable (brownianEndpointExponential hab μ Theta hTheta hK hbound lambda)
      (μ.prod (vectorPathLaw hab ι)) ∧
    (∫ ω, brownianEndpointExponential hab μ Theta hTheta hK hbound lambda ω
      ∂μ.prod (vectorPathLaw hab ι)) = 1 ∧
    (μ.prod (vectorPathLaw hab ι))[
      brownianEndpointExponential hab μ Theta hTheta hK hbound lambda |
      brownianHistoryFiltration hab ⟨a, le_rfl, hab⟩] =ᵐ[μ.prod (vectorPathLaw hab ι)]
      fun _ => (1 : ℝ) := by
  obtain ⟨N, times, coeff, hmono, hfirst, _hlast, hmeas, hbounds, _hint, hL2⟩ :=
    exists_brownianPredictableApproximation hab μ Theta hTheta hK hbound
  have hZ := tendstoInMeasure_brownianEndpointExponential hab μ Theta hTheta hK hbound
    N times hmono coeff hmeas hbounds hL2 lambda
  have hm := brownianPredictableExponential_limit_mass hab μ N times hmono coeff hmeas
    lambda K hK hbounds hfirst (fun n => Fin.last (N n)) _ hZ
  exact ⟨hm.1, hm.2.2,
    condExp_brownianPredictableExponential_limit_initial hab μ N times hmono coeff hmeas
      lambda K hK hbounds hfirst (fun n => Fin.last (N n)) _ hZ⟩

end SqrtDiffusion.Diffusion
