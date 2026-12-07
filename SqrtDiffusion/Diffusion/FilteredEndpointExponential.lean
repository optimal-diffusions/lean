import SqrtDiffusion.Diffusion.FilteredBrownianEndpointIto
import SqrtDiffusion.Diffusion.FilteredFieldEnergyConvergence
import SqrtDiffusion.Diffusion.FilteredExponentialLimitConditional

/-! The actual bounded terminal stochastic exponential on an arbitrary filtered
Brownian space. Integrability, mass and the original initial conditional law
are derived from the actual constructed integral and actual finite arrays. -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian Filter ProgressiveAverage
open scoped Topology ENNReal
private theorem filtered_tendstoInMeasure_exp_pair {X : Type*} [MeasurableSpace X]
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

private theorem filtered_tendstoInMeasure_of_integral_abs {X : Type*} [MeasurableSpace X]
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

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {a b K : ℝ} {hab : a ≤ b}
variable {F : Filtration (Icc a b) (inferInstance : MeasurableSpace Ω)}
variable {Q : Measure Ω} {B : Ω → VectorPath a b ι}

/-- The exponential uses the genuine L2 integral representative and the literal
pathwise coefficient energy. The representative is strongly measurable. -/
def filteredEndpointExponential (hB : IsFilteredBrownianPath hab F Q B)
    (Theta : Icc a b → Ω → EuclideanSpace ℝ ι) (hTheta : IsProgressive F Theta)
    (hK : 0 ≤ K) (hb : ∀ t omega,‖Theta t omega‖ ≤ K) (lambda : ℝ) (omega : Ω) : ℝ :=
  let : IsProbabilityMeasure Q := hB.probability
  Real.exp (lambda*filteredEndpointIto (F := F) (hab := hab) (Q := Q)
      (theta := Theta) (htheta := hTheta) (hK := hK) (hbound := hb) hB omega-
    lambda^2/2*filteredFieldEnergy (a := a) (b := b) (intervalZero Theta) omega)

/-- Actual ambient measurability of the selected terminal representative. -/
theorem measurable_filteredEndpointExponential (hB : IsFilteredBrownianPath hab F Q B)
    (Theta : Icc a b → Ω → EuclideanSpace ℝ ι) (hTheta : IsProgressive F Theta)
    (hK : 0 ≤ K) (hb : ∀ t omega,‖Theta t omega‖ ≤ K) (lambda : ℝ) :
    Measurable (filteredEndpointExponential hB Theta hTheta hK hb lambda) := by
  let : IsProbabilityMeasure Q := hB.probability
  have hi := (Lp.stronglyMeasurable (filteredEndpointIto (F := F) (hab := hab) (Q := Q)
    (theta := Theta) (htheta := hTheta) (hK := hK) (hbound := hb) hB)).measurable
  have he : Measurable (filteredFieldEnergy (a := a) (b := b) (intervalZero Theta)) :=
    ((measurable_intervalZero Theta (measurable_process F hab Theta hTheta)).norm.pow_const 2).stronglyMeasurable.integral_prod_left.measurable
  exact (hi.const_mul lambda |>.sub (he.const_mul (lambda^2/2))).exp

/-- Actual finite exponentials converge in measure to the literal exponential
of the constructed integral. The only sequence premise is field convergence;
the final normalization theorem derives its actual sequence. -/
theorem tendstoInMeasure_filteredEndpointExponential (hB : IsFilteredBrownianPath hab F Q B)
    (Theta : Icc a b → Ω → EuclideanSpace ℝ ι) (hTheta : IsProgressive F Theta)
    (hK : 0 ≤ K) (hb : ∀ t omega,‖Theta t omega‖ ≤ K)
    (N : ℕ → ℕ) (times : (n : ℕ) → Fin (N n+1) → Icc a b)
    (htimes : ∀ n,Monotone (times n))
    (coeff : (n : ℕ) → Fin (N n) → Ω → EuclideanSpace ℝ ι)
    (hcoeff : ∀ n j,Measurable[F (times n j.castSucc)] (coeff n j))
    (hcb : ∀ n j omega,‖coeff n j omega‖ ≤ K)
    (hL2 : Tendsto (fun n => ∫ p : ℝ × Ω,
      ‖filteredPredictableField (times n) (coeff n) p.1 p.2-intervalZero Theta p.1 p.2‖^2
        ∂((volume.restrict (Icc a b)).prod Q)) atTop (𝓝 (0 : ℝ))) (lambda : ℝ) :
    TendstoInMeasure Q
      (fun n => filteredPredictableExponential (B := B) (times n) (coeff n) lambda (Fin.last (N n)))
      atTop (filteredEndpointExponential hB Theta hTheta hK hb lambda) := by
  let : IsProbabilityMeasure Q := hB.probability
  let D : ℕ → FilteredBrownianFiniteArray (ι := ι) F := fun n =>
    ⟨N n,times n,htimes n,coeff n,hcoeff n,K,hK,hcb n⟩
  have ht : MemLp (fun p : ℝ × Ω => intervalZero Theta p.1 p.2) 2
      ((volume.restrict (Icc a b)).prod Q) := MemLp.of_bound
    (measurable_intervalZero Theta (measurable_process F hab Theta hTheta)).aestronglyMeasurable K
    (Eventually.of_forall fun p => intervalZero_norm_le Theta hK hb p.1 p.2)
  have hfields : Tendsto (fun n => (D n).fieldLp Q) atTop
      (𝓝 (filteredProgressiveFieldLp F hab Q Theta hTheta hK hb)) :=
    brownian_tendsto_toLp_of_integral_sq _
      (fun n => hB.memLp_finiteField_two (times n) (htimes n) (coeff n) (hcoeff n) K hK (hcb n)) ht hL2
  have hsum := tendstoInMeasure_of_tendsto_Lp
    (tendsto_filteredEndpointIto_of_fields (F := F) (hab := hab) (Q := Q) (theta := Theta)
      (htheta := hTheta) (hK := hK) (hbound := hb) hB D hfields)
  have hsum' : TendstoInMeasure Q
      (fun n => filteredPredictableSum (B := B) (times n) (coeff n) (Fin.last (N n))) atTop
      (filteredEndpointIto (F := F) (hab := hab) (Q := Q) (theta := Theta)
        (htheta := hTheta) (hK := hK) (hbound := hb) hB) := by
    apply hsum.congr_left
    intro n
    exact (hB.memLp_finiteSum_two (times n) (coeff n) (hcoeff n) K hK (hcb n) (Fin.last (N n))).coeFn_toLp
  have he := tendsto_integral_abs_filteredPredictableEnergy_sub (F := F) hab Q N times htimes coeff hcoeff
    (intervalZero Theta) (measurable_intervalZero Theta (measurable_process F hab Theta hTheta)) K hK hcb
    (fun t _ omega => intervalZero_norm_le Theta hK hb t omega) hL2
  have he' := filtered_tendstoInMeasure_of_integral_abs Q _ _ he.2.1 he.1 he.2.2
  have hh := filtered_tendstoInMeasure_exp_pair Q _ _ _ _ lambda
    (fun n => (hB.memLp_finiteSum_two (times n) (coeff n) (hcoeff n) K hK (hcb n) (Fin.last (N n))).aestronglyMeasurable)
    (fun n => (he.2.1 n).aestronglyMeasurable) hsum' he'
  change TendstoInMeasure Q
    (fun n omega => Real.exp (lambda*filteredPredictableSum (B := B) (times n) (coeff n) (Fin.last (N n)) omega-
      lambda^2*filteredPredictableEnergy (times n) (coeff n) (Fin.last (N n)) omega/2)) atTop
    (fun omega => Real.exp (lambda*filteredEndpointIto (F := F) (hab := hab) (Q := Q) (theta := Theta)
      (htheta := hTheta) (hK := hK) (hbound := hb) hB omega-
      lambda^2/2*filteredFieldEnergy (a := a) (b := b) (intervalZero Theta) omega))
  simpa only [div_mul_eq_mul_div] using hh

/-- Actual bounded stochastic exponentials have mass one and preserve every
initial event of the original filtration, without any approximation premise. -/
theorem filteredEndpointExponential_normalization (hB : IsFilteredBrownianPath hab F Q B)
    (Theta : Icc a b → Ω → EuclideanSpace ℝ ι) (hTheta : IsProgressive F Theta)
    (hK : 0 ≤ K) (hb : ∀ t omega,‖Theta t omega‖ ≤ K) (lambda : ℝ) :
    Integrable (filteredEndpointExponential hB Theta hTheta hK hb lambda) Q ∧
    (∫ omega,filteredEndpointExponential hB Theta hTheta hK hb lambda omega ∂Q) = 1 ∧
    Q[filteredEndpointExponential hB Theta hTheta hK hb lambda | F ⟨a,le_rfl,hab⟩] =ᵐ[Q]
      fun _ => (1 : ℝ) := by
  let : IsProbabilityMeasure Q := hB.probability
  obtain ⟨N,times,coeff,hmono,hfirst,_hlast,hmeas,hbounds,_hint,hL2⟩ :=
    exists_filteredPredictableApproximation F hab Q Theta hTheta hK hb
  have hZ := tendstoInMeasure_filteredEndpointExponential hB Theta hTheta hK hb
    N times hmono coeff hmeas hbounds hL2 lambda
  have hm := hB.finiteExponential_limit_mass N times hmono coeff hmeas lambda K hK hbounds hfirst
    (fun n => Fin.last (N n)) _ hZ
  exact ⟨hm.1,hm.2.2,hB.condExp_finiteExponential_limit_initial N times hmono coeff hmeas
    lambda K hK hbounds hfirst (fun n => Fin.last (N n)) _ hZ⟩

/-- The actual exponential is strictly positive at every representative point. -/
theorem filteredEndpointExponential_pos (hB : IsFilteredBrownianPath hab F Q B)
    (Theta : Icc a b → Ω → EuclideanSpace ℝ ι) (hTheta : IsProgressive F Theta)
    (hK : 0 ≤ K) (hb : ∀ t omega,‖Theta t omega‖ ≤ K) (lambda : ℝ) (omega : Ω) :
    0 < filteredEndpointExponential hB Theta hTheta hK hb lambda omega := Real.exp_pos _

/-- The actual terminal exponential inherits the uniform finite-array L2
budget by lower semicontinuity in measure; no L2 convergence is assumed. -/
theorem filteredEndpointExponential_secondMoment (hB : IsFilteredBrownianPath hab F Q B)
    (Theta : Icc a b → Ω → EuclideanSpace ℝ ι) (hTheta : IsProgressive F Theta)
    (hK : 0 ≤ K) (hb : ∀ t omega,‖Theta t omega‖ ≤ K) (lambda : ℝ) :
    MemLp (filteredEndpointExponential hB Theta hTheta hK hb lambda) 2 Q ∧
    (∫ omega,(filteredEndpointExponential hB Theta hTheta hK hb lambda omega)^2 ∂Q) ≤
      Real.exp (lambda^2*K^2*(b-a)) := by
  let : IsProbabilityMeasure Q := hB.probability
  obtain ⟨N,times,coeff,hmono,hfirst,_hlast,hmeas,hbounds,_hint,hL2⟩ :=
    exists_filteredPredictableApproximation F hab Q Theta hTheta hK hb
  have hZ := tendstoInMeasure_filteredEndpointExponential hB Theta hTheta hK hb
    N times hmono coeff hmeas hbounds hL2 lambda
  have hm (n : ℕ) : AEStronglyMeasurable
      (filteredPredictableExponential (B := B) (times n) (coeff n) lambda (Fin.last (N n))) Q :=
    ((measurable_filteredPredictableExponential_at (times n) (hmono n)
    (coeff n) (hmeas n) hB lambda (Fin.last (N n))).mono (F.le _) le_rfl).aestronglyMeasurable
  have hnorm := eLpNorm_le_of_tendstoInMeasure
    (Eventually.of_forall fun n => hB.eLpNorm_finiteExponential_two_le (times n) (hmono n)
      (coeff n) (hmeas n) lambda K hK (hbounds n) (hfirst n) (Fin.last (N n))) hZ hm
  have hmem : MemLp (filteredEndpointExponential hB Theta hTheta hK hb lambda) 2 Q :=
    hnorm.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hmem,?_⟩
  rw [MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num) hmem] at hnorm
  norm_num only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs] at hnorm
  rw [← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow] at hnorm
  have hs := (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).mp hnorm
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
  rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),Real.sq_sqrt (Real.exp_nonneg _)] at hsq
  exact hsq

end SqrtDiffusion.Diffusion
