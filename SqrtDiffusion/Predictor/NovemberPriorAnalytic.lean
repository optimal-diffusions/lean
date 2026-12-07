import SqrtDiffusion.Predictor.NovemberCenteredVelocity

/-! Complex differentiation of the actual Gaussian-channel integrals under
the original finite prior. No moments of the prior are required. -/
noncomputable section
open scoped Topology
open MeasureTheory
open scoped RealInnerProductSpace
namespace SqrtDiffusion.Posterior

variable {ι : Type*} [Fintype ι]

/-- Coefficient coordinates: positive real quadratic damping and a complex linear tilt. -/
def priorGaussianForm (x : EuclideanSpace ℝ ι) : EulerTiltParameter ι →L[ℂ] ℂ :=
  (complexBilinearRealDotCLM x).comp (ContinuousLinearMap.snd ℂ ℂ (EuclideanSpace ℂ ι)) -
  (‖x‖ ^ 2 : ℝ) • ContinuousLinearMap.fst ℂ ℂ (EuclideanSpace ℂ ι)

theorem priorGaussianForm_apply (x : EuclideanSpace ℝ ι) (p : EulerTiltParameter ι) :
    priorGaussianForm x p = complexBilinearRealDot p.2 x - p.1 * (‖x‖ ^ 2 : ℝ) := by
  simp [priorGaussianForm, complexBilinearRealDotCLM, Complex.real_smul, mul_comm]

theorem continuous_priorGaussianForm :
    Continuous (priorGaussianForm : EuclideanSpace ℝ ι → EulerTiltParameter ι →L[ℂ] ℂ) := by
  unfold priorGaussianForm
  exact (continuous_complexBilinearRealDotCLM.clm_comp continuous_const).sub
    ((continuous_norm.pow 2).smul continuous_const)

theorem norm_priorGaussianForm_le (x : EuclideanSpace ℝ ι) :
    ‖priorGaussianForm x‖ ≤ 2 * (1 + ‖x‖ ^ 2) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro p
  rw [priorGaussianForm_apply]
  have h₁ : ‖p.1‖ ≤ ‖p‖ := le_max_left _ _
  have h₂ : ‖p.2‖ ≤ ‖p‖ := le_max_right _ _
  have hx : ‖x‖ ≤ 1 + ‖x‖^2 := by nlinarith [sq_nonneg (‖x‖ - 1)]
  calc
    _ ≤ ‖complexBilinearRealDot p.2 x‖ + ‖p.1 * (‖x‖ ^ 2 : ℝ)‖ := norm_sub_le _ _
    _ ≤ ‖p‖ * ‖x‖ + ‖p‖ * ‖x‖^2 := by
      rw [norm_mul, Complex.norm_real, norm_pow, norm_norm]
      exact add_le_add
        ((norm_complexBilinearRealDot_le p.2 x).trans (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)))
        (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _))
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hx (norm_nonneg p), norm_nonneg p]

/-- Explicit absorption of quadratic-growth weights and their derivatives. -/
private theorem priorGaussian_envelope {a B : ℝ} (ha : 0 < a) {t : ℝ}
    :
    Real.exp (B*t-a*t^2)*(1+t^2)^2 ≤ (1+4/a)^2*Real.exp (B^2/(2*a)) := by
  have hy : 0 ≤ a/4*t^2 := by positivity
  have hk : 0 ≤ 1+4/a := by positivity
  have hh : 1+t^2 ≤ (1+4/a)*Real.exp (a/4*t^2) := by
    calc
      _ ≤ (1+4/a)*(a/4*t^2+1) := by
        have hida : (4/a)*(a/4)=1 := by field_simp
        nlinarith [mul_nonneg (show 0 ≤ 4/a by positivity) (show 0 ≤ t^2 by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hk
  have hs := pow_le_pow_left₀ (show 0 ≤ 1+t^2 by positivity) hh 2
  calc
    _ ≤ Real.exp (B*t-a*t^2)*((1+4/a)*Real.exp (a/4*t^2))^2 :=
      mul_le_mul_of_nonneg_left hs (Real.exp_nonneg _)
    _ = (1+4/a)^2*Real.exp (B*t-a/2*t^2) := by
      rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add, mul_left_comm, ← Real.exp_add]
      congr 2
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (sq_nonneg _)
      apply (le_div_iff₀ (show 0 < 2*a by positivity)).2
      nlinarith [sq_nonneg (a*t-B)]

private theorem norm_priorGaussianWeight_le (x : EuclideanSpace ℝ ι)
    (p : EulerTiltParameter ι) {a B : ℝ} (ha : a ≤ p.1.re) (hB : ‖p.2‖ ≤ B) :
    ‖Complex.exp (priorGaussianForm x p)‖ ≤ Real.exp (B*‖x‖-a*‖x‖^2) := by
  rw [Complex.norm_exp, priorGaussianForm_apply, Complex.sub_re, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  apply Real.exp_le_exp.mpr
  have hdot := (Complex.re_le_norm (complexBilinearRealDot p.2 x)).trans
    ((norm_complexBilinearRealDot_le p.2 x).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg x)))
  exact sub_le_sub hdot (mul_le_mul_of_nonneg_right ha (sq_nonneg _))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Under any finite prior, the genuine weighted integral has a joint
complex Fréchet derivative wherever the quadratic coefficient has positive real part. -/
theorem hasFDerivAt_priorGaussianIntegral
    {X : Ω → EuclideanSpace ℝ ι} (hX : Measurable X)
    {V : Ω → E} (hV : AEStronglyMeasurable V μ)
    {C : ℝ} (hC : 0 ≤ C) (hGrowth : ∀ᵐ x ∂μ, ‖V x‖ ≤ C*(1+‖X x‖^2))
    {p : EulerTiltParameter ι} (hp : 0 < p.1.re) :
    let W := fun (q : EulerTiltParameter ι) x => Complex.exp (priorGaussianForm (X x) q)
    let F := fun q x => W q x • V x
    let D := fun q x => (W q x • priorGaussianForm (X x)).smulRight (V x)
    Integrable (F p) μ ∧ Integrable (D p) μ ∧
      HasFDerivAt (fun q => ∫ x, F q x ∂μ) (∫ x, D p x ∂μ) p := by
  let W := fun (q : EulerTiltParameter ι) (x : Ω) => Complex.exp (priorGaussianForm (X x) q)
  let F := fun q x => W q x • V x
  let D := fun q x => (W q x • priorGaussianForm (X x)).smulRight (V x)
  change Integrable (F p) μ ∧ Integrable (D p) μ ∧
    HasFDerivAt (fun q => ∫ x, F q x ∂μ) (∫ x, D p x ∂μ) p
  let a := p.1.re / 2
  let B := ‖p.2‖ + 1
  let S := {q : EulerTiltParameter ι | a < q.1.re ∧ ‖q.2‖ < B}
  let M := (1+4/a)^2 * Real.exp (B^2/(2*a))
  have ha : 0 < a := by dsimp [a]; positivity
  have hpS : p ∈ S := by
    change p.1.re/2 < p.1.re ∧ ‖p.2‖ < ‖p.2‖ + 1
    constructor <;> linarith
  have hS : IsOpen S :=
    (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)).inter
      (isOpen_lt continuous_snd.norm continuous_const)
  have hL : AEStronglyMeasurable (fun x => priorGaussianForm (X x)) μ :=
    continuous_priorGaussianForm.comp_aestronglyMeasurable hX.aestronglyMeasurable
  have hW (q : EulerTiltParameter ι) : AEStronglyMeasurable (W q) μ :=
    (Complex.continuous_exp.comp (ContinuousLinearMap.apply ℂ ℂ q).continuous).comp_aestronglyMeasurable hL
  have hF (q : EulerTiltParameter ι) : AEStronglyMeasurable (F q) μ := (hW q).smul hV
  have hD (q : EulerTiltParameter ι) : AEStronglyMeasurable (D q) μ :=
    (ContinuousLinearMap.smulRightL ℂ (EulerTiltParameter ι) E).continuous₂.comp_aestronglyMeasurable₂
      ((hW q).smul hL) hV
  have hbd (q : EulerTiltParameter ι) (hq : q ∈ S) (x : Ω) :
      ‖W q x‖*(1+‖X x‖^2)^2 ≤ M := by
    exact (mul_le_mul_of_nonneg_right (norm_priorGaussianWeight_le (X x) q hq.1.le hq.2.le)
      (sq_nonneg _)).trans (priorGaussian_envelope ha)
  have hDf (x : Ω) (hx : ‖V x‖ ≤ C*(1+‖X x‖^2)) (q : EulerTiltParameter ι) (hq : q ∈ S) :
      ‖D q x‖ ≤ 2*C*M := by
    dsimp only [D]
    rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul]
    calc
      _ ≤ (‖W q x‖ * (2*(1+‖X x‖^2)))*(C*(1+‖X x‖^2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (norm_priorGaussianForm_le _) (norm_nonneg _))
          hx (norm_nonneg _) (by positivity)
      _ = 2*C*(‖W q x‖*(1+‖X x‖^2)^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hbd q hq x) (by positivity)
  have hFi : Integrable (F p) μ := by
    apply (integrable_const (C*M)).mono' (hF p)
    filter_upwards [hGrowth] with x hx
    dsimp only [F]
    rw [norm_smul]
    have hsq : 1+‖X x‖^2 ≤ (1+‖X x‖^2)^2 := by nlinarith [sq_nonneg (‖X x‖^2)]
    calc
      _ ≤ ‖W p x‖*(C*(1+‖X x‖^2)) := mul_le_mul_of_nonneg_left hx (norm_nonneg _)
      _ = C*(‖W p x‖*(1+‖X x‖^2)) := by ring
      _ ≤ C*(‖W p x‖*(1+‖X x‖^2)^2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (norm_nonneg _)) hC
      _ ≤ _ := mul_le_mul_of_nonneg_left (hbd p hpS x) hC
  have hBound := integrable_const (μ := μ) (2*C*M)
  refine ⟨hFi, hBound.mono' (hD p) (hGrowth.mono (fun x hx => hDf x hx p hpS)), ?_⟩
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := μ) (𝕜 := ℂ) (x₀ := p) (F := F) (F' := D)
    (s := S) (bound := fun _ => 2*C*M)
    (hS.mem_nhds hpS) (Filter.Eventually.of_forall hF) hFi (hD p)
    (hGrowth.mono hDf) hBound
  exact Filter.Eventually.of_forall fun x q _ =>
    ((priorGaussianForm (X x)).hasFDerivAt.cexp).smul_const (V x)


/-- Differentiation under the original prior yields a jointly continuous
real derivative in the full coefficient space, not just linewise complex
differentiability. -/
theorem contDiffAt_priorGaussianIntegral_real
    {X : Ω → EuclideanSpace ℝ ι} (hX : Measurable X)
    {V : Ω → E} (hV : AEStronglyMeasurable V μ)
    {C : ℝ} (hC : 0 ≤ C) (hGrowth : ∀ᵐ x ∂μ, ‖V x‖ ≤ C*(1+‖X x‖^2))
    {p : EulerTiltParameter ι} (hp : 0 < p.1.re) :
    ContDiffAt ℝ 1 (fun q : EulerTiltParameter ι =>
      ∫ x, Complex.exp (priorGaussianForm (X x) q) • V x ∂μ) p := by
  let P := EulerTiltParameter ι
  let W (q : P) (x : Ω) := Complex.exp (priorGaussianForm (X x) q)
  let J (q : P) (x : Ω) := (W q x • priorGaussianForm (X x)).smulRight (V x)
  have hcont (p₀ : P) (hp₀ : 0 < p₀.1.re) :
      ContinuousAt (fun q => ∫ x, J q x ∂μ) p₀ := by
    let a := p₀.1.re/2
    let B := ‖p₀.2‖+1
    let M := (1+4/a)^2*Real.exp (B^2/(2*a))
    let U : Set P := {q | a < q.1.re ∧ ‖q.2‖ < B}
    have ha : 0 < a := by dsimp [a]; positivity
    have hU : U ∈ 𝓝 p₀ := by
      apply ((isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)).inter
        (isOpen_lt continuous_snd.norm continuous_const)).mem_nhds
      change p₀.1.re/2 < p₀.1.re ∧ ‖p₀.2‖ < ‖p₀.2‖+1
      constructor <;> linarith
    have hL : AEStronglyMeasurable (fun x => priorGaussianForm (X x)) μ :=
      continuous_priorGaussianForm.comp_aestronglyMeasurable hX.aestronglyMeasurable
    have hJ (q : P) : AEStronglyMeasurable (J q) μ := by
      have hW : AEStronglyMeasurable (W q) μ :=
        (Complex.continuous_exp.comp (ContinuousLinearMap.apply ℂ ℂ q).continuous).comp_aestronglyMeasurable hL
      exact (ContinuousLinearMap.smulRightL ℂ P E).continuous₂.comp_aestronglyMeasurable₂
        (hW.smul hL) hV
    have hDom : ∀ᶠ q in 𝓝 p₀, ∀ᵐ x ∂μ, ‖J q x‖ ≤ 2*C*M := by
      filter_upwards [hU] with q hq
      filter_upwards [hGrowth] with x hx
      have hbd : ‖W q x‖*(1+‖X x‖^2)^2 ≤ M :=
        (mul_le_mul_of_nonneg_right (norm_priorGaussianWeight_le (X x) q hq.1.le hq.2.le)
          (sq_nonneg _)).trans (priorGaussian_envelope ha)
      dsimp only [J]
      rw [ContinuousLinearMap.norm_smulRight_apply,norm_smul]
      calc
        _ ≤ (‖W q x‖*(2*(1+‖X x‖^2)))*(C*(1+‖X x‖^2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (norm_priorGaussianForm_le _) (norm_nonneg _))
            hx (norm_nonneg _) (by positivity)
        _ = 2*C*(‖W q x‖*(1+‖X x‖^2)^2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hbd (by positivity)
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => 2*C*M)
      (Filter.Eventually.of_forall hJ) hDom (integrable_const _)
    apply ae_of_all
    intro x
    change ContinuousAt (fun q => J q x) p₀
    let l := priorGaussianForm (X x)
    have hh : Continuous (fun q : P => Complex.exp (l q) • l) :=
      (Complex.continuous_exp.comp l.continuous).smul continuous_const
    exact ((ContinuousLinearMap.smulRightL ℂ P E).continuous₂.comp
      (hh.prodMk continuous_const)).continuousAt
  let R := ContinuousLinearMap.restrictScalarsIsometry ℂ P E ℝ ℝ
  let Jreal (q : P) : P →L[ℝ] E := R (∫ x, J q x ∂μ)
  let S : Set P := {q | 0 < q.1.re}
  have hS : IsOpen S := isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)
  have hSn : S ∈ 𝓝 p := hS.mem_nhds hp
  have hJC : ContDiffAt ℝ 0 Jreal p := by
    refine contDiffAt_zero.mpr ⟨S,hSn,?_⟩
    intro q hq
    exact (R.continuous.continuousAt.comp (hcont q hq)).continuousWithinAt
  apply contDiffAt_succ_iff_hasFDerivAt (n := 0) |>.2
  refine ⟨Jreal,⟨S,hSn,?_⟩,hJC⟩
  intro q hq
  exact (hasFDerivAt_priorGaussianIntegral hX hV hC hGrowth hq).2.2.restrictScalars ℝ

/-- The physical Euler parameters in the prior's Gaussian coefficient coordinates. -/
def channelPriorCoefficients (r : EuclideanSpace ℝ ι) (p : EulerTiltParameter ι) :
    EulerTiltParameter ι :=
  ((Complex.exp p.1)^2/2, Complex.exp p.1 • (realEuclideanComplexification r + p.2))

theorem differentiable_channelPriorCoefficients (r : EuclideanSpace ℝ ι) :
    Differentiable ℂ (channelPriorCoefficients r) := by
  unfold channelPriorCoefficients
  fun_prop

theorem priorGaussianForm_channelPriorCoefficients (p : EulerTiltParameter ι)
    (r U : EuclideanSpace ℝ ι) :
    Complex.ofReal (-‖r-U‖^2/2) + eulerTiltExponent p.1 p.2 r U =
      Complex.ofReal (-‖r‖^2/2) + priorGaussianForm U (channelPriorCoefficients r p) := by
  rw [norm_sub_sq_real, priorGaussianForm_apply]
  simp only [channelPriorCoefficients, complexBilinearRealDot_smul, complexBilinearRealDot_add,
    complexBilinearRealDot_complexification, eulerTiltExponent, Complex.ofReal_div,
    Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  ring

variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The actual tilted, weighted moment uses exactly the original-prior
integral up to a constant independent of both complex parameters. -/
theorem channelComplexMoment_eq_prior (s : ℝ) (z : EuclideanSpace ℝ ι)
    (V : EuclideanSpace ℝ ι → ℂ) (p : EulerTiltParameter ι) :
    let U := Channel.posteriorFluctuation prior s z
    let r := z - Channel.posteriorMean prior s z
    (∫ x, Complex.exp (channelComplexTiltExponent prior s z p x) * V x
        ∂Channel.posterior prior s z) =
      ((Real.exp (-‖r‖^2/2) / Channel.normalizer prior s z : ℝ) : ℂ) *
        ∫ x, Complex.exp (priorGaussianForm (U x) (channelPriorCoefficients r p)) * V x ∂prior := by
  dsimp only
  change (∫ x, _ ∂prior.tilted (fun x => -‖z - Real.exp s • x‖^2/2)) = _
  rw [integral_tilted]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have heq : z - Real.exp s • x =
      (z - Channel.posteriorMean prior s z) - Channel.posteriorFluctuation prior s z x := by
    unfold Channel.posteriorFluctuation
    abel
  let r := z - Channel.posteriorMean prior s z
  let U := Channel.posteriorFluctuation prior s z x
  let Z := Channel.normalizer prior s z
  change (Real.exp (-‖z - Real.exp s • x‖^2/2) / Z) •
      (Complex.exp (eulerTiltExponent p.1 p.2 r U)*V x) =
    ((Real.exp (-‖r‖^2/2)/Z : ℝ):ℂ) *
      (Complex.exp (priorGaussianForm U (channelPriorCoefficients r p))*V x)
  rw [heq]
  have h := congrArg Complex.exp (priorGaussianForm_channelPriorCoefficients p r U)
  simp only [Complex.exp_add] at h
  rw [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_exp, Complex.ofReal_exp]
  calc
    _ = (↑Z : ℂ)⁻¹ * (Complex.exp (Complex.ofReal (-‖r-U‖^2/2)) *
      Complex.exp (eulerTiltExponent p.1 p.2 r U)) * V x := by ring
    _ = _ := by rw [h]; ring

/-- The actual posterior numerator is complex differentiable on the full
Gaussian damping domain, even if the prior does not have a first moment. -/
theorem differentiableAt_channelComplexMoment (s : ℝ) (z : EuclideanSpace ℝ ι)
    {V : EuclideanSpace ℝ ι → ℂ} (hV : AEStronglyMeasurable V prior)
    {C : ℝ} (hC : 0 ≤ C)
    (hGrowth : ∀ᵐ x ∂prior, ‖V x‖ ≤ C*(1+‖Channel.posteriorFluctuation prior s z x‖^2))
    {p : EulerTiltParameter ι} (hp : 0 < ((Complex.exp p.1)^2).re) :
    DifferentiableAt ℂ (fun q => ∫ x, Complex.exp (channelComplexTiltExponent prior s z q x) *
      V x ∂Channel.posterior prior s z) p := by
  let r := z - Channel.posteriorMean prior s z
  have hp' : 0 < (channelPriorCoefficients r p).1.re := by
    change 0 < (((Complex.exp p.1)^2)/2).re
    rw [show (2:ℂ) = (↑(2:ℝ) : ℂ) by norm_num, Complex.div_ofReal_re]
    positivity
  have h := hasFDerivAt_priorGaussianIntegral
    (measurable_channelComplexTilt_signal prior s z) hV hC hGrowth hp'
  have hh := h.2.2.differentiableAt.comp p (differentiable_channelPriorCoefficients r p)
  have hEq : (fun q => ∫ x, Complex.exp (channelComplexTiltExponent prior s z q x) * V x
      ∂Channel.posterior prior s z) =
      fun q => ((Real.exp (-‖r‖^2/2) / Channel.normalizer prior s z : ℝ) : ℂ) *
        ∫ x, Complex.exp (priorGaussianForm (Channel.posteriorFluctuation prior s z x)
          (channelPriorCoefficients r q)) • V x ∂prior := by
    funext q
    simpa only [smul_eq_mul] using channelComplexMoment_eq_prior prior s z V q
  rw [hEq]
  exact hh.const_mul _

/-- Genuine complex differentiability of the original channel's partition. -/
theorem differentiableAt_channelComplexTiltPartition (s : ℝ) (z : EuclideanSpace ℝ ι)
    {p : EulerTiltParameter ι} (hp : 0 < ((Complex.exp p.1)^2).re) :
    DifferentiableAt ℂ (channelComplexTiltPartition prior s z) p := by
  change DifferentiableAt ℂ (fun q => ∫ x, Complex.exp
    (channelComplexTiltExponent prior s z q x) ∂Channel.posterior prior s z) p
  simpa only [mul_one] using
    differentiableAt_channelComplexMoment prior s z (V := fun _ => (1:ℂ))
      aestronglyMeasurable_const (C := 1) (by norm_num)
      (Filter.Eventually.of_forall fun x => by simp) hp


/-- A normalized moment is differentiable wherever the genuine partition is
nonzero and the original Gaussian quadratic has positive real part. -/
theorem differentiableAt_channelComplexNormalizedMoment (s : ℝ) (z : EuclideanSpace ℝ ι)
    {V : EuclideanSpace ℝ ι → ℂ} (hV : AEStronglyMeasurable V prior)
    {C : ℝ} (hC : 0 ≤ C)
    (hGrowth : ∀ᵐ x ∂prior, ‖V x‖ ≤ C*(1+‖Channel.posteriorFluctuation prior s z x‖^2))
    {p : EulerTiltParameter ι} (hp : 0 < ((Complex.exp p.1)^2).re)
    (hZ : channelComplexTiltPartition prior s z p ≠ 0) :
    DifferentiableAt ℂ (fun q => ∫ x, channelComplexTiltDensity prior s z q x *
      V x ∂Channel.posterior prior s z) p := by
  have hEq : (fun q => ∫ x, channelComplexTiltDensity prior s z q x *
      V x ∂Channel.posterior prior s z) =
      fun q => (channelComplexTiltPartition prior s z q)⁻¹ *
        ∫ x, Complex.exp (channelComplexTiltExponent prior s z q x) *
          V x ∂Channel.posterior prior s z := by
    funext q
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    unfold channelComplexTiltDensity normalizedDensity partition channelComplexTiltPartition
    ring
  rw [hEq]
  exact ((differentiableAt_channelComplexTiltPartition prior s z hp).inv hZ).mul
    (differentiableAt_channelComplexMoment prior s z hV hC hGrowth hp)

theorem differentiableAt_channelComplexWeightedMean (s : ℝ) (z : EuclideanSpace ℝ ι)
    {p : EulerTiltParameter ι} (hp : 0 < ((Complex.exp p.1)^2).re)
    (hZ : channelComplexTiltPartition prior s z p ≠ 0) :
    DifferentiableAt ℂ (fun q => WithLp.toLp 2
      (complexWeightedMean (Channel.posterior prior s z) (channelComplexTiltDensity prior s z q)
        (Channel.posteriorFluctuation prior s z)) : EulerTiltParameter ι → EuclideanSpace ℂ ι) p := by
  rw [differentiableAt_piLp]
  intro i
  let U := Channel.posteriorFluctuation prior s z
  have hU : Measurable U := measurable_channelComplexTilt_signal prior s z
  have hV : Measurable (fun x => (U x i : ℂ)) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable).comp hU).complex_ofReal
  change DifferentiableAt ℂ (fun q => ∫ x, channelComplexTiltDensity prior s z q x *
    (U x i : ℂ) ∂Channel.posterior prior s z) p
  apply differentiableAt_channelComplexNormalizedMoment prior s z hV.aestronglyMeasurable
    (C := 1) (by norm_num) _ hp hZ
  filter_upwards with x
  rw [Complex.norm_real, one_mul]
  exact (PiLp.norm_apply_le (U x) i).trans (by nlinarith [sq_nonneg (‖U x‖-1)])

end SqrtDiffusion.Posterior

namespace SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Posterior
variable {ι : Type} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- Joint holomorphy of the actual centered physical velocity at every
point in the prior-damped domain with nonzero tilted partition. -/
theorem differentiableAt_centeredVelocity (s : ℝ) (z : EuclideanSpace ℝ ι)
    {p : EulerTiltParameter ι} (hp : 0 < ((Complex.exp p.1)^2).re)
    (hZ : channelComplexTiltPartition prior s z p ≠ 0) :
    DifferentiableAt ℂ (centeredVelocity prior s z) p := by
  unfold centeredVelocity
  exact (Complex.differentiable_exp.differentiableAt.comp p differentiableAt_fst).smul
    (differentiableAt_channelComplexWeightedMean prior s z hp hZ)

end SqrtDiffusion.Predictor.NovemberCausal
