import SqrtDiffusion.CurrentUpper.PosteriorShift
import Mathlib.MeasureTheory.Measure.Tilted

/-! The third source posterior-shift estimate concerns the genuine centered
covariance of the normalized tilted probability law, not its raw numerator. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory SqrtDiffusion.Posterior
open scoped ENNReal RealInnerProductSpace
variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]

def anchoredPosteriorExponent (t : ℝ) (β g : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (ω : Ω) :=
  t*⟪U ω,g⟫-t^2*‖U ω‖^2/2+t^2*⟪β,U ω⟫

def anchoredPosteriorLaw (μ : Measure Ω) (t : ℝ) (β : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (g : EuclideanSpace ℝ ι) :=
  μ.tilted (anchoredPosteriorExponent t β g U)

def anchoredPosteriorCovariance (μ : Measure Ω) (t : ℝ) (β : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (g : EuclideanSpace ℝ ι) :=
  realCenteredSecondMoment (anchoredPosteriorLaw μ t β U g) U

omit [MeasurableSpace Ω] in
theorem anchoredPosteriorExponent_exp (t : ℝ) (β g : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (ω : Ω) :
    Real.exp (anchoredPosteriorExponent t β g U ω) = anchoredCovarianceWeight t β g (U ω) := by
  rw [anchoredCovarianceWeight_exp]
  rfl

/-- Square completion proves true posterior moments at every Gaussian point. -/
theorem anchoredPosterior_moments (t : ℝ) (β : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (hi2 : Integrable (fun ω => ‖U ω‖^2) μ) (g : EuclideanSpace ℝ ι) :
    IsProbabilityMeasure (anchoredPosteriorLaw μ t β U g) ∧
    MemLp U 2 (anchoredPosteriorLaw μ t β U g) := by
  let w := fun ω => anchoredCovarianceWeight t β g (U ω)
  have hw : Measurable w := by unfold w anchoredCovarianceWeight gaussianExponential; fun_prop
  have hb : ∀ ω, ‖w ω‖ ≤ Real.exp (‖t • β+g‖^2/2) :=
    fun ω => norm_gaussianExponential_le_exp_norm_sq t (t • β+g) (U ω)
  have hiw : Integrable w μ := (integrable_const _).mono' hw.aestronglyMeasurable (.of_forall hb)
  have hiw2 : Integrable (fun ω => w ω*‖U ω‖^2) μ := by
    apply (hi2.const_mul (Real.exp (‖t • β+g‖^2/2))).mono' (hw.mul (hU.norm.pow_const 2)).aestronglyMeasurable
    exact .of_forall (fun ω => by
      dsimp only [Pi.mul_apply]
      rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_right (hb ω) (sq_nonneg _))
  have hie : Integrable (fun ω => Real.exp (anchoredPosteriorExponent t β g U ω)) μ := by
    simpa only [anchoredPosteriorExponent_exp] using hiw
  have hprob : IsProbabilityMeasure (anchoredPosteriorLaw μ t β U g) := isProbabilityMeasure_tilted hie
  refine ⟨hprob,?_⟩
  apply (memLp_two_iff_integrable_sq_norm hU.aestronglyMeasurable).2
  apply (integrable_tilted_iff hie (fun ω => ‖U ω‖^2)).2
  simpa only [anchoredPosteriorExponent_exp,smul_eq_mul] using hiw2

omit [IsProbabilityMeasure μ] in
/-- The raw numerator and actual normalized tilted second moment agree
with exactly the actual partition denominator. -/
theorem anchoredPosterior_secondMoment (t : ℝ) (β : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (g : EuclideanSpace ℝ ι) :
    secondMomentMatrix (μ:=anchoredPosteriorLaw μ t β U g) U = fun i j =>
      (anchoredCovariancePartition μ t β U g)⁻¹*anchoredCovarianceRaw μ t β U g i j := by
  funext i j
  unfold secondMomentMatrix anchoredPosteriorLaw
  rw [integral_tilted]
  simp_rw [anchoredPosteriorExponent_exp,smul_eq_mul]
  unfold anchoredCovariancePartition anchoredCovarianceRaw realWeightedSecondMoment
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact .of_forall (fun ω => by ring)

/-- Centering decreases the actual covariance's Frobenius square, and the
partition lower bound loses at most a factor two after normalization. -/
theorem anchoredPosterior_covariance_le_raw (t : ℝ) (β : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (hi2 : Integrable (fun ω => ‖U ω‖^2) μ) (hcenter : (∫ ω,U ω ∂μ)=0)
    (hsmall : t^2*(∫ ω,‖U ω‖^2 ∂μ) ≤ 1) (g : EuclideanSpace ℝ ι) :
    Real.sqrt (frobeniusSq (anchoredPosteriorCovariance μ t β U g)) ≤
      2*Real.sqrt (frobeniusSq (anchoredCovarianceRaw μ t β U g)) := by
  obtain ⟨hprob,hmem⟩ := anchoredPosterior_moments t β U hU hi2 g
  let := hprob
  have hc := frobeniusSq_realCenteredSecondMoment_le (anchoredPosteriorLaw μ t β U g) U hmem
  have hpart := anchoredCovariancePartition_half μ t β U hU hi2 hcenter hsmall g
  have hinv : |(anchoredCovariancePartition μ t β U g)⁻¹| ≤ 2 := by
    rw [abs_of_pos (inv_pos.2 (by linarith only [hpart]))]
    exact (inv_le_iff_one_le_mul₀ (by linarith only [hpart])).2 (by linarith only [hpart])
  have hsq : frobeniusSq (secondMomentMatrix (μ:=anchoredPosteriorLaw μ t β U g) U) =
      ((anchoredCovariancePartition μ t β U g)⁻¹)^2*
        frobeniusSq (anchoredCovarianceRaw μ t β U g) := by
    rw [anchoredPosterior_secondMoment]
    unfold frobeniusSq
    simp only [mul_pow,Finset.mul_sum]
  have hs := Real.sqrt_le_sqrt hc
  rw [hsq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right hinv (Real.sqrt_nonneg _))

/-- A finite scalar moment bound gives membership and the exact Lp norm
bound. The function's measurability is included, not inferred from a
potentially totalized integral. -/
theorem real_memLp_of_lintegral_power {X : Type*} [MeasurableSpace X] (ν : Measure X)
    (f : X → ℝ) (hf : Measurable f) {p B : ℝ} (hp : 0 < p)
    (hbound : (∫⁻ x, ‖f x‖ₑ^p ∂ν) ≤ (ENNReal.ofReal B)^p) :
    MemLp f (ENNReal.ofReal p) ν ∧ eLpNorm f (ENNReal.ofReal p) ν ≤ ENNReal.ofReal B := by
  have hn : eLpNorm f (ENNReal.ofReal p) ν ≤ ENNReal.ofReal B := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp.le]
    have hh := ENNReal.rpow_le_rpow hbound (by positivity : (0:ℝ)≤1/p)
    rwa [← ENNReal.rpow_mul,mul_one_div_cancel hp.ne',ENNReal.rpow_one] at hh
  exact ⟨hn.trans_lt ENNReal.ofReal_lt_top,hn⟩

/-- The true normalized covariance is measurable in the Gaussian observation. -/
theorem measurable_anchoredPosterior_covariance (t : ℝ) (β : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (hi2 : Integrable (fun ω => ‖U ω‖^2) μ) :
    Measurable (fun g => Real.sqrt (frobeniusSq (anchoredPosteriorCovariance μ t β U g))) := by
  have hweighted (f : Ω → ℝ) (hf : Measurable f) :
      Measurable (fun g : EuclideanSpace ℝ ι => ∫ ω, anchoredCovarianceWeight t β g (U ω)*f ω ∂μ) := by
    have hm : StronglyMeasurable (fun p : EuclideanSpace ℝ ι × Ω =>
        anchoredCovarianceWeight t β p.1 (U p.2)*f p.2) := by
      unfold anchoredCovarianceWeight gaussianExponential
      fun_prop
    exact hm.integral_prod_right'.measurable
  have hZ : Measurable (anchoredCovariancePartition μ t β U) := by
    unfold anchoredCovariancePartition
    simpa only [mul_one] using hweighted (fun _ => 1) measurable_const
  have hmean (i : ι) : Measurable (fun g => realCoordinateMean (anchoredPosteriorLaw μ t β U g) U i) := by
    have heq : (fun g => realCoordinateMean (anchoredPosteriorLaw μ t β U g) U i) =
        fun g => (anchoredCovariancePartition μ t β U g)⁻¹*
          ∫ ω,anchoredCovarianceWeight t β g (U ω)*U ω i ∂μ := by
      funext g
      change (∫ ω,U ω i ∂μ.tilted (anchoredPosteriorExponent t β g U)) = _
      rw [integral_tilted]
      simp_rw [anchoredPosteriorExponent_exp,smul_eq_mul]
      unfold anchoredCovariancePartition
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact .of_forall fun ω => by ring
    rw [heq]
    exact hZ.inv.mul (hweighted _ (by fun_prop))
  have hentry (i j : ι) : Measurable (fun g => anchoredPosteriorCovariance μ t β U g i j) := by
    have heq : (fun g => anchoredPosteriorCovariance μ t β U g i j) = fun g =>
        (anchoredCovariancePartition μ t β U g)⁻¹*anchoredCovarianceRaw μ t β U g i j-
          realCoordinateMean (anchoredPosteriorLaw μ t β U g) U i*
            realCoordinateMean (anchoredPosteriorLaw μ t β U g) U j := by
      funext g
      obtain ⟨hprob,hmem⟩ := anchoredPosterior_moments t β U hU hi2 g
      let := hprob
      have hcoord (i : ι) := hmem.const_inner (𝕜:=ℝ) (EuclideanSpace.basisFun ι ℝ i)
      have hc (i : ι) : Integrable (fun ω => U ω i) (anchoredPosteriorLaw μ t β U g) := by
        simpa only [EuclideanSpace.basisFun_inner] using (hcoord i).integrable (by norm_num)
      have hp (i j : ι) : Integrable (fun ω => U ω i*U ω j) (anchoredPosteriorLaw μ t β U g) := by
        exact ((hcoord i).integrable_mul (hcoord j)).congr (.of_forall fun ω => by
          simp only [Pi.mul_apply,EuclideanSpace.basisFun_inner])
      rw [anchoredPosteriorCovariance,realCenteredSecondMoment_eq_sub_rank_one U hc hp,
        anchoredPosterior_secondMoment]
    rw [heq]
    exact (hZ.inv.mul (hweighted _ (by fun_prop))).sub ((hmean i).mul (hmean j))
  apply Real.continuous_sqrt.measurable.comp
  unfold frobeniusSq
  exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => (hentry i j).pow_const 2

/-- The replica is used at q=p>1, hence it controls the 2p-th moment and
covers p=2 without invoking an unavailable q=1 endpoint. -/
theorem posterior_shift_raw_covariance (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    {c C D a p : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hD : 1 ≤ D) (ha : 0 ≤ a) (hp : 2 ≤ p)
    (hexp : Integrable (fun ω => Real.exp (c*‖U ω‖^2)) μ)
    (hbudget : (∫ ω,Real.exp (c*‖U ω‖^2) ∂μ) ≤ Real.exp (C*D))
    (hsmall : a ≤ posteriorShiftPrecisionConstant c C/(p*D))
    (β : EuclideanSpace ℝ ι) (hβ : ‖β‖ ≤ C*Real.sqrt D) :
    let L := max 1 (Real.sqrt (frobeniusSq (secondMomentMatrix (μ:=μ) U)))
    let f := fun g => Real.sqrt (frobeniusSq (anchoredCovarianceRaw μ (Real.sqrt a) β U g))
    MemLp f (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
      eLpNorm f (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤
        ENNReal.ofReal (Real.exp (1/2:ℝ)*(2+4/c)*L) := by
  let M := max 1 C
  let K := M*D
  let L := max 1 (Real.sqrt (frobeniusSq (secondMomentMatrix (μ:=μ) U)))
  let R := Real.sqrt (posteriorShiftRadiusCoefficient c C*D)
  let f := fun g => Real.sqrt (frobeniusSq (anchoredCovarianceRaw μ (Real.sqrt a) β U g))
  let B := Real.exp (1/2:ℝ)*(2+4/c)*L
  obtain ⟨hK,hL,_,hR,_,hcut,hap,hβR,_,hcoef⟩ :=
    posterior_shift_radius_margins U hU hc hC hD ha hp hexp hbudget hsmall β hβ
  have hp0 : 0 < p := by linarith
  have hR0 : 0 ≤ R := by linarith
  have hbudget' : (∫ ω,Real.exp (c*‖U ω‖^2) ∂μ) ≤ Real.exp K :=
    hbudget.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_right 1 C) (by linarith : (0:ℝ)≤D)))
  have hraw := lintegral_anchoredCovarianceRaw_frobeniusSq_rpow_le μ (Real.sqrt a) p c K R
    (by linarith) hc hR0 (by simpa only [Real.sq_sqrt ha] using hcoef)
    (by rw [Real.sq_sqrt ha]; nlinarith only [hap]) hcut β U hU hexp hbudget'
  have hf : Measurable f := by
    apply Real.continuous_sqrt.measurable.comp
    have he (i j : ι) : Measurable (fun g => anchoredCovarianceRaw μ (Real.sqrt a) β U g i j) := by
      have hm : StronglyMeasurable (fun q : EuclideanSpace ℝ ι × Ω =>
          anchoredCovarianceWeight (Real.sqrt a) β q.1 (U q.2)*(U q.2 i*U q.2 j)) := by
        unfold anchoredCovarianceWeight gaussianExponential
        fun_prop
      exact hm.integral_prod_right'.measurable
    unfold frobeniusSq
    exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => (he i j).pow_const 2
  have hβsmall : a*‖β‖^2 ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hβR 2) ha
    have hh' : a*R^2 ≤ a*p*R^2 := by
      have h := mul_le_mul_of_nonneg_right (by linarith : (1:ℝ)≤p) (mul_nonneg ha (sq_nonneg R))
      nlinarith only [h]
    nlinarith only [hh,hh',hap]
  have hbracket : 2*Real.sqrt (frobeniusSq (secondMomentMatrix (μ:=μ) U))+
      (4/c)*Real.exp (-c*R^2/8) ≤ (2+4/c)*L := by
    have hex : Real.exp (-c*R^2/8) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith only [mul_nonneg hc.le (sq_nonneg R)])
    have hh := mul_le_mul_of_nonneg_left hex (by positivity : (0:ℝ)≤4/c)
    have hL₁ := mul_le_mul_of_nonneg_left hL (by positivity : (0:ℝ)≤4/c)
    have hLF := le_max_right (1:ℝ) (Real.sqrt (frobeniusSq (secondMomentMatrix (μ:=μ) U)))
    nlinarith only [hh,hL₁,hLF]
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hcoeff : Real.exp ((Real.sqrt a)^2*‖β‖^2)*
      (2*Real.sqrt (frobeniusSq (secondMomentMatrix (μ:=μ) U))+(4/c)*Real.exp (-c*R^2/8))^2 ≤ B^2 := by
    rw [Real.sq_sqrt ha]
    have h₁ := Real.exp_le_exp.2 hβsmall
    have h₂ := pow_le_pow_left₀ (by positivity) hbracket 2
    have hh := mul_le_mul h₁ h₂ (by positivity) (Real.exp_nonneg 1)
    convert hh using 1
    dsimp [B]
    rw [mul_pow,mul_pow,← Real.exp_nat_mul]
    norm_num
    ring
  have hpower : (∫⁻ g,‖f g‖ₑ^(2*p) ∂stdGaussian (EuclideanSpace ℝ ι)) ≤ (ENNReal.ofReal B)^(2*p) := by
    have heq (g : EuclideanSpace ℝ ι) :
        ‖f g‖ₑ^(2*p) = ENNReal.ofReal (frobeniusSq (anchoredCovarianceRaw μ (Real.sqrt a) β U g))^p := by
      rw [Real.enorm_eq_ofReal_abs,abs_of_nonneg (Real.sqrt_nonneg _),ENNReal.rpow_mul,
        ENNReal.rpow_two,← ENNReal.ofReal_pow (Real.sqrt_nonneg _),Real.sq_sqrt (by unfold frobeniusSq; positivity)]
    simp_rw [heq]
    refine hraw.trans ?_
    have hh := ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hcoeff) hp0.le
    simpa only [ENNReal.rpow_mul,ENNReal.rpow_two,ENNReal.ofReal_pow hB0] using hh
  have hnorm := real_memLp_of_lintegral_power (stdGaussian (EuclideanSpace ℝ ι)) f hf
    (by positivity : (0:ℝ)<2*p) hpower
  have hexp : ENNReal.ofReal p ≤ ENNReal.ofReal (2*p) := ENNReal.ofReal_le_ofReal (by linarith)
  exact ⟨hnorm.1.mono_exponent hexp,(eLpNorm_le_eLpNorm_of_exponent_le hexp).trans hnorm.2⟩

def posteriorShiftCovarianceConstant (c : ℝ) := 2*Real.exp (1/2:ℝ)*(2+4/c)

theorem posteriorShiftCovarianceConstant_pos {c : ℝ} (hc : 0 < c) :
    0 < posteriorShiftCovarianceConstant c := by unfold posteriorShiftCovarianceConstant; positivity

/-- The third bound of `lem:posteriorshift`, for the genuine centered
covariance under the actual normalized tilted probability law. -/
theorem posterior_shift_covariance (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    {c C D a p : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hD : 1 ≤ D) (ha : 0 ≤ a) (hp : 2 ≤ p)
    (hexp : Integrable (fun ω => Real.exp (c*‖U ω‖^2)) μ)
    (hbudget : (∫ ω,Real.exp (c*‖U ω‖^2) ∂μ) ≤ Real.exp (C*D))
    (hcenter : ∫ ω,U ω ∂μ = 0)
    (hsmall : a ≤ posteriorShiftPrecisionConstant c C/(p*D))
    (β : EuclideanSpace ℝ ι) (hβ : ‖β‖ ≤ C*Real.sqrt D) :
    let L := max 1 (Real.sqrt (frobeniusSq (secondMomentMatrix (μ:=μ) U)))
    let f := fun g => Real.sqrt (frobeniusSq (anchoredPosteriorCovariance μ (Real.sqrt a) β U g))
    MemLp f (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
      eLpNorm f (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤
        ENNReal.ofReal (posteriorShiftCovarianceConstant c*L) := by
  let L := max 1 (Real.sqrt (frobeniusSq (secondMomentMatrix (μ:=μ) U)))
  let raw := fun g => Real.sqrt (frobeniusSq (anchoredCovarianceRaw μ (Real.sqrt a) β U g))
  let f := fun g => Real.sqrt (frobeniusSq (anchoredPosteriorCovariance μ (Real.sqrt a) β U g))
  let R := Real.sqrt (posteriorShiftRadiusCoefficient c C*D)
  have hi2 : Integrable (fun ω => ‖U ω‖^2) μ := by
    simpa only [Real.rpow_two,zero_mul,Real.exp_zero,mul_one] using
      integrable_norm_rpow_mul_exp_norm_sq U hU (p:=2) (a:=0) (by norm_num) hc hexp
  have hm := measurable_anchoredPosterior_covariance (Real.sqrt a) β U hU hi2
  obtain ⟨hK,hL,_,hR,_,hcut,hap,_,_,_⟩ :=
    posterior_shift_radius_margins U hU hc hC hD ha hp hexp hbudget hsmall β hβ
  have hbudget' := hbudget.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
    (le_max_right 1 C) (by linarith : (0:ℝ)≤D)))
  have hmoment := (frobenius_secondMoment_unbounded_le_exponential_budget U hU hc hexp hbudget').2
  have haR : a*R^2 ≤ 1 := by
    have hh : a*R^2 ≤ a*p*R^2 := by
      have h := mul_le_mul_of_nonneg_right (by linarith : (1:ℝ)≤p) (mul_nonneg ha (sq_nonneg R))
      nlinarith only [h]
    linarith only [hh,hap]
  have hmomentR : (∫ ω,‖U ω‖^2 ∂μ) ≤ R^2 := by
    have hK0 : 0 ≤ max 1 C*D/c := by positivity
    have heq : 8*(max 1 C*D)/c = 8*(max 1 C*D/c) := by ring
    rw [heq] at hcut
    linarith only [hmoment,hcut,hK0]
  have hmomentSmall : (Real.sqrt a)^2*(∫ ω,‖U ω‖^2 ∂μ) ≤ 1 := by
    rw [Real.sq_sqrt ha]
    exact (mul_le_mul_of_nonneg_left hmomentR ha).trans haR
  have hpoint : ∀ᵐ g ∂stdGaussian (EuclideanSpace ℝ ι), ‖f g‖ ≤ ‖2*raw g‖ := by
    exact .of_forall fun g => by
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.norm_of_nonneg (by dsimp [raw]; positivity)]
      exact anchoredPosterior_covariance_le_raw (Real.sqrt a) β U hU hi2 hcenter hmomentSmall g
  have hraw := posterior_shift_raw_covariance U hU hc hC hD ha hp hexp hbudget hsmall β hβ
  have hmem : MemLp (fun g => 2*raw g) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) :=
    hraw.1.const_mul 2
  refine ⟨hmem.mono hm.aestronglyMeasurable hpoint,?_⟩
  calc
    _ ≤ eLpNorm (fun g => 2*raw g) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) :=
      eLpNorm_mono_ae hm.aestronglyMeasurable hpoint
    _ = ENNReal.ofReal 2*eLpNorm raw (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) := by
      change eLpNorm ((2:ℝ) • raw) _ _ = _
      rw [eLpNorm_const_smul,Real.enorm_eq_ofReal_abs]
      norm_num
    _ ≤ ENNReal.ofReal 2*ENNReal.ofReal (Real.exp (1/2:ℝ)*(2+4/c)*L) :=
      mul_le_mul' le_rfl hraw.2
    _ = _ := by rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]; congr 1; unfold posteriorShiftCovarianceConstant; ring

omit [IsProbabilityMeasure μ] in
/-- The covariance above and the mean estimates use exactly the same
normalized posterior, with anchor precision t². -/
theorem anchoredPosterior_mean (t : ℝ) (β : EuclideanSpace ℝ ι)
    (U : Ω → EuclideanSpace ℝ ι) (g : EuclideanSpace ℝ ι) :
    (∫ ω,U ω ∂anchoredPosteriorLaw μ t β U g) = gaussianTiltMean μ (t^2) t β U g := by
  have hw (ω : Ω) : Real.exp (t^2*⟪β,U ω⟫)*gaussianExponential t g (U ω) =
      anchoredCovarianceWeight t β g (U ω) := by
    rw [anchoredCovarianceWeight_exp]
    unfold gaussianExponential
    rw [← Real.exp_add]
    congr 1
    ring
  unfold anchoredPosteriorLaw gaussianTiltMean gaussianTiltPartition gaussianWeightedNumerator
  rw [integral_tilted]
  simp_rw [hw,anchoredPosteriorExponent_exp]
  rw [← integral_smul]
  apply integral_congr_ae
  exact .of_forall fun ω => by dsimp only; rw [smul_smul]; congr 1; ring

def posteriorShiftConstant (c C : ℝ) :=
  posteriorShiftErrorConstant c C+1+posteriorShiftCovarianceConstant c

theorem posteriorShiftConstant_pos {c C : ℝ} (hc : 0 < c) :
    0 < posteriorShiftConstant c C := by
  have he := posteriorShiftErrorConstant_pos (C:=C) hc
  have hv := posteriorShiftCovarianceConstant_pos hc
  unfold posteriorShiftConstant
  positivity

/-- All three conclusions of current `lem:posteriorshift`, with one common
positive constant depending only on c,C. The actual tilted covariance and
mean are connected by `anchoredPosterior_mean`. All boundaries a=0 and p=2
are included, and membership certifies every norm is a true finite moment. -/
theorem posterior_shift (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    {c C D a p : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hD : 1 ≤ D) (ha : 0 ≤ a) (hp : 2 ≤ p)
    (hexp : Integrable (fun ω => Real.exp (c*‖U ω‖^2)) μ)
    (hbudget : (∫ ω,Real.exp (c*‖U ω‖^2) ∂μ) ≤ Real.exp (C*D))
    (hcenter : ∫ ω,U ω ∂μ = 0)
    (hsmall : a ≤ posteriorShiftPrecisionConstant c C/(p*D))
    (β : EuclideanSpace ℝ ι) (hβ : ‖β‖ ≤ C*Real.sqrt D) :
    let Sigma := secondMomentMatrix (μ:=μ) U
    let L := max 1 (Real.sqrt (frobeniusSq Sigma))
    let m := gaussianTiltMean μ a (Real.sqrt a) β U
    let err := fun g => m g-Real.sqrt a • gaussianMatrixLinearMap Sigma g
    let cov := fun g => Real.sqrt (frobeniusSq (anchoredPosteriorCovariance μ (Real.sqrt a) β U g))
    MemLp m (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
    MemLp err (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
    MemLp cov (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
    eLpNorm m (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal (posteriorShiftConstant c C*Real.sqrt (a*p)*L) ∧
    eLpNorm err (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal (posteriorShiftConstant c C*a*p*Real.sqrt D*L) ∧
    eLpNorm cov (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal (posteriorShiftConstant c C*L) := by
  let L := max 1 (Real.sqrt (frobeniusSq (secondMomentMatrix (μ:=μ) U)))
  have hm := posterior_shift_mean U hU hc hC hD ha hp hexp hbudget hcenter hsmall β hβ
  have he := posterior_shift_linear_remainder U hU hc hC hD ha hp hexp hbudget hcenter hsmall β hβ
  have hv := posterior_shift_covariance U hU hc hC hD ha hp hexp hbudget hcenter hsmall β hβ
  have hE0 := (posteriorShiftErrorConstant_pos (C:=C) hc).le
  have hV0 := (posteriorShiftCovarianceConstant_pos hc).le
  have hL0 : 0 ≤ L := (by norm_num : (0:ℝ)≤1).trans (le_max_left _ _)
  have hp0 : 0 ≤ p := by linarith
  have hD0 : 0 ≤ D := by linarith
  have hM : posteriorShiftErrorConstant c C+1 ≤ posteriorShiftConstant c C := by
    unfold posteriorShiftConstant; linarith only [hV0]
  have hE : posteriorShiftErrorConstant c C ≤ posteriorShiftConstant c C := by linarith only [hM]
  have hV : posteriorShiftCovarianceConstant c ≤ posteriorShiftConstant c C := by
    unfold posteriorShiftConstant; linarith only [hE0]
  refine ⟨hm.1,he.1,hv.1,hm.2.trans (ENNReal.ofReal_le_ofReal ?_),
    he.2.trans (ENNReal.ofReal_le_ofReal ?_),hv.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM (Real.sqrt_nonneg _)) hL0
  · gcongr
  · exact mul_le_mul_of_nonneg_right hV hL0

omit [IsProbabilityMeasure μ] in
/-- For the centered original signal, the uncentered second-moment matrix
used in the bounds is precisely its actual covariance matrix. -/
theorem centered_signal_covariance (U : Ω → EuclideanSpace ℝ ι)
    (hi : Integrable U μ) (hcenter : (∫ ω,U ω ∂μ)=0) :
    realCenteredSecondMoment μ U = secondMomentMatrix (μ:=μ) U := by
  have hm : realCoordinateMean μ U = 0 := by
    ext i
    change (∫ ω,U ω i ∂μ)=0
    have h := (EuclideanSpace.proj (𝕜:=ℝ) i).integral_comp_comm hi
    simpa only [hcenter,map_zero,EuclideanSpace.coe_proj] using h
  unfold realCenteredSecondMoment
  rw [hm]
  simp only [sub_zero]

end SqrtDiffusion.CurrentUpper
