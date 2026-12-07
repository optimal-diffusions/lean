import SqrtDiffusion.Diffusion.BrownianEndpointReverseKL
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Forward KL of the actual bounded endpoint tilt

The endpoint integral I and energy V are the existing actual constructors on
one fixed labelled Brownian probability P. All-real-parameter normalization of
exp(t I - t² V / 2), together with 0 ≤ V ≤ C, supplies exponential moments of
|I|. For |t - lambda| < 1, put L = |lambda| + 1. The derivative is dominated by
(1 + L C) exp((L + 1) |I|), a genuinely integrable function. Differentiating the
constant mass gives the tilted score identity, including weighted integrability.
The literal RN density then yields KL(Q || P), with energy averaged under Q.
No compensated-process martingale, original-filtration Brownian property,
initial-label independence, or localization is assumed or inferred here.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory InformationTheory Set Brownian ProgressiveAverage Filter
open scoped ENNReal Topology

private theorem exp_abs_integrable_of_normalization
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (I V : Ω → ℝ) (hI : AEStronglyMeasurable I P)
    (C : ℝ) (hV : ∀ ω, 0 ≤ V ω ∧ V ω ≤ C)
    (hZ : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * I ω - t ^ 2 / 2 * V ω)) P)
    (t : ℝ) : Integrable (fun ω => Real.exp (t * |I ω|)) P := by
  have hi (s : ℝ) : Integrable (fun ω => Real.exp (s * I ω)) P := by
    apply ((hZ s).const_mul (Real.exp (s ^ 2 / 2 * C))).mono'
      (Real.continuous_exp.comp_aestronglyMeasurable (hI.const_mul s)) (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, Real.abs_exp, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (sq_nonneg s) (sub_nonneg.mpr (hV ω).2)]
  apply ((hi t).add (hi (-t))).mono' (Real.continuous_exp.comp_aestronglyMeasurable (hI.norm.const_mul t))
    (Eventually.of_forall fun ω => ?_)
  simp only [Real.norm_eq_abs, Real.abs_exp]
  rcases le_total 0 (I ω) with h | h
  · rw [abs_of_nonneg h]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos h]
    simpa only [Pi.add_apply, mul_neg, neg_mul] using
      le_add_of_nonneg_left (a := Real.exp ((-t) * I ω)) (Real.exp_pos (t * I ω)).le

private theorem exponential_score_normalization
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (I V : Ω → ℝ) (hI : AEStronglyMeasurable I P)
    (hVm : AEStronglyMeasurable V P)
    (C : ℝ) (hC : 0 ≤ C) (hV : ∀ ω, 0 ≤ V ω ∧ V ω ≤ C)
    (hZ : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * I ω - t ^ 2 / 2 * V ω)) P)
    (hmass : ∀ t : ℝ, ∫ ω, Real.exp (t * I ω - t ^ 2 / 2 * V ω) ∂P = 1)
    (lambda : ℝ) :
    Integrable (fun ω => (I ω - lambda * V ω) *
      Real.exp (lambda * I ω - lambda ^ 2 / 2 * V ω)) P ∧
    (∫ ω, (I ω - lambda * V ω) *
      Real.exp (lambda * I ω - lambda ^ 2 / 2 * V ω) ∂P) = 0 := by
  let L := |lambda| + 1
  have hL : 0 ≤ L := by dsimp [L]; positivity
  let B := fun ω => (1 + L * C) * Real.exp ((L + 1) * |I ω|)
  have hB : Integrable B P :=
    (exp_abs_integrable_of_normalization P I V hI C hV hZ (L + 1)).const_mul _
  have hderiv (ω : Ω) (t : ℝ) :
      HasDerivAt (fun s => Real.exp (s * I ω - s ^ 2 / 2 * V ω))
        ((I ω - t * V ω) * Real.exp (t * I ω - t ^ 2 / 2 * V ω)) t := by
    convert (((hasDerivAt_id t).mul_const (I ω)).sub
      ((((hasDerivAt_id t).pow 2).div_const 2).mul_const (V ω))).exp using 1 <;> simp only [Pi.sub_apply, Pi.pow_apply, id_eq]
    ring
  have hb : ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball lambda 1,
      ‖(I ω - t * V ω) * Real.exp (t * I ω - t ^ 2 / 2 * V ω)‖ ≤ B ω := by
    apply Eventually.of_forall
    intro ω t ht
    have htL : |t| ≤ L := by
      have ht' : |t - lambda| < 1 := by simpa [Real.dist_eq] using ht
      have := abs_add_le (t - lambda) lambda
      dsimp [L]
      simpa only [sub_add_cancel] using this.trans (by linarith : |t - lambda| + |lambda| ≤ |lambda| + 1)
    have hv := hV ω
    have hcoef : |I ω - t * V ω| ≤ |I ω| + L * C := by
      calc
        _ ≤ |I ω| + |t * V ω| := abs_sub _ _
        _ = |I ω| + |t| * V ω := by rw [abs_mul, abs_of_nonneg hv.1]
        _ ≤ _ := add_le_add_right (mul_le_mul htL hv.2 hv.1 hL) _
    have hexp : Real.exp (t * I ω - t ^ 2 / 2 * V ω) ≤ Real.exp (L * |I ω|) := by
      apply Real.exp_le_exp.mpr
      have hprod := (le_abs_self (t * I ω)).trans_eq (abs_mul t (I ω))
      have hmul := mul_le_mul_of_nonneg_right htL (abs_nonneg (I ω))
      nlinarith [mul_nonneg (sq_nonneg t) hv.1]
    have ha : |I ω| ≤ Real.exp |I ω| := by linarith [Real.add_one_le_exp |I ω|]
    have hone : 1 ≤ Real.exp |I ω| := Real.one_le_exp (abs_nonneg _)
    have hcoef' : |I ω| + L * C ≤ (1 + L * C) * Real.exp |I ω| := by
      nlinarith [mul_nonneg (mul_nonneg hL hC) (sub_nonneg.mpr hone)]
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp]
    calc
      _ ≤ (|I ω| + L * C) * Real.exp (L * |I ω|) :=
        mul_le_mul hcoef hexp (Real.exp_pos _).le (by positivity)
      _ ≤ ((1 + L * C) * Real.exp |I ω|) * Real.exp (L * |I ω|) :=
        mul_le_mul_of_nonneg_right hcoef' (Real.exp_pos _).le
      _ = B ω := by dsimp [B]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := P) (F := fun t ω => Real.exp (t * I ω - t ^ 2 / 2 * V ω))
    (F' := fun t ω => (I ω - t * V ω) * Real.exp (t * I ω - t ^ 2 / 2 * V ω))
    (Metric.ball_mem_nhds lambda (by norm_num : (0 : ℝ) < 1))
    (Eventually.of_forall fun t => (hZ t).aestronglyMeasurable) (hZ lambda)
    ((hI.sub (hVm.const_mul lambda)).mul (hZ lambda).aestronglyMeasurable)
    hb hB (Eventually.of_forall fun ω t _ => hderiv ω t)
  refine ⟨hd.1, ?_⟩
  have hconst : (fun t => ∫ ω, Real.exp (t * I ω - t ^ 2 / 2 * V ω) ∂P) = fun _ => 1 :=
    funext hmass
  rw [hconst] at hd
  exact hd.2.unique (hasDerivAt_const lambda 1)

variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b K : ℝ}

/-- Under the actual bounded terminal tilt, the original endpoint Ito integral
and energy are integrable and satisfy the weighted score identity. This follows
by dominated differentiation of the proved normalization for every real tilt. -/
theorem brownianEndpointTiltedMeasure_score
    (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]
    (Theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (hTheta : IsProgressive (brownianHistoryFiltration hab) Theta)
    (hK : 0 ≤ K) (hbound : ∀ t ω, ‖Theta t ω‖ ≤ K) (lambda : ℝ) :
    let Q := brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
    let I := brownianEndpointIto hab μ Theta hTheta hK hbound
    let V := brownianFieldEnergy (intervalZero Theta)
    Integrable I Q ∧ Integrable V Q ∧ (∫ ω, I ω ∂Q) = lambda * ∫ ω, V ω ∂Q := by
  let P := μ.prod (vectorPathLaw hab ι)
  let Q := brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
  let I := brownianEndpointIto hab μ Theta hTheta hK hbound
  let V := brownianFieldEnergy (intervalZero Theta)
  let Z := brownianEndpointExponential hab μ Theta hTheta hK hbound lambda
  change Integrable I Q ∧ Integrable V Q ∧ (∫ ω, I ω ∂Q) = lambda * ∫ ω, V ω ∂Q
  have hI : Integrable I P := (Lp.memLp I).integrable (by norm_num)
  have hVm := measurable_intervalZero Theta (measurable_process _ hab Theta hTheta)
  have hV : Integrable V P := integrable_brownianFieldEnergy hab μ _ hVm K hK
    (fun u _ ω => intervalZero_norm_le Theta hK hbound u ω)
  have hVB : ∀ ω, 0 ≤ V ω ∧ V ω ≤ K ^ 2 * (b - a) :=
    brownianFieldEnergy_bounds hab _ hVm K hK
      (fun u _ ω => intervalZero_norm_le Theta hK hbound u ω)
  have hn (t : ℝ) := brownianEndpointExponential_normalization hab μ Theta hTheta hK hbound t
  have hs := exponential_score_normalization P I V hI.aestronglyMeasurable
    hV.aestronglyMeasurable (K ^ 2 * (b - a)) (mul_nonneg (sq_nonneg K) (sub_nonneg.mpr hab))
    hVB (fun t => (hn t).1) (fun t => (hn t).2.1) lambda
  have hZ : Integrable Z P := (hn lambda).1
  have hZpos : ∀ ω, 0 ≤ Z ω := fun ω => (Real.exp_pos _).le
  have hvz : Integrable (fun ω => Z ω * V ω) P := by
    apply (hZ.const_mul (K ^ 2 * (b - a))).mono'
      (hZ.aestronglyMeasurable.mul hV.aestronglyMeasurable)
    apply Eventually.of_forall
    intro ω
    rw [Pi.mul_apply, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hZpos ω) (hVB ω).1)]
    nlinarith [mul_nonneg (hZpos ω) (sub_nonneg.mpr (hVB ω).2)]
  have hiz : Integrable (fun ω => Z ω * I ω) P := by
    convert hs.1.add (hvz.const_mul lambda) using 1
    funext ω
    dsimp [Z, brownianEndpointExponential, I, V]
    ring
  have htransfer (f : H × VectorPath a b ι → ℝ)
      (hf : Integrable (fun ω => Z ω * f ω) P) : Integrable f Q := by
    apply (integrable_withDensity_iff_integrable_smul₀'
      hZ.aemeasurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).2
    simpa only [ENNReal.toReal_ofReal (hZpos _), smul_eq_mul] using hf
  have hiq := htransfer I hiz
  have hvq := htransfer V hvz
  refine ⟨hiq, hvq, ?_⟩
  have hint (f : H × VectorPath a b ι → ℝ) :
      (∫ ω, f ω ∂Q) = ∫ ω, Z ω * f ω ∂P := by
    exact (integral_withDensity_eq_integral_toReal_smul₀ hZ.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f).trans
      (integral_congr_ae (Eventually.of_forall fun ω => by
        simp only [ENNReal.toReal_ofReal (hZpos ω), smul_eq_mul]))
  rw [hint I, hint V]
  have heq : (fun ω => (I ω - lambda * V ω) *
      Real.exp (lambda * I ω - lambda ^ 2 / 2 * V ω)) =
      fun ω => Z ω * I ω - lambda * (Z ω * V ω) := by
    funext ω
    dsimp [Z, brownianEndpointExponential, I, V]
    ring
  rw [heq, integral_sub hiz (hvz.const_mul lambda), integral_const_mul] at hs
  exact sub_eq_zero.mp hs.2

/-- Forward-orientation entropy of the actual terminal tilt. In particular the
log-likelihood is genuinely integrable under Q, and KL(Q || P) is its tilted
expected energy. No martingale or Brownian claim under the original filtration
is used. -/
theorem brownianEndpointTiltedMeasure_forward_kl
    (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]
    (Theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (hTheta : IsProgressive (brownianHistoryFiltration hab) Theta)
    (hK : 0 ≤ K) (hbound : ∀ t ω, ‖Theta t ω‖ ≤ K) (lambda : ℝ) :
    let P := μ.prod (vectorPathLaw hab ι)
    let Q := brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
    Integrable (llr Q P) Q ∧
    klDiv Q P = ENNReal.ofReal (lambda ^ 2 / 2 *
      ∫ ω, brownianFieldEnergy (intervalZero Theta) ω ∂Q) := by
  let P := μ.prod (vectorPathLaw hab ι)
  let Q := brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
  let I := brownianEndpointIto hab μ Theta hTheta hK hbound
  let V := brownianFieldEnergy (intervalZero Theta)
  let Z := brownianEndpointExponential hab μ Theta hTheta hK hbound lambda
  let _ := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
  have hQP : Q ≪ P := (brownianEndpointTiltedMeasure_equivalent hab μ Theta hTheta hK hbound lambda).1
  have hZ : Integrable Z P := (brownianEndpointExponential_normalization hab μ Theta hTheta hK hbound lambda).1
  have hr : (fun ω => Q.rnDeriv P ω) =ᵐ[P] fun ω => ENNReal.ofReal (Z ω) :=
    Measure.rnDeriv_withDensity₀ P hZ.aemeasurable.ennreal_ofReal
  have hl : llr Q P =ᵐ[Q] fun ω => lambda * I ω - lambda ^ 2 / 2 * V ω := by
    filter_upwards [hQP.ae_le hr] with ω hω
    rw [llr, hω, ENNReal.toReal_ofReal (show 0 ≤ Z ω from (Real.exp_pos _).le)]
    exact Real.log_exp _
  have hs := brownianEndpointTiltedMeasure_score hab μ Theta hTheta hK hbound lambda
  have hi : Integrable (llr Q P) Q :=
    ((hs.1.const_mul lambda).sub (hs.2.1.const_mul (lambda ^ 2 / 2))).congr hl.symm
  refine ⟨hi, ?_⟩
  rw [klDiv_of_ac_of_integrable hQP hi, integral_congr_ae hl,
    integral_sub (hs.1.const_mul lambda) (hs.2.1.const_mul (lambda ^ 2 / 2)),
    integral_const_mul, integral_const_mul, hs.2.2]
  simp only [probReal_univ, add_sub_cancel_right]
  congr 1
  ring

/-- Public access to the existing dominated-normalization score theorem.
The original private declaration and its proof remain unchanged. -/
theorem exponential_score_normalization_of_bounded_energy
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (I V : Ω → ℝ) (hI : AEStronglyMeasurable I P)
    (hVm : AEStronglyMeasurable V P)
    (C : ℝ) (hC : 0 ≤ C) (hV : ∀ ω, 0 ≤ V ω ∧ V ω ≤ C)
    (hZ : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * I ω - t ^ 2 / 2 * V ω)) P)
    (hmass : ∀ t : ℝ, ∫ ω, Real.exp (t * I ω - t ^ 2 / 2 * V ω) ∂P = 1)
    (lambda : ℝ) :
    Integrable (fun ω => (I ω - lambda * V ω) *
      Real.exp (lambda * I ω - lambda ^ 2 / 2 * V ω)) P ∧
    (∫ ω, (I ω - lambda * V ω) *
      Real.exp (lambda * I ω - lambda ^ 2 / 2 * V ω) ∂P) = 0 :=
  exponential_score_normalization P I V hI hVm C hC hV hZ hmass lambda

end SqrtDiffusion.Diffusion
