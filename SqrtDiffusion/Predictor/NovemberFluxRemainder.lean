import SqrtDiffusion.Predictor.NovemberFluxTransport
import Mathlib.Analysis.Convex.Integral

/-! Exponential control of the finite Picard signed transport remainder
from the source starting radius moment. -/
noncomputable section
open MeasureTheory Set SqrtDiffusion.Posterior
open scoped RealInnerProductSpace
namespace SqrtDiffusion.Predictor.NovemberCausal

/-- Fractional exponential moments retain the linear dependence on their
exponent. No bound quadratic in the starting dimension is introduced. -/
theorem exp_moment_of_smaller_exponent
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (hX : Measurable X) {c w K : ℝ}
    (hc : 0 < c) (hw : 0 ≤ w) (hW : w ≤ c)
    (hE : Integrable (fun x => Real.exp (c*X x)) μ)
    (hK : (∫ x, Real.exp (c*X x) ∂μ) ≤ Real.exp K) :
    Integrable (fun x => Real.exp (w*X x)) μ ∧
      (∫ x, Real.exp (w*X x) ∂μ) ≤ Real.exp (w*K/c) := by
  let A (x : Ω) := Real.exp (c*X x)
  let q := w/c
  have hq : 0 ≤ q := div_nonneg hw hc.le
  have hq₁ : q ≤ 1 := (div_le_iff₀ hc).mpr (by simpa only [one_mul] using hW)
  have hm : Measurable A := Real.continuous_exp.measurable.comp (hX.const_mul c)
  have hEq (x : Ω) : A x ^ q = Real.exp (w*X x) := by
    dsimp [A,q]
    rw [← Real.exp_mul]
    congr 1
    field_simp
  have hI : Integrable (fun x => A x ^ q) μ := by
    apply (integrable_norm_rpow_of_le hm.aestronglyMeasurable hq (by norm_num) hq₁ ?_).congr
    · exact ae_of_all _ fun x => by
        change ‖A x‖^q = A x^q
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    · have he : ∀ x, ‖A x‖ = A x := fun x => Real.norm_of_nonneg (Real.exp_nonneg _)
      simp_rw [he,Real.rpow_one]
      exact hE
  have hJ := (Real.concaveOn_rpow hq hq₁).le_map_integral
    (Real.continuous_rpow_const hq).continuousOn isClosed_Ici
    (ae_of_all _ fun x => show A x ∈ Ici (0:ℝ) from Real.exp_nonneg _) hE hI
  simp_rw [hEq] at hI hJ
  refine ⟨hI,hJ.trans ?_⟩
  calc
    _ ≤ (Real.exp K)^q :=
      Real.rpow_le_rpow (integral_nonneg fun _ => Real.exp_nonneg _) hK hq
    _ = _ := by rw [← Real.exp_mul]; congr 1; dsimp [q]; ring

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "CF" => EuclideanSpace ℂ ι
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

theorem fluxTransportRemainder_le (s : ℝ) (t : ℂ) (σ β scale : ℝ)
    (n : ℕ) (z x : E) (hp : MemLp id 2 prior) (hσ : |σ| ≤ 1) (hs : 0 ≤ scale)
    {D : E →L[ℝ] CF} (hP : HasFDerivAt (fun y => centeredPicardIterate prior s y n t) D z)
    {T A J : ℝ} (_hT₀ : 0 ≤ T) (_hA₀ : 0 ≤ A) (_hJ₀ : 0 ≤ J)
    (hT : |Matrix.trace (channelCovarianceMatrix prior s z)| ≤ T)
    (hA : ‖signedPicardDisplacement prior s t σ n z‖ ≤ A)
    (hJ : |scale*fluxLinearCoeff σ t| * Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) +
      |-scale*β| * 2*‖Complex.exp t‖*startFrobenius D ≤ J) (hJs : J ≤ 1/5) :
    let a := fluxLinearCoeff σ t
    let b := fluxQuadraticCoeff σ t
    let K := scale*|b| * T+scale^2*β^2*A^2+6*J^2
    let w := scale*|b|+scale^2*a^2
    fluxTransportRemainder prior s t σ β scale n z x ≤
      K+w*‖Channel.posteriorFluctuation prior s z x‖^2 := by
  dsimp only
  let a := fluxLinearCoeff σ t
  let b := fluxQuadraticCoeff σ t
  let U := Channel.posteriorFluctuation prior s z x
  let d := signedPicardDisplacement prior s t σ n z
  let V := fluxDirection prior s t σ β n z x
  let KJ := fluxJacobian prior s t σ β scale n z
  let M := realStartJacobianMatrix (KJ-ContinuousLinearMap.id ℝ E)
  have hJF : Real.sqrt (frobeniusSq M) ≤ J :=
    (signedPicardJacobian_frobenius_le prior s t σ (scale*a) (-scale*β) n z hp hσ hP).trans hJ
  have hz := (abs_logDet_signedPicardJacobian_le prior s t σ (scale*a) (-scale*β) n z
    hp hσ hP (hJ.trans hJs)).2
  change |Real.log |KJ.det|-M.trace| ≤ 6*frobeniusSq M at hz
  have hQ : fluxCorrection prior s t σ z x ≤ |b| * (T+‖U‖^2) := by
    let tr := Matrix.trace (channelCovarianceMatrix prior s z)
    change b*(tr-‖U‖^2) ≤ _
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have he := abs_sub_le tr 0 (‖U‖^2)
    have hA0 : |‖U‖^2| = ‖U‖^2 := abs_of_nonneg (sq_nonneg _)
    rw [sub_zero,zero_sub,abs_neg,hA0] at he
    exact he.trans (add_le_add hT le_rfl)
  have hV : ‖V‖^2 ≤ 2*a^2*‖U‖^2+2*β^2*A^2 := by
    have hnorm : ‖V‖ ≤ |a| * ‖U‖+|β| * A := by
      change ‖a • U+β • d‖ ≤ _
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hA (abs_nonneg _))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    nlinarith only [hsq,sq_abs a,sq_abs β,sq_nonneg (|a| * ‖U‖-|β| * A)]
  have hM0 : 0 ≤ frobeniusSq M := by unfold frobeniusSq; positivity
  have hM : frobeniusSq M ≤ J^2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hJF 2
    rwa [Real.sq_sqrt hM0] at h
  have hDiff : M.trace-Real.log |KJ.det| ≤ 6*J^2 := by
    rw [← neg_sub] at hz
    rw [abs_neg] at hz
    exact (le_abs_self _).trans (hz.trans (mul_le_mul_of_nonneg_left hM (by norm_num)))
  change scale*fluxCorrection prior s t σ z x + scale^2*‖V‖^2/2 +
      (M.trace-Real.log |KJ.det|) ≤ _
  have h₁ := mul_le_mul_of_nonneg_left hQ hs
  have h₂ := mul_le_mul_of_nonneg_left hV (sq_nonneg scale)
  change _ ≤ (scale*|b| * T+scale^2*β^2*A^2+6*J^2)+
    (scale*|b|+scale^2*a^2)*‖U‖^2
  nlinarith only [h₁,h₂,hDiff]


theorem measurable_fluxTransportRemainder_at (s : ℝ) (t : ℂ) (σ β scale : ℝ)
    (n : ℕ) (z : E) :
    Measurable (fluxTransportRemainder prior s t σ β scale n z) := by
  have hU := measurable_channelComplexTilt_signal prior s z
  have hV : Measurable (fluxDirection prior s t σ β n z) :=
    ((measurable_const (a := fluxLinearCoeff σ t)).smul hU).add measurable_const
  have hQ : Measurable (fluxCorrection prior s t σ z) := by
    unfold fluxCorrection
    fun_prop
  unfold fluxTransportRemainder
  exact (hQ.const_mul scale).add ((hV.norm.pow_const 2).const_mul (scale^2) |>.div_const 2)
    |>.add measurable_const

/-- The true signed remainder has an exponential moment at every good
start under the source local radius and determinant budgets. -/
theorem integrable_exp_fluxTransportRemainder_of_moments (s : ℝ) (t : ℂ) (σ β scale : ℝ)
    (n : ℕ) (z : E) (hp : MemLp id 2 prior) (hσ : |σ| ≤ 1) (hs : 0 ≤ scale)
    {D : E →L[ℝ] CF} (hP : HasFDerivAt (fun y => centeredPicardIterate prior s y n t) D z)
    {T A J c K : ℝ} (hT₀ : 0 ≤ T) (hA₀ : 0 ≤ A) (hJ₀ : 0 ≤ J) (hc : 0 < c)
    (hT : |Matrix.trace (channelCovarianceMatrix prior s z)| ≤ T)
    (hA : ‖signedPicardDisplacement prior s t σ n z‖ ≤ A)
    (hJ : |scale*fluxLinearCoeff σ t| * Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) +
      |-scale*β| * 2*‖Complex.exp t‖*startFrobenius D ≤ J) (hJs : J ≤ 1/5)
    (hE : Integrable (fun x => Real.exp (c*‖Channel.posteriorFluctuation prior s z x‖^2))
      (Channel.posterior prior s z))
    (hK : (∫ x, Real.exp (c*‖Channel.posteriorFluctuation prior s z x‖^2)
      ∂Channel.posterior prior s z) ≤ Real.exp K) :
    let a := fluxLinearCoeff σ t
    let b := fluxQuadraticCoeff σ t
    let base := scale*|b| * T+scale^2*β^2*A^2+6*J^2
    let w := scale*|b|+scale^2*a^2
    w ≤ c →
    Integrable (fun x => Real.exp (fluxTransportRemainder prior s t σ β scale n z x))
      (Channel.posterior prior s z) ∧
    (∫ x, Real.exp (fluxTransportRemainder prior s t σ β scale n z x)
      ∂Channel.posterior prior s z) ≤ Real.exp (base+w*K/c) := by
  dsimp only
  intro hw
  let a := fluxLinearCoeff σ t
  let b := fluxQuadraticCoeff σ t
  let base := scale*|b| * T+scale^2*β^2*A^2+6*J^2
  let w := scale*|b|+scale^2*a^2
  let X (x : E) := ‖Channel.posteriorFluctuation prior s z x‖^2
  let μ := Channel.posterior prior s z
  let G := fluxTransportRemainder prior s t σ β scale n z
  have hX : Measurable X := (measurable_channelComplexTilt_signal prior s z).norm.pow_const 2
  have hw₀ : 0 ≤ w := by unfold w; positivity
  obtain ⟨hi,hB⟩ := exp_moment_of_smaller_exponent μ X hX hc hw₀ hw hE hK
  have hi' : Integrable (fun x => Real.exp base*Real.exp (w*X x)) μ := hi.const_mul _
  have hpt (x : E) : Real.exp (G x) ≤ Real.exp base*Real.exp (w*X x) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    exact fluxTransportRemainder_le prior s t σ β scale n z x hp hσ hs hP
      hT₀ hA₀ hJ₀ hT hA hJ hJs
  have hm : Integrable (fun x => Real.exp (G x)) μ :=
    hi'.mono' ((Real.continuous_exp.measurable.comp
      (measurable_fluxTransportRemainder_at prior s t σ β scale n z)).aestronglyMeasurable)
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hpt x)
  refine ⟨hm,(integral_mono hm hi' hpt).trans ?_⟩
  rw [integral_const_mul]
  change Real.exp base*(∫ x, Real.exp (w*X x) ∂μ) ≤ Real.exp (base+w*K/c)
  rw [Real.exp_add base (w*K/c)]
  exact mul_le_mul_of_nonneg_left hB (Real.exp_nonneg _)

end SqrtDiffusion.Predictor.NovemberCausal
