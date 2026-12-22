import SqrtDiffusion.CurrentMatching.Picard.Initial
import SqrtDiffusion.Predictor.NovemberPicardMomentCaps

/-! The true potential is nonnegative and convex wherever the exponential
integrals are finite. No test sublevel hypothesis is used. -/
noncomputable section
open MeasureTheory Set Metric SqrtDiffusion.Posterior
open scoped RealInnerProductSpace
namespace SqrtDiffusion.CurrentMatching.Picard
open SqrtDiffusion.Predictor.NovemberCausal

section Generic
variable {Ω : Type*} [MeasurableSpace Ω]
theorem logExpMoment_blend (μ : Measure Ω)
    {V W U : Ω → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hV : Integrable (fun x => Real.exp (V x)) μ)
    (hW : Integrable (fun x => Real.exp (W x)) μ)
    (hU : Integrable (fun x => Real.exp (U x)) μ)
    (hV0 : 0 < ∫ x, Real.exp (V x) ∂μ)
    (hW0 : 0 < ∫ x, Real.exp (W x) ∂μ)
    (hU0 : 0 < ∫ x, Real.exp (U x) ∂μ)
    (hle : ∀ x, U x ≤ a * V x + b * W x) :
    logExpMoment μ U ≤ a * logExpMoment μ V + b * logExpMoment μ W := by
  let A := logExpMoment μ V
  let B := logExpMoment μ W
  let T := a * A + b * B
  have hA : Real.exp A = ∫ x, Real.exp (V x) ∂μ := Real.exp_log hV0
  have hB : Real.exp B = ∫ x, Real.exp (W x) ∂μ := Real.exp_log hW0
  have ih (Y : Ω → ℝ) (c : ℝ) (hY : Integrable (fun x => Real.exp (Y x)) μ) :
      Integrable (fun x => Real.exp (Y x - c)) μ := by
    simpa only [Real.exp_sub] using hY.div_const (Real.exp c)
  have hpt (x : Ω) : Real.exp (U x - T) ≤
      a * Real.exp (V x - A) + b * Real.exp (W x - B) := by
    have ht : U x - T ≤ a * (V x - A) + b * (W x - B) := by
      unfold T
      linarith only [hle x, show a * (V x - A) + b * (W x - B) =
          (a * V x + b * W x) - (a * A + b * B) by ring]
    exact (Real.exp_le_exp.mpr ht).trans
      (convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab)
  have h := integral_mono (ih U T hU)
    (((ih V A hV).const_mul a).add ((ih W B hW).const_mul b)) hpt
  change (∫ x, Real.exp (U x - T) ∂μ) ≤
    (∫ x, a * Real.exp (V x - A) + b * Real.exp (W x - B) ∂μ) at h
  rw [integral_add ((ih V A hV).const_mul a) ((ih W B hW).const_mul b)] at h
  simp only [Real.exp_sub, integral_div, integral_const_mul] at h
  rw [← hA, ← hB, div_self (Real.exp_ne_zero _), div_self (Real.exp_ne_zero _),
    mul_one, mul_one, hab] at h
  have hZ : (∫ x, Real.exp (U x) ∂μ) ≤ Real.exp T := by
    simpa only [one_mul] using (div_le_iff₀ (Real.exp_pos T)).mp h
  change Real.log (∫ x, Real.exp (U x) ∂μ) ≤ T
  simpa only [Real.log_exp] using Real.log_le_log hU0 hZ

end Generic

variable {ι : Type} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

theorem likelihood_affine_displacement
    (s : ℝ) (z : EuclideanSpace ℝ ι) (t : ℂ) (x : EuclideanSpace ℝ ι)
    (D E : EuclideanSpace ℂ ι) (a b : ℝ) (hab : a+b=1) :
    centeredLikelihood prior s z (t,a•D+b•E) x =
      (a:ℂ)*centeredLikelihood prior s z (t,D) x +
      (b:ℂ)*centeredLikelihood prior s z (t,E) x := by
  have hcast (c : ℝ) (W : EuclideanSpace ℂ ι) : c • W = (c : ℂ) • W := by
    apply PiLp.ext
    intro i
    simp only [PiLp.smul_apply, Complex.real_smul, smul_eq_mul]
  rw [hcast a D,hcast b E]
  simp only [centeredLikelihood_eq_source, complexBilinearRealDot_add, complexBilinearRealDot_smul]
  have hc : (a:ℂ)+(b:ℂ)=1 := by exact_mod_cast hab
  linear_combination
    -hc * ((Complex.exp t-1)*Complex.ofReal
      (inner ℝ (z-Channel.posteriorMean prior s z) (Channel.posteriorFluctuation prior s z x)) -
      ((Complex.exp t)^2-1)/2*Complex.ofReal
        (‖Channel.posteriorFluctuation prior s z x‖^2 -
          Matrix.trace (channelCovarianceMatrix prior s z)))

theorem potential_convexOn_of_integrable (s : ℝ) (z : EuclideanSpace ℝ ι) (t : ℂ)
    {p : ℝ} (hp : 0≤p) (S : Set (EuclideanSpace ℂ ι)) (hS : Convex ℝ S)
    (hInt : ∀ D∈S, Integrable (fun x => Real.exp (centeredPotentialIntegrand prior s z (t,D) p x))
      (SqrtDiffusion.Channel.posterior prior s z)) :
    ConvexOn ℝ S (fun D => centeredPotential prior s z (t,D) p) := by
  refine ⟨hS,?_⟩
  intro D hD E hE a b ha hb hab
  let U := fun Δ x => centeredPotentialIntegrand prior s z (t,Δ) p x
  have hU (x : EuclideanSpace ℝ ι) : U (a•D+b•E) x≤a*U D x+b*U E x := by
    dsimp only [U]
    unfold centeredPotentialIntegrand
    rw [likelihood_affine_displacement prior s z t x D E a b hab]
    simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
    have H := abs_add_le (a*(centeredLikelihood prior s z (t,D) x).im)
      (b*(centeredLikelihood prior s z (t,E) x).im)
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb] at H
    nlinarith only [mul_le_mul_of_nonneg_left H hp]
  have hCombo := hS hD hE ha hb hab
  exact logExpMoment_blend (SqrtDiffusion.Channel.posterior prior s z) ha hb hab
    (hInt D hD) (hInt E hE) (hInt _ hCombo)
    (lt_of_lt_of_le zero_lt_one (centeredPotential_partition_ge_one prior s z (t,D) hp (hInt D hD)))
    (lt_of_lt_of_le zero_lt_one (centeredPotential_partition_ge_one prior s z (t,E) hp (hInt E hE)))
    (lt_of_lt_of_le zero_lt_one (centeredPotential_partition_ge_one prior s z (t,a•D+b•E) hp (hInt _ hCombo))) hU

theorem potential_nonneg_of_integrable (s : ℝ) (z : EuclideanSpace ℝ ι)
    (v : EulerTiltParameter ι) {p : ℝ} (hp : 0≤p)
    (hInt : Integrable (fun x => Real.exp (centeredPotentialIntegrand prior s z v p x))
      (SqrtDiffusion.Channel.posterior prior s z)) :
    0≤centeredPotential prior s z v p :=
  Real.log_nonneg (centeredPotential_partition_ge_one prior s z v hp hInt)

end SqrtDiffusion.CurrentMatching.Picard
