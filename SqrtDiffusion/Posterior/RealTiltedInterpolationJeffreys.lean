import SqrtDiffusion.Posterior.RealTiltRawPartition
import SqrtDiffusion.Posterior.RealCenteredTiltMoment
import SqrtDiffusion.Posterior.InterpolationKL

/-! # Genuine Jeffreys control for a real geometric interpolation plus centered tilt

The raw likelihoods are normalized actual RN derivatives. Convexity supplies
the doubled exponential moment, and centering supplies the quadratic Euler
cost. Both KL terms are proved finite before the extended bound is concluded.
-/
noncomputable section
open MeasureTheory InformationTheory
open scoped ENNReal BigOperators
namespace SqrtDiffusion.Posterior
variable {κ : Type*} [Fintype κ]

/-- The unused interpolation mass leaves a fixed quarter for the real Euler tilt. -/
theorem exp_two_mul_tilted_interpolation_le (a ℓ : κ → ℝ)
    (ha : ∀ i, 0≤a i) (hcap : ∑ i, a i≤3/8) (c A : ℝ) :
    Real.exp (2*((∑ i, a i*ℓ i)+c*A)) ≤
      1-2*(∑ i, a i)-1/4 + 2*(∑ i, a i*Real.exp (ℓ i)) + (1/4)*Real.exp (8*c*A) := by
  let w : Option κ → ℝ := fun | none => 1/4 | some i => 2*a i
  let x : Option κ → ℝ := fun | none => 8*c*A | some i => ℓ i
  have hw (i : Option κ) : 0≤w i := by
    cases i with
    | none => norm_num [w]
    | some i => exact mul_nonneg (by norm_num) (ha i)
  have hsum : ∑ i, w i≤1 := by
    simp only [Fintype.sum_option,w,← Finset.mul_sum]
    linarith
  have h := exp_weighted_sum_le Finset.univ w x (fun i _ => hw i) hsum
  simp only [Fintype.sum_option,w,x] at h
  have hs : (∑ i, 2*a i*ℓ i) = 2*∑ i, a i*ℓ i := by rw [Finset.mul_sum]; ring_nf
  have hs' : (∑ i, 2*a i*Real.exp (ℓ i)) = 2*∑ i, a i*Real.exp (ℓ i) := by
    rw [Finset.mul_sum]; ring_nf
  rw [hs,hs',← Finset.mul_sum] at h
  convert h using 1
  · congr 1; ring
  · ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (νs : κ → Measure Ω) [∀ i, IsProbabilityMeasure (νs i)]

/-- Actual geometric interpolation plus centered real tilt has a finite, quantified Jeffreys sum. -/
theorem jeffreysDiv_real_tilted_interpolation_le
    (hνμ : ∀ i, νs i ≪ μ) (hfinite : ∀ i, klDiv μ (νs i) ≠ ∞)
    (a : κ → ℝ) (ha : ∀ i, 0≤a i) (hcap : ∑ i, a i≤3/8)
    (A Θ : Ω → ℝ) (hAm : Measurable A) (hA : Integrable A μ)
    (hcenter : (∫ x, A x ∂μ)=0) (hΘm : Measurable Θ) (hΘ : ∀ x, 0≤Θ x)
    (hdom : ∀ x, |A x| ≤ Θ x) (θ D c : ℝ) (hθ : 0<θ) (hD : 1≤D)
    (hc : 64*|c| *D≤θ) (hexp : Integrable (fun x => Real.exp (θ*Θ x)) μ)
    (hbound : (∫ x, Real.exp (θ*Θ x) ∂μ)≤Real.exp D) :
    let f := fun x => (∑ i, a i*llr (νs i) μ x)+c*A x
    Integrable (fun x => Real.exp (f x)) μ ∧
      jeffreysDiv μ (μ.tilted f) ≠ ∞ ∧
      jeffreysDiv μ (μ.tilted f) ≤
        ENNReal.ofReal (2*(∑ i, a i*(klDiv μ (νs i)).toReal)+1792*(|c| *D/θ)^2) := by
  intro f
  have hlogs (i) := integrable_reverse_llr_of_klDiv_ne_top (hfinite i)
  have hμν (i) := (klDiv_ne_top_iff.mp (hfinite i)).1
  have he_i (i) := integrable_exp_reverse_llr (hμν i)
  have hn_i (i) := integral_exp_reverse_llr_eq_one (hμν i) (hνμ i)
  have hfm : Measurable f := by
    dsimp [f]
    exact (Finset.measurable_sum _ (fun i _ => (measurable_llr _ _).const_mul _)).add
      (hAm.const_mul c)
  have hfi : Integrable f μ :=
    (integrable_finsetSum _ (fun i _ => (hlogs i).const_mul (a i))).add (hA.const_mul c)
  have hη : 8*|8*c| *D≤θ := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<8)]; nlinarith
  obtain ⟨h8,h8b⟩ := integral_exp_centered_le_of_exponential_moment hAm hA hcenter hΘm hΘ hdom
    hθ hD hη hexp hbound
  have h8b' : (∫ x, Real.exp (8*c*A x) ∂μ)≤1+7168*(|c| *D/θ)^2 := by
    have heq : 112*(|8*c| *D/θ)^2 = 7168*(|c| *D/θ)^2 := by
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<8)]
      ring
    rwa [heq] at h8b
  let M : Ω → ℝ := fun x => 1-2*(∑ i, a i)-1/4 +
    2*(∑ i, a i*Real.exp (llr (νs i) μ x)) + (1/4)*Real.exp (8*c*A x)
  have hMi : Integrable M μ :=
    ((integrable_const _).add ((integrable_finsetSum _ (fun i _ => (he_i i).const_mul _)).const_mul 2)).add
      (h8.const_mul (1/4))
  have hpoint (x) : Real.exp (2*f x)≤M x :=
    exp_two_mul_tilted_interpolation_le a (fun i => llr (νs i) μ x) ha hcap c (A x)
  have h2 : Integrable (fun x => Real.exp (2*f x)) μ :=
    hMi.mono' ((hfm.const_mul 2).exp).aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hpoint x)
  have hInt : (∫ x, Real.exp (2*f x) ∂μ)≤1+1792*(|c| *D/θ)^2 := by
    have hh := integral_mono h2 hMi hpoint
    change (∫ x, Real.exp (2*f x) ∂μ)≤∫ x,
      (1-2*(∑ i, a i)-1/4 + 2*(∑ i, a i*Real.exp (llr (νs i) μ x)))+
        (1/4)*Real.exp (8*c*A x) ∂μ at hh
    rw [integral_add (f := fun x => 1-2*(∑ i, a i)-1/4 +
        2*(∑ i, a i*Real.exp (llr (νs i) μ x))) ((integrable_const _).add
        ((integrable_finsetSum _ (fun i _ => (he_i i).const_mul _)).const_mul 2)) (h8.const_mul _),
      integral_add (integrable_const _) ((integrable_finsetSum _ (fun i _ => (he_i i).const_mul _)).const_mul 2),
      integral_const_mul,integral_const_mul,
      integral_finsetSum _ (fun i _ => (he_i i).const_mul _)] at hh
    simp only [integral_const,probReal_univ,smul_eq_mul,one_mul,integral_const_mul,hn_i,mul_one] at hh
    linarith
  have hfmean : (∫ x, f x ∂μ) = -(∑ i, a i*(klDiv μ (νs i)).toReal) := by
    change (∫ x, (∑ i, a i*llr (νs i) μ x)+c*A x ∂μ) = _
    rw [integral_add (integrable_finsetSum _ (fun i _ => (hlogs i).const_mul _)) (hA.const_mul _),
      integral_finsetSum _ (fun i _ => (hlogs i).const_mul _),integral_const_mul,hcenter,mul_zero,add_zero]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_const_mul]
    have h := logIntegralDeficit_reverse_llr_eq_klDiv_toReal (hfinite i)
    unfold logIntegralDeficit at h
    rw [← h]
    ring
  obtain ⟨hJ,hJb⟩ := jeffreysDiv_real_tilt_le_raw_partition hfm hfi h2
  have hlog := Real.log_le_sub_one_of_pos (integral_exp_pos h2)
  have hreal : (jeffreysDiv μ (μ.tilted f)).toReal ≤
      2*(∑ i, a i*(klDiv μ (νs i)).toReal)+1792*(|c| *D/θ)^2 := by
    rw [hfmean] at hJb
    linarith
  refine ⟨(integrable_real_tilt_of_double hfm h2).1,hJ,?_⟩
  exact (ENNReal.le_ofReal_iff_toReal_le hJ (by
    exact (ENNReal.toReal_nonneg).trans hreal)).2 hreal

end SqrtDiffusion.Posterior
