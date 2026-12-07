import SqrtDiffusion.November.WindowGaussianPairLikelihood
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory ProbabilityTheory Real Set SqrtDiffusion.Channel
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- A tail bound for the actual shared-Gaussian pair integral. The measure on
the copies may be arbitrary. The covariance application takes the product prior
and q equal to the squared inner product times the deterministic tilt envelope. -/
theorem window_gaussian_gram_tail (μ : Measure (E×E)) [IsFiniteMeasure μ]
    (a k D : ℝ) (β : E) (ha : 0≤a) (hk : 1≤k) (hD : 0<D)
    (q : E×E → ℝ) (mq : Measurable q) (qp : ∀ z,0≤q z)
    (iq : Integrable q μ) (mass : ∫ z,q z ∂μ ≤ D) :
    (stdGaussian E).real {g | 2*exp 1*D <
      ∫ z, q z*exp (pairTiltLog a k β z.1 z.2 g) ∂μ} ≤ exp (-k) := by
  let G := stdGaussian E
  let L := fun (z : E×E) (g : E) ↦ pairTiltLog a k β z.1 z.2 g
  let f := fun p : (E×E)×E ↦ q p.1 * exp (k*L p.1 p.2)
  have mf : Measurable f := by dsimp [f,L,pairTiltLog];fun_prop
  have pos z g : 0≤f (z,g) := mul_nonneg (qp _) (exp_pos _).le
  have row z : Integrable (fun g ↦ f (z,g)) G ∧ (∫ g,f (z,g) ∂G)≤q z := by
    have h := pair_tilt_gaussian_moment a k β z.1 z.2 ha (zero_le_one.trans hk)
    refine ⟨h.1.const_mul (q z),?_⟩
    simp only [f,integral_const_mul]
    simpa using mul_le_mul_of_nonneg_left h.2 (qp z)
  have intf : Integrable f (μ.prod G) := by
    apply (integrable_prod_iff mf.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ (fun z ↦ (row z).1),?_⟩
    apply iq.mono' mf.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    apply ae_of_all
    intro z
    simp only [Real.norm_of_nonneg (pos z _),Real.norm_of_nonneg (integral_nonneg (pos z))]
    exact (row z).2
  let B := fun g ↦ ∫ z, f (z,g) ∂μ
  have intB : Integrable B G := intf.integral_prod_right
  have av : ∫ g,B g ∂G ≤ D := by
    calc
      _ = ∫ z, ∫ g,f (z,g) ∂G ∂μ := (integral_integral_swap (f := fun z g ↦ f (z,g)) intf).symm
      _ ≤ ∫ z, q z ∂μ := integral_mono intf.integral_prod_left iq (fun z ↦ (row z).2)
      _ ≤ _ := mass
  have mark := mul_meas_ge_le_integral_of_nonneg (μ := G) (f := B)
    (ae_of_all _ fun g ↦ integral_nonneg fun z ↦ pos z g) intB (exp k*D)
  have inc : {g | 2*exp 1*D < ∫ z, q z*exp (L z g) ∂μ} ≤ᵐ[G] {g | exp k*D ≤ B g} := by
    filter_upwards [intf.prod_left_ae] with g ig
    intro hit
    change 2*exp 1*D < ∫ z, q z*exp (L z g) ∂μ at hit
    have dom z : exp (L z g) ≤ exp 1 + exp (1-k)*exp (k*L z g) := by
      by_cases small : L z g≤1
      · exact (exp_le_exp.mpr small).trans (le_add_of_nonneg_right (by positivity))
      · apply le_trans _ (le_add_of_nonneg_left (exp_pos 1).le)
        rw [←exp_add,exp_le_exp]
        nlinarith only [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr (le_of_not_ge small))]
    have up := (iq.const_mul (exp 1)).add (ig.const_mul (exp (1-k)))
    have cmp := integral_mono_of_nonneg (μ := μ) (f := fun z ↦ q z*exp (L z g))
      (g := fun z ↦ exp 1*q z + exp (1-k)*f (z,g))
      (ae_of_all _ fun z ↦ mul_nonneg (qp z) (exp_pos _).le) up
      (ae_of_all _ fun z ↦ by
        calc
          _ ≤ q z*(exp 1+exp (1-k)*exp (k*L z g)) := mul_le_mul_of_nonneg_left (dom z) (qp z)
          _ = _ := by dsimp [f]; ring)
    rw [integral_add (iq.const_mul _) (ig.const_mul _),integral_const_mul,integral_const_mul] at cmp
    have target : exp (1-k)*(exp k*D) ≤ exp (1-k)*B g := by
      rw [←mul_assoc,← exp_add,sub_add_cancel]
      change _ ≤ exp (1-k)*(∫ z,f (z,g) ∂μ)
      linarith only [hit,cmp,mul_le_mul_of_nonneg_left mass (exp_pos 1).le]
    exact le_of_mul_le_mul_left target (exp_pos _)
  have bound := (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top G _) (measure_mono_ae inc)) (mul_nonneg (exp_pos k).le hD.le)).trans (mark.trans av)
  change G.real _ ≤ _
  apply le_of_mul_le_mul_left (a := exp k*D) _ (mul_pos (exp_pos k) hD)
  calc
    _ ≤ D := bound
    _ = (exp k*D)*exp (-k) := by rw [exp_neg]; field_simp

end SqrtDiffusion.November
