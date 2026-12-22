import DiffusionLower.Revision20261203.PreprocessingGaussianRotation
import DiffusionLower.Revision20261203.PreprocessingDenseRetainedLaw
import Mathlib.Analysis.Convex.Integral

/-! A constructive dimension-free Gaussian MGF bound for differences of
smooth functions with a bounded derivative. This is the rotational
proof needed by the soft maximum in the A.17 threshold calculation. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Interval Set Real
open scoped ENNReal RealInnerProductSpace

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2000000

variable {m : ℕ}

def gaussianQuarterInterval : Set ℝ := Ioc 0 (π/2)
def gaussianQuarterLaw : Measure ℝ := retainedBookLaw volume gaussianQuarterInterval

theorem gaussianQuarterInterval_volume : volume gaussianQuarterInterval = ENNReal.ofReal (π/2) := by
  unfold gaussianQuarterInterval
  rw [Real.volume_Ioc,sub_zero]

instance gaussianQuarterProbability : IsProbabilityMeasure gaussianQuarterLaw := by
  apply retainedBookLaw_probability
  · rw [gaussianQuarterInterval_volume]
    exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  · rw [gaussianQuarterInterval_volume]
    exact ENNReal.ofReal_ne_top

def circularDirectionalWork (D : Euc m → Euc m) (p : Euc m × Euc m) (θ : ℝ) : ℝ :=
  ⟪D (circularGaussianMotion θ p).1,(circularGaussianMotion θ p).2⟫

theorem circularDirectionalWork_continuous (D : Euc m → Euc m) (hD : Continuous D)
    (p : Euc m × Euc m) : Continuous (circularDirectionalWork D p) := by
  unfold circularDirectionalWork circularGaussianMotion
  fun_prop

theorem gaussian_circular_work_integral (f : Euc m → ℝ) (D : Euc m → Euc m)
    (hD : Continuous D) (hf : ∀ x, HasFDerivAt f (innerSL ℝ (D x)) x)
    (p : Euc m × Euc m) :
    (∫ θ in (0:ℝ)..π/2, circularDirectionalWork D p θ)=f p.2-f p.1 := by
  let g := fun θ => f (circularGaussianMotion θ p).1
  have hDeriv (θ : ℝ) : HasDerivAt g (circularDirectionalWork D p θ) θ := by
    have H : HasDerivAt (fun θ => (circularGaussianMotion θ p).1)
        (circularGaussianMotion θ p).2 θ := by
      exact ((hasDerivAt_cos θ).smul_const p.1).add ((hasDerivAt_sin θ).smul_const p.2)
    exact (hf (circularGaussianMotion θ p).1).comp_hasDerivAt θ H
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hDeriv θ)
    ((circularDirectionalWork_continuous D hD p).intervalIntegrable (μ:=volume) 0 (π/2))]
  unfold g circularGaussianMotion
  simp

theorem gaussian_circular_exp_pointwise_jensen (f : Euc m → ℝ) (D : Euc m → Euc m)
    (hD : Continuous D) (hf : ∀ x, HasFDerivAt f (innerSL ℝ (D x)) x)
    (p : Euc m × Euc m) (a : ℝ) :
    ENNReal.ofReal (exp (a*(f p.2-f p.1)))≤
      ∫⁻ θ, ENNReal.ofReal (exp ((a*(π/2))*circularDirectionalWork D p θ)) ∂gaussianQuarterLaw := by
  let C := π/2
  let G := fun θ => (a*C)*circularDirectionalWork D p θ
  have hC : 0<C := by unfold C; positivity
  have hCG : Continuous G := continuous_const.mul (circularDirectionalWork_continuous D hD p)
  have hCE : Continuous (fun θ => exp (G θ)) := continuous_exp.comp hCG
  have hIG : Integrable G (volume.restrict gaussianQuarterInterval) :=
    (hCG.intervalIntegrable 0 C).1
  have hIE : Integrable (fun θ => exp (G θ)) (volume.restrict gaussianQuarterInterval) :=
    (hCE.intervalIntegrable 0 C).1
  have hI : Integrable G gaussianQuarterLaw := hIG.smul_measure
    (ENNReal.inv_ne_top.mpr (by rw [gaussianQuarterInterval_volume]; exact (ENNReal.ofReal_pos.2 hC).ne'))
  have hI' : Integrable (fun θ => exp (G θ)) gaussianQuarterLaw := hIE.smul_measure
    (ENNReal.inv_ne_top.mpr (by rw [gaussianQuarterInterval_volume]; exact (ENNReal.ofReal_pos.2 hC).ne'))
  have hJ := convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
    (Filter.Eventually.of_forall (fun θ => mem_univ (G θ))) hI hI'
  have hh : (∫ θ, G θ ∂gaussianQuarterLaw)=a*(f p.2-f p.1) := by
    unfold gaussianQuarterLaw retainedBookLaw G
    rw [gaussianQuarterInterval_volume,integral_smul_measure,ENNReal.toReal_inv,
      ENNReal.toReal_ofReal hC.le,smul_eq_mul,integral_const_mul]
    have hInt : (∫ θ in gaussianQuarterInterval, circularDirectionalWork D p θ)=f p.2-f p.1 := by
      change (∫ θ in Ioc 0 C, circularDirectionalWork D p θ)=_
      rw [← intervalIntegral.integral_of_le hC.le,gaussian_circular_work_integral f D hD hf p]
    rw [hInt]
    change C⁻¹*(a*C*(f p.2-f p.1))=_
    field_simp [hC.ne']
  rw [← ofReal_integral_eq_lintegral_ofReal hI' (Filter.Eventually.of_forall fun _ => exp_nonneg _)]
  rw [hh] at hJ
  exact ENNReal.ofReal_le_ofReal hJ

theorem gaussian_circular_difference_mgf (f : Euc m → ℝ) (D : Euc m → Euc m)
    (hD : Continuous D) (hf : ∀ x, HasFDerivAt f (innerSL ℝ (D x)) x)
    {K : ℝ} (hK : 0≤K) (hBound : ∀ x, ‖D x‖≤K) (a : ℝ) :
    let G := stdGaussian (Euc m)
    (∫⁻ p : Euc m × Euc m, ENNReal.ofReal (exp (a*(f p.2-f p.1))) ∂G.prod G) ≤
      ENNReal.ofReal (exp (K^2*(a*(π/2))^2/2)) := by
  dsimp only
  let G := stdGaussian (Euc m)
  let F := fun q : (Euc m × Euc m) × ℝ =>
    ENNReal.ofReal (exp ((a*(π/2))*circularDirectionalWork D q.1 q.2))
  have hF : Measurable F := by
    unfold F circularDirectionalWork circularGaussianMotion
    fun_prop
  calc
    _ ≤ ∫⁻ p, ∫⁻ θ, F (p,θ) ∂gaussianQuarterLaw ∂G.prod G :=
      lintegral_mono (gaussian_circular_exp_pointwise_jensen f D hD hf · a)
    _ = ∫⁻ θ, ∫⁻ p, F (p,θ) ∂G.prod G ∂gaussianQuarterLaw := lintegral_lintegral_swap hF.aemeasurable
    _ ≤ ∫⁻ _ : ℝ, ENNReal.ofReal (exp (K^2*(a*(π/2))^2/2)) ∂gaussianQuarterLaw := by
      apply lintegral_mono
      intro θ
      exact nativeGaussian_circular_directional_mgf D hD.measurable hK hBound (a*(π/2)) θ
    _ = _ := by simp

end
end DiffusionLower.Revision20261203
