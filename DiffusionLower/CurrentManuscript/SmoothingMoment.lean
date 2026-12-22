import DiffusionLower.CurrentManuscript.SmoothingSemigroup
import DiffusionLower.Revision20261203.PreprocessingWrappedAmbientMoment

/-! A concrete second-moment allowance for the variance-one smoothed auxiliary prior. -/

noncomputable section
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript
open Revision20261203
set_option maxHeartbeats 1000000

theorem smoothed_one_moment_bound {d : ℕ} (P : Measure (Euc d)) [IsProbabilityMeasure P]
    {M : ℝ} (hM : 0≤M) (hMoment : (∫⁻x,ENNReal.ofReal (‖x‖^2) ∂P)≤ENNReal.ofReal M) :
    (∫⁻x,ENNReal.ofReal (‖x‖^2) ∂smoothed P 1)≤ENNReal.ofReal (2*M+4*log 2*d) := by
  let G := stdGaussian (Euc d)
  have hG : (∫⁻g,ENNReal.ofReal (‖g‖^2) ∂G)≤ENNReal.ofReal (2*log 2*d) := by
    have hEq : physicalShiftGaussian 1 (0:Euc d)=G := by
      rw [show physicalShiftGaussian 1 (0:Euc d)=smoothed (Measure.dirac 0) 1 from
        (Ambiguity.smoothed_dirac_eq_withDensity zero_lt_one 0).symm,smoothed_dirac]
      simp only [sqrt_one,one_smul,zero_add,Measure.map_id']
      rfl
    have hh := wrapped_gaussian_centered_lintegral_second_moment zero_lt_one (0:Euc d)
    rw [hEq] at hh
    simpa only [sub_zero,mul_one] using hh
  have hX : (∫⁻p : Euc d × Euc d,ENNReal.ofReal (‖p.1‖^2) ∂P.prod G)=∫⁻x,ENNReal.ofReal (‖x‖^2) ∂P := by
    rw [lintegral_prod _ (by fun_prop)]
    simp only [lintegral_const,measure_univ,mul_one]
  have hY : (∫⁻p : Euc d × Euc d,ENNReal.ofReal (‖p.2‖^2) ∂P.prod G)=∫⁻g,ENNReal.ofReal (‖g‖^2) ∂G := by
    rw [lintegral_prod_symm _ (by fun_prop)]
    simp only [lintegral_const,measure_univ,mul_one]
  rw [smoothed,lintegral_map (by fun_prop) (by fun_prop)]
  simp only [sqrt_one,one_smul]
  calc
    _ ≤ ∫⁻p : Euc d × Euc d,(2:ℝ≥0∞)*ENNReal.ofReal (‖p.1‖^2)+(2:ℝ≥0∞)*ENNReal.ofReal (‖p.2‖^2) ∂P.prod G := by
      apply lintegral_mono
      intro p
      have hh := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr (norm_add_le p.1 p.2)
      have hn : ‖p.1+p.2‖^2≤2*‖p.1‖^2+2*‖p.2‖^2 := by nlinarith [sq_nonneg (‖p.1‖-‖p.2‖)]
      have he := ENNReal.ofReal_le_ofReal hn
      rw [ENNReal.ofReal_add (show (0:ℝ)≤2*‖p.1‖^2 by positivity) (show (0:ℝ)≤2*‖p.2‖^2 by positivity),
        ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)] at he
      norm_num only [ENNReal.ofReal_ofNat] at he
      exact he
    _ = 2*(∫⁻x,ENNReal.ofReal (‖x‖^2) ∂P)+2*(∫⁻g,ENNReal.ofReal (‖g‖^2) ∂G) := by
      rw [lintegral_add_left (by fun_prop),lintegral_const_mul _ (by fun_prop),lintegral_const_mul _ (by fun_prop),hX,hY]
    _ ≤ 2*ENNReal.ofReal M+2*ENNReal.ofReal (2*log 2*d) := add_le_add (mul_le_mul' le_rfl hMoment) (mul_le_mul' le_rfl hG)
    _ = _ := by
      rw [show (2:ℝ≥0∞)=ENNReal.ofReal (2:ℝ) by norm_num]
      rw [←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),
        ←ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

end DiffusionLower.CurrentManuscript
