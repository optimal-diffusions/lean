import DiffusionLower.Revision20261203.PreprocessingSineMoment
import DiffusionLower.Ambiguity.TwoGaussiansTail
import SqrtDiffusion.Probability.MeanHellinger

/-! Actual random-label geometry in the very small smoothing family:
equi-probable clean orthants and a true sign-crossing/noisy-mask cost. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Set Real
open scoped ENNReal NNReal

namespace DiffusionLower.Revision20261203
noncomputable section

local notation "G" => gaussianReal 0 1

private theorem half_standardPhysicalGaussian (b : Bool) :
    G {z : ℝ | decide (0 ≤ z)=b}=1/2 := by
  let _ : NullSingletonClass G := nullSingletonClass_gaussianReal (by norm_num)
  have hP : Measure.real G (Ici 0)=1/2 := by
    rw [TwoGaussians.standardGaussian_Ici,TwoGaussians.normalCDF_zero]
    norm_num
  have hQ : Measure.real G (Iio 0)=1/2 := by
    rw [← compl_Ici,measureReal_compl measurableSet_Ici,probReal_univ,hP]
    norm_num
  have hP' : G (Ici 0)=1/2 := by
    have h := congrArg ENNReal.ofReal hP
    rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at h
    exact h.trans (by rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2),
      ENNReal.ofReal_one,ENNReal.ofReal_ofNat])
  have hQ' : G (Iio 0)=1/2 := by
    have h := congrArg ENNReal.ofReal hQ
    rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at h
    exact h.trans (by rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2),
      ENNReal.ofReal_one,ENNReal.ofReal_ofNat])
  cases b
  · simpa only [decide_eq_false_iff_not,not_le,Set.Iio] using hQ'
  · simpa only [decide_eq_true_eq,Set.Ici] using hP'

theorem exact_clean_orthant_probability {r : ℕ} (j : Orthant r) :
    (stdGaussian (Euc r)) {z | trueOrthant z=j}=(1/2:ℝ≥0∞)^r := by
  let E := fun i : Fin r => {x : ℝ | decide (0 ≤ x)=j i}
  have hE (i : Fin r) : MeasurableSet (E i) := by
    cases h : j i
    · simpa only [E,h,decide_eq_false_iff_not,not_le,Set.Iio] using
        (measurableSet_Iio : MeasurableSet (Iio (0:ℝ)))
    · simpa only [E,h,decide_eq_true_eq,Set.Ici] using
        (measurableSet_Ici : MeasurableSet (Ici (0:ℝ)))
  have he : (WithLp.toLp 2) ⁻¹' {z : Euc r | trueOrthant z=j}=Set.pi univ E := by
    ext a
    change (trueOrthant (WithLp.toLp 2 a)=j) ↔ a∈Set.pi univ E
    simp only [mem_pi,mem_univ,true_implies]
    exact funext_iff
  have hM : MeasurableSet {z : Euc r | trueOrthant z=j} := by
    have HH : MeasurableSet ((WithLp.toLp 2) ⁻¹' {z : Euc r | trueOrthant z=j}) := by
      rw [he]
      exact MeasurableSet.pi (Set.to_countable _) (fun i _ => hE i)
    exact (MeasurableEquiv.toLp 2 _).measurableSet_preimage.mp HH
  have hLp : Measurable (WithLp.toLp 2 : (Fin r → ℝ) → Euc r) :=
    (MeasurableEquiv.toLp 2 _).measurable
  rw [← map_pi_eq_stdGaussian,Measure.map_apply hLp hM,he,
    Measure.pi_pi]
  simp only [E,half_standardPhysicalGaussian,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem standardPhysicalGaussian_interval_about_zero (a : ℝ) (_ha : 0 ≤ a) :
    G (Icc (-a) a) ≤ ENNReal.ofReal (2*a) := by
  rw [gaussianReal_apply _ (by norm_num : (1:ℝ≥0)≠0)]
  have hPdf (x : ℝ) : gaussianPDF 0 1 x ≤ 1 := by
    change ENNReal.ofReal (gaussianPDFReal 0 1 x) ≤ _
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    unfold gaussianPDFReal
    simp only [NNReal.coe_one,mul_one,sub_zero]
    have hS : 1 ≤ sqrt (2*π) := by
      rw [← sqrt_one]
      exact sqrt_le_sqrt (by nlinarith [Real.pi_gt_three])
    have hB : (sqrt (2*π))⁻¹≤1 := by
      exact inv_le_one_of_one_le₀ hS
    exact (mul_le_of_le_one_right (inv_nonneg.2 (sqrt_nonneg _))
      (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)))).trans hB
  refine (lintegral_mono (fun x => hPdf x)).trans_eq ?_
  rw [setLIntegral_const,Real.volume_Icc,one_mul]
  congr 1
  ring

private theorem integral_abs_standardPhysicalGaussian_le :
    (∫ y, |y| ∂G)≤1 := by
  have hl : MemLp (fun y : ℝ => |y|) 2 G := by
    simpa only [Real.norm_eq_abs,id_eq,ENNReal.coe_ofNat] using (memLp_id_gaussianReal (μ:=0) (v:=1) (2:ℝ≥0)).norm
  have h :=
    SqrtDiffusion.Probability.integral_mul_sq_le_integral_sq_mul_integral_sq
      G (fun y : ℝ => |y|) (fun _ => 1) hl (memLp_const _)
  simp only [mul_one,sq_abs,one_pow,integral_const,probReal_univ,one_smul] at h
  rw [Ambiguity.Revised.integral_std_real_sq] at h
  exact (sq_le_sq₀ (integral_nonneg abs_nonneg) zero_le_one).1 (by simpa only [one_pow] using h)

theorem scalar_gaussian_noising_sign_loss {s : ℝ} (hs : 0 ≤ s) :
    (Measure.prod G G) {p : ℝ × ℝ | (decide (0 ≤ p.1):Bool) ≠ decide (0 ≤ p.1+s*p.2)} ≤
      ENNReal.ofReal (2*s) := by
  let E := {p : ℝ × ℝ | |p.1|≤s*|p.2|}
  have hE : MeasurableSet E := by
    unfold E
    exact measurableSet_le (by fun_prop) (by fun_prop)
  have hSub : {p : ℝ × ℝ | (decide (0 ≤ p.1):Bool) ≠ decide (0 ≤ p.1+s*p.2)} ⊆ E := by
    intro p h
    change |p.1|≤s*|p.2|
    by_contra! H
    have hA : |s*p.2| < |p.1| := by rw [abs_mul,abs_of_nonneg hs]; exact H
    by_cases hp : 0 ≤ p.1
    · have hh : 0 ≤ p.1+s*p.2 := by linarith [abs_of_nonneg hp,(abs_le.1 hA.le).1]
      exact h (by simp [hp,hh])
    · have hh : ¬0 ≤ p.1+s*p.2 := by
        rw [abs_of_neg (lt_of_not_ge hp)] at hA
        have hh := (abs_lt.1 hA).2
        linarith
      exact h (by simp [hp,hh])
  apply (measure_mono hSub).trans
  rw [Measure.prod_apply_symm hE]
  have hS (y : ℝ) : ((fun x => (x,y)) ⁻¹' E)=Icc (-(s*|y|)) (s*|y|) := by
    ext x
    change |x|≤s*|y| ↔ -(s*|y|)≤x ∧ x≤s*|y|
    exact abs_le
  simp_rw [hS]
  have hI : Integrable (fun y : ℝ => 2*s*|y|) G :=
    ((memLp_id_gaussianReal (μ:=0) (v:=1) (2:ℝ≥0)).norm.integrable (by norm_num)).const_mul _
  calc
    _ ≤ ∫⁻ y, ENNReal.ofReal (2*(s*|y|)) ∂G :=
      lintegral_mono (fun y => standardPhysicalGaussian_interval_about_zero _ (mul_nonneg hs (abs_nonneg _)))
    _ = ENNReal.ofReal (∫ y, 2*s*|y| ∂G) := by
      simp_rw [← mul_assoc]
      exact (ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall (fun _ => by positivity))).symm
    _ ≤ _ := by
      rw [integral_const_mul]
      exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right
        (mul_nonneg (by norm_num) hs : 0 ≤ 2*s)
        integral_abs_standardPhysicalGaussian_le)

end
end DiffusionLower.Revision20261203
