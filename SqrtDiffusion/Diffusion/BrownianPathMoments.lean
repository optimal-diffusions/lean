import SqrtDiffusion.Diffusion.BrownianSeriesMoments
import SqrtDiffusion.Diffusion.BrownianSpatialPath
import Mathlib.Algebra.Order.Chebyshev

/-! # Full path moments of the actual interval and vector Brownian laws -/
noncomputable section
namespace SqrtDiffusion.Diffusion.Brownian
open MeasureTheory ProbabilityTheory Set Filter WithLp
open scoped ENNReal NNReal Topology

theorem timeScaledPath_norm_le {a b : ℝ} (hab : a≤b) (w : UnitPath) :
    ‖timeScaledPath hab w‖≤Real.sqrt (b-a)*‖w‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  simp only [timeScaledPath_apply,Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm w _) (Real.sqrt_nonneg _)

theorem memLp_scalarPath_four {a b : ℝ} (hab : a≤b) :
    MemLp (id : ScalarPath a b → ScalarPath a b) 4 (scalarPathLaw hab) := by
  rw [scalarPathLaw]
  apply (memLp_map_measure_iff (by fun_prop) (measurable_timeScaledPath hab).aemeasurable).mpr
  exact (memLp_unitPath_four.const_smul (Real.sqrt (b-a))).mono
    (measurable_timeScaledPath hab).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun w => by
      simpa only [Function.comp_apply,Pi.smul_apply,id_eq,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)] using timeScaledPath_norm_le hab w))

theorem eLpNorm_scalarPath_four_le {a b : ℝ} (hab : a≤b) :
    eLpNorm (id : ScalarPath a b → ScalarPath a b) 4 (scalarPathLaw hab)≤
      ENNReal.ofReal (Real.sqrt (b-a)*unitPathMomentBound) := by
  rw [scalarPathLaw,eLpNorm_map_measure (by fun_prop) (measurable_timeScaledPath hab).aemeasurable]
  calc
    _ ≤ eLpNorm (Real.sqrt (b-a) • (id : UnitPath → UnitPath)) 4 unitPathLaw :=
      eLpNorm_mono (measurable_timeScaledPath hab).aestronglyMeasurable (fun w => by
        simpa only [Function.comp_apply,Pi.smul_apply,id_eq,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)] using timeScaledPath_norm_le hab w)
    _ = ENNReal.ofReal (Real.sqrt (b-a))*eLpNorm (id : UnitPath → UnitPath) 4 unitPathLaw := by
      rw [eLpNorm_const_smul (c := Real.sqrt (b-a)) (f := (id : UnitPath → UnitPath)) (μ := unitPathLaw)]
      simp only [Real.enorm_eq_ofReal_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    _ ≤ _ := by
      rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      exact mul_le_mul (le_refl _) eLpNorm_unitPath_four_le (by positivity) (by positivity)

theorem integral_scalarPath_norm_four_le {a b : ℝ} (hab : a≤b) :
    (∫ w : ScalarPath a b,‖w‖^4 ∂scalarPathLaw hab)≤
      (Real.sqrt (b-a)*unitPathMomentBound)^4 :=
  integral_four_le_of_eLpNorm (memLp_scalarPath_four hab) (by positivity [unitPathMomentBound_nonneg]) (eLpNorm_scalarPath_four_le hab)

variable {ι : Type*} [Fintype ι]

theorem assemblePath_norm_sq_le {a b : ℝ} (w : ι → ScalarPath a b) :
    ‖assemblePath w‖^2≤∑ i,‖w i‖^2 := by
  classical
  have hs : 0≤∑ i,‖w i‖^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have h : ‖assemblePath w‖≤Real.sqrt (∑ i,‖w i‖^2) := by
    apply (ContinuousMap.norm_le _ (Real.sqrt_nonneg _)).mpr
    intro t
    apply (Real.le_sqrt (norm_nonneg _) hs).mpr
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (ContinuousMap.norm_coe_le_norm (w i) t) 2)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (Real.sq_sqrt hs)

theorem assemblePath_norm_four_le {a b : ℝ} (w : ι → ScalarPath a b) :
    ‖assemblePath w‖^4≤(Fintype.card ι:ℝ)*∑ i,‖w i‖^4 := by
  have h := pow_le_pow_left₀ (sq_nonneg ‖assemblePath w‖) (assemblePath_norm_sq_le w) 2
  apply (show ‖assemblePath w‖^4≤(∑ i,‖w i‖^2)^2 by simpa only [← pow_mul] using h).trans
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖w i‖^2)
  have hp (i : ι) : (‖w i‖^2)^2=‖w i‖^4 := by ring
  simpa only [Finset.card_univ,hp] using hcs

theorem memLp_assemblePath_four {a b : ℝ} (hab : a≤b) :
    MemLp (assemblePath (ι := ι) (a := a) (b := b)) 4 (Measure.pi (fun _ : ι => scalarPathLaw hab)) := by
  classical
  let μ := Measure.pi (fun _ : ι => scalarPathLaw hab)
  have hi (i : ι) : Integrable (fun w : ι → ScalarPath a b => ‖w i‖^4) μ := by
    exact ((memLp_scalarPath_four hab).comp_measurePreserving (measurePreserving_eval _ i)).integrable_norm_pow (by norm_num)
  have hsum : Integrable (fun w : ι → ScalarPath a b => (Fintype.card ι:ℝ)*∑ i,‖w i‖^4) μ :=
    (integrable_finsetSum _ (fun i _ => hi i)).const_mul _
  apply (integrable_norm_rpow_iff (p := 4) (measurable_assemblePath (ι := ι) (a := a) (b := b)).aestronglyMeasurable (by norm_num) (by norm_num)).mp
  have hI : Integrable (fun w : ι → ScalarPath a b => ‖assemblePath w‖^4) μ := by
    apply hsum.mono' (((measurable_assemblePath (ι := ι) (a := a) (b := b)).norm.pow_const 4).aestronglyMeasurable)
    exact Filter.Eventually.of_forall (fun w => by
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤‖assemblePath w‖^4)]
      exact assemblePath_norm_four_le w)
  convert hI using 1
  norm_num [ENNReal.toReal_ofNat]

theorem memLp_vectorPath_four {a b : ℝ} (hab : a≤b) :
    MemLp (id : VectorPath a b ι → VectorPath a b ι) 4 (vectorPathLaw hab ι) := by
  rw [vectorPathLaw]
  exact (memLp_map_measure_iff (by fun_prop) measurable_assemblePath.aemeasurable).mpr (memLp_assemblePath_four hab)

theorem integral_vectorPath_norm_four_le {a b : ℝ} (hab : a≤b) :
    (∫ w : VectorPath a b ι,‖w‖^4 ∂vectorPathLaw hab ι)≤
      (Fintype.card ι:ℝ)^2*(Real.sqrt (b-a)*unitPathMomentBound)^4 := by
  classical
  let μ := Measure.pi (fun _ : ι => scalarPathLaw hab)
  have hi (i : ι) : Integrable (fun w : ι → ScalarPath a b => ‖w i‖^4) μ :=
    ((memLp_scalarPath_four hab).comp_measurePreserving (measurePreserving_eval _ i)).integrable_norm_pow (by norm_num)
  rw [vectorPathLaw,integral_map measurable_assemblePath.aemeasurable (by fun_prop)]
  calc
    _ ≤ ∫ w : ι → ScalarPath a b,(Fintype.card ι:ℝ)*∑ i,‖w i‖^4 ∂μ :=
      integral_mono ((memLp_assemblePath_four hab).integrable_norm_pow (by norm_num))
        ((integrable_finsetSum _ (fun i _ => hi i)).const_mul _) assemblePath_norm_four_le
    _ = (Fintype.card ι:ℝ)*∑ i,(∫ w : ScalarPath a b,‖w‖^4 ∂scalarPathLaw hab) := by
      rw [integral_const_mul,integral_finsetSum _ (fun i _ => hi i)]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      have hme : AEStronglyMeasurable (fun w : ScalarPath a b => ‖w‖^4) ((Measure.pi (fun _ : ι => scalarPathLaw hab)).map (Function.eval i)) := by
        rw [(measurePreserving_eval (fun _ : ι => scalarPathLaw hab) i).map_eq]
        fun_prop
      have he := integral_map (measurePreserving_eval (fun _ : ι => scalarPathLaw hab) i).aemeasurable hme
      rw [(measurePreserving_eval (fun _ : ι => scalarPathLaw hab) i).map_eq] at he
      exact he.symm
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := (Finset.univ : Finset ι)) (fun (_ : ι) _ => integral_scalarPath_norm_four_le hab)) (Nat.cast_nonneg (Fintype.card ι))
      simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,pow_two,mul_assoc] using h

def vectorPathMomentBound {a b : ℝ} (_hab : a≤b) (ι : Type*) [Fintype ι] : ℝ :=
  Real.sqrt (Fintype.card ι)*Real.sqrt (b-a)*unitPathMomentBound

theorem eLpNorm_vectorPath_four_le {a b : ℝ} (hab : a≤b) :
    eLpNorm (id : VectorPath a b ι → VectorPath a b ι) 4 (vectorPathLaw hab ι)≤
      ENNReal.ofReal (vectorPathMomentBound hab ι) := by
  apply eLpNorm_four_le_of_integral (memLp_vectorPath_four hab) (by dsimp [vectorPathMomentBound]; positivity [unitPathMomentBound_nonneg])
  apply (integral_vectorPath_norm_four_le hab).trans_eq
  dsimp [vectorPathMomentBound]
  simp only [mul_pow]
  rw [show (Real.sqrt (Fintype.card ι))^4=((Real.sqrt (Fintype.card ι))^2)^2 by ring,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  ring

/-- All exponents below four are genuine; no assertion is made at infinity. -/
theorem memLp_vectorPath_of_le_four {a b : ℝ} (hab : a≤b) {p : ℝ≥0∞} (hp : p≤4) :
    MemLp (id : VectorPath a b ι → VectorPath a b ι) p (vectorPathLaw hab ι) :=
  (memLp_vectorPath_four hab).mono_exponent hp

theorem memLp_vectorPath_two {a b : ℝ} (hab : a≤b) :
    MemLp (id : VectorPath a b ι → VectorPath a b ι) 2 (vectorPathLaw hab ι) :=
  (memLp_vectorPath_four hab).mono_exponent (by norm_num)

theorem integrable_vectorPath_norm_sq {a b : ℝ} (hab : a≤b) :
    Integrable (fun w : VectorPath a b ι => ‖w‖^2) (vectorPathLaw hab ι) :=
  (memLp_vectorPath_two hab).integrable_norm_pow (by norm_num)

theorem eLpNorm_vectorPath_two_le {a b : ℝ} (hab : a≤b) :
    eLpNorm (id : VectorPath a b ι → VectorPath a b ι) 2 (vectorPathLaw hab ι)≤
      ENNReal.ofReal (vectorPathMomentBound hab ι) :=
  (eLpNorm_le_eLpNorm_of_exponent_le (μ := vectorPathLaw hab ι) (f := id) (by norm_num : (2:ℝ≥0∞)≤4)).trans
    (eLpNorm_vectorPath_four_le hab)

end SqrtDiffusion.Diffusion.Brownian
