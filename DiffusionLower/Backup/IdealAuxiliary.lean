import DiffusionLower.Backup.IdealGrowth
import DiffusionLower.Backup.PoissonRejection
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

/-!
# Absolute auxiliary integrability and the actual ideal estimator mean

The precise source-dependencies Section 13 contract passed independent review
by `backup_reuse` and coordinator release on 2026-10-17. Gaussian moments and
the proved actual mean/log-density growth supply integrability before Fubini.
No auxiliary mean identity or clipping estimate is an assumed supplier.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
namespace DiffusionLower.Backup
variable {d : ℕ}

def idealAuxLaw (h : Euc d) (v : ℝ) : Measure (Euc d × Euc d) :=
  (arcGaussian h (v/2)).prod (arcGaussian 0 (v/2))

instance (h : Euc d) (v : ℝ) : IsProbabilityMeasure (idealAuxLaw h v) := by
  unfold idealAuxLaw
  infer_instance

theorem arcGaussian_memLp_two (h : Euc d) (v : ℝ) : MemLp id 2 (arcGaussian h v) := by
  unfold arcGaussian
  apply (memLp_map_measure_iff (g := id)
    (by fun_prop : AEStronglyMeasurable id ((stdGaussian (Euc d)).map
      (fun z => h+Real.sqrt v • z)))
    (by fun_prop : AEMeasurable (fun z : Euc d => h+Real.sqrt v • z) (stdGaussian (Euc d)))).mpr
  change MemLp (fun z : Euc d => h+Real.sqrt v • z) 2 (stdGaussian (Euc d))
  have h₀ : MemLp (fun _ : Euc d => h) 2 (stdGaussian (Euc d)) := memLp_const h
  have h₁ : MemLp (fun z : Euc d => Real.sqrt v • z) 2 (stdGaussian (Euc d)) :=
    (IsGaussian.memLp_two_id (μ := stdGaussian (Euc d))).const_smul (Real.sqrt v)
  exact h₀.add h₁

theorem idealAuxLaw_sum {v : ℝ} (hv : 0 < v) (h : Euc d) :
    (idealAuxLaw h v).map (fun a => a.1+a.2) = arcGaussian h v := by
  have he := congrArg (fun μ : Measure (Euc d × Euc d) => μ.map Prod.fst)
    (gaussianArc_joint_law h hv 0)
  rw [Measure.map_map measurable_fst (by fun_prop),Measure.map_fst_prod,
    measure_univ,one_smul] at he
  have hs : (Prod.fst ∘ (fun p : Euc d × (Euc d × Euc d) =>
      (gaussianArc 0 p,gaussianArcVelocity 0 p))) =
      (fun a : Euc d × Euc d => a.1+a.2) ∘ Prod.snd := by
    funext p
    exact (gaussianArc_endpoints p).1
  rw [hs,← Measure.map_map (by fun_prop) measurable_snd] at he
  simpa only [arcTripleLaw,idealAuxLaw,Measure.map_snd_prod,measure_univ,one_smul] using he

theorem gaussianArc_norm_bounds : ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Set.Icc (0:ℝ) 1,
    ∀ p : Euc d × (Euc d × Euc d),
      ‖gaussianArc r p‖ ≤ C*(‖p.1‖+‖p.2.1‖+‖p.2.2‖) ∧
      ‖gaussianArcVelocity r p‖ ≤ C*(‖p.1‖+‖p.2.1‖+‖p.2.2‖) := by
  let f : ℝ → ℝ := fun r => |arcA r|+|1-arcA r|+|arcB r|+|arcADot r|+|arcBDot r|
  have hf : Continuous f := by unfold f arcA arcB arcADot arcBDot arcTheta; fun_prop
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨|C|,abs_nonneg _,fun r hr p => ?_⟩
  have hb : f r ≤ |C| := (le_abs_self (f r)).trans ((hC r hr).trans (le_abs_self C))
  have h₁ : |arcA r| ≤ |C| := by dsimp [f] at hb; linarith [abs_nonneg (1-arcA r),abs_nonneg (arcB r),abs_nonneg (arcADot r),abs_nonneg (arcBDot r)]
  have h₂ : |1-arcA r| ≤ |C| := by dsimp [f] at hb; linarith [abs_nonneg (arcA r),abs_nonneg (arcB r),abs_nonneg (arcADot r),abs_nonneg (arcBDot r)]
  have h₃ : |arcB r| ≤ |C| := by dsimp [f] at hb; linarith [abs_nonneg (arcA r),abs_nonneg (1-arcA r),abs_nonneg (arcADot r),abs_nonneg (arcBDot r)]
  have h₄ : |arcADot r| ≤ |C| := by dsimp [f] at hb; linarith [abs_nonneg (arcA r),abs_nonneg (1-arcA r),abs_nonneg (arcB r),abs_nonneg (arcBDot r)]
  have h₅ : |arcBDot r| ≤ |C| := by dsimp [f] at hb; linarith [abs_nonneg (arcA r),abs_nonneg (1-arcA r),abs_nonneg (arcB r),abs_nonneg (arcADot r)]
  constructor
  · calc
      _ ≤ ‖arcA r • p.1‖+‖(1-arcA r) • p.2.1‖+‖arcB r • p.2.2‖ :=
        (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ ≤ _ := by
        simp only [norm_smul,Real.norm_eq_abs]
        nlinarith [norm_nonneg p.1,norm_nonneg p.2.1,norm_nonneg p.2.2]
  · calc
      _ ≤ |arcADot r| *(‖p.1‖+‖p.2.1‖)+|arcBDot r| *‖p.2.2‖ := by
        exact (norm_add_le _ _).trans (by
          simp only [norm_smul,Real.norm_eq_abs]
          gcongr
          exact norm_sub_le _ _)
      _ ≤ _ := by nlinarith [norm_nonneg p.1,norm_nonneg p.2.1,norm_nonneg p.2.2]

/-- Separate log-density envelopes preserve the sharp quadratic coefficient in H. -/
theorem idealPotential_growth (π : Measure (Euc d)) [IsProbabilityMeasure π]
    {t delta : ℝ} (ht : 0 < t) (y : Euc d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Euc d,
      |idealPotential π t delta y x| ≤ ‖x‖^2/(2*t)+
        (‖Dense.PhysicalChannel.posteriorMean π (t+delta) y‖/t)*‖x‖+C := by
  obtain ⟨K,hK,hL⟩ := exists_physicalLikelihood_lower π ht
  let A : ℝ := (2*Real.pi*t)^(-(d:ℝ)/2)
  have hA : 0 < A := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨|Real.log A|+K,by positivity,fun x => ?_⟩
  have hl := Real.log_le_log (Real.exp_pos _) (hL x)
  rw [Real.log_exp] at hl
  have hu : Real.log (physicalLikelihood π t x) ≤ 0 :=
    Real.log_nonpos (physicalLikelihood_pos π ht x).le (physicalLikelihood_le_one π ht x)
  have hq : Real.log (smoothedDensity π t x) =
      Real.log A+Real.log (physicalLikelihood π t x) := by
    rw [smoothedDensity_eq_likelihood,Real.log_mul hA.ne' (physicalLikelihood_pos π ht x).ne']
  have hi := abs_real_inner_le_norm (Dense.PhysicalChannel.posteriorMean π (t+delta) y) x
  have hil := neg_le_of_abs_le hi
  have hiu := le_of_abs_le hi
  have hil' := div_le_div_of_nonneg_right hil ht.le
  have hiu' := div_le_div_of_nonneg_right hiu ht.le
  unfold idealPotential
  rw [hq]
  apply abs_le.mpr
  have hn : ‖x‖^2/t = 2*(‖x‖^2/(2*t)) := by ring
  have hp : (‖Dense.PhysicalChannel.posteriorMean π (t+delta) y‖/t)*‖x‖ =
      (‖Dense.PhysicalChannel.posteriorMean π (t+delta) y‖*‖x‖)/t := by ring
  simp only [neg_div] at hl hil'
  constructor <;> rw [hp] <;>
    linarith [le_abs_self (Real.log A),neg_abs_le (Real.log A)]

theorem idealPotential_integrable (π : Measure (Euc d)) [IsProbabilityMeasure π]
    {t delta : ℝ} (ht : 0 < t) (y h : Euc d) (v : ℝ) :
    Integrable (idealPotential π t delta y) (arcGaussian h v) := by
  obtain ⟨C,hC,hbound⟩ := idealPotential_growth π ht y
  have h2 := arcGaussian_memLp_two h v
  have hsq : Integrable (fun x : Euc d => ‖x‖^2) (arcGaussian h v) := h2.integrable_norm_pow'
  have hn := (h2.integrable (by norm_num)).norm
  have hdom := ((hsq.div_const (2*t)).add
    (hn.const_mul (‖Dense.PhysicalChannel.posteriorMean π (t+delta) y‖/t))).add (integrable_const C)
  apply hdom.mono' (measurable_idealPotential π t delta y).aestronglyMeasurable
  filter_upwards with x
  simpa only [Real.norm_eq_abs,Pi.add_apply,id_eq] using hbound x

theorem measurable_idealWeight (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (t delta : ℝ) (y x : Euc d) :
    Measurable (fun p : ℝ × (Euc d × Euc d) => idealWeight π t delta y p.1 (x,p.2)) := by
  have ha : Measurable (fun p : ℝ × (Euc d × Euc d) => gaussianArc p.1 (x,p.2)) :=
    by
      unfold gaussianArc arcA arcB arcTheta
      fun_prop
  have hv : Measurable (fun p : ℝ × (Euc d × Euc d) => gaussianArcVelocity p.1 (x,p.2)) :=
    by
      unfold gaussianArcVelocity arcADot arcBDot arcTheta
      fun_prop
  have hm := (Dense.PhysicalChannel.measurable_posteriorMean π).comp
    (show Measurable (fun p : ℝ × (Euc d × Euc d) => (t,gaussianArc p.1 (x,p.2))) from
      measurable_const.prodMk ha)
  exact measurable_const.mul (hv.inner (hm.sub measurable_const))

/-- All fixed-proposal sections are absolutely integrable before any Fubini exchange. -/
theorem idealWeight_aux_integrable (π : Measure (Euc d)) [IsProbabilityMeasure π]
    {t delta : ℝ} (ht : 0 < t) (y x h : Euc d) (v : ℝ) :
    Integrable (fun p : ℝ × (Euc d × Euc d) => idealWeight π t delta y p.1 (x,p.2))
      (PoissonRejection.unitUniform.prod (idealAuxLaw h v)) := by
  let μ := PoissonRejection.unitUniform.prod (idealAuxLaw h v)
  have h₁ : MemLp (fun p : ℝ × (Euc d × Euc d) => p.2.1) 2 μ :=
    ((arcGaussian_memLp_two h (v/2)).comp_fst (arcGaussian 0 (v/2))).comp_snd _
  have h₂ : MemLp (fun p : ℝ × (Euc d × Euc d) => p.2.2) 2 μ :=
    ((arcGaussian_memLp_two 0 (v/2)).comp_snd (arcGaussian h (v/2))).comp_snd _
  have hbase : MemLp (fun p : ℝ × (Euc d × Euc d) => ‖x‖+‖p.2.1‖+‖p.2.2‖) 2 μ :=
    ((memLp_const ‖x‖).add h₁.norm).add h₂.norm
  obtain ⟨C,hC,hbound⟩ := gaussianArc_norm_bounds (d := d)
  have hr : ∀ᵐ p : ℝ × (Euc d × Euc d) ∂μ, p.1 ∈ Set.Icc (0:ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  have hγm : Measurable (fun p : ℝ × (Euc d × Euc d) => gaussianArc p.1 (x,p.2)) :=
    by
      unfold gaussianArc arcA arcB arcTheta
      fun_prop
  have hvm : Measurable (fun p : ℝ × (Euc d × Euc d) => gaussianArcVelocity p.1 (x,p.2)) :=
    by
      unfold gaussianArcVelocity arcADot arcBDot arcTheta
      fun_prop
  have hγ : MemLp (fun p : ℝ × (Euc d × Euc d) => gaussianArc p.1 (x,p.2)) 2 μ := by
    apply (hbase.const_mul C).mono' hγm.aestronglyMeasurable
    filter_upwards [hr] with p hp
    exact (hbound p.1 hp (x,p.2)).1
  have hv : MemLp (fun p : ℝ × (Euc d × Euc d) => gaussianArcVelocity p.1 (x,p.2)) 2 μ := by
    apply (hbase.const_mul C).mono' hvm.aestronglyMeasurable
    filter_upwards [hr] with p hp
    exact (hbound p.1 hp (x,p.2)).2
  obtain ⟨K,hK,hmean⟩ := exists_physicalMean_linear_growth π ht
  have hmm := (Dense.PhysicalChannel.measurable_posteriorMean π).comp
    (show Measurable (fun p : ℝ × (Euc d × Euc d) => (t,gaussianArc p.1 (x,p.2))) from
      measurable_const.prodMk hγm)
  have hm : MemLp (fun p : ℝ × (Euc d × Euc d) =>
      Dense.PhysicalChannel.posteriorMean π t (gaussianArc p.1 (x,p.2))) 2 μ := by
    apply ((hγ.norm.const_mul 3).add (memLp_const K)).mono' hmm.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun p => hmean _
  have hdiff := hm.sub (memLp_const (Dense.PhysicalChannel.posteriorMean π (t+delta) y))
  have hprod := hv.norm.integrable_mul hdiff.norm
  apply (hprod.const_mul t⁻¹).mono' (measurable_idealWeight π t delta y x).aestronglyMeasurable
  filter_upwards with p
  simp only [idealWeight,Real.norm_eq_abs,abs_mul,abs_inv,abs_of_pos ht,Pi.mul_apply]
  exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (inv_nonneg.mpr ht.le)

/-- Averaging the genuine auxiliary seed gives H minus its Gaussian reference mean. -/
theorem idealWeight_aux_mean (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (hπ : MemLp id 2 π) {t delta v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (y x h : Euc d) :
    (∫ p : ℝ × (Euc d × Euc d), idealWeight π t delta y p.1 (x,p.2)
      ∂PoissonRejection.unitUniform.prod (idealAuxLaw h v)) =
      idealPotential π t delta y x-
        ∫ z, idealPotential π t delta y z ∂arcGaussian h v := by
  have hi := idealWeight_aux_integrable π (delta := delta) ht y x h v
  rw [integral_prod_symm _ hi]
  have he (a : Euc d × Euc d) :
      (∫ r, idealWeight π t delta y r (x,a) ∂PoissonRejection.unitUniform) =
      idealPotential π t delta y x-idealPotential π t delta y (a.1+a.2) := by
    rw [PoissonRejection.unitUniform,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    exact (idealWeight_integral π hπ ht y (x,a)).2
  simp_rw [he]
  have hH := idealPotential_integrable π (delta := delta) ht y h v
  have haux : Integrable (fun a : Euc d × Euc d => idealPotential π t delta y (a.1+a.2))
      (idealAuxLaw h v) := by
    rw [← idealAuxLaw_sum hv h] at hH
    exact (integrable_map_measure (measurable_idealPotential π t delta y).aestronglyMeasurable
      (by fun_prop)).mp hH
  rw [integral_sub (integrable_const _) haux,integral_const,probReal_univ,one_smul,
    ← integral_map (by fun_prop) (measurable_idealPotential π t delta y).aestronglyMeasurable,
    idealAuxLaw_sum hv h]

end DiffusionLower.Backup
