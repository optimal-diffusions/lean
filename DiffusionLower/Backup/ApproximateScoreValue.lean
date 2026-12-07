import DiffusionLower.Backup.ApproximatePotential
import DiffusionLower.Backup.IdealClippedKernel
import DiffusionLower.Backup.RNSquareCauchy
import SqrtDiffusion.Posterior.GaussianLinearization

/-!
# Score-value comparison at the actual ideal auxiliary center

The finer source-dependencies Section 16 contract passed independent review
by `backup_reuse` and coordinator release on 2026-10-17. Clipping is retained
before every Gaussian integration, so no unbounded score-error moment under
the Gaussian proposal is required.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
namespace DiffusionLower.Backup
variable {d : ℕ}

def physicalScoreError (π : Measure (Euc d)) (f : Query d → Euc d) (t : ℝ) (x : Euc d) : Euc d :=
  f (t,x)-exactScore π t x

def approxUnclippedWeight (f : Query d → Euc d) (t delta : ℝ) (y : Euc d)
    (r : ℝ) (p : Euc d × (Euc d × Euc d)) : ℝ :=
  t⁻¹*⟪gaussianArcVelocity r p,
    approxPhysicalMean f t (gaussianArc r p)-approxPhysicalMean f (t+delta) y⟫

theorem approxClippedWeight_eq_clip (f : Query d → Euc d) (t delta B : ℝ)
    (y : Euc d) (r : ℝ) (p : Euc d × (Euc d × Euc d)) :
    approxClippedWeight f t delta B y r p =
      ClippingMean.clip B (approxUnclippedWeight f t delta y r p) := rfl

theorem physicalMean_error_eq (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (hπ : MemLp id 2 π) (f : Query d → Euc d) {t : ℝ} (ht : 0 < t) (x : Euc d) :
    approxPhysicalMean f t x-Dense.PhysicalChannel.posteriorMean π t x =
      t • physicalScoreError π f t x := by
  unfold approxPhysicalMean physicalScoreError
  rw [Dense.PhysicalChannel.exactScore_eq π hπ ht,smul_sub,smul_smul,
    mul_inv_cancel₀ ht.ne',one_smul]
  module

theorem measurable_physicalScoreError (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (hπ : MemLp id 2 π) {f : Query d → Euc d} (hf : Measurable f)
    {t : ℝ} (ht : 0 < t) : Measurable (physicalScoreError π f t) := by
  have hm := (Dense.PhysicalChannel.measurable_posteriorMean π).comp
    (show Measurable (fun x : Euc d => (t,x)) by fun_prop)
  have he : physicalScoreError π f t = fun x =>
      f (t,x)-t⁻¹ • (Dense.PhysicalChannel.posteriorMean π t x-x) := by
    funext x
    rw [physicalScoreError,Dense.PhysicalChannel.exactScore_eq π hπ ht]
  rw [he]
  exact (hf.comp (measurable_const.prodMk measurable_id)).sub
    ((hm.sub measurable_id).const_smul t⁻¹)

theorem approxUnclippedWeight_sub_ideal (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (hπ : MemLp id 2 π) (f : Query d → Euc d) {t delta : ℝ}
    (ht : 0 < t) (hd : 0 < delta) (y : Euc d) (r : ℝ)
    (p : Euc d × (Euc d × Euc d)) :
    approxUnclippedWeight f t delta y r p-idealWeight π t delta y r p =
      t⁻¹*⟪gaussianArcVelocity r p,
        t • physicalScoreError π f t (gaussianArc r p)-
          (t+delta) • physicalScoreError π f (t+delta) y⟫ := by
  rw [← physicalMean_error_eq π hπ f ht,← physicalMean_error_eq π hπ f (add_pos ht hd)]
  unfold approxUnclippedWeight idealWeight
  simp only [inner_sub_right]
  ring

theorem clip_sub_abs_le (B u w : ℝ) : |ClippingMean.clip B u-ClippingMean.clip B w| ≤ |u-w| := by
  have h : LipschitzWith 1 (ClippingMean.clip B) :=
    (LipschitzWith.id.const_min B).const_max (-B)
  simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using h.dist_le_mul u w

theorem clipped_difference_sq_le_min {B : ℝ} (hB : 0 ≤ B) (u w : ℝ) :
    (ClippingMean.clip B u-ClippingMean.clip B w)^2 ≤ min (4*B^2) ((u-w)^2) := by
  have hl := clip_sub_abs_le B u w
  have hb : |ClippingMean.clip B u-ClippingMean.clip B w| ≤ 2*B :=
    (abs_sub _ _).trans (by linarith [ClippingMean.abs_clip_le (w := u) hB,
      ClippingMean.abs_clip_le (w := w) hB])
  apply le_min
  · have hs := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 2*B)).mpr hb
    rw [sq_abs] at hs
    nlinarith
  · simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr hl

/-- Exact Gaussian second moment at a fixed position; no score moment is assumed. -/
theorem integral_inner_sq_arcGaussian {v : ℝ} (hv : 0 ≤ v) (a : Euc d) :
    (∫ z, ⟪z,a⟫^2 ∂arcGaussian 0 v) = v*‖a‖^2 := by
  rw [arcGaussian,integral_map (by fun_prop) (by fun_prop)]
  simp only [zero_add,real_inner_smul_left,mul_pow]
  rw [Real.sq_sqrt hv,integral_const_mul]
  have he : (fun z : Euc d => ⟪z,a⟫^2) = fun z => ⟪a,z⟫*⟪a,z⟫ := by
    funext z
    rw [real_inner_comm,pow_two]
  rw [he,SqrtDiffusion.Posterior.integral_inner_mul_inner_stdGaussian,
    real_inner_self_eq_norm_sq]

theorem integral_min_inner_sq_le {v t M : ℝ} (hv : 0 ≤ v) (hM : 0 ≤ M) (a : Euc d) :
    (∫ z, min M ((t⁻¹*⟪z,a⟫)^2) ∂arcGaussian 0 v) ≤
      min M ((v/t^2)*‖a‖^2) := by
  have hl2 := ((arcGaussian_memLp_two (0 : Euc d) v).inner_const a).const_mul t⁻¹
  have hi2 : Integrable (fun z : Euc d => (t⁻¹*⟪z,a⟫)^2) (arcGaussian 0 v) :=
    (memLp_two_iff_integrable_sq hl2.aestronglyMeasurable).mp hl2
  have hib : Integrable (fun z : Euc d => min M ((t⁻¹*⟪z,a⟫)^2)) (arcGaussian 0 v) := by
    apply integrable_of_abs_bounded _ (by fun_prop)
    intro z
    rw [abs_of_nonneg (le_min hM (sq_nonneg _))]
    exact min_le_left _ _
  apply le_min
  · simpa using integral_mono hib (integrable_const M) (fun z => min_le_left _ _)
  · have he : (∫ z, (t⁻¹*⟪z,a⟫)^2 ∂arcGaussian 0 v) = (v/t^2)*‖a‖^2 := by
      simp_rw [mul_pow]
      rw [integral_const_mul,integral_inner_sq_arcGaussian hv]
      ring
    rw [← he]
    exact integral_mono hib hi2 (fun z => min_le_right _ _)

def scoreValueTest (π : Measure (Euc d)) (f : Query d → Euc d) (t delta B : ℝ)
    (y x : Euc d) : ℝ :=
  min (4*B^2) (6*reverseVariance t delta*‖physicalScoreError π f t x‖^2+
    6*reverseVariance t delta*(t+delta)^2/t^2*‖physicalScoreError π f (t+delta) y‖^2)

theorem scoreValueTest_bounds (π : Measure (Euc d)) (f : Query d → Euc d)
    {t delta : ℝ} (ht : 0 < t) (hd : 0 < delta) (B : ℝ) (y x : Euc d) :
    0 ≤ scoreValueTest π f t delta B y x ∧ scoreValueTest π f t delta B y x ≤ 4*B^2 := by
  have hv := (reverseVariance_pos ht hd).le
  exact ⟨le_min (by positivity) (by positivity),min_le_left _ _⟩

theorem measurable_scoreValueTest (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (hπ : MemLp id 2 π) {f : Query d → Euc d} (hf : Measurable f)
    {t delta : ℝ} (ht : 0 < t) (hd : 0 < delta) (B : ℝ) :
    Measurable (Function.uncurry (scoreValueTest π f t delta B)) := by
  have hm : Measurable (fun p : Euc d × Euc d => physicalScoreError π f t p.2) :=
    (measurable_physicalScoreError π hπ hf ht).comp measurable_snd
  have hM : Measurable (fun p : Euc d × Euc d => physicalScoreError π f (t+delta) p.1) :=
    (measurable_physicalScoreError π hπ hf (add_pos ht hd)).comp measurable_fst
  exact measurable_const.min ((measurable_const.mul (hm.norm.pow_const 2)).add
    (measurable_const.mul (hM.norm.pow_const 2)))

theorem measurable_scoreValueTest_fixed (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (hπ : MemLp id 2 π) {f : Query d → Euc d} (hf : Measurable f)
    {t delta : ℝ} (ht : 0 < t) (_hd : 0 < delta) (B : ℝ) (y : Euc d) :
    Measurable (scoreValueTest π f t delta B y) := by
  have hm := measurable_physicalScoreError π hπ hf ht
  exact measurable_const.min ((measurable_const.mul (hm.norm.pow_const 2)).add measurable_const)

def clippedValueDifference (π : Measure (Euc d)) (f : Query d → Euc d)
    (t delta B : ℝ) (y : Euc d) (r : ℝ) (p : Euc d × (Euc d × Euc d)) : ℝ :=
  approxClippedWeight f t delta B y r p-ClippingMean.clip B (idealWeight π t delta y r p)

theorem measurable_clippedValueDifference_comp {Ω : Type*} [MeasurableSpace Ω]
    (π : Measure (Euc d)) [IsProbabilityMeasure π] {f : Query d → Euc d} (hf : Measurable f)
    (t delta B : ℝ) {y : Ω → Euc d} {r : Ω → ℝ} {p : Ω → Euc d × (Euc d × Euc d)}
    (hy : Measurable y) (hr : Measurable r) (hp : Measurable p) :
    Measurable (fun ω => clippedValueDifference π f t delta B (y ω) (r ω) (p ω)) := by
  have ha : Measurable (fun ω => gaussianArc (r ω) (p ω)) := by
    unfold gaussianArc arcA arcB arcTheta
    fun_prop
  have hv : Measurable (fun ω => gaussianArcVelocity (r ω) (p ω)) := by
    unfold gaussianArcVelocity arcADot arcBDot arcTheta
    fun_prop
  have hm := (Dense.PhysicalChannel.measurable_posteriorMean π).comp
    (show Measurable (fun ω => (t,gaussianArc (r ω) (p ω))) from measurable_const.prodMk ha)
  have hM := (Dense.PhysicalChannel.measurable_posteriorMean π).comp
    (show Measurable (fun ω => (t+delta,y ω)) from measurable_const.prodMk hy)
  exact (measurable_approxClippedWeight_comp hf t delta B hy hr hp).sub
    ((ClippingMean.measurable_clip B).comp (measurable_const.mul (hv.inner (hm.sub hM))))

theorem clippedValueDifference_abs_le (π : Measure (Euc d)) (f : Query d → Euc d)
    (t delta : ℝ) {B : ℝ} (hB : 0 ≤ B) (y : Euc d) (r : ℝ)
    (p : Euc d × (Euc d × Euc d)) : |clippedValueDifference π f t delta B y r p| ≤ 2*B :=
  (abs_sub _ _).trans (by linarith [approxClippedWeight_abs_le f t delta hB y r p,
    ClippingMean.abs_clip_le (w := idealWeight π t delta y r p) hB])

def scoreDifferenceTest (π : Measure (Euc d)) (f : Query d → Euc d)
    (t delta B : ℝ) (y : Euc d) (p : Euc d × Euc d) : ℝ :=
  min (4*B^2) ((t⁻¹*⟪p.2,t • physicalScoreError π f t p.1-
    (t+delta) • physicalScoreError π f (t+delta) y⟫)^2)

theorem measurable_scoreDifferenceTest (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (hπ : MemLp id 2 π) {f : Query d → Euc d} (hf : Measurable f)
    {t delta : ℝ} (ht : 0 < t) (_hd : 0 < delta) (B : ℝ) (y : Euc d) :
    Measurable (scoreDifferenceTest π f t delta B y) := by
  have hm : Measurable (fun p : Euc d × Euc d => t • physicalScoreError π f t p.1) :=
    ((measurable_physicalScoreError π hπ hf ht).comp measurable_fst).const_smul t
  exact measurable_const.min ((measurable_const.mul
    (measurable_snd.inner (hm.sub measurable_const))).pow_const 2)

theorem scoreDifferenceTest_bounds (π : Measure (Euc d)) (f : Query d → Euc d)
    (t delta B : ℝ) (y : Euc d) (p : Euc d × Euc d) :
    0 ≤ scoreDifferenceTest π f t delta B y p ∧ scoreDifferenceTest π f t delta B y p ≤ 4*B^2 :=
  ⟨le_min (by positivity) (sq_nonneg _),min_le_left _ _⟩

theorem scoreDifferenceTest_velocity_le (π : Measure (Euc d)) (f : Query d → Euc d)
    {t delta : ℝ} (ht : 0 < t) (hd : 0 < delta) (B : ℝ) (y z : Euc d) :
    (∫ V, scoreDifferenceTest π f t delta B y (z,V)
      ∂arcGaussian 0 (arcVariance*reverseVariance t delta)) ≤ scoreValueTest π f t delta B y z := by
  have hv := reverseVariance_pos ht hd
  have hT := add_pos ht hd
  have hcond := integral_min_inner_sq_le (t := t) (mul_nonneg arcVariance_pos.le hv.le)
    (show 0 ≤ 4*B^2 by positivity)
    (t • physicalScoreError π f t z-(t+delta) • physicalScoreError π f (t+delta) y)
  apply hcond.trans
  apply min_le_min_left
  have hn := norm_sub_le (t • physicalScoreError π f t z)
    ((t+delta) • physicalScoreError π f (t+delta) y)
  simp only [norm_smul,Real.norm_eq_abs,abs_of_pos ht,abs_of_pos hT] at hn
  have hs : ‖t • physicalScoreError π f t z-(t+delta) • physicalScoreError π f (t+delta) y‖^2 ≤
      2*t^2*‖physicalScoreError π f t z‖^2+
        2*(t+delta)^2*‖physicalScoreError π f (t+delta) y‖^2 := by
    nlinarith [norm_nonneg (t • physicalScoreError π f t z-
      (t+delta) • physicalScoreError π f (t+delta) y),
      sq_nonneg (t*‖physicalScoreError π f t z‖-(t+delta)*‖physicalScoreError π f (t+delta) y‖)]
  calc
    _ ≤ (3*reverseVariance t delta/t^2)*
        ‖t • physicalScoreError π f t z-(t+delta) • physicalScoreError π f (t+delta) y‖^2 := by
      gcongr
      exact arcVariance_le_three
    _ ≤ (3*reverseVariance t delta/t^2)*(2*t^2*‖physicalScoreError π f t z‖^2+
        2*(t+delta)^2*‖physicalScoreError π f (t+delta) y‖^2) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by field_simp; ring

theorem clippedValueDifference_sq_le (π : Measure (Euc d)) (f : Query d → Euc d)
    (t delta : ℝ) {B : ℝ} (hB : 0 ≤ B) (y : Euc d) (r : ℝ)
    (p : Euc d × (Euc d × Euc d)) : (clippedValueDifference π f t delta B y r p)^2 ≤ 4*B^2 := by
  have hs := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 2*B)).mpr
    (clippedValueDifference_abs_le π f t delta hB y r p)
  rw [sq_abs] at hs
  nlinarith

theorem clippedValueDifference_arc_le (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (hπ : MemLp id 2 π) {f : Query d → Euc d} (hf : Measurable f)
    {t delta v B : ℝ} (ht : 0 < t) (hd : 0 < delta) (hv : 0 < v)
    (hB : 0 ≤ B) (h y : Euc d) (r : ℝ) (hvar : v=reverseVariance t delta) :
    (∫ p, (clippedValueDifference π f t delta B y r p)^2 ∂arcTripleLaw h v) ≤
      ∫ z, scoreValueTest π f t delta B y z ∂arcGaussian h v := by
  have hD : Measurable (fun p : Euc d × (Euc d × Euc d) => clippedValueDifference π f t delta B y r p) :=
    measurable_clippedValueDifference_comp π hf t delta B measurable_const measurable_const measurable_id
  have hG : Measurable (fun p : Euc d × (Euc d × Euc d) =>
      (gaussianArc r p,gaussianArcVelocity r p)) := by
    unfold gaussianArc gaussianArcVelocity
    fun_prop
  have hF := measurable_scoreDifferenceTest π hπ hf ht hd B y
  have hiD : Integrable (fun p : Euc d × (Euc d × Euc d) =>
      (clippedValueDifference π f t delta B y r p)^2) (arcTripleLaw h v) := by
    apply integrable_of_abs_bounded _ (hD.pow_const 2)
    intro p
    rw [abs_of_nonneg (sq_nonneg _)]
    exact clippedValueDifference_sq_le π f t delta hB y r p
  have hb (p : Euc d × Euc d) : |scoreDifferenceTest π f t delta B y p| ≤ 4*B^2 := by
    rw [abs_of_nonneg (scoreDifferenceTest_bounds π f t delta B y p).1]
    exact (scoreDifferenceTest_bounds π f t delta B y p).2
  have hiF : Integrable (scoreDifferenceTest π f t delta B y)
      ((arcGaussian h v).prod (arcGaussian 0 (arcVariance*v))) := integrable_of_abs_bounded _ hF hb
  have hiFG := integrable_of_abs_bounded (arcTripleLaw h v) (hF.comp hG) (fun p => hb (gaussianArc r p,gaussianArcVelocity r p))
  calc
    _ ≤ ∫ p, scoreDifferenceTest π f t delta B y (gaussianArc r p,gaussianArcVelocity r p)
        ∂arcTripleLaw h v := by
      apply integral_mono hiD hiFG
      intro p
      have hs := clipped_difference_sq_le_min hB
        (approxUnclippedWeight f t delta y r p) (idealWeight π t delta y r p)
      rw [approxUnclippedWeight_sub_ideal π hπ f ht hd] at hs
      exact hs
    _ = ∫ p, scoreDifferenceTest π f t delta B y p
        ∂(arcGaussian h v).prod (arcGaussian 0 (arcVariance*v)) := by
      have he := integral_map (μ := arcTripleLaw h v) hG.aemeasurable hF.aestronglyMeasurable
      rw [gaussianArc_joint_law h hv r] at he
      exact he.symm
    _ = ∫ z, ∫ V, scoreDifferenceTest π f t delta B y (z,V)
        ∂arcGaussian 0 (arcVariance*v) ∂arcGaussian h v := integral_prod _ hiF
    _ ≤ _ := by
      have hTest : Measurable (scoreValueTest π f t delta B y) :=
        measurable_scoreValueTest_fixed π hπ hf ht hd B y
      have hTestBound (z : Euc d) : |scoreValueTest π f t delta B y z| ≤ 4*B^2 := by
        rw [abs_of_nonneg (scoreValueTest_bounds π f ht hd B y z).1]
        exact (scoreValueTest_bounds π f ht hd B y z).2
      have hiTest : Integrable (scoreValueTest π f t delta B y) (arcGaussian h v) :=
        integrable_of_abs_bounded (arcGaussian h v) hTest hTestBound
      apply integral_mono hiF.integral_prod_left hiTest
      intro z
      rw [hvar]
      exact scoreDifferenceTest_velocity_le π f ht hd B y z

theorem squared_integral_le_integral_square_of_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {g : Ω → ℝ} (hg : Measurable g)
    {C : ℝ} (hb : ∀ x, |g x| ≤ C) : (∫ x, g x ∂μ)^2 ≤ ∫ x, (g x)^2 ∂μ := by
  have h2 : MemLp g 2 μ := MemLp.of_bound hg.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hb x)
  have hs := SqrtDiffusion.Probability.integral_mul_sq_le_integral_sq_mul_integral_sq
    μ (fun _ => 1) g (memLp_const 1) h2
  simpa only [one_mul,one_pow,integral_const,probReal_univ,one_smul] using hs

/-- Bounded score-value comparison with both genuine Gaussian-density transfers. -/
theorem approxPotential_score_value_le (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (hπ : MemLp id 2 π) {f : Query d → Euc d} (hf : Measurable f)
    {t delta B : ℝ} (ht : 0 < t) (hd : 0 < delta) (hB : 0 ≤ B) (y : Euc d) :
    (∫ x, (approxPotential f t delta B y (idealCenter π t delta y) x-
      idealClippedPotential π t delta B y x)^2 ∂idealClippedKernel π t delta B y) ≤
      Real.exp (4*B)*(∫ z, scoreValueTest π f t delta B y z ∂idealClippedKernel π t delta B y) := by
  let v := reverseVariance t delta
  let h := idealCenter π t delta y
  let q := arcGaussian h v
  let a := idealRowSeedLaw h v
  let ν := idealClippedKernel π t delta B y
  let h0 := idealClippedPotential π t delta B y
  let F : (Euc d × IdealRowSeed d) → ℝ := fun p =>
    (clippedValueDifference π f t delta B y p.2.1 (p.1,p.2.2))^2
  let J : Euc d → ℝ := fun x => ∫ s, F (x,s) ∂a
  have hF : Measurable F := (measurable_clippedValueDifference_comp π hf t delta B
    measurable_const (measurable_fst.comp measurable_snd)
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).pow_const 2
  have hF0 (p : Euc d × IdealRowSeed d) : 0 ≤ F p := sq_nonneg _
  have hFb (p : Euc d × IdealRowSeed d) : F p ≤ 4*B^2 :=
    clippedValueDifference_sq_le π f t delta hB y p.2.1 (p.1,p.2.2)
  have hFi (μ : Measure (Euc d × IdealRowSeed d)) [IsProbabilityMeasure μ] : Integrable F μ :=
    integrable_of_abs_bounded μ hF (fun p => by rw [abs_of_nonneg (hF0 p)]; exact hFb p)
  have hJm : Measurable J := hF.stronglyMeasurable.integral_prod_right'.measurable
  have hJ0 (x : Euc d) : 0 ≤ J x := integral_nonneg (fun s => hF0 (x,s))
  have hJb (x : Euc d) : J x ≤ 4*B^2 := by
    have hi : Integrable (fun s => F (x,s)) a := integrable_of_abs_bounded _
      (hF.comp (measurable_const.prodMk measurable_id))
      (fun s => by rw [abs_of_nonneg (hF0 (x,s))]; exact hFb (x,s))
    simpa using integral_mono hi (integrable_const (4*B^2)) (fun s => hFb (x,s))
  have hJi (μ : Measure (Euc d)) [IsProbabilityMeasure μ] : Integrable J μ :=
    integrable_of_abs_bounded μ hJm (fun x => by rw [abs_of_nonneg (hJ0 x)]; exact hJb x)
  have hh0 : Measurable h0 := (measurable_idealClippedPotential π hπ ht hd B).comp
    (show Measurable (fun x : Euc d => (y,x)) from measurable_const.prodMk measurable_id)
  have hh0b : ∀ x, |h0 x| ≤ B := idealClippedPotential_bound π ht hB y
  have hν : ν=q.tilted h0 := idealClippedKernel_apply π hπ ht hd B y
  let := idealClippedKernel_isMarkov π hπ ht hd hB
  have hgm : Measurable (scoreValueTest π f t delta B y) :=
    measurable_scoreValueTest_fixed π hπ hf ht hd B y
  have hgb (x : Euc d) : |scoreValueTest π f t delta B y x| ≤ 4*B^2 := by
    rw [abs_of_nonneg (scoreValueTest_bounds π f ht hd B y x).1]
    exact (scoreValueTest_bounds π f ht hd B y x).2
  have hgi : Integrable (scoreValueTest π f t delta B y) ν := integrable_of_abs_bounded _ hgm hgb
  have hpoint (x : Euc d) : (approxPotential f t delta B y h x-h0 x)^2 ≤ J x := by
    have hDm : Measurable (fun s : IdealRowSeed d => clippedValueDifference π f t delta B y s.1 (x,s.2)) :=
      measurable_clippedValueDifference_comp π hf t delta B measurable_const measurable_fst
        (measurable_const.prodMk measurable_snd)
    have hDi := integrable_of_abs_bounded a hDm
      (fun s => clippedValueDifference_abs_le π f t delta hB y s.1 (x,s.2))
    have hAi := approxClippedWeight_integrable hf t delta hB y h x
    have hIi : Integrable (fun s : IdealRowSeed d => ClippingMean.clip B (idealEstimatorWeight π t delta ((y,x),s))) a :=
      integrable_of_abs_bounded a ((ClippingMean.measurable_clip B).comp
        ((measurable_idealEstimatorWeight π t delta).comp
          (show Measurable (fun s : IdealRowSeed d => ((y,x),s)) by fun_prop)))
        (fun s => ClippingMean.abs_clip_le (w := idealEstimatorWeight π t delta ((y,x),s)) hB)
    have he : approxPotential f t delta B y h x-h0 x =
        ∫ s, clippedValueDifference π f t delta B y s.1 (x,s.2) ∂a := by
      change (∫ s, approxClippedWeight f t delta B y s.1 (x,s.2) ∂a)-
        (∫ s, ClippingMean.clip B (idealEstimatorWeight π t delta ((y,x),s)) ∂a) = _
      rw [← integral_sub hAi hIi]
      rfl
    rw [he]
    exact squared_integral_le_integral_square_of_bound a hDm
      (fun s => clippedValueDifference_abs_le π f t delta hB y s.1 (x,s.2))
  have hPJm : Measurable (fun x => (approxPotential f t delta B y h x-h0 x)^2) :=
    (((measurable_approxPotential hf t delta B).comp
      (show Measurable (fun x : Euc d => (y,(h,x))) by fun_prop)).sub hh0).pow_const 2
  have hPJi : Integrable (fun x => (approxPotential f t delta B y h x-h0 x)^2) ν := by
    apply integrable_of_abs_bounded ν hPJm
    intro x
    rw [abs_of_nonneg (sq_nonneg _)]
    exact (hpoint x).trans (hJb x)
  have htransfer := ClippingMean.clipped_density_transfer q h0 J hh0 hJm hJ0 (hJi q) B
    (fun x => (abs_le.mp (hh0b x)).2) (bounded_exp_normalizer q hh0 hh0b).1
  have hGaussian : (∫ x, J x ∂q) ≤ ∫ z, scoreValueTest π f t delta B y z ∂q := by
    calc
      _ = ∫ p, F p ∂q.prod a := (integral_prod _ (hFi (q.prod a))).symm
      _ = ∫ p : ℝ × (Euc d × (Euc d × Euc d)),
          (clippedValueDifference π f t delta B y p.1 p.2)^2
          ∂PoissonRejection.unitUniform.prod (arcTripleLaw h v) :=
        integral_swap_first_two_bounded _ _ _ hF
          (fun p => by rw [abs_of_nonneg (hF0 p)]; exact hFb p)
      _ = ∫ r, ∫ p, (clippedValueDifference π f t delta B y r p)^2
          ∂arcTripleLaw h v ∂PoissonRejection.unitUniform := by
        apply integral_prod
        apply integrable_of_abs_bounded _
          ((measurable_clippedValueDifference_comp π hf t delta B measurable_const
            measurable_fst measurable_snd).pow_const 2)
        intro p
        rw [abs_of_nonneg (sq_nonneg _)]
        exact clippedValueDifference_sq_le π f t delta hB y p.1 p.2
      _ ≤ ∫ _ : ℝ, (∫ z, scoreValueTest π f t delta B y z ∂q) ∂PoissonRejection.unitUniform := by
        apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun r => integral_nonneg fun p => sq_nonneg _)
          (integrable_const _)
        exact Filter.Eventually.of_forall fun r =>
          clippedValueDifference_arc_le π hπ hf ht hd (reverseVariance_pos ht hd) hB h y r rfl
      _ = _ := by simp
  have hinverse := integral_base_le_exp_mul_tilt q hh0 hB hh0b hgm
    (fun x => (scoreValueTest_bounds π f ht hd B y x).1) (by rwa [← hν])
  calc
    _ ≤ ∫ x, J x ∂ν := integral_mono hPJi (hJi ν) hpoint
    _ ≤ Real.exp (2*B)*(∫ x, J x ∂q) := by rw [hν]; exact htransfer.2
    _ ≤ Real.exp (2*B)*(∫ z, scoreValueTest π f t delta B y z ∂q) :=
      mul_le_mul_of_nonneg_left hGaussian (Real.exp_pos _).le
    _ ≤ Real.exp (2*B)*(Real.exp (2*B)*(∫ z, scoreValueTest π f t delta B y z ∂ν)) :=
      mul_le_mul_of_nonneg_left (by rw [hν]; exact hinverse.2) (Real.exp_pos _).le
    _ = _ := by rw [← mul_assoc,← Real.exp_add]; congr 2; ring

end DiffusionLower.Backup
