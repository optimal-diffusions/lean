import DiffusionLower.Dense.Oracle
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Actual dilation and padding of local Gaussian experiments

Source: `lem:common-embedding`. Coordinate maps and all transported channel
laws are constructed from the literal Euclidean prior and Gaussian noise.
-/

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ENNReal NNReal BigOperators RealInnerProductSpace

namespace DiffusionLower.Dense
noncomputable section

private def paddingLinear {m d : ℕ} (hmd : m ≤ d) : Euc m →ₗ[ℝ] Euc d :=
  (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.constr ℝ
    (fun i => EuclideanSpace.basisFun (Fin d) ℝ (Fin.castLE hmd i))

private theorem paddingLinear_orthonormal {m d : ℕ} (hmd : m ≤ d) :
    Orthonormal ℝ (paddingLinear hmd ∘ (EuclideanSpace.basisFun (Fin m) ℝ).toBasis) := by
  have h := (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.comp
    (Fin.castLE hmd) (Fin.castLE_injective hmd)
  convert h using 1
  funext i
  simp [paddingLinear]

/-- Canonical zero padding into the first `m` ambient coordinates. -/
def padding {m d : ℕ} (hmd : m ≤ d) : Euc m →ₗᵢ[ℝ] Euc d :=
  (paddingLinear hmd).isometryOfOrthonormal (v := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis)
    (EuclideanSpace.basisFun (Fin m) ℝ).orthonormal (paddingLinear_orthonormal hmd)

/-- The actual first-coordinate projection, defined as the padding adjoint. -/
def projection {m d : ℕ} (hmd : m ≤ d) : Euc d →L[ℝ] Euc m :=
  (padding hmd).toContinuousLinearMap.adjoint

theorem norm_padding {m d : ℕ} (hmd : m ≤ d) (y : Euc m) : ‖padding hmd y‖ = ‖y‖ :=
  (padding hmd).norm_map y

theorem padding_basis {m d : ℕ} (hmd : m ≤ d) (i : Fin m) :
    padding hmd (EuclideanSpace.basisFun (Fin m) ℝ i) =
      EuclideanSpace.basisFun (Fin d) ℝ (Fin.castLE hmd i) := by
  change paddingLinear hmd ((EuclideanSpace.basisFun (Fin m) ℝ).toBasis i) = _
  simp [paddingLinear]

theorem projection_apply {m d : ℕ} (hmd : m ≤ d) (x : Euc d) (i : Fin m) :
    projection hmd x i = x (Fin.castLE hmd i) := by
  rw [← EuclideanSpace.basisFun_inner (𝕜 := ℝ) (ι := Fin m) (projection hmd x) i]
  change inner ℝ (EuclideanSpace.basisFun (Fin m) ℝ i)
    ((padding hmd).toContinuousLinearMap.adjoint x) = _
  rw [ContinuousLinearMap.adjoint_inner_right]
  change inner ℝ (padding hmd (EuclideanSpace.basisFun (Fin m) ℝ i)) x = _
  rw [padding_basis, EuclideanSpace.basisFun_inner]

@[simp] theorem projection_padding {m d : ℕ} (hmd : m ≤ d) (y : Euc m) :
    projection hmd (padding hmd y) = y := by
  have h := congrArg (fun A : Euc m →L[ℝ] Euc m => A y) (padding hmd).adjoint_comp_self
  exact h

theorem inner_padding_projection {m d : ℕ} (hmd : m ≤ d) (y : Euc m) (x : Euc d) :
    inner ℝ (padding hmd y) x = inner ℝ y (projection hmd x) :=
  ((padding hmd).toContinuousLinearMap.adjoint_inner_right y x).symm

/-- The perpendicular Gaussian likelihood is independent of the local data. -/
theorem norm_sub_padding_sq {m d : ℕ} (hmd : m ≤ d) (lambda : ℝ)
    (x : Euc d) (y : Euc m) :
    ‖x - lambda • padding hmd y‖ ^ 2 =
      ‖projection hmd x - lambda • y‖ ^ 2 + ‖x - padding hmd (projection hmd x)‖ ^ 2 := by
  simp only [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_right, norm_padding]
  have hself : inner ℝ x (padding hmd (projection hmd x)) = ‖projection hmd x‖ ^ 2 := by
    rw [real_inner_comm, inner_padding_projection, real_inner_self_eq_norm_sq]
  have hxy : inner ℝ x (padding hmd y) = inner ℝ (projection hmd x) y := by
    calc
      _ = inner ℝ (padding hmd y) x := real_inner_comm _ _
      _ = inner ℝ y (projection hmd x) := inner_padding_projection hmd y x
      _ = _ := real_inner_comm _ _
  rw [hself, hxy]
  ring

/-- The actual standard Gaussian projected onto its first coordinates. -/
theorem stdGaussian_map_projection {m d : ℕ} (hmd : m ≤ d) :
    (stdGaussian (Euc d)).map (projection hmd) = stdGaussian (Euc m) := by
  apply Measure.ext_of_charFunDual
  funext L
  let v : Euc m := (toDual ℝ (Euc m)).symm L
  have hv : (toDual ℝ (Euc m)) v = L := (toDual ℝ (Euc m)).apply_symm_apply L
  have hcomp : L.comp (projection hmd) = (toDual ℝ (Euc d)) (padding hmd v) := by
    ext x
    rw [← hv]
    simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
      inner_padding_projection]
  have hn : ‖L.comp (projection hmd)‖ = ‖L‖ := by
    rw [hcomp, (toDual ℝ (Euc d)).norm_map, norm_padding]
    exact (toDual ℝ (Euc m)).symm.norm_map L
  rw [charFunDual_map, charFunDual_stdGaussian, charFunDual_stdGaussian, hn]

/-- The literal prior dilated and padded into the ambient coordinates. -/
def embeddedPrior {m d : ℕ} (hmd : m ≤ d) (lambda : ℝ) (ν : Measure (Euc m)) :
    Measure (Euc d) := ν.map (fun y => lambda • padding hmd y)

def localPoint {m d : ℕ} (hmd : m ≤ d) (lambda : ℝ) (x : Euc d) : Euc m :=
  lambda⁻¹ • projection hmd x

def localVariance (lambda t : ℝ) : ℝ := t / lambda ^ 2

theorem measurable_localPoint {m d : ℕ} (hmd : m ≤ d) (lambda : ℝ) :
    Measurable (localPoint hmd lambda) :=
  (projection hmd).measurable.const_smul lambda⁻¹

theorem isProbabilityMeasure_embeddedPrior {m d : ℕ} (hmd : m ≤ d) (lambda : ℝ)
    (ν : Measure (Euc m)) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (embeddedPrior hmd lambda ν) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

theorem localVariance_pos {lambda t : ℝ} (hlambda : 0 < lambda) (ht : 0 < t) :
    0 < localVariance lambda t := div_pos ht (sq_pos_of_pos hlambda)

/-- The actual ambient noisy observation projects to the actual local noisy law. -/
theorem smoothed_map_localPoint {m d : ℕ} (hmd : m ≤ d)
    {lambda t : ℝ} (hlambda : 0 < lambda) (ht : 0 < t)
    (ν : Measure (Euc m)) [IsProbabilityMeasure ν] :
    (smoothed (embeddedPrior hmd lambda ν) t).map (localPoint hmd lambda) =
      smoothed ν (localVariance lambda t) := by
  have hA : Measurable (fun y : Euc m => lambda • padding hmd y) := by fun_prop
  have hprodA : (embeddedPrior hmd lambda ν).prod (stdGaussian (Euc d)) =
      (ν.prod (stdGaussian (Euc d))).map
        (Prod.map (fun y : Euc m => lambda • padding hmd y) id) := by
    simpa only [embeddedPrior, Measure.map_id] using
      (Measure.map_prod_map ν (stdGaussian (Euc d)) hA measurable_id)
  have hprodP : ν.prod (stdGaussian (Euc m)) =
      (ν.prod (stdGaussian (Euc d))).map (Prod.map id (projection hmd)) := by
    rw [← stdGaussian_map_projection hmd]
    simpa only [Measure.map_id] using
      (Measure.map_prod_map ν (stdGaussian (Euc d)) measurable_id (projection hmd).measurable)
  rw [smoothed, hprodA, Measure.map_map (measurable_localPoint hmd lambda) (by fun_prop),
    Measure.map_map ((measurable_localPoint hmd lambda).comp (by fun_prop)) (by fun_prop), smoothed, hprodP,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext p
  have hsqrt : Real.sqrt (localVariance lambda t) = Real.sqrt t / lambda := by
    rw [localVariance, Real.sqrt_div ht.le, Real.sqrt_sq hlambda.le]
  change lambda⁻¹ • projection hmd (lambda • padding hmd p.1 + Real.sqrt t • p.2) =
    p.1 + Real.sqrt (localVariance lambda t) • projection hmd p.2
  simp only [map_add, map_smul, projection_padding, smul_add, smul_smul,
    inv_mul_cancel₀ hlambda.ne', one_smul, hsqrt]
  rw [div_eq_mul_inv, mul_comm (Real.sqrt t)]

private def physicalLikelihood {m : ℕ} (t : ℝ) (x y : Euc m) : ℝ :=
  Real.exp (-‖x - y‖ ^ 2 / (2 * t))

private theorem integrable_physicalLikelihood {m : ℕ} (ν : Measure (Euc m))
    [IsProbabilityMeasure ν] {t : ℝ} (ht : 0 < t) (x : Euc m) :
    Integrable (physicalLikelihood t x) ν := by
  apply (integrable_const (1 : ℝ)).mono' (by unfold physicalLikelihood; fun_prop)
  filter_upwards [] with y
  change ‖Real.exp (-‖x - y‖ ^ 2 / (2 * t))‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))

private theorem physicalNormalizer_pos {m : ℕ} (ν : Measure (Euc m))
    [IsProbabilityMeasure ν] {t : ℝ} (ht : 0 < t) (x : Euc m) :
    0 < ∫ y, physicalLikelihood t x y ∂ν :=
  integral_exp_pos (integrable_physicalLikelihood ν ht x)

private theorem posterior_eq_physicalLikelihood {m : ℕ} (ν : Measure (Euc m))
    {t : ℝ} (ht : 0 < t) (x : Euc m) :
    PhysicalChannel.posterior ν t x = ν.withDensity (fun y =>
      ENNReal.ofReal (physicalLikelihood t x y / ∫ z, physicalLikelihood t x z ∂ν)) := by
  have he : (fun y : Euc m => -‖(Real.sqrt t)⁻¹ • x - (Real.sqrt t)⁻¹ • y‖ ^ 2 / 2) =
      fun y : Euc m => -‖x - y‖ ^ 2 / (2 * t) := by
    funext y
    rw [← smul_sub, norm_smul]
    simp only [Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, Real.sq_sqrt ht.le]
    field_simp
  unfold PhysicalChannel.posterior SqrtDiffusion.Channel.quadraticTilt Measure.tilted
  rw [he]
  rfl

private theorem physicalLikelihood_embedded {m d : ℕ} (hmd : m ≤ d)
    {lambda t : ℝ} (hlambda : 0 < lambda) (ht : 0 < t) (x : Euc d) (y : Euc m) :
    physicalLikelihood t x (lambda • padding hmd y) =
      Real.exp (-‖x - padding hmd (projection hmd x)‖ ^ 2 / (2 * t)) *
        physicalLikelihood (localVariance lambda t) (localPoint hmd lambda x) y := by
  have hnorm : ‖projection hmd x - lambda • y‖ ^ 2 =
      lambda ^ 2 * ‖localPoint hmd lambda x - y‖ ^ 2 := by
    have he : projection hmd x - lambda • y = lambda • (localPoint hmd lambda x - y) := by
      simp only [localPoint, smul_sub, smul_smul, mul_inv_cancel₀ hlambda.ne', one_smul]
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos hlambda, mul_pow]
  unfold physicalLikelihood
  rw [norm_sub_padding_sq hmd lambda x y, hnorm, ← Real.exp_add]
  congr 1
  unfold localVariance
  field_simp
  ring

/-- The perpendicular factor cancels from the actual normalized posterior. -/
theorem posterior_embeddedPrior {m d : ℕ} (hmd : m ≤ d)
    {lambda t : ℝ} (hlambda : 0 < lambda) (ht : 0 < t)
    (ν : Measure (Euc m)) [IsProbabilityMeasure ν] (x : Euc d) :
    PhysicalChannel.posterior (embeddedPrior hmd lambda ν) t x =
      (PhysicalChannel.posterior ν (localVariance lambda t) (localPoint hmd lambda x)).map
        (fun y => lambda • padding hmd y) := by
  have hp := isProbabilityMeasure_embeddedPrior hmd lambda ν
  have hA : Measurable (fun y : Euc m => lambda • padding hmd y) := by fun_prop
  have hlocal := localVariance_pos hlambda ht
  have _hi := integrable_physicalLikelihood (embeddedPrior hmd lambda ν) ht x
  have _hl := integrable_physicalLikelihood ν hlocal (localPoint hmd lambda x)
  have hN : (∫ z, physicalLikelihood t x z ∂embeddedPrior hmd lambda ν) =
      Real.exp (-‖x - padding hmd (projection hmd x)‖ ^ 2 / (2 * t)) *
        ∫ y, physicalLikelihood (localVariance lambda t) (localPoint hmd lambda x) y ∂ν := by
    rw [embeddedPrior, integral_map hA.aemeasurable
      (show AEStronglyMeasurable (physicalLikelihood t x) (ν.map (fun y => lambda • padding hmd y)) from
        (show Measurable (physicalLikelihood t x) from by unfold physicalLikelihood; fun_prop).aestronglyMeasurable)]
    simp_rw [physicalLikelihood_embedded hmd hlambda ht]
    rw [integral_const_mul]
  rw [posterior_eq_physicalLikelihood _ ht, posterior_eq_physicalLikelihood _ hlocal]
  ext s hs
  rw [withDensity_apply _ hs, Measure.map_apply hA hs, withDensity_apply _ (hA hs)]
  rw [embeddedPrior, setLIntegral_map hs (by unfold physicalLikelihood; fun_prop) hA]
  apply setLIntegral_congr_fun (hA hs)
  intro y _
  dsimp only
  dsimp only [embeddedPrior] at hN
  rw [physicalLikelihood_embedded hmd hlambda ht, hN]
  congr 1
  field_simp [(Real.exp_pos (-‖x - padding hmd (projection hmd x)‖ ^ 2 / (2 * t))).ne',
    (physicalNormalizer_pos ν hlocal (localPoint hmd lambda x)).ne']

theorem memLp_id_embeddedPrior {m d : ℕ} (hmd : m ≤ d) (lambda : ℝ)
    (ν : Measure (Euc m)) (hν : MemLp id 2 ν) :
    MemLp id 2 (embeddedPrior hmd lambda ν) := by
  rw [embeddedPrior, memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)]
  exact (hν.const_smul lambda).congr_norm (by fun_prop)
    (Filter.Eventually.of_forall fun y => by simp only [Pi.smul_apply, Function.comp_apply, id_eq, norm_smul, norm_padding])

theorem memLp_id_physicalPosterior {m : ℕ} (ν : Measure (Euc m)) [IsProbabilityMeasure ν]
    (hν : MemLp id 2 ν) {t : ℝ} (ht : 0 < t) (x : Euc m) :
    MemLp id 2 (PhysicalChannel.posterior ν t x) := by
  let a : ℝ := (Real.sqrt t)⁻¹
  have ha : 0 < a := inv_pos.mpr (Real.sqrt_pos.mpr ht)
  have heq : PhysicalChannel.posterior ν t x =
      SqrtDiffusion.Channel.posterior ν (Real.log a) (a • x) := by
    simp only [PhysicalChannel.posterior, SqrtDiffusion.Channel.posterior,
      SqrtDiffusion.Channel.scaledPosterior_apply, Real.exp_log ha]
    rfl
  rw [heq]
  exact SqrtDiffusion.Channel.memLp_posterior ν _ _ hν

/-- Actual posterior means transport through the genuine padded data map. -/
theorem posteriorMean_embeddedPrior {m d : ℕ} (hmd : m ≤ d)
    {lambda t : ℝ} (hlambda : 0 < lambda) (ht : 0 < t)
    (ν : Measure (Euc m)) [IsProbabilityMeasure ν] (hν : MemLp id 2 ν) (x : Euc d) :
    PhysicalChannel.posteriorMean (embeddedPrior hmd lambda ν) t x =
      lambda • padding hmd (PhysicalChannel.posteriorMean ν (localVariance lambda t)
        (localPoint hmd lambda x)) := by
  have hp := isProbabilityMeasure_embeddedPrior hmd lambda ν
  have hpa := PhysicalChannel.isProbabilityMeasure_posterior (embeddedPrior hmd lambda ν) t x
  have hpl := PhysicalChannel.isProbabilityMeasure_posterior ν (localVariance lambda t) (localPoint hmd lambda x)
  have _hambient := (memLp_id_physicalPosterior _ (memLp_id_embeddedPrior hmd lambda ν hν) ht x).integrable
    (by norm_num)
  have hi := (memLp_id_physicalPosterior ν hν (localVariance_pos hlambda ht)
    (localPoint hmd lambda x)).integrable (by norm_num)
  rw [PhysicalChannel.posteriorMean, posterior_embeddedPrior hmd hlambda ht ν x,
    integral_map (by fun_prop) (by fun_prop), integral_smul]
  congr 1
  exact (padding hmd).toContinuousLinearMap.integral_comp_comm hi

/-- The exact ambient score, including the perpendicular Gaussian component. -/
theorem exactScore_embeddedPrior {m d : ℕ} (hmd : m ≤ d)
    {lambda t : ℝ} (hlambda : 0 < lambda) (ht : 0 < t)
    (ν : Measure (Euc m)) [IsProbabilityMeasure ν] (hν : MemLp id 2 ν) (x : Euc d) :
    exactScore (embeddedPrior hmd lambda ν) t x =
      lambda⁻¹ • padding hmd (exactScore ν (localVariance lambda t) (localPoint hmd lambda x)) -
        t⁻¹ • (x - padding hmd (projection hmd x)) := by
  have hp := isProbabilityMeasure_embeddedPrior hmd lambda ν
  rw [PhysicalChannel.exactScore_eq _ (memLp_id_embeddedPrior hmd lambda ν hν) ht,
    posteriorMean_embeddedPrior hmd hlambda ht ν hν x,
    PhysicalChannel.exactScore_eq _ hν (localVariance_pos hlambda ht)]
  simp only [localVariance, localPoint, map_sub, map_smul, smul_sub, smul_smul]
  have hcoef : lambda⁻¹ * (t / lambda ^ 2)⁻¹ = t⁻¹ * lambda := by
    field_simp
  have hcancel : lambda⁻¹ * ((t / lambda ^ 2)⁻¹ * lambda⁻¹) = t⁻¹ := by
    field_simp
  rw [hcoef, hcancel]
  module

/-- The source ambient field, with its exact perpendicular Gaussian score. -/
def embeddedField {m d : ℕ} (hmd : m ≤ d) (lambda : ℝ) (s : Field m) : Field d :=
  fun t x => if 0 < t then
    lambda⁻¹ • padding hmd (s (localVariance lambda t) (localPoint hmd lambda x)) -
      t⁻¹ • (x - padding hmd (projection hmd x)) else 0

theorem embeddedField_nonpos {m d : ℕ} (hmd : m ≤ d) (lambda : ℝ)
    (s : Field m) {t : ℝ} (ht : t ≤ 0) (x : Euc d) :
    embeddedField hmd lambda s t x = 0 := by
  simp [embeddedField, not_lt.mpr ht]

/-- Joint Borel measurability, including a measurable random book parameter. -/
theorem embeddedField_joint_measurable {B : Type*} [MeasurableSpace B]
    {m d : ℕ} (hmd : m ≤ d) (lambda : ℝ) (s : B → Field m)
    (hs : Measurable (fun p : B × Query m => s p.1 p.2.1 p.2.2)) :
    Measurable (fun p : B × Query d => embeddedField hmd lambda (s p.1) p.2.1 p.2.2) := by
  have hq : Measurable (fun p : B × Query d =>
      (p.1, (localVariance lambda p.2.1, localPoint hmd lambda p.2.2))) :=
    measurable_fst.prodMk ((measurable_fst.comp measurable_snd).div_const _ |>.prodMk
      ((measurable_localPoint hmd lambda).comp (measurable_snd.comp measurable_snd)))
  have hlocal := hs.comp hq
  have hpad := (padding hmd).continuous.measurable.comp hlocal
  unfold embeddedField
  apply Measurable.ite (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd))
  · exact (hpad.const_smul (lambda⁻¹ : ℝ)).sub
      (((measurable_fst.comp measurable_snd).inv).smul
        ((measurable_snd.comp measurable_snd).sub
          ((padding hmd).continuous.measurable.comp
            ((projection hmd).measurable.comp (measurable_snd.comp measurable_snd)))))
  · exact measurable_const

theorem measurable_embeddedField {m d : ℕ} (hmd : m ≤ d) (lambda : ℝ) (s : Field m)
    (hs : Measurable s.onQueries) : Measurable (embeddedField hmd lambda s).onQueries := by
  have h := embeddedField_joint_measurable hmd lambda (fun _ : Unit => s)
    (hs.comp measurable_snd)
  exact h.comp ((measurable_const : Measurable (fun _ : Query d => ())).prodMk measurable_id)

theorem embeddedField_error {m d : ℕ} (hmd : m ≤ d)
    {lambda t : ℝ} (hlambda : 0 < lambda) (ht : 0 < t)
    (ν : Measure (Euc m)) [IsProbabilityMeasure ν] (hν : MemLp id 2 ν)
    (s : Field m) (x : Euc d) :
    embeddedField hmd lambda s t x - exactScore (embeddedPrior hmd lambda ν) t x =
      lambda⁻¹ • padding hmd (s (localVariance lambda t) (localPoint hmd lambda x) -
        exactScore ν (localVariance lambda t) (localPoint hmd lambda x)) := by
  rw [embeddedField, ite_eq_left ht, exactScore_embeddedPrior hmd hlambda ht ν hν x,
    map_sub, smul_sub]
  module

private theorem measurable_exactScore_at {m : ℕ} (ν : Measure (Euc m))
    [IsProbabilityMeasure ν] (hν : MemLp id 2 ν) {t : ℝ} (ht : 0 < t) :
    Measurable (exactScore ν t) := by
  have hm := (PhysicalChannel.measurable_posteriorMean ν).comp
    (measurable_const.prodMk measurable_id : Measurable (fun x : Euc m => (t,x)))
  have he : exactScore ν t = fun x => t⁻¹ • (PhysicalChannel.posteriorMean ν t x - x) := by
    funext x
    exact PhysicalChannel.exactScore_eq ν hν ht x
  rw [he]
  exact (hm.sub measurable_id).const_smul (t⁻¹ : ℝ)

/-- Normalized score energy is invariant, including infinite energies. -/
theorem embeddedField_energy_identity {m d : ℕ} (hmd : m ≤ d)
    {lambda t : ℝ} (hlambda : 0 < lambda) (ht : 0 < t)
    (ν : Measure (Euc m)) [IsProbabilityMeasure ν] (hν : MemLp id 2 ν)
    (s : Field m) (hs : Measurable s.onQueries) :
    ENNReal.ofReal t * (∫⁻ x, ENNReal.ofReal
      (‖embeddedField hmd lambda s t x - exactScore (embeddedPrior hmd lambda ν) t x‖ ^ 2)
      ∂smoothed (embeddedPrior hmd lambda ν) t) =
    ENNReal.ofReal (localVariance lambda t) * (∫⁻ z, ENNReal.ofReal
      (‖s (localVariance lambda t) z - exactScore ν (localVariance lambda t) z‖ ^ 2)
      ∂smoothed ν (localVariance lambda t)) := by
  have hlocal := localVariance_pos hlambda ht
  have hf : Measurable (fun z : Euc m => ENNReal.ofReal
      (‖s (localVariance lambda t) z - exactScore ν (localVariance lambda t) z‖ ^ 2)) := by
    exact (((hs.comp (measurable_const.prodMk measurable_id)).sub
      (measurable_exactScore_at ν hν hlocal)).norm.pow_const 2).ennreal_ofReal
  have he : (∫⁻ x, ENNReal.ofReal
      (‖embeddedField hmd lambda s t x - exactScore (embeddedPrior hmd lambda ν) t x‖ ^ 2)
      ∂smoothed (embeddedPrior hmd lambda ν) t) =
      ENNReal.ofReal ((lambda ^ 2)⁻¹) * ∫⁻ z, ENNReal.ofReal
      (‖s (localVariance lambda t) z - exactScore ν (localVariance lambda t) z‖ ^ 2)
      ∂smoothed ν (localVariance lambda t) := by
    rw [← smoothed_map_localPoint hmd hlambda ht ν,
      lintegral_map hf (measurable_localPoint hmd lambda)]
    rw [← lintegral_const_mul' _ _ (by simp : ENNReal.ofReal ((lambda ^ 2)⁻¹) ≠ ⊤)]
    apply lintegral_congr
    intro x
    rw [embeddedField_error hmd hlambda ht ν hν s x, norm_smul, norm_padding,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlambda), mul_pow, inv_pow,
      ENNReal.ofReal_mul (by positivity)]
  rw [he, ← mul_assoc, ← ENNReal.ofReal_mul ht.le]
  rfl

/-- A local output event becomes a cylinder in the actual ambient output. -/
def embeddedPrivateSet {m d : ℕ} (hmd : m ≤ d) (lambda : ℝ) (A : Set (Euc m)) :
    Set (Euc d) := localPoint hmd lambda ⁻¹' A

theorem measurableSet_joint_embeddedPrivateSet {B : Type*} [MeasurableSpace B]
    {m d : ℕ} (hmd : m ≤ d) (lambda : ℝ) (A : B → Set (Euc m))
    (hA : MeasurableSet {p : B × Euc m | p.2 ∈ A p.1}) :
    MeasurableSet {p : B × Euc d | p.2 ∈ embeddedPrivateSet hmd lambda (A p.1)} :=
  hA.preimage (measurable_fst.prodMk ((measurable_localPoint hmd lambda).comp measurable_snd))

theorem smoothed_embeddedPrivateSet {m d : ℕ} (hmd : m ≤ d)
    {lambda t : ℝ} (hlambda : 0 < lambda) (ht : 0 < t)
    (ν : Measure (Euc m)) [IsProbabilityMeasure ν]
    (A : Set (Euc m)) (hA : MeasurableSet A) :
    smoothed (embeddedPrior hmd lambda ν) t (embeddedPrivateSet hmd lambda A) =
      smoothed ν (localVariance lambda t) A := by
  rw [← smoothed_map_localPoint hmd hlambda ht ν,
    Measure.map_apply (measurable_localPoint hmd lambda) hA]
  rfl

/-- The fixed local query map used by the source simulation. -/
def localQuery {m d : ℕ} (hmd : m ≤ d) (lambda : ℝ) (q : Query d) : Query m :=
  (localVariance lambda q.1, localPoint hmd lambda q.2)

theorem measurable_localQuery {m d : ℕ} (hmd : m ≤ d) (lambda : ℝ) :
    Measurable (localQuery hmd lambda) :=
  (measurable_fst.div_const _).prodMk ((measurable_localPoint hmd lambda).comp measurable_snd)

/-- The ambient revealing event is empty at nonpositive queries. -/
def embeddedRevealingSet {m d : ℕ} (hmd : m ≤ d) (lambda : ℝ) (R : Set (Query m)) :
    Set (Query d) := {q | 0 < q.1 ∧ localQuery hmd lambda q ∈ R}

theorem measurableSet_joint_embeddedRevealingSet {B : Type*} [MeasurableSpace B]
    {m d : ℕ} (hmd : m ≤ d) (lambda : ℝ) (R : B → Set (Query m))
    (hR : MeasurableSet {p : B × Query m | p.2 ∈ R p.1}) :
    MeasurableSet {p : B × Query d | p.2 ∈ embeddedRevealingSet hmd lambda (R p.1)} :=
  (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)).inter
    (hR.preimage (measurable_fst.prodMk ((measurable_localQuery hmd lambda).comp measurable_snd)))

theorem embeddedField_agree {m d : ℕ} (hmd : m ≤ d) (lambda : ℝ)
    (s r : Field m) (R : Set (Query m))
    (hag : ∀ q : Query m, q ∉ R → s.onQueries q = r.onQueries q)
    (q : Query d) (hq : q ∉ embeddedRevealingSet hmd lambda R) :
    (embeddedField hmd lambda s).onQueries q = (embeddedField hmd lambda r).onQueries q := by
  by_cases ht : 0 < q.1
  · have hr : localQuery hmd lambda q ∉ R := fun h => hq ⟨ht,h⟩
    have he := hag (localQuery hmd lambda q) hr
    simp only [Field.onQueries, localQuery] at he
    simp only [Field.onQueries, embeddedField, ite_eq_left ht, he]
  · simp only [Field.onQueries, embeddedField, ite_eq_right ht]

/-- A fixed ambient query inherits the literal local hidden-book probability. -/
theorem embeddedRevealingSet_prob_le {B : Type*} [MeasurableSpace B]
    {m d : ℕ} (hmd : m ≤ d) (lambda : ℝ) (μ : Measure B)
    (R : B → Set (Query m)) (q : Query d) :
    μ {b | q ∈ embeddedRevealingSet hmd lambda (R b)} ≤
      μ {b | localQuery hmd lambda q ∈ R b} :=
  measure_mono fun _ h => h.2

end
end DiffusionLower.Dense
