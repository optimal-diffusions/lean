import SqrtDiffusion.Channel.Posterior
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Current `prop:compose`: merging independent Gaussian likelihoods.
The zero-amplitude boundary is retained. The later joint-law theorem uses
this pointwise posterior identity to identify the conditional law. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory SqrtDiffusion.Channel
open scoped ENNReal
variable {ι : Type*} [Fintype ι]

/-- The normalized sufficient observation for two unit-noise observations
with amplitudes a,b. The formula is total even at a=b=0. -/
def combinedObservation (a b : ℝ) (z w : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (Real.sqrt (a^2+b^2))⁻¹ • (a • z+b • w)

/-- The exact Gaussian exponent identity underlying precision addition. -/
theorem gaussian_observation_exponents (a b : ℝ) (z w x : EuclideanSpace ℝ ι) :
    -‖z-a • x‖^2/2 + -‖w-b • x‖^2/2 =
      -‖combinedObservation a b z w-Real.sqrt (a^2+b^2) • x‖^2/2 +
        (‖combinedObservation a b z w‖^2-‖z‖^2-‖w‖^2)/2 := by
  let s := Real.sqrt (a^2+b^2)
  let q := combinedObservation a b z w
  have hs : s^2 = a^2+b^2 := Real.sq_sqrt (by positivity)
  have hscale : s • q = a • z+b • w := by
    by_cases hz : s = 0
    · have ha : a = 0 := by nlinarith [sq_nonneg b]
      have hb : b = 0 := by nlinarith [sq_nonneg a]
      simp [ha, hb, hz]
    · dsimp [q, combinedObservation, s] at *
      rw [smul_smul, mul_inv_cancel₀ hz, one_smul]
  have hi : s*inner ℝ q x = a*inner ℝ z x+b*inner ℝ w x := by
    rw [← real_inner_smul_left, hscale, inner_add_left, real_inner_smul_left,
      real_inner_smul_left]
  change -‖z-a • x‖^2/2 + -‖w-b • x‖^2/2 = -‖q-s • x‖^2/2+(‖q‖^2-‖z‖^2-‖w‖^2)/2
  simp only [norm_sub_sq_real, norm_smul, inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs]
  nlinarith only [hi, hs]

/-- Two independent Gaussian likelihoods update the prior to exactly the
posterior at their combined precision and sufficient observation. -/
theorem compose_gaussian_posteriors (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] (a b : ℝ) (z w : EuclideanSpace ℝ ι) :
    quadraticTilt (quadraticTilt μ a z) b w =
      quadraticTilt μ (Real.sqrt (a^2+b^2)) (combinedObservation a b z w) := by
  let s := Real.sqrt (a^2+b^2)
  let q := combinedObservation a b z w
  let k := (‖q‖^2-‖z‖^2-‖w‖^2)/2
  have he : (fun x : EuclideanSpace ℝ ι => -‖z-a • x‖^2/2) +
      (fun x => -‖w-b • x‖^2/2) = (fun x => -‖q-s • x‖^2/2) + (fun _ => k) := by
    funext x
    exact gaussian_observation_exponents a b z w x
  unfold quadraticTilt
  rw [tilted_tilted (integrable_quadraticWeight μ a z), he]
  rw [← tilted_tilted (integrable_quadraticWeight μ s q) (fun _ => k)]
  let : IsProbabilityMeasure (μ.tilted (fun x => -‖q-s • x‖^2/2)) :=
    isProbabilityMeasure_quadraticTilt μ s q
  exact tilted_const _ k

/-- Product form of the Gaussian likelihood identity, including a=b=0. -/
theorem gaussian_observation_weight_product (a b : ℝ)
    (z w x : EuclideanSpace ℝ ι) :
    quadraticWeight a z x*quadraticWeight b w x =
      Real.exp ((‖combinedObservation a b z w‖^2-‖z‖^2-‖w‖^2)/2)*
        quadraticWeight (Real.sqrt (a^2+b^2)) (combinedObservation a b z w) x := by
  unfold quadraticWeight
  rw [← Real.exp_add, gaussian_observation_exponents]
  rw [Real.exp_add]
  ring

/-- Translate two independent unit-noise observations while retaining the signal. -/
def doubleSignalShear (a b : ℝ) :
    (EuclideanSpace ℝ ι × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) ≃ᵐ
      (EuclideanSpace ℝ ι × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) where
  toFun p := (p.1, (a • p.1+p.2.1, b • p.1+p.2.2))
  invFun p := (p.1, (p.2.1-a • p.1, p.2.2-b • p.1))
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  measurable_toFun := by
    change Measurable (fun p : EuclideanSpace ℝ ι × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) =>
      (p.1, (a • p.1+p.2.1, b • p.1+p.2.2)))
    fun_prop
  measurable_invFun := by
    change Measurable (fun p : EuclideanSpace ℝ ι × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) =>
      (p.1, (p.2.1-a • p.1, p.2.2-b • p.1)))
    fun_prop

theorem measurePreserving_doubleSignalShear
    (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ] (a b : ℝ) :
    MeasurePreserving (doubleSignalShear (ι := ι) a b)
      (μ.prod (volume.prod volume)) (μ.prod (volume.prod volume)) := by
  exact (MeasurePreserving.id μ).skew_product (by fun_prop)
    (.of_forall (fun x => Measure.IsAddLeftInvariant.map_add_left_eq_self (a • x, b • x)))

/-- The literal two-observation joint law under independent Gaussian noises. -/
def gaussianObservationJoint (μ : Measure (EuclideanSpace ℝ ι)) (a b : ℝ) :
    Measure ((EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι) :=
  (μ.prod ((ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)).prod
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)))).map
      (fun p => ((a • p.1+p.2.1, b • p.1+p.2.2), p.1))

/-- The exact density of the joint observation and signal, derived from
independent Gaussian noise rather than posited as a posterior hypothesis. -/
theorem gaussianObservationJoint_density (μ : Measure (EuclideanSpace ℝ ι))
    [IsFiniteMeasure μ] (a b : ℝ) :
    gaussianObservationJoint μ a b = ((volume.prod volume).prod μ).withDensity
      (fun p => ENNReal.ofReal (gaussianConstant ι*quadraticWeight a p.1.1 p.2)*
        ENNReal.ofReal (gaussianConstant ι*quadraticWeight b p.1.2 p.2)) := by
  have hd : (μ.prod ((ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)).prod
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)))).map
        (doubleSignalShear (ι := ι) a b) = (μ.prod (volume.prod volume)).withDensity
        (fun p => ENNReal.ofReal (gaussianConstant ι*quadraticWeight a p.2.1 p.1)*
          ENNReal.ofReal (gaussianConstant ι*quadraticWeight b p.2.2 p.1)) := by
    rw [stdGaussian_eq_withDensity,
      prod_withDensity (by fun_prop) (by fun_prop), prod_withDensity_right (by fun_prop)]
    rw [map_withDensity_equiv _ (doubleSignalShear (ι := ι) a b) _ (by fun_prop),
      (measurePreserving_doubleSignalShear μ a b).map_eq]
    rfl
  unfold gaussianObservationJoint
  change ((μ.prod ((ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)).prod
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)))).map
      (Prod.swap ∘ doubleSignalShear (ι := ι) a b)) = _
  rw [← Measure.map_map (by fun_prop) (doubleSignalShear (ι := ι) a b).measurable, hd]
  change ((μ.prod (volume.prod volume)).withDensity _).map
    (MeasurableEquiv.prodComm : (EuclideanSpace ℝ ι × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) ≃ᵐ _) = _
  rw [map_withDensity_equiv _ _ _ (by unfold quadraticWeight; fun_prop)]
  rw [show (μ.prod (volume.prod volume)).map
      (MeasurableEquiv.prodComm : (EuclideanSpace ℝ ι × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) ≃ᵐ _) =
        (volume.prod volume).prod μ from Measure.prod_swap]
  rfl

/-- The combined posterior is a genuine Markov kernel on the observed pair. -/
def gaussianCombinedPosterior (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ]
    (a b : ℝ) : ProbabilityTheory.Kernel (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
      (EuclideanSpace ℝ ι) :=
  (quadraticKernel μ).comap
    (fun p => (Real.sqrt (a^2+b^2), combinedObservation a b p.1 p.2)) (by
      unfold combinedObservation
      fun_prop)

instance gaussianCombinedPosterior_markov (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] (a b : ℝ) :
    ProbabilityTheory.IsMarkovKernel (gaussianCombinedPosterior μ a b) := by
  unfold gaussianCombinedPosterior
  infer_instance

/-- The observation-pair marginal density. Its identification with the
actual independent-noise output is proved by the disintegration below. -/
def gaussianObservationOutput (μ : Measure (EuclideanSpace ℝ ι)) (a b : ℝ) :
    Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
  (volume.prod volume).withDensity (fun p => ENNReal.ofReal
    ((gaussianConstant ι)^2*
      Real.exp ((‖combinedObservation a b p.1 p.2‖^2-‖p.1‖^2-‖p.2‖^2)/2)*
        quadraticNormalizer μ (Real.sqrt (a^2+b^2)) (combinedObservation a b p.1 p.2)))

instance gaussianObservationOutput_sfinite (μ : Measure (EuclideanSpace ℝ ι)) (a b : ℝ) :
    SFinite (gaussianObservationOutput μ a b) := by
  unfold gaussianObservationOutput
  infer_instance

set_option maxHeartbeats 1200000 in
/-- Literal disintegration of the independent two-observation experiment.
Thus the combined Gaussian posterior is the actual conditional law, rather
than just a formal equality between likelihood functions. -/
theorem gaussian_observation_disintegration (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] (a b : ℝ) :
    gaussianObservationOutput μ a b ⊗ₘ gaussianCombinedPosterior μ a b =
      gaussianObservationJoint μ a b := by
  let s := Real.sqrt (a^2+b^2)
  let q := fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι => combinedObservation a b p.1 p.2
  let k := fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι => (‖q p‖^2-‖p.1‖^2-‖p.2‖^2)/2
  let d := fun (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) =>
    ENNReal.ofReal (quadraticWeight s (q p) x/quadraticNormalizer μ s (q p))
  have hq : Measurable q := by dsimp [q, combinedObservation]; fun_prop
  have hk : Measurable k := by dsimp [k]; fun_prop
  have hpair : Measurable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι => (s, q p)) :=
    measurable_const.prodMk hq
  have hrawN := (measurable_quadraticNormalizer μ).comp hpair
  have hN : Measurable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι => quadraticNormalizer μ s (q p)) := by
    simpa only [Function.comp_def] using hrawN
  have hd : Measurable (Function.uncurry d) := by
    dsimp only [Function.uncurry, d]
    have hW : Measurable (fun p : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι =>
        quadraticWeight s (q p.1) p.2) := by unfold quadraticWeight; fun_prop
    exact (hW.div (hN.comp measurable_fst)).ennreal_ofReal
  have hkernel : gaussianCombinedPosterior μ a b =
      (ProbabilityTheory.Kernel.const (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) μ).withDensity d := by
    ext p S
    rw [ProbabilityTheory.Kernel.withDensity_apply _ hd]
    rfl
  let : ProbabilityTheory.IsMarkovKernel
      ((ProbabilityTheory.Kernel.const (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) μ).withDensity d) := by
    rw [← hkernel]
    infer_instance
  have hpoint (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
      ((gaussianConstant ι)^2*Real.exp (k p)*quadraticNormalizer μ s (q p))*
          (quadraticWeight s (q p) x/quadraticNormalizer μ s (q p)) =
        (gaussianConstant ι*quadraticWeight a p.1 x)*(gaussianConstant ι*quadraticWeight b p.2 x) := by
    have hne := (quadraticNormalizer_pos μ s (q p)).ne'
    have hW : quadraticWeight a p.1 x*quadraticWeight b p.2 x =
        Real.exp (k p)*quadraticWeight s (q p) x :=
      gaussian_observation_weight_product a b p.1 p.2 x
    rw [show (gaussianConstant ι*quadraticWeight a p.1 x)*(gaussianConstant ι*quadraticWeight b p.2 x) =
      (gaussianConstant ι)^2*(quadraticWeight a p.1 x*quadraticWeight b p.2 x) by ring, hW]
    field_simp [hne]
  unfold gaussianObservationOutput
  rw [hkernel, Measure.withDensity_compProd_withDensity
    (show Measurable (fun p => ENNReal.ofReal ((gaussianConstant ι)^2*Real.exp (k p)*quadraticNormalizer μ s (q p))) from
      ((measurable_const.mul hk.exp).mul hN).ennreal_ofReal) hd,
    Measure.compProd_const, gaussianObservationJoint_density]
  congr 1
  funext p
  change ENNReal.ofReal ((gaussianConstant ι)^2*Real.exp (k p.1)*quadraticNormalizer μ s (q p.1))*
      ENNReal.ofReal (quadraticWeight s (q p.1) p.2/quadraticNormalizer μ s (q p.1)) = _
  rw [← ENNReal.ofReal_mul
    (mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
      (quadraticNormalizer_pos μ s (q p.1)).le), hpoint, ENNReal.ofReal_mul (by
    exact mul_nonneg gaussianConstant_pos.le (quadraticWeight_pos _ _ _).le)]

/-- The output density above is exactly the marginal of the actual joint law. -/
theorem gaussianObservationOutput_eq_marginal (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] (a b : ℝ) :
    gaussianObservationOutput μ a b = (gaussianObservationJoint μ a b).fst := by
  have h := congrArg Measure.fst (gaussian_observation_disintegration μ a b)
  simpa only [Measure.fst_compProd] using h

/-- Push forward the observed coordinate of a disintegration whose kernel
factors through that coordinate. No invertibility is needed. -/
theorem map_compProd_comap_fst {A B X : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace X] (ν : Measure A) [SFinite ν] (K : Kernel B X) [IsSFiniteKernel K]
    (f : A → B) (hf : Measurable f) :
    (ν ⊗ₘ K.comap f hf).map (Prod.map f id) = ν.map f ⊗ₘ K := by
  apply Measure.ext
  intro S hS
  rw [Measure.map_apply (hf.prodMap measurable_id) hS,
    Measure.compProd_apply (hS.preimage (hf.prodMap measurable_id)), Measure.compProd_apply hS]
  rw [lintegral_map (Kernel.measurable_kernel_prodMk_left hS) hf]
  apply lintegral_congr
  intro z
  rw [Kernel.comap_apply]
  rfl

/-- Convert the two unit-noise observations to observations at precisions
`a²,b²`. This map is allowed to be singular, including a=b=0. -/
def naturalObservationMap (a b : ℝ) (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι × EuclideanSpace ℝ ι := (a • p.1, b • p.2)

/-- The source posterior conditioned on the natural observations. -/
def gaussianNaturalPosterior (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ]
    (a b : ℝ) : Kernel (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) :=
  (quadraticKernel μ).comap (fun p => (Real.sqrt (a^2+b^2),
    (Real.sqrt (a^2+b^2))⁻¹ • (p.1+p.2))) (by fun_prop)

instance gaussianNaturalPosterior_markov (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] (a b : ℝ) : IsMarkovKernel (gaussianNaturalPosterior μ a b) := by
  unfold gaussianNaturalPosterior
  infer_instance

/-- Literal natural-observation joint experiment, retaining the signal. -/
def gaussianNaturalObservationJoint (μ : Measure (EuclideanSpace ℝ ι)) (a b : ℝ) :
    Measure ((EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι) :=
  (gaussianObservationJoint μ a b).map (Prod.map (naturalObservationMap a b) id)

/-- The posterior of the signal given the actual observations at precisions
`a²,b²` is the combined posterior. The noninvertible observation map causes
no exception at zero precision. -/
theorem natural_gaussian_observation_disintegration (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] (a b : ℝ) :
    (gaussianNaturalObservationJoint μ a b).fst ⊗ₘ gaussianNaturalPosterior μ a b =
      gaussianNaturalObservationJoint μ a b := by
  have hf : Measurable (naturalObservationMap (ι := ι) a b) := by
    unfold naturalObservationMap
    fun_prop
  have hK : gaussianCombinedPosterior μ a b =
      (gaussianNaturalPosterior μ a b).comap (naturalObservationMap a b) hf := by rfl
  have h := map_compProd_comap_fst (gaussianObservationOutput μ a b)
    (gaussianNaturalPosterior μ a b) (naturalObservationMap a b) hf
  rw [← hK, gaussian_observation_disintegration] at h
  have he : (gaussianObservationOutput μ a b).map (naturalObservationMap a b) =
      (gaussianNaturalObservationJoint μ a b).fst := by
    have hfst := congrArg Measure.fst h
    rw [Measure.fst_compProd] at hfst
    exact hfst.symm
  rw [← he, ← h]
  rfl

/-- Unfolding the experiment shows the original latent signal and two
independent Gaussian noises with precisions exactly a² and b². -/
theorem gaussianNaturalObservationJoint_eq_independent (μ : Measure (EuclideanSpace ℝ ι))
    (a b : ℝ) :
    gaussianNaturalObservationJoint μ a b =
      (μ.prod ((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι)))).map
        (fun p => (((a^2) • p.1+a • p.2.1, (b^2) • p.1+b • p.2.2), p.1)) := by
  unfold gaussianNaturalObservationJoint gaussianObservationJoint
  rw [Measure.map_map (by unfold naturalObservationMap; fun_prop) (by fun_prop)]
  congr 1
  funext p
  simp only [Function.comp_def, Prod.map, id_eq, naturalObservationMap, smul_add, smul_smul, pow_two]

/-- Source `prop:compose`: the conditional posterior at the sum of the two
precisions, evaluated at the sum of the natural observations. Both zero
precisions give the prior on the actual zero-observation event. -/
theorem precision_addition_conditional (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] {lam lam' : ℝ} (hlam : 0 ≤ lam) (hlam' : 0 ≤ lam') :
    (gaussianNaturalObservationJoint μ (Real.sqrt lam) (Real.sqrt lam')).fst ⊗ₘ
      ((quadraticKernel μ).comap (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
        (Real.sqrt (lam+lam'), (Real.sqrt (lam+lam'))⁻¹ • (p.1+p.2))) (by fun_prop)) =
      gaussianNaturalObservationJoint μ (Real.sqrt lam) (Real.sqrt lam') := by
  have h := natural_gaussian_observation_disintegration μ (Real.sqrt lam) (Real.sqrt lam')
  simpa only [gaussianNaturalPosterior, Real.sq_sqrt hlam, Real.sq_sqrt hlam'] using h

end SqrtDiffusion.CurrentUpper
