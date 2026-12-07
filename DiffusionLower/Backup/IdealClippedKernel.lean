import DiffusionLower.Backup.IdealSeed
import DiffusionLower.Backup.ClippingMean

/-!
# Literal ideal clipped potential and its measurable Markov row

C2 of the independently reviewed actual clipping contract. The auxiliary
averages and Gaussian laws below are literal; measurability is proved by fixed
primitive seeds and every row is a probability, without a moment-error premise.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
namespace DiffusionLower.Backup
variable {d : ℕ}

theorem measurable_idealCenter (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (hπ : MemLp id 2 π) {t delta : ℝ} (ht : 0 < t) (hd : 0 < delta) :
    Measurable (idealCenter π t delta) := by
  have hm := (Dense.PhysicalChannel.measurable_posteriorMean π).comp
    (show Measurable (fun y : Euc d => (t+delta,y)) by fun_prop)
  have he : idealCenter π t delta = fun y => (t/(t+delta)) • y+
      (delta/(t+delta)) • Dense.PhysicalChannel.posteriorMean π (t+delta) y :=
    funext (idealCenter_eq π hπ ht hd)
  rw [he]
  exact (measurable_const_smul _).add ((measurable_const_smul _).comp hm)

def idealEstimatorWeight (π : Measure (Euc d)) (t delta : ℝ)
    (p : (Euc d × Euc d) × IdealRowSeed d) : ℝ :=
  idealWeight π t delta p.1.1 p.2.1 (p.1.2,p.2.2)

theorem measurable_idealEstimatorWeight (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (t delta : ℝ) : Measurable (idealEstimatorWeight π t delta) := by
  have hγ : Measurable (fun p : (Euc d × Euc d) × IdealRowSeed d =>
      gaussianArc p.2.1 (p.1.2,p.2.2)) := by
    unfold gaussianArc arcA arcB arcTheta
    fun_prop
  have hV : Measurable (fun p : (Euc d × Euc d) × IdealRowSeed d =>
      gaussianArcVelocity p.2.1 (p.1.2,p.2.2)) := by
    unfold gaussianArcVelocity arcADot arcBDot arcTheta
    fun_prop
  have hm := (Dense.PhysicalChannel.measurable_posteriorMean π).comp
    (show Measurable (fun p : (Euc d × Euc d) × IdealRowSeed d =>
      (t,gaussianArc p.2.1 (p.1.2,p.2.2))) from measurable_const.prodMk hγ)
  have hM := (Dense.PhysicalChannel.measurable_posteriorMean π).comp
    (show Measurable (fun p : (Euc d × Euc d) × IdealRowSeed d => (t+delta,p.1.1)) by fun_prop)
  exact measurable_const.mul (hV.inner (hm.sub hM))

def idealRawPotential (π : Measure (Euc d)) (t delta : ℝ) (y x : Euc d) : ℝ :=
  ∫ s, idealEstimatorWeight π t delta ((y,x),s)
    ∂idealRowSeedLaw (idealCenter π t delta y) (reverseVariance t delta)

def idealClippedPotential (π : Measure (Euc d)) (t delta B : ℝ) (y x : Euc d) : ℝ :=
  ∫ s, ClippingMean.clip B (idealEstimatorWeight π t delta ((y,x),s))
    ∂idealRowSeedLaw (idealCenter π t delta y) (reverseVariance t delta)

theorem measurable_idealRawPotential (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (hπ : MemLp id 2 π) {t delta : ℝ} (ht : 0 < t) (hd : 0 < delta) :
    Measurable (Function.uncurry (idealRawPotential π t delta)) :=
  measurable_integral_idealRowSeedLaw ((measurable_idealCenter π hπ ht hd).comp measurable_fst)
    (reverseVariance t delta) (measurable_idealEstimatorWeight π t delta)

theorem measurable_idealClippedPotential (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (hπ : MemLp id 2 π) {t delta : ℝ} (ht : 0 < t) (hd : 0 < delta) (B : ℝ) :
    Measurable (Function.uncurry (idealClippedPotential π t delta B)) :=
  measurable_integral_idealRowSeedLaw ((measurable_idealCenter π hπ ht hd).comp measurable_fst)
    (reverseVariance t delta) ((ClippingMean.measurable_clip B).comp
      (measurable_idealEstimatorWeight π t delta))

theorem idealClippedPotential_bound (π : Measure (Euc d)) [IsProbabilityMeasure π]
    {t delta B : ℝ} (ht : 0 < t) (hB : 0 ≤ B) (y x : Euc d) :
    |idealClippedPotential π t delta B y x| ≤ B := by
  have hm : Measurable (fun p : Euc d × IdealRowSeed d => idealEstimatorWeight π t delta ((y,p.1),p.2)) :=
    (measurable_idealEstimatorWeight π t delta).comp (by fun_prop)
  have hi (z : Euc d) : Integrable (fun s => idealEstimatorWeight π t delta ((y,z),s))
      (idealRowSeedLaw (idealCenter π t delta y) (reverseVariance t delta)) :=
    idealWeight_aux_integrable π ht y z (idealCenter π t delta y) (reverseVariance t delta)
  exact (ClippingMean.clipping_mean_basic _ hm hB hi).2.2.2.1 x

theorem idealRawPotential_eq (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (hπ : MemLp id 2 π) {t delta : ℝ} (ht : 0 < t) (hd : 0 < delta) (y x : Euc d) :
    idealRawPotential π t delta y x = idealPotential π t delta y x-
      ∫ z, idealPotential π t delta y z
        ∂arcGaussian (idealCenter π t delta y) (reverseVariance t delta) :=
  idealWeight_aux_mean π hπ ht (reverseVariance_pos ht hd) y x (idealCenter π t delta y)

theorem idealRawPotential_tilt (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (hπ : MemLp id 2 π) {t delta : ℝ} (ht : 0 < t) (hd : 0 < delta) (y : Euc d) :
    (arcGaussian (idealCenter π t delta y) (reverseVariance t delta)).tilted
      (idealRawPotential π t delta y) = reverseKernel π t delta y := by
  let q := arcGaussian (idealCenter π t delta y) (reverseVariance t delta)
  let H := idealPotential π t delta y
  let C := ∫ z, H z ∂q
  have hi := idealPotential_exp_integrable π hπ ht hd y
  let := isProbabilityMeasure_tilted hi
  have he : idealRawPotential π t delta y = H+(fun _ => -C) := by
    funext x
    exact idealRawPotential_eq π hπ ht hd y x
  rw [he,← tilted_tilted hi,tilted_const]
  exact (reverseKernel_eq_ideal_tilt π hπ ht hd y).symm

def idealClippedNormalizer (π : Measure (Euc d)) (t delta B : ℝ) (y : Euc d) : ℝ :=
  ∫ x, Real.exp (idealClippedPotential π t delta B y x)
    ∂arcGaussian (idealCenter π t delta y) (reverseVariance t delta)

theorem measurable_idealClippedNormalizer (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (hπ : MemLp id 2 π) {t delta : ℝ} (ht : 0 < t) (hd : 0 < delta) (B : ℝ) :
    Measurable (idealClippedNormalizer π t delta B) :=
  measurable_integral_arcGaussian (measurable_idealCenter π hπ ht hd)
    (reverseVariance t delta) (measurable_idealClippedPotential π hπ ht hd B).exp

theorem idealClippedNormalizer_pos (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (hπ : MemLp id 2 π) {t delta B : ℝ} (ht : 0 < t) (hd : 0 < delta) (hB : 0 ≤ B) (y : Euc d) :
    0 < idealClippedNormalizer π t delta B y :=
  integral_exp_pos (integrable_exp_of_abs_bounded _
    ((measurable_idealClippedPotential π hπ ht hd B).comp (measurable_const.prodMk measurable_id))
    (idealClippedPotential_bound π ht hB y))

def idealClippedKernel (π : Measure (Euc d)) (t delta B : ℝ) : Kernel (Euc d) (Euc d) :=
  (Kernel.const (Euc d) (volume : Measure (Euc d))).withDensity (fun y x =>
    ENNReal.ofReal (gaussianKernel d (reverseVariance t delta) (x-idealCenter π t delta y))*
    ENNReal.ofReal (Real.exp (idealClippedPotential π t delta B y x)/
      idealClippedNormalizer π t delta B y))

theorem idealClippedKernel_apply (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (hπ : MemLp id 2 π) {t delta : ℝ} (ht : 0 < t) (hd : 0 < delta) (B : ℝ) (y : Euc d) :
    idealClippedKernel π t delta B y =
      (arcGaussian (idealCenter π t delta y) (reverseVariance t delta)).tilted
        (idealClippedPotential π t delta B y) := by
  have hc := measurable_idealCenter π hπ ht hd
  have hh := measurable_idealClippedPotential π hπ ht hd B
  have hZ := measurable_idealClippedNormalizer π hπ ht hd B
  have hgauss : Measurable (fun x : Euc d => ENNReal.ofReal
      (gaussianKernel d (reverseVariance t delta) x)) := by unfold gaussianKernel; fun_prop
  have hpdf : Measurable (fun p : Euc d × Euc d => ENNReal.ofReal
      (gaussianKernel d (reverseVariance t delta) (p.2-idealCenter π t delta p.1))) :=
    hgauss.comp (measurable_snd.sub (hc.comp measurable_fst))
  have hweight := (hh.exp.div (hZ.comp measurable_fst)).ennreal_ofReal
  have hpdfy : Measurable (fun x : Euc d => ENNReal.ofReal
      (gaussianKernel d (reverseVariance t delta) (x-idealCenter π t delta y))) :=
    hgauss.comp (measurable_id.sub measurable_const)
  have hweighty : Measurable (fun x : Euc d => ENNReal.ofReal
      (Real.exp (idealClippedPotential π t delta B y x)/idealClippedNormalizer π t delta B y)) :=
    ((hh.comp (show Measurable (fun x : Euc d => (y,x)) from
      measurable_const.prodMk measurable_id)).exp.div_const _).ennreal_ofReal
  rw [idealClippedKernel,Kernel.withDensity_apply _ (hpdf.mul hweight)]
  change volume.withDensity ((fun x : Euc d => ENNReal.ofReal
      (gaussianKernel d (reverseVariance t delta) (x-idealCenter π t delta y))) *
      (fun x => ENNReal.ofReal (Real.exp (idealClippedPotential π t delta B y x)/
        idealClippedNormalizer π t delta B y))) = _
  rw [withDensity_mul _ hpdfy hweighty,← arcGaussian_eq_density (reverseVariance_pos ht hd)]
  rfl

theorem idealClippedKernel_isMarkov (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (hπ : MemLp id 2 π) {t delta B : ℝ} (ht : 0 < t) (hd : 0 < delta) (hB : 0 ≤ B) :
    IsMarkovKernel (idealClippedKernel π t delta B) := by
  constructor
  intro y
  rw [idealClippedKernel_apply π hπ ht hd B y]
  exact isProbabilityMeasure_tilted (integrable_exp_of_abs_bounded _
    ((measurable_idealClippedPotential π hπ ht hd B).comp (measurable_const.prodMk measurable_id))
    (idealClippedPotential_bound π ht hB y))

end DiffusionLower.Backup
