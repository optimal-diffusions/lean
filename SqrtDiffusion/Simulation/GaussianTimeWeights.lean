import SqrtDiffusion.Simulation.GaussianCoin
import SqrtDiffusion.Simulation.SimplexNormalization

/-!
# Independent gamma time weights from an actual Gaussian coordinate block

The seed contains exactly two scalar normals and an independent `Fin n` array.
The first weight uses the first two coordinates; each later weight uses one
of the remaining coordinates. No gamma distribution is a supplied hypothesis.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace SqrtDiffusion.Simulation

abbrev TimeWeights (n : ℕ) := ℝ × (Fin n → ℝ)
abbrev GaussianTimeSeed (n : ℕ) := (ℝ × ℝ) × (Fin n → ℝ)

/-- The specified `n+2` independent standard normal draws. -/
def gaussianTimeSeedLaw (n : ℕ) : Measure (GaussianTimeSeed n) :=
  ((gaussianReal 0 1).prod (gaussianReal 0 1)).prod
    (Measure.pi fun _ : Fin n => gaussianReal 0 1)

instance (n : ℕ) : IsProbabilityMeasure (gaussianTimeSeedLaw n) := by
  unfold gaussianTimeSeedLaw
  infer_instance

/-- Shapes are `1,1/2,...,1/2`, with rate one in every coordinate. -/
def gammaTimeWeightsLaw (n : ℕ) : Measure (TimeWeights n) :=
  (gammaMeasure 1 1).prod (Measure.pi fun _ : Fin n => gammaMeasure (1/2) 1)

instance gammaHalf_probability : IsProbabilityMeasure (gammaMeasure (1/2) 1) :=
  isProbabilityMeasure_gammaMeasure (by norm_num) (by norm_num)

instance gammaOne_probability : IsProbabilityMeasure (gammaMeasure 1 1) :=
  isProbabilityMeasure_gammaMeasure (by norm_num) (by norm_num)

instance (n : ℕ) : IsProbabilityMeasure (gammaTimeWeightsLaw n) := by
  unfold gammaTimeWeightsLaw
  infer_instance

/-- Squared coordinates, grouped on disjoint coordinate sets. -/
def gaussianTimeWeights (n : ℕ) (g : GaussianTimeSeed n) : TimeWeights n :=
  (gaussianPairEnergy g.1, fun j => (g.2 j)^2 / 2)

theorem measurable_gaussianTimeWeights (n : ℕ) : Measurable (gaussianTimeWeights n) := by
  unfold gaussianTimeWeights gaussianPairEnergy
  fun_prop

/-- An actual joint product-gamma pushforward, including independence. -/
theorem gaussianTimeWeights_preserving (n : ℕ) :
    MeasurePreserving (gaussianTimeWeights n) (gaussianTimeSeedLaw n) (gammaTimeWeightsLaw n) := by
  have hp : MeasurePreserving gaussianPairEnergy
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) (gammaMeasure 1 1) :=
    ⟨measurable_gaussianPairEnergy, gaussian_pair_square_half_law⟩
  have hs : MeasurePreserving (fun x : ℝ => x^2 / 2)
      (gaussianReal 0 1) (gammaMeasure (1/2) 1) :=
    ⟨by fun_prop, gaussian_square_half_law⟩
  exact hp.prod (measurePreserving_pi _ _ fun _ : Fin n => hs)

/-- Strict positivity is checked for every weight, not just the denominator. -/
def timeWeightsPositive (n : ℕ) (w : TimeWeights n) : Prop :=
  0 < w.1 ∧ ∀ i, 0 < w.2 i

theorem measurableSet_timeWeightsPositive (n : ℕ) :
    MeasurableSet {w | timeWeightsPositive n w} := by
  unfold timeWeightsPositive
  simp only [ofPred_and, ofPred_forall]
  exact (measurableSet_lt measurable_const measurable_fst).inter
    (MeasurableSet.iInter fun i =>
      measurableSet_lt measurable_const ((measurable_pi_apply i).comp measurable_snd))

theorem gammaTimeWeights_positive_ae (n : ℕ) :
    ∀ᵐ w ∂gammaTimeWeightsLaw n, timeWeightsPositive n w := by
  have hp : ∀ᵐ v ∂(Measure.pi fun _ : Fin n => gammaMeasure (1/2) 1), ∀ i, 0 < v i := by
    apply Filter.eventually_all.mpr
    intro i
    exact Measure.tendsto_eval_ae_ae.eventually (gamma_ae_pos (1/2))
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_timeWeightsPositive n)).2
  filter_upwards [gamma_ae_pos 1] with x hx
  filter_upwards [hp] with v hv
  exact ⟨hx,hv⟩

theorem gaussianTimeWeights_positive_ae (n : ℕ) :
    ∀ᵐ g ∂gaussianTimeSeedLaw n, timeWeightsPositive n (gaussianTimeWeights n g) := by
  have hp := gaussianTimeWeights_preserving n
  have h := gammaTimeWeights_positive_ae n
  rw [← hp.map_eq] at h
  exact ae_of_ae_map hp.measurable.aemeasurable h

/-- Radius before normalization. -/
def timeWeightRadius (n : ℕ) (w : TimeWeights n) : ℝ := w.1 + ∑ i, w.2 i

theorem measurable_timeWeightRadius (n : ℕ) : Measurable (timeWeightRadius n) := by
  unfold timeWeightRadius
  fun_prop

theorem timeWeightRadius_pos {n : ℕ} {w : TimeWeights n} (hw : timeWeightsPositive n w) :
    0 < timeWeightRadius n w :=
  add_pos_of_pos_of_nonneg hw.1 (Finset.sum_nonneg fun i _ => (hw.2 i).le)

theorem gaussianTimeWeights_nonneg (n : ℕ) (g : GaussianTimeSeed n) :
    0 ≤ (gaussianTimeWeights n g).1 ∧ ∀ i, 0 ≤ (gaussianTimeWeights n g).2 i := by
  exact ⟨gaussianPairEnergy_nonneg g.1, fun i => div_nonneg (sq_nonneg _) (by norm_num)⟩

/-- Append a new half-shape weight, retaining the initial shape-one weight. -/
def snocTimeWeight (n : ℕ) (z : TimeWeights n × ℝ) : TimeWeights (n+1) :=
  (z.1.1, Fin.snoc z.1.2 z.2)

theorem measurable_snocTimeWeight (n : ℕ) : Measurable (snocTimeWeight n) := by
  unfold snocTimeWeight
  exact (measurable_fst.comp measurable_fst).prodMk
    (Measurable.of_eval fun i => by
      induction i using Fin.lastCases with
      | last => simpa using measurable_snd
      | cast i => simpa only [Fin.snoc_castSucc, Function.comp_def] using (measurable_pi_apply i).comp (measurable_snd.comp measurable_fst))

@[simp] theorem timeWeightRadius_snoc (n : ℕ) (w : TimeWeights n) (v : ℝ) :
    timeWeightRadius (n+1) (snocTimeWeight n (w,v)) = timeWeightRadius n w + v := by
  simp [timeWeightRadius, snocTimeWeight, Fin.sum_univ_castSucc, add_assoc]

theorem snocTimeWeight_preserving (n : ℕ) :
    MeasurePreserving (snocTimeWeight n)
      ((gammaTimeWeightsLaw n).prod (gammaMeasure (1/2) 1)) (gammaTimeWeightsLaw (n+1)) := by
  have hs : MeasurePreserving
      (fun z : ℝ × (Fin n → ℝ) => (Fin.snoc z.2 z.1 : Fin (n+1) → ℝ))
      ((gammaMeasure (1/2) 1).prod (Measure.pi fun _ : Fin n => gammaMeasure (1/2) 1))
      (Measure.pi fun _ : Fin (n+1) => gammaMeasure (1/2) 1) := by
    simpa only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_last,
      Fin.snocEquiv, Equiv.coe_fn_mk] using
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => gammaMeasure (1/2) 1)
        (Fin.last n)).symm
  have hs' := hs.comp (Measure.measurePreserving_swap (μ := Measure.pi fun _ : Fin n => gammaMeasure (1/2) 1)
    (ν := gammaMeasure (1/2) 1))
  exact ((MeasurePreserving.id (gammaMeasure 1 1)).prod hs').comp
    (measurePreserving_prodAssoc (gammaMeasure 1 1)
      (Measure.pi fun _ : Fin n => gammaMeasure (1/2) 1) (gammaMeasure (1/2) 1))

/-- The ordinary flat coordinate presentation of the same `n+2` independent draws. -/
def gaussianTimeCoordinates (n : ℕ) (g : Fin (n+2) → ℝ) : GaussianTimeSeed n :=
  ((g 0, g (Fin.succ 0)), fun i => g i.succ.succ)

lemma gaussian_head_tail_preserving (n : ℕ) : MeasurePreserving
    (fun g : Fin (n+1) → ℝ => (g 0, Fin.tail g))
    (Measure.pi fun _ : Fin (n+1) => gaussianReal 0 1)
    ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin n => gaussianReal 0 1)) := by
  simpa only [MeasurableEquiv.piFinSuccAbove_apply, Fin.succAbove_zero,
    Fin.insertNthEquiv_zero, Fin.consEquiv, Equiv.symm_mk, Equiv.coe_fn_mk] using
    measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => gaussianReal 0 1) 0

/-- Regrouping the flat product law introduces no dependence or additional randomness. -/
theorem gaussianTimeCoordinates_preserving (n : ℕ) :
    MeasurePreserving (gaussianTimeCoordinates n)
      (Measure.pi fun _ : Fin (n+2) => gaussianReal 0 1) (gaussianTimeSeedLaw n) := by
  exact (measurePreserving_prodAssoc (gaussianReal 0 1) (gaussianReal 0 1)
    (Measure.pi fun _ : Fin n => gaussianReal 0 1)).symm.comp
      (((MeasurePreserving.id (gaussianReal 0 1)).prod (gaussian_head_tail_preserving n)).comp
        (gaussian_head_tail_preserving (n+1)))

end SqrtDiffusion.Simulation
