import SqrtDiffusion.Simulation.GaussianTimeWeights

/-! # The actual normalized cumulative time array and its total fallback -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace SqrtDiffusion.Simulation

/-- The initial shape-one weight plus all earlier half-shape weights. -/
def timeWeightPrefix (n : ℕ) (w : TimeWeights n) (j : Fin (n+1)) : ℝ :=
  w.1 + Fin.partialSum w.2 j

/-- Source `t_(j+1) = h (W_0+...+W_j)/r`; this is an actual finite-coordinate map. -/
def normalizedTimeArray (n : ℕ) (h : ℝ) (w : TimeWeights n) : Fin n → ℝ :=
  fun j => h * timeWeightPrefix n w j.castSucc / timeWeightRadius n w

lemma measurable_partialSum (n : ℕ) (j : Fin (n+1)) :
    Measurable (fun w : Fin n → ℝ => Fin.partialSum w j) := by
  induction j using Fin.inductionOn with
  | zero => simp
  | succ j ih =>
    convert ih.add (measurable_pi_apply j) using 1
    funext w
    exact Fin.partialSum_succ w j

lemma measurable_timeWeightPrefix (n : ℕ) (j : Fin (n+1)) :
    Measurable (fun w => timeWeightPrefix n w j) :=
  measurable_fst.add ((measurable_partialSum n j).comp measurable_snd)

lemma measurable_normalizedTimeArray (n : ℕ) (h : ℝ) : Measurable (normalizedTimeArray n h) :=
  Measurable.of_eval fun j =>
    (measurable_const.mul (measurable_timeWeightPrefix n j.castSucc)).div (measurable_timeWeightRadius n)

@[simp] lemma partialSum_last (n : ℕ) (w : Fin n → ℝ) :
    Fin.partialSum w (Fin.last n) = ∑ i, w i := by
  rw [Fin.partialSum, show (Fin.last n : ℕ) = n from rfl,
    List.take_of_length_le (by simp), List.sum_ofFn]

@[simp] lemma timeWeightPrefix_last (n : ℕ) (w : TimeWeights n) :
    timeWeightPrefix n w (Fin.last n) = timeWeightRadius n w := by
  simp [timeWeightPrefix, timeWeightRadius]

@[simp] lemma timeWeightPrefix_snoc (n : ℕ) (w : TimeWeights n) (v : ℝ) (j : Fin (n+1)) :
    timeWeightPrefix (n+1) (snocTimeWeight n (w,v)) j.castSucc = timeWeightPrefix n w j := by
  simp only [timeWeightPrefix, snocTimeWeight]
  congr 1
  simpa only [Fin.init_snoc] using (Fin.partialSum_init (f := Fin.snoc w.2 v) j).symm

/-- The recursive beta extension is algebraically the explicit cumulative normalization. -/
lemma normalizedTimeArray_snoc (n : ℕ) (h : ℝ) (w : TimeWeights n) (v : ℝ)
    (hr : timeWeightRadius n w ≠ 0) :
    normalizedTimeArray (n+1) h (snocTimeWeight n (w,v)) =
      Fin.snoc
        (fun i => h * (timeWeightRadius n w / (timeWeightRadius n w + v)) *
          normalizedTimeArray n 1 w i)
        (h * (timeWeightRadius n w / (timeWeightRadius n w + v))) := by
  funext j
  induction j using Fin.lastCases with
  | last =>
    simp [normalizedTimeArray, mul_div_assoc]
  | cast j =>
    simp only [normalizedTimeArray, timeWeightPrefix_snoc, timeWeightRadius_snoc, Fin.snoc_castSucc, one_mul]
    field_simp

lemma normalizedTimeArray_scale (n : ℕ) (h k : ℝ) (w : TimeWeights n) :
    (fun i => h * normalizedTimeArray n k w i) = normalizedTimeArray n (h*k) w := by
  funext i
  simp only [normalizedTimeArray]
  ring

lemma normalizedTimeArray_mem_orderedTimes (n : ℕ) {h : ℝ} (hh : 0 < h)
    {w : TimeWeights n} (hw : timeWeightsPositive n w) :
    normalizedTimeArray n h w ∈ orderedTimes n h := by
  induction n generalizing h with
  | zero => simp
  | succ n ih =>
    let u : TimeWeights n := (w.1, Fin.init w.2)
    let v : ℝ := w.2 (Fin.last n)
    have hu : timeWeightsPositive n u := ⟨hw.1, fun i => hw.2 i.castSucc⟩
    have hv : 0 < v := hw.2 (Fin.last n)
    have hr : 0 < timeWeightRadius n u := timeWeightRadius_pos hu
    have he : snocTimeWeight n (u,v) = w := by
      apply Prod.ext
      · rfl
      · exact Fin.snoc_init_self w.2
    rw [← he, normalizedTimeArray_snoc n h u v (ne_of_gt hr), orderedTimes_snoc]
    have hq : 0 < timeWeightRadius n u / (timeWeightRadius n u + v) :=
      div_pos hr (add_pos hr hv)
    have hq1 : timeWeightRadius n u / (timeWeightRadius n u + v) < 1 :=
      (div_lt_one (add_pos hr hv)).2 (lt_add_of_pos_right _ hv)
    refine ⟨⟨mul_pos hh hq, by nlinarith⟩,?_⟩
    rw [normalizedTimeArray_scale, mul_one]
    exact ih (mul_pos hh hq) hu

/-- The validity flag checks horizon, all weights, and the actual denominator. -/
def gaussianTimeValid (n : ℕ) (h : ℝ) (g : GaussianTimeSeed n) : Prop :=
  0 < h ∧ timeWeightsPositive n (gaussianTimeWeights n g) ∧
    0 < timeWeightRadius n (gaussianTimeWeights n g)

lemma measurableSet_gaussianTimeValid (n : ℕ) (h : ℝ) :
    MeasurableSet {g | gaussianTimeValid n h g} := by
  unfold gaussianTimeValid
  exact (MeasurableSet.const _).inter
    (((measurableSet_timeWeightsPositive n).preimage (measurable_gaussianTimeWeights n)).inter
      (measurableSet_lt measurable_const
        ((measurable_timeWeightRadius n).comp (measurable_gaussianTimeWeights n))))

lemma gaussianTimeValid_ae (n : ℕ) {h : ℝ} (hh : 0 < h) :
    ∀ᵐ g ∂gaussianTimeSeedLaw n, gaussianTimeValid n h g := by
  filter_upwards [gaussianTimeWeights_positive_ae n] with g hg
  exact ⟨hh,hg,timeWeightRadius_pos hg⟩

lemma gaussianTimeInvalid_null (n : ℕ) {h : ℝ} (hh : 0 < h) :
    gaussianTimeSeedLaw n {g | ¬gaussianTimeValid n h g} = 0 :=
  ae_iff.mp (gaussianTimeValid_ae n hh)

/-- Every invalid input returns the caller's fixed fallback time array. -/
def gaussianTimeArray (n : ℕ) (h : ℝ) (fallback : Fin n → ℝ) (g : GaussianTimeSeed n) : Fin n → ℝ := by
  classical
  exact if gaussianTimeValid n h g then normalizedTimeArray n h (gaussianTimeWeights n g) else fallback

lemma gaussianTimeArray_of_invalid (n : ℕ) (h : ℝ) (fallback : Fin n → ℝ)
    (g : GaussianTimeSeed n) (hg : ¬gaussianTimeValid n h g) :
    gaussianTimeArray n h fallback g = fallback := by
  simp [gaussianTimeArray, hg]

lemma gaussianTimeArray_of_zero_denominator (n : ℕ) (h : ℝ) (fallback : Fin n → ℝ)
    (g : GaussianTimeSeed n) (hg : timeWeightRadius n (gaussianTimeWeights n g) = 0) :
    gaussianTimeArray n h fallback g = fallback := by
  apply gaussianTimeArray_of_invalid
  intro hvalid
  have := hvalid.2.2
  rw [hg] at this
  exact lt_irrefl 0 this

lemma measurable_gaussianTimeArray (n : ℕ) (h : ℝ) (fallback : Fin n → ℝ) :
    Measurable (gaussianTimeArray n h fallback) :=
  Measurable.ite (measurableSet_gaussianTimeValid n h)
    ((measurable_normalizedTimeArray n h).comp (measurable_gaussianTimeWeights n)) measurable_const

lemma gaussianTimeArray_mem_orderedTimes (n : ℕ) (h : ℝ) (fallback : Fin n → ℝ)
    (g : GaussianTimeSeed n) (hg : gaussianTimeValid n h g) :
    gaussianTimeArray n h fallback g ∈ orderedTimes n h := by
  rw [gaussianTimeArray, ite_eq_left hg]
  exact normalizedTimeArray_mem_orderedTimes n hg.1 hg.2.1

end SqrtDiffusion.Simulation
