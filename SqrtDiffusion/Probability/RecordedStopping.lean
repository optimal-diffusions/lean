import SqrtDiffusion.Probability.StoppedMap
import SqrtDiffusion.Probability.HellingerMap

/-!
# Recorded stopping laws

A common measurable flag records whether stopping occurred. On flagged
histories a measurable truncation map is applied; other histories are retained.
The original record is a lossless measurable embedding, and no-stop
full-history restrictions agree by construction.

For a sequential application, the truncation must be the first-stop absorbing
history map. Its equality with a separately defined absorbing-kernel law is an
additional interface obligation, not an assumption used inside these proofs.
-/

open MeasureTheory

namespace SqrtDiffusion

variable {Ω : Type*} [MeasurableSpace Ω]

def recordFlag (b : Ω → Bool) (x : Ω) : Ω × Bool := (x, b x)

def stoppedRecord (c : Ω → Ω) (b : Ω → Bool) (x : Ω) : Ω × Bool :=
  censorFlagged c (recordFlag b x)

theorem measurableEmbedding_recordFlag (b : Ω → Bool) (hb : Measurable b) :
    MeasurableEmbedding (recordFlag b) where
  injective := by
    intro x y h
    exact congrArg Prod.fst h
  measurable := measurable_id.prodMk hb
  measurableSet_image' := by
    intro s hs
    have heq : recordFlag b '' s = {y : Ω × Bool | y.1 ∈ s ∧ y.2 = b y.1} := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨hx, rfl⟩
      · rintro ⟨hs', hb'⟩
        exact ⟨y.1, hs', by simp only [recordFlag, ← hb']⟩
    rw [heq]
    exact (measurable_fst hs).inter (measurableSet_eq_fun measurable_snd (hb.comp measurable_fst))

theorem measurable_stoppedRecord (c : Ω → Ω) (hc : Measurable c)
    (b : Ω → Bool) (hb : Measurable b) : Measurable (stoppedRecord c b) :=
  (measurable_censorFlagged c hc).comp (measurableEmbedding_recordFlag b hb).measurable

theorem map_stoppedRecord (P : Measure Ω) (c : Ω → Ω) (hc : Measurable c)
    (b : Ω → Bool) (hb : Measurable b) :
    P.map (stoppedRecord c b) = (P.map (recordFlag b)).map (censorFlagged c) := by
  rw [Measure.map_map (measurable_censorFlagged c hc) (measurableEmbedding_recordFlag b hb).measurable]
  rfl

/-- The stopped law agrees with the full original record on no-stop histories. -/
theorem stoppedRecord_restrict_noStop (P : Measure Ω) (c : Ω → Ω) (hc : Measurable c)
    (b : Ω → Bool) (hb : Measurable b) :
    (P.map (stoppedRecord c b)).restrict {x | x.2 = false} =
      (P.map (recordFlag b)).restrict {x | x.2 = false} := by
  rw [map_stoppedRecord P c hc b hb]
  exact censorFlagged_restrict_noStop _ c hc

theorem measureReal_recordFlag_true (P : Measure Ω) (b : Ω → Bool) (hb : Measurable b) :
    (P.map (recordFlag b)).real {x | x.2 = true} = P.real {x | b x = true} := by
  have hs : MeasurableSet {x : Ω × Bool | x.2 = true} :=
    measurable_snd (measurableSet_singleton true)
  rw [measureReal_def, Measure.map_apply (measurableEmbedding_recordFlag b hb).measurable hs]
  rfl

/-- Original-history Hellinger bound for a common recorded stopping transformation. -/
theorem squaredHellinger_le_three_stoppedRecord (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (c : Ω → Ω) (hc : Measurable c) (b : Ω → Bool) (hb : Measurable b) :
    squaredHellinger P Q ≤ 3 * P.real {x | b x = true} +
      3 * squaredHellinger (P.map (stoppedRecord c b)) (Q.map (stoppedRecord c b)) := by
  have h := squaredHellinger_le_three_censorFlagged
    (P.map (recordFlag b)) (Q.map (recordFlag b)) c hc
  rw [squaredHellinger_map P Q (measurableEmbedding_recordFlag b hb)] at h
  simp only [← map_stoppedRecord P c hc b hb, ← map_stoppedRecord Q c hc b hb] at h
  simpa only [measureReal_recordFlag_true P b hb] using h

/-- Event transfer for the original histories, with the source's explicit constant four. -/
theorem measureReal_le_stoppedRecord (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (c : Ω → Ω) (hc : Measurable c) (b : Ω → Bool) (hb : Measurable b)
    (A : Set Ω) (hA : MeasurableSet A) :
    Q.real A ≤ 2 * P.real A + 4 * P.real {x | b x = true} +
      4 * squaredHellinger (P.map (stoppedRecord c b)) (Q.map (stoppedRecord c b)) := by
  have h := measureReal_le_of_restrict_eq
    (P.map (recordFlag b)) (Q.map (recordFlag b))
    (P.map (stoppedRecord c b)) (Q.map (stoppedRecord c b))
    {x | x.2 = false} (measurable_snd (measurableSet_singleton false))
    (stoppedRecord_restrict_noStop P c hc b hb).symm
    (stoppedRecord_restrict_noStop Q c hc b hb).symm (Prod.fst ⁻¹' A)
  have hflag : {x : Ω × Bool | x.2 = false}ᶜ = {x | x.2 = true} := by
    ext x
    cases x.2 <;> simp
  have hmass (μ : Measure Ω) : (μ.map (recordFlag b)).real (Prod.fst ⁻¹' A) = μ.real A := by
    rw [measureReal_def, Measure.map_apply (measurableEmbedding_recordFlag b hb).measurable
      (measurable_fst hA)]
    rfl
  simpa only [hmass P, hmass Q, hflag, measureReal_recordFlag_true P b hb] using h

/-- The source terminal-TV estimate with the stop flag retained in the stopped-law comparison. -/
theorem totalVariationDistance_map_le_stoppedRecord {β : Type*} [MeasurableSpace β]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (c : Ω → Ω) (hc : Measurable c) (b : Ω → Bool) (hb : Measurable b)
    (f : Ω → β) (hf : Measurable f) (ε₁ ε₂ : ℝ)
    (hstop : P.real {x | b x = true} ≤ ε₁)
    (hH : squaredHellinger (P.map (stoppedRecord c b)) (Q.map (stoppedRecord c b)) ≤ ε₂) :
    totalVariationDistance (P.map f) (Q.map f) ≤ 3 * ε₁ + Real.sqrt ε₂ + 2 * ε₂ := by
  have hm := (measurableEmbedding_recordFlag b hb).measurable
  have hflag : {x : Ω × Bool | x.2 = false}ᶜ = {x | x.2 = true} := by
    ext x
    cases x.2 <;> simp
  have hmass : (P.map (recordFlag b)).real {x | x.2 = false}ᶜ ≤ ε₁ := by
    rw [hflag, measureReal_recordFlag_true P b hb]
    exact hstop
  have h := totalVariationDistance_map_le_of_restrict_eq
    (P.map (recordFlag b)) (Q.map (recordFlag b))
    (P.map (stoppedRecord c b)) (Q.map (stoppedRecord c b))
    {x | x.2 = false} (measurable_snd (measurableSet_singleton false))
    (stoppedRecord_restrict_noStop P c hc b hb).symm
    (stoppedRecord_restrict_noStop Q c hc b hb).symm
    (fun x : Ω × Bool ↦ f x.1) (hf.comp measurable_fst) ε₁ ε₂ hmass hH
  have hmap (μ : Measure Ω) :
      (μ.map (recordFlag b)).map (fun x : Ω × Bool ↦ f x.1) = μ.map f := by
    have hf' : Measurable (fun x : Ω × Bool ↦ f x.1) := hf.comp measurable_fst
    rw [Measure.map_map hf' hm]
    rfl
  simpa only [hmap P, hmap Q] using h

end SqrtDiffusion
