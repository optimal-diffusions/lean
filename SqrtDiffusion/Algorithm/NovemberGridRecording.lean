import SqrtDiffusion.Algorithm.NovemberGridPadding

/-! The finite recorded comparison on the November fine grid. Every live
comparison is between the untagged physical endpoint laws at the actual
selected site and dyadic level. A padded row has no local error. -/

open MeasureTheory ProbabilityTheory Finset Preorder

noncomputable section

namespace SqrtDiffusion.NovemberGridPadding

universe u

def physicalTime {N : ℕ} (uMin hFine : ℝ) (s : Site N) : ℝ :=
  uMin + (s.val : ℝ) * hFine

def physicalLength {J : ℕ} (hFine : ℝ) (j : Level J) : ℝ :=
  (lengthSlots j : ℝ) * hFine

theorem physicalTime_nextSite_of_admissible {N J : ℕ} (uMin hFine : ℝ)
    (s : Site N) (j : Level J) (h : admissible s j) :
    physicalTime uMin hFine (nextSite s j) =
      physicalTime uMin hFine s + physicalLength hFine j := by
  unfold physicalTime physicalLength
  rw [nextSite_admissible s j h, Nat.cast_add, add_mul, add_assoc]

abbrev History (N J : ℕ) (Z Ω : Type u) (i : ℕ) :=
  SharedRecordingHistory (State N Z) (Draw J Ω) (State N Z) i

variable {N J : ℕ} {Z Ω : Type u} [MeasurableSpace Z] [MeasurableSpace Ω]

def stateAt : (i : ℕ) → History N J Z Ω i → State N Z
  | 0, h => recordedBase 0 h
  | i+1, h => (recordedDraws (i+1) h ⟨i,Nat.lt_succ_self i⟩).2

theorem measurable_stateAt (i : ℕ) :
    Measurable (stateAt (N := N) (J := J) (Z := Z) (Ω := Ω) i) := by
  cases i with
  | zero => exact measurable_recordedBase 0
  | succ i =>
    have h : Measurable (fun f : Fin (i+1) → Draw J Ω × State N Z =>
      f ⟨i,Nat.lt_succ_self i⟩) := measurable_pi_apply _
    exact measurable_snd.comp (h.comp (measurable_recordedDraws (i+1)))

def liftedInput (i : ℕ) (p : History N J Z Ω i × Draw J Ω) : Input N J Z Ω :=
  (stateAt i p.1,p.2)

theorem measurable_liftedInput (i : ℕ) :
    Measurable (liftedInput (N := N) (J := J) (Z := Z) (Ω := Ω) i) :=
  ((measurable_stateAt i).comp measurable_fst).prodMk measurable_snd

def liftedRecording (selector : Kernel (State N Z) (Level J))
    (predictor : Kernel (State N Z × Level J) Ω) (dummy : Draw J Ω)
    (i : ℕ) : Kernel (History N J Z Ω i) (Draw J Ω) :=
  (paddedRecording selector predictor dummy).comap (stateAt i) (measurable_stateAt i)

instance (selector : Kernel (State N Z) (Level J))
    (predictor : Kernel (State N Z × Level J) Ω) (dummy : Draw J Ω)
    [IsMarkovKernel selector] [IsMarkovKernel predictor] (i : ℕ) :
    IsMarkovKernel (liftedRecording selector predictor dummy i) := by
  unfold liftedRecording
  infer_instance

def liftedCompletion (E : Kernel (Input N J Z Ω) Z)
    (i : ℕ) : Kernel (History N J Z Ω i × Draw J Ω) (State N Z) :=
  (paddedCompletion E).comap (liftedInput i) (measurable_liftedInput i)

instance (E : Kernel (Input N J Z Ω) Z) [IsMarkovKernel E] (i : ℕ) :
    IsMarkovKernel (liftedCompletion E i) := by
  unfold liftedCompletion
  infer_instance

def active (i : ℕ) (p : History N J Z Ω i × Draw J Ω) : Bool :=
  decide ((liftedInput i p).1.1.val < N)

theorem liftedCompletion_inactive (E D : Kernel (Input N J Z Ω) Z)
    [IsMarkovKernel E] [IsMarkovKernel D]
    (i : ℕ) (p : History N J Z Ω i × Draw J Ω) (hp : active i p = false) :
    liftedCompletion E i p = liftedCompletion D i p := by
  have h : ¬ (liftedInput i p).1.1.val < N := by simpa [active] using hp
  simp only [liftedCompletion, Kernel.comap_apply, paddedCompletion_inactive _ _ h]

/-- The deterministic time tag does not change live endpoint Hellinger loss. -/
theorem squaredHellinger_paddedCompletion_active (E D : Kernel (Input N J Z Ω) Z)
    [IsMarkovKernel E] [IsMarkovKernel D] (p : Input N J Z Ω) (hp : p.1.1.val < N) :
    squaredHellinger (paddedCompletion E p) (paddedCompletion D p) =
      squaredHellinger (E p) (D p) := by
  have h := squaredHellinger_map (E p) (D p) (measurableEmbedding_prodMk_left (destination p))
  rw [squaredHellinger_eq_two_sub_integral_sqrtDensity _ (paddedCompletion D p),
    squaredHellinger_eq_two_sub_integral_sqrtDensity (E p) (D p)]
  rw [squaredHellinger_eq_two_sub_integral_sqrtDensity _ ((D p).map (Prod.mk (destination p))),
    squaredHellinger_eq_two_sub_integral_sqrtDensity (E p) (D p)] at h
  simpa only [paddedCompletion_active _ p hp] using h

variable [MeasurableSpace.CountablyGenerated Z] [MeasurableSpace.CountablyGenerated Ω]
variable (selector : Kernel (State N Z) (Level J))
    (predictor : Kernel (State N Z × Level J) Ω) (dummy : Draw J Ω)
    [IsMarkovKernel selector] [IsMarkovKernel predictor]
    (E : Addr N J → Kernel Z Z) (D : Addr N J → Kernel (Z × Ω) Z)
    [∀ a, IsMarkovKernel (E a)] [∀ a, IsMarkovKernel (D a)]

abbrev exactComplete := liftedCompletion (exactLookup (Ω := Ω) E)
abbrev implComplete := liftedCompletion (implementedLookup D)

def startTag (z : Z) : State N Z := (⟨0,Nat.zero_lt_succ N⟩,z)

def exactLaw (μ : Measure Z) (n : ℕ) : Measure (History N J Z Ω n) :=
  sharedRecordingLaw (μ.map (startTag (N := N))) (liftedRecording selector predictor dummy)
    (exactComplete (Ω := Ω) E) n

def implLaw (ν : Measure Z) (n : ℕ) : Measure (History N J Z Ω n) :=
  sharedRecordingLaw (ν.map (startTag (N := N))) (liftedRecording selector predictor dummy)
    (implComplete D) n

instance (μ : Measure Z) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (exactLaw selector predictor dummy E μ n) := by
  unfold exactLaw
  infer_instance

instance (ν : Measure Z) [IsProbabilityMeasure ν] (n : ℕ) :
    IsProbabilityMeasure (implLaw selector predictor dummy D ν n) := by
  unfold implLaw
  infer_instance

def liveLoss (i : ℕ) (p : History N J Z Ω i × Draw J Ω) : ℝ :=
  let q := liftedInput i p
  if q.1.1.val < N then
    squaredHellinger (E (q.1.1,q.2.1) q.1.2) (D (q.1.1,q.2.1) (q.1.2,q.2.2))
  else 0

/-- Concrete finite-grid comparison into a common measurably postprocessed
carried endpoint. This does not identify either endpoint law with a stochastic
diffusion or assert that a selector has the manuscript's numerical bounds. -/
theorem squaredHellinger_finiteGridOutput_le
    (μ ν : Measure Z) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (n : ℕ) {Y : Type*} [MeasurableSpace Y] (scale : Z → Y) (hscale : Measurable scale) :
    squaredHellinger ((exactLaw selector predictor dummy E μ n).map
        (fun h ↦ scale (stateAt n h).2))
      ((implLaw selector predictor dummy D ν n).map
        (fun h ↦ scale (stateAt n h).2)) ≤
        4 * squaredHellinger μ ν +
          4 * ∫ h, ∑ i : Fin n,
            liveLoss E D i (recordedAugmentation i n i.isLt h)
          ∂(exactLaw selector predictor dummy E μ n) := by
  have h := squaredHellinger_sharedRecordingLaw_map_le_active
    (μ.map (startTag (N := N))) (ν.map (startTag (N := N)))
    (liftedRecording selector predictor dummy) (exactComplete (Ω := Ω) E) (implComplete D) n
    (fun x ↦ scale (stateAt n x).2)
    (hscale.comp (measurable_snd.comp (measurable_stateAt n))) active
    (liftedCompletion_inactive (exactLookup E) (implementedLookup D))
  have heq (i : ℕ) (p : History N J Z Ω i × Draw J Ω) :
      (if active i p then sharedRecordingLocalLoss
          (exactComplete (Ω := Ω) E) (implComplete D) i p else 0) = liveLoss E D i p := by
    by_cases hp : (liftedInput i p).1.1.val < N
    · simpa [active, hp, liveLoss, sharedRecordingLocalLoss, exactComplete,
        implComplete, liftedCompletion, Kernel.comap_apply] using
          squaredHellinger_paddedCompletion_active (exactLookup E)
            (implementedLookup D) (liftedInput i p) hp
    · simp [active, liveLoss, hp]
  have hemb : MeasurableEmbedding (startTag (N := N) (Z := Z)) :=
    measurableEmbedding_prodMk_left (⟨0,Nat.zero_lt_succ N⟩ : Site N)
  rw [squaredHellinger_map μ ν hemb] at h
  simp only [heq] at h
  exact h

end SqrtDiffusion.NovemberGridPadding
