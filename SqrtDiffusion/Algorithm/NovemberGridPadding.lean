import SqrtDiffusion.Probability.AdaptiveHellingerSharedRecording

/-! State/look-up and padding for the November uniform aligned dyadic grid.
The exact completion kernel at a fixed grid site and level does not read the
predictor tape. Both terminal branches keep the carried physical endpoint. -/

noncomputable section

open MeasureTheory ProbabilityTheory Finset Preorder

namespace SqrtDiffusion.NovemberGridPadding

abbrev Site (N : ℕ) := Fin (N + 1)
abbrev Level (J : ℕ) := Fin (J + 1)
abbrev State (N : ℕ) (Z : Type*) := Site N × Z
abbrev Draw (J : ℕ) (Ω : Type*) := Level J × Ω
abbrev Input (N J : ℕ) (Z Ω : Type*) := State N Z × Draw J Ω

def terminal (N : ℕ) : Site N := ⟨N, Nat.lt_succ_self N⟩
def lengthSlots {J : ℕ} (j : Level J) : ℕ := 2 ^ j.val
def admissible {N J : ℕ} (s : Site N) (j : Level J) : Prop :=
  lengthSlots j ∣ s.val ∧ s.val + lengthSlots j ≤ N

/-- Total extension on all record rows. The clamp is inactive for every
admissible selector result, including a step that lands exactly at the end. -/
def nextSite {N J : ℕ} (s : Site N) (j : Level J) : Site N :=
  ⟨min N (s.val + lengthSlots j), Nat.lt_succ_of_le (min_le_left _ _)⟩

theorem nextSite_admissible {N J : ℕ} (s : Site N) (j : Level J) (h : admissible s j) :
    (nextSite s j).val = s.val + lengthSlots j := min_eq_right h.2

theorem nextSite_terminal {N J : ℕ} (s : Site N) (j : Level J) (h : s.val = N) :
    nextSite s j = s := by
  apply Fin.ext
  change min N (s.val + lengthSlots j) = s.val
  rw [h, min_eq_left (Nat.le_add_right _ _)]

theorem progress_site {N J : ℕ} (s : Site N) (j : Level J) :
    min N (s.val + 1) ≤ (nextSite s j).val := by
  have h : 0 < lengthSlots j := by unfold lengthSlots; positivity
  exact min_le_min_left _ (by omega)

section Kernels

variable {N J : ℕ} {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]

/-- Finite discrete lookup of the genuine total rows, not a conditional
distribution version constructed under either experiment's own law. -/
def dispatch {I X Y : Type*} [MeasurableSpace I] [MeasurableSpace X] [MeasurableSpace Y]
    [Countable I] [MeasurableSingletonClass I] (T : I → Kernel X Y) : Kernel (I × X) Y :=
  ⟨fun p ↦ T p.1 p.2, measurable_from_prod_countable_right fun i ↦ (T i).measurable⟩

instance {I X Y : Type*} [MeasurableSpace I] [MeasurableSpace X] [MeasurableSpace Y]
    [Countable I] [MeasurableSingletonClass I] (T : I → Kernel X Y)
    [∀ i, IsMarkovKernel (T i)] : IsMarkovKernel (dispatch T) where
  isProbabilityMeasure p := inferInstanceAs (IsProbabilityMeasure (T p.1 p.2))

abbrev Addr (N J : ℕ) := Site N × Level J

def exactLookup (E : Addr N J → Kernel Z Z) : Kernel (Input N J Z Ω) Z :=
  (dispatch E).comap (fun p ↦ ((p.1.1,p.2.1),p.1.2)) (by fun_prop)

def implementedLookup (E : Addr N J → Kernel (Z × Ω) Z) : Kernel (Input N J Z Ω) Z :=
  (dispatch E).comap (fun p ↦ ((p.1.1,p.2.1),(p.1.2,p.2.2))) (by fun_prop)

instance (E : Addr N J → Kernel Z Z) [∀ a, IsMarkovKernel (E a)] :
    IsMarkovKernel (exactLookup (Ω := Ω) E) := by
  unfold exactLookup
  infer_instance

instance (E : Addr N J → Kernel (Z × Ω) Z) [∀ a, IsMarkovKernel (E a)] :
    IsMarkovKernel (implementedLookup E) := by
  unfold implementedLookup
  infer_instance

@[simp] theorem exactLookup_apply (E : Addr N J → Kernel Z Z) (p : Input N J Z Ω) :
    exactLookup E p = E (p.1.1,p.2.1) p.1.2 := rfl

@[simp] theorem implementedLookup_apply (E : Addr N J → Kernel (Z × Ω) Z) (p : Input N J Z Ω) :
    implementedLookup E p = E (p.1.1,p.2.1) (p.1.2,p.2.2) := rfl

def activeSet : Set (State N Z) := {p | p.1.val < N}

local instance activeSetDecidable : DecidablePred (· ∈ activeSet (N := N) (Z := Z)) :=
  fun x ↦ inferInstanceAs (Decidable (x.1.val < N))

theorem measurable_activeSet : MeasurableSet (activeSet (N := N) (Z := Z)) :=
  (MeasurableSet.of_discrete : MeasurableSet {i : Site N | i.val < N}).preimage measurable_fst

theorem measurable_activeInput :
    MeasurableSet {p : Input N J Z Ω | p.1.1.val < N} :=
  measurable_activeSet.preimage measurable_fst

/-- Record the actual selector and actual predictor draw when active. The
inactive record is a supplied common dummy (e.g. level zero and zero tape). -/
def paddedRecording (selector : Kernel (State N Z) (Level J))
    (predictor : Kernel (State N Z × Level J) Ω) (dummy : Draw J Ω) :
    Kernel (State N Z) (Draw J Ω) :=
  Kernel.piecewise measurable_activeSet (selector ⊗ₖ predictor)
    (Kernel.deterministic (fun _ ↦ dummy) measurable_const)

instance (selector : Kernel (State N Z) (Level J))
    (predictor : Kernel (State N Z × Level J) Ω) (dummy : Draw J Ω)
    [IsMarkovKernel selector] [IsMarkovKernel predictor] :
    IsMarkovKernel (paddedRecording selector predictor dummy) := by
  unfold paddedRecording
  infer_instance

theorem paddedRecording_active (selector : Kernel (State N Z) (Level J))
    (predictor : Kernel (State N Z × Level J) Ω) (dummy : Draw J Ω) (x : State N Z)
    (hx : x.1.val < N) : paddedRecording selector predictor dummy x = (selector ⊗ₖ predictor) x := by
  unfold paddedRecording
  rw [Kernel.piecewise_apply]
  split_ifs with h
  · rfl
  · exact (h hx).elim

theorem paddedRecording_inactive (selector : Kernel (State N Z) (Level J))
    (predictor : Kernel (State N Z × Level J) Ω) (dummy : Draw J Ω) (x : State N Z)
    (hx : ¬ x.1.val < N) : paddedRecording selector predictor dummy x = Measure.dirac dummy := by
  unfold paddedRecording
  rw [Kernel.piecewise_apply]
  split_ifs with h
  · exact (hx h).elim
  · exact Kernel.deterministic_apply _ _

def paddedValue (E : Kernel (Input N J Z Ω) Z) : Kernel (Input N J Z Ω) Z :=
  Kernel.piecewise measurable_activeInput E (Kernel.deterministic (fun p ↦ p.1.2) (by fun_prop))

instance (E : Kernel (Input N J Z Ω) Z) [IsMarkovKernel E] :
    IsMarkovKernel (paddedValue E) := by unfold paddedValue; infer_instance

def destination (p : Input N J Z Ω) : Site N := nextSite p.1.1 p.2.1

theorem measurable_destination : Measurable (destination (N := N) (J := J) (Z := Z) (Ω := Ω)) :=
  (measurable_of_finite (fun a : Addr N J ↦ nextSite a.1 a.2)).comp
    (by fun_prop : Measurable (fun p : Input N J Z Ω ↦ (p.1.1,p.2.1)))

private def carry (p : Input N J Z Ω × Z) : State N Z := (destination p.1,p.2)

private theorem measurable_carry : Measurable (carry (N := N) (J := J) (Z := Z) (Ω := Ω)) :=
  (measurable_destination.comp measurable_fst).prodMk measurable_snd

/-- Attach the mechanically computed grid site to the sampled endpoint. -/
def paddedCompletion (E : Kernel (Input N J Z Ω) Z) : Kernel (Input N J Z Ω) (State N Z) :=
  (Kernel.id.prod (paddedValue E)).map carry

instance (E : Kernel (Input N J Z Ω) Z) [IsMarkovKernel E] :
    IsMarkovKernel (paddedCompletion E) := by
  unfold paddedCompletion
  exact Kernel.IsMarkovKernel.map _ measurable_carry

theorem paddedCompletion_apply (E : Kernel (Input N J Z Ω) Z) [IsMarkovKernel E]
    (p : Input N J Z Ω) :
    paddedCompletion E p = (paddedValue E p).map (Prod.mk (destination p)) := by
  rw [paddedCompletion, Kernel.map_apply _ measurable_carry,
    Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
    Measure.map_map measurable_carry measurable_prodMk_left]
  rfl

theorem paddedCompletion_active (E : Kernel (Input N J Z Ω) Z) [IsMarkovKernel E]
    (p : Input N J Z Ω) (hp : p.1.1.val < N) :
    paddedCompletion E p = (E p).map (Prod.mk (destination p)) := by
  simp [paddedCompletion_apply, paddedValue, Kernel.piecewise_apply, hp]

theorem paddedCompletion_inactive (E : Kernel (Input N J Z Ω) Z) [IsMarkovKernel E]
    (p : Input N J Z Ω) (hp : ¬ p.1.1.val < N) :
    paddedCompletion E p = Measure.dirac p.1 := by
  have he : p.1.1.val = N := by have := p.1.1.isLt; omega
  simp only [paddedCompletion_apply, paddedValue, Kernel.piecewise_apply, Set.mem_ofPred_eq,
    ite_eq_right hp, Kernel.deterministic_apply, Measure.map_dirac' measurable_prodMk_left]
  change Measure.dirac (nextSite p.1.1 p.2.1,p.1.2) = _
  rw [nextSite_terminal _ _ he]

end Kernels

section DeterministicTail

variable {N J : ℕ} {Z : Type*}

def oneStep (x : State N Z) (j : Level J) (y : Z) : State N Z :=
  if x.1.val < N then (nextSite x.1 j,y) else x

def run (x : State N Z) (levels : ℕ → Level J) (ends : ℕ → Z) : ℕ → State N Z
  | 0 => x
  | i+1 => oneStep (run x levels ends i) (levels i) (ends i)

theorem oneStep_progress (x : State N Z) (j : Level J) (y : Z) :
    min N (x.1.val + 1) ≤ (oneStep x j y).1.val := by
  by_cases h : x.1.val < N
  · simpa [oneStep, h] using progress_site x.1 j
  · have he : x.1.val = N := by have := x.1.isLt; omega
    simp [oneStep, he]

/-- Deterministic fine-grid horizon, independent of any smaller stochastic cap. -/
theorem run_site_ge (x : State N Z) (levels : ℕ → Level J) (ends : ℕ → Z) (i : ℕ) :
    min N i ≤ (run x levels ends i).1.val := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h := oneStep_progress (run x levels ends i) (levels i) (ends i)
    change min N (i+1) ≤ (oneStep (run x levels ends i) (levels i) (ends i)).1.val
    omega

theorem run_terminal (x : State N Z) (levels : ℕ → Level J) (ends : ℕ → Z) :
    (run x levels ends N).1 = terminal N := by
  apply Fin.ext
  have h := run_site_ge x levels ends N
  have h' := (run x levels ends N).1.isLt
  simp only [min_self] at h
  change (run x levels ends N).1.val = N
  omega

/-- The entire endpoint is retained after termination, not just the site. -/
theorem run_tail (x : State N Z) (levels : ℕ → Level J) (ends : ℕ → Z) (t : ℕ) :
    run x levels ends (N + t) = run x levels ends N := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change oneStep (run x levels ends (N + t)) (levels (N + t)) (ends (N + t)) = _
    rw [ih]
    have h := run_terminal x levels ends
    have h' : ¬ (run x levels ends N).1.val < N := by rw [h]; exact Nat.lt_irrefl _
    simp [oneStep, h']

end DeterministicTail

end SqrtDiffusion.NovemberGridPadding
