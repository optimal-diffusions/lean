import DiffusionLower.Model.Class

/-!
# Positive query variances and restricted risks

The original oracle and transcript implementation accept a generic query
type. The manuscript's query type admits all strictly positive variances,
including ones below the terminal variance. Readdressing is just composition
of the query address; it supplies the same answers without inserting calls.
The supremum and almost-sure termination over a chosen class are separate
definitions, so neither silently quantifies over a larger class.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace DiffusionLower.Algorithm

variable {Ω Q Q' R O : Type*}
  [MeasurableSpace Ω] [MeasurableSpace Q] [MeasurableSpace Q']
  [MeasurableSpace R] [MeasurableSpace O]
  (A : Algorithm Ω Q R O) (e : Q → Q') (he : Measurable e)

def readdress : Algorithm Ω Q' R O where
  query n ω h := e (A.query n ω h)
  stop := A.stop
  out := A.out
  measurable_query n := he.comp (A.measurable_query n)
  measurable_stop := A.measurable_stop
  measurable_out := A.measurable_out

@[simp] theorem transcript_readdress (f : Q' → R) (ω : Ω) (n : ℕ) :
    (A.readdress e he).transcript f ω n = A.transcript (f ∘ e) ω n := rfl

@[simp] theorem stopped_readdress (f : Q' → R) (ω : Ω) (n : ℕ) :
    (A.readdress e he).stopped f ω n = A.stopped (f ∘ e) ω n := rfl

@[simp] theorem active_readdress (f : Q' → R) (ω : Ω) (n : ℕ) :
    (A.readdress e he).Active f ω n ↔ A.Active (f ∘ e) ω n := Iff.rfl

@[simp] theorem nthQuery_readdress (f : Q' → R) (ω : Ω) (n : ℕ) :
    (A.readdress e he).nthQuery f ω n = e (A.nthQuery (f ∘ e) ω n) := rfl

@[simp] theorem halts_readdress (f : Q' → R) (ω : Ω) :
    (A.readdress e he).Halts f ω ↔ A.Halts (f ∘ e) ω := Iff.rfl

@[simp] theorem queryCount_readdress (f : Q' → R) (ω : Ω) :
    (A.readdress e he).queryCount f ω = A.queryCount (f ∘ e) ω := rfl

@[simp] theorem expectedCount_readdress (f : Q' → R) (μ : Measure Ω) :
    (A.readdress e he).expectedCount f μ = A.expectedCount (f ∘ e) μ := rfl

@[simp] theorem result_readdress (f : Q' → R) (ω : Ω) :
    (A.readdress e he).result f ω = A.result (f ∘ e) ω := rfl

end DiffusionLower.Algorithm

namespace DiffusionLower

abbrev PositiveQuery (d : ℕ) := {q : Query d // 0 < q.1}

variable {d : ℕ} {D δ esc : ℝ}

/-- View a literally positive-query algorithm in the old ambient address type.
Nonpositive queries remain unreachable on every reply tape. -/
def Algorithm.embedPositive {Ω : Type*} [MeasurableSpace Ω]
    (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d)) :
    Algorithm Ω (Query d) (Euc d) (Euc d) :=
  A.readdress Subtype.val measurable_subtype_coe

theorem Algorithm.embedPositive_nthQuery_pos {Ω : Type*} [MeasurableSpace Ω]
    (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d)) (f : Query d → Euc d) (ω : Ω) (n : ℕ) :
    0 < (A.embedPositive.nthQuery f ω n).1 :=
  (A.nthQuery (f ∘ Subtype.val) ω n).property

def Input.positiveOracle (I : Input d D δ esc) : PositiveQuery d → Euc d :=
  I.oracle ∘ Subtype.val

theorem Input.measurable_positiveOracle (I : Input d D δ esc) :
    Measurable I.positiveOracle :=
  I.measurable_oracle.comp measurable_subtype_coe

/-- Every genuine Borel field on positive noise variances extends to the old
storage type. Irrelevant replies at nonpositive variance are chosen as zero. -/
def Field.ofPositive (f : PositiveQuery d → Euc d) : Field d :=
  fun t x => if h : 0 < t then f ⟨(t,x),h⟩ else 0

theorem Field.ofPositive_apply (f : PositiveQuery d → Euc d) (q : PositiveQuery d) :
    (Field.ofPositive f).onQueries q.val = f q := by
  simp [Field.ofPositive, Field.onQueries, q.property]

theorem Field.measurable_ofPositive {f : PositiveQuery d → Euc d} (hf : Measurable f) :
    Measurable ((Field.ofPositive f).onQueries) := by
  let S : Set (Query d) := {q | 0 < q.1}
  change Measurable fun q : Query d => if h : q ∈ S then f ⟨q,h⟩ else 0
  exact Measurable.dite (s := S) hf
    (measurable_const : Measurable fun _ : (Sᶜ : Set (Query d)) => (0 : Euc d))
    (measurableSet_lt measurable_const measurable_fst)

/-- Borel extensions introduce no constraint or change in the physical score
error at any variance covered by the manuscript. -/
theorem IsAdmissibleField.ofPositive {π : Measure (Euc d)} (hδ : 0 < δ)
    {f : PositiveQuery d → Euc d} (hf : Measurable f)
    (herr : ∀ t (ht : δ ≤ t),
      ENNReal.ofReal t *
        ∫⁻ x, ENNReal.ofReal (‖f ⟨(t,x), hδ.trans_le ht⟩ - exactScore π t x‖^2) ∂(smoothed π t)
        ≤ ENNReal.ofReal (esc^2)) :
    IsAdmissibleField d δ esc π (Field.ofPositive f) := by
  refine ⟨Field.measurable_ofPositive hf, fun t ht => ?_⟩
  simpa [Field.ofPositive, hδ.trans_le ht] using herr t ht

def Field.replaceBelow (δ : ℝ) (s arbitrary : Field d) : Field d :=
  fun t x => if t < δ then arbitrary t x else s t x

theorem Field.replaceBelow_of_lt (s arbitrary : Field d) {t : ℝ} (ht : t < δ) (x : Euc d) :
    s.replaceBelow δ arbitrary t x = arbitrary t x := by simp [Field.replaceBelow, ht]

theorem Field.replaceBelow_of_le (s arbitrary : Field d) {t : ℝ} (ht : δ ≤ t) (x : Euc d) :
    s.replaceBelow δ arbitrary t x = s t x := by simp [Field.replaceBelow, not_lt.mpr ht]

theorem IsAdmissibleField.replaceBelow {π : Measure (Euc d)} {s : Field d}
    (hs : IsAdmissibleField d δ esc π s)
    {arbitrary : Field d} (hm : Measurable fun q : Query d => arbitrary q.1 q.2) :
    IsAdmissibleField d δ esc π (s.replaceBelow δ arbitrary) := by
  constructor
  · change Measurable fun q : Query d => if q.1 < δ then arbitrary q.1 q.2 else s q.1 q.2
    exact Measurable.ite (measurableSet_lt measurable_fst measurable_const) hm hs.measurable
  · intro t ht
    simpa only [Field.replaceBelow_of_le s arbitrary ht] using hs.score_error t ht

section Restricted

variable {Ω : Type*} [MeasurableSpace Ω]
    (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
    (μ : Measure Ω) (S : Set (Input d D δ esc))

/-- Actual requested stopped output for one fixed admissible field. -/
def positiveOutput (I : Input d D δ esc) : Measure (Euc d) :=
  μ.map (A.result I.positiveOracle)

instance [IsProbabilityMeasure μ] (I : Input d D δ esc) :
    IsProbabilityMeasure (positiveOutput A μ I) :=
  (Measure.isProbabilityMeasure_map_iff
    (A.measurable_result' I.measurable_positiveOracle).aemeasurable).2 inferInstance

def positiveCountOn : ℝ≥0∞ :=
  ⨆ I : S, A.expectedCount I.val.positiveOracle μ

def positiveTerminatesOn : Prop :=
  ∀ I : S, μ {ω | A.Halts I.val.positiveOracle ω}ᶜ = 0

theorem positive_expectedCount_le_countOn (I : S) :
    A.expectedCount I.val.positiveOracle μ ≤ positiveCountOn A μ S :=
  le_iSup (fun J : S => A.expectedCount J.val.positiveOracle μ) I

/-- Exact paper orientation, taken over the same class as count and halt. -/
def positiveForwardKLOn : ℝ≥0∞ :=
  ⨆ I : S, InformationTheory.klDiv I.val.target (positiveOutput A μ I.val)

def positiveReverseKLOn : ℝ≥0∞ :=
  ⨆ I : S, InformationTheory.klDiv (positiveOutput A μ I.val) I.val.target

theorem positive_forwardKL_le_on (I : S) :
    InformationTheory.klDiv I.val.target (positiveOutput A μ I.val) ≤
      positiveForwardKLOn A μ S :=
  le_iSup (fun J : S => InformationTheory.klDiv J.val.target (positiveOutput A μ J.val)) I

theorem positive_reverseKL_le_on (I : S) :
    InformationTheory.klDiv (positiveOutput A μ I.val) I.val.target ≤
      positiveReverseKLOn A μ S :=
  le_iSup (fun J : S => InformationTheory.klDiv (positiveOutput A μ J.val) J.val.target) I

/-- Readdressing into the old total query space does not change the law of any
run (including its nonterminating branch). -/
theorem positiveOutput_eq_readdress (I : Input d D δ esc) :
    positiveOutput A μ I =
      outputLaw A.embedPositive μ I := rfl

/-- Full ambient old-class risks coincide without paying for a domain adapter;
for any smaller class, use the literal subtype definitions above. -/
theorem positiveCountOn_univ : positiveCountOn A μ (Set.univ : Set (Input d D δ esc)) =
    uniformCount A.embedPositive μ D δ esc := by
  apply le_antisymm
  · exact iSup_le fun I => expectedCount_le_uniformCount A.embedPositive μ D δ esc I.val
  · exact iSup_le fun I => positive_expectedCount_le_countOn A μ Set.univ ⟨I,Set.mem_univ I⟩

theorem positiveTerminatesOn_univ :
    positiveTerminatesOn A μ (Set.univ : Set (Input d D δ esc)) ↔
      TerminatesAS A.embedPositive μ D δ esc :=
  ⟨fun h I => h ⟨I, Set.mem_univ _⟩, fun h I => h I.val⟩

theorem positiveForwardKLOn_univ :
    positiveForwardKLOn A μ (Set.univ : Set (Input d D δ esc)) =
      uniformForwardKL A.embedPositive μ D δ esc := by
  apply le_antisymm
  · exact iSup_le fun I => forwardKL_le_uniform A.embedPositive μ D δ esc I.val
  · exact iSup_le fun I => positive_forwardKL_le_on A μ Set.univ ⟨I,Set.mem_univ I⟩

theorem positiveReverseKLOn_univ :
    positiveReverseKLOn A μ (Set.univ : Set (Input d D δ esc)) =
      uniformReverseKL A.embedPositive μ D δ esc := by
  apply le_antisymm
  · exact iSup_le fun I => reverseKL_le_uniform A.embedPositive μ D δ esc I.val
  · exact iSup_le fun I => positive_reverseKL_le_on A μ Set.univ ⟨I,Set.mem_univ I⟩

end Restricted

/-- A legal positive query can be strictly below the terminal variance. -/
def earlyPositiveQuery (d : ℕ) {δ : ℝ} (hδ : 0 < δ) (x : Euc d) : PositiveQuery d :=
  ⟨(δ / 2, x), by positivity⟩

theorem earlyPositiveQuery_lt {δ : ℝ} (hδ : 0 < δ) (x : Euc d) :
    (earlyPositiveQuery d hδ x).val.1 < δ := by
  change δ / 2 < δ
  linarith

/-- Regression for any arbitrary fixed below-terminal reply, not just zero.
The same field replacement continues to obey the original upper-variance
quadratic score promise by `IsAdmissibleField.replaceBelow`. -/
theorem earlyPositiveQuery_reads_arbitrary (s arbitrary : Field d)
    {δ : ℝ} (hδ : 0 < δ) (x : Euc d) :
    (s.replaceBelow δ arbitrary).onQueries (earlyPositiveQuery d hδ x).val = arbitrary (δ / 2) x :=
  s.replaceBelow_of_lt arbitrary (earlyPositiveQuery_lt hδ x) x

end DiffusionLower
