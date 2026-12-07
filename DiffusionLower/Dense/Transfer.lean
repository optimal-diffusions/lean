import DiffusionLower.Dense.Input
import DiffusionLower.Reduction.ReferenceKL
import DiffusionLower.Model.Class

/-!
# Actual dense-family private events and reference transfer

Source: `lem:common-embedding` and `lem:reference-kl`. All private and revealing
probabilities are the proved probabilities of the actual independent dense
books, before the model's reference reduction is applied.
-/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

namespace DiffusionLower.Dense
noncomputable section

/-- The actual local private mass at the actual floor dimension, with the
proved common exponential remainder. -/
theorem target_private_mass_sub_remainder {D beta : ℝ}
    (hD : dimensionThreshold ≤ D) (C : Book (localDimension D))
    (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1) :
    beta - remainder D ≤
      (smoothed (prior C beta) terminalVariance).real (privateSet C terminalVariance) := by
  have ht := witness_tail_le_remainder (dimensionThreshold_spec hD).1
  have hmass := target_private_mass (localDimension_pos_of_threshold hD) C hbeta hbeta'
    terminalVariance_pos
  have he : 0 ≤ Real.exp (-witnessTailRate * (localDimension D : ℝ)) :=
    (Real.exp_pos _).le
  nlinarith

/-- At every fixed local output point, the actual full product book law has
private-hit probability at most the proved source remainder. -/
theorem bookLaw_private_hit_le_remainder {D : ℝ} (hD : dimensionThreshold ≤ D)
    (x : Euc (localDimension D)) :
    bookLaw (localDimension D) {C | x ∈ privateSet C terminalVariance} ≤
      ENNReal.ofReal (remainder D) := by
  have : IsProbabilityMeasure (bookLaw (localDimension D)) :=
    isProbabilityMeasure_bookLaw (localDimension_pos_of_threshold hD)
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal (remainder_pos D).le]
  exact (bookLaw_private_hit_le (localDimension_pos_of_threshold hD) terminalVariance_pos x).trans
    (private_hit_le_remainder (dimensionThreshold_spec hD).1)

/-- The actual floor and beta cutoff discharge the complete two-event
visibility estimate, uniformly over every local query. -/
theorem revealingSet_visibility_of_dimension {D beta K : ℝ}
    (hD : dimensionThreshold ≤ D)
    (hbeta : (2 : ℝ)^(-(localDimension D : ℝ)/4) ≤ beta)
    (hbeta' : beta ≤ 1/2) (hK : 1 ≤ K) (q : Query (localDimension D)) :
    bookLaw (localDimension D) {C | q ∈ revealingSet C beta K terminalVariance
      (budget (localDimension D) visibilityBudgetConstant beta K)} ≤ ENNReal.ofReal (3/K) := by
  have hb : 0 < beta := (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ)<2) _).trans_le hbeta
  exact revealingSet_visibility_of_size_condition (localDimension_pos_of_threshold hD)
    hb hbeta' hK terminalVariance_pos le_rfl
    (visibilityDimension_spec (dimensionThreshold_spec hD).2.1 le_rfl hbeta) q

/-- The literal ambient private cylinder. -/
def ambientPrivateSet {m d : ℕ} (hmd : m ≤ d) (δ : ℝ) (C : Book m) : Set (Euc d) :=
  embeddedPrivateSet hmd (inputScale δ) (privateSet C terminalVariance)

/-- The literal ambient revealing event, including the empty nonpositive branch. -/
def ambientRevealingSet {m d : ℕ} (hmd : m ≤ d) (δ : ℝ) (C : Book m)
    (beta K : ℝ) : Set (Query d) :=
  embeddedRevealingSet hmd (inputScale δ)
    (revealingSet C beta K terminalVariance (budget m visibilityBudgetConstant beta K))

theorem measurableSet_joint_ambientPrivateSet {m d : ℕ} (hmd : m ≤ d) (δ : ℝ) :
    MeasurableSet {p : Book m × Euc d | p.2 ∈ ambientPrivateSet hmd δ p.1} :=
  measurableSet_joint_embeddedPrivateSet hmd (inputScale δ)
    (fun C : Book m => privateSet C terminalVariance)
    (measurableSet_joint_privateSet m terminalVariance)

theorem measurableSet_joint_ambientRevealingSet {m d : ℕ} (hmd : m ≤ d)
    (hm : 1 ≤ m) (δ beta K : ℝ) :
    MeasurableSet {p : Book m × Query d | p.2 ∈ ambientRevealingSet hmd δ p.1 beta K} :=
  measurableSet_joint_embeddedRevealingSet hmd (inputScale δ)
    (fun C : Book m => revealingSet C beta K terminalVariance
      (budget m visibilityBudgetConstant beta K))
    (measurableSet_joint_revealingSet hm beta K terminalVariance
      (budget m visibilityBudgetConstant beta K))

theorem localVariance_inputScale_terminal {δ : ℝ} (hδ : 0 < δ) :
    localVariance (inputScale δ) δ = terminalVariance := by
  rw [localVariance, inputScale_sq hδ]
  field_simp [terminalVariance_pos.ne', hδ.ne']

/-- The actual terminal target has private mass at least beta minus the actual
remainder. Only scalar domain/calibration hypotheses occur. -/
theorem denseInput_target_private_mass {d : ℕ} {D δ esc beta K : ℝ}
    (hD : dimensionThreshold ≤ D) (hDd : D ≤ d) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hbeta : 0 < beta) (hbeta' : beta ≤ 1/2) (hK : 0 < K)
    (hscore : scoreConstant*beta^2*K/D ≤ esc^2) (C : Book (localDimension D)) :
    beta - remainder D ≤ (denseInput hD hDd hδ hδ1 hbeta hbeta' hK hscore C).target.real
      (ambientPrivateSet (localDimension_le_ambient_of_threshold hD hDd) δ C) := by
  have hm := localDimension_pos_of_threshold hD
  have hmd := localDimension_le_ambient_of_threshold hD hDd
  have : IsProbabilityMeasure (prior C beta) := isProbabilityMeasure_prior hm C hbeta.le (by linarith)
  change beta - remainder D ≤
    (smoothed (embeddedPrior hmd (inputScale δ) (prior C beta)) δ).real
      (embeddedPrivateSet hmd (inputScale δ) (privateSet C terminalVariance))
  unfold Measure.real
  rw [smoothed_embeddedPrivateSet hmd (inputScale_pos hδ) hδ (prior C beta) _
    (measurableSet_privateSet C terminalVariance), localVariance_inputScale_terminal hδ]
  exact target_private_mass_sub_remainder hD C hbeta.le (by linarith)

/-- The actual ambient private cylinder has the true fixed-output book bound
at every ambient point, with no output support restriction. -/
theorem ambientPrivateSet_prob_le {d : ℕ} {D δ : ℝ}
    (hD : dimensionThreshold ≤ D) (hDd : D ≤ d) (x : Euc d) :
    bookLaw (localDimension D) {C | x ∈ ambientPrivateSet
      (localDimension_le_ambient_of_threshold hD hDd) δ C} ≤ ENNReal.ofReal (remainder D) :=
  bookLaw_private_hit_le_remainder hD
    (localPoint (localDimension_le_ambient_of_threshold hD hDd) (inputScale δ) x)

/-- Every ambient query inherits the actual complete local revelation bound. -/
theorem ambientRevealingSet_prob_le {d : ℕ} {D δ beta K : ℝ}
    (hD : dimensionThreshold ≤ D) (hDd : D ≤ d)
    (hbeta : (2 : ℝ)^(-(localDimension D : ℝ)/4) ≤ beta)
    (hbeta' : beta ≤ 1/2) (hK : 1 ≤ K) (q : Query d) :
    bookLaw (localDimension D) {C | q ∈ ambientRevealingSet
      (localDimension_le_ambient_of_threshold hD hDd) δ C beta K} ≤ ENNReal.ofReal (3/K) :=
  (embeddedRevealingSet_prob_le _ _ _ _ q).trans
    (revealingSet_visibility_of_dimension hD hbeta hbeta' hK _)

/-- Actual ambient fields agree off the literal revealing event. At positive
time this is the source local cancellation; both fields are zero otherwise. -/
theorem ambientDenseField_agree {m d : ℕ} (hmd : m ≤ d) (hm : 1 ≤ m)
    {δ beta K : ℝ} (_hδ : 0 < δ) (C : Book m) (hbeta : 0 < beta)
    (hbeta' : beta ≤ 1/2) (hK : 0 < K) (q : Query d)
    (hq : q ∉ ambientRevealingSet hmd δ C beta K) :
    (ambientDenseField hmd δ C beta K).onQueries q =
      (embeddedField hmd (inputScale δ) (referenceField m)).onQueries q := by
  apply embeddedField_agree hmd (inputScale δ) _ _ _ ?_ q hq
  intro z hz
  by_cases ht : 0 < z.1
  · change oracle C beta K terminalVariance (budget m visibilityBudgetConstant beta K) z.1 z.2 =
      referenceField m z.1 z.2
    rw [referenceField, ite_eq_left ht]
    exact oracle_eq_reference_of_not_mem hm C hbeta.le hbeta' hK
      (budget_pos hm visibilityBudgetConstant_pos hbeta hK) terminalVariance ht z.2 hz
  · simp only [Field.onQueries, oracle, referenceField, ite_eq_right ht]

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

/-- Actual dense Inputs instantiate the arbitrary-seed reference reduction.
The conclusion supplies one actual book with both KL directions large. -/
theorem dense_exists_kl_lower_bounds
    (A : Algorithm Ω (Query d) (Euc d) (Euc d)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {D δ esc beta K : ℝ}
    (hD : dimensionThreshold ≤ D) (hDd : D ≤ d) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hbetaCut : (2 : ℝ)^(-(localDimension D : ℝ)/4) ≤ beta)
    (hbeta' : beta ≤ 1/2) (hK : 1 ≤ K)
    (hscore : scoreConstant*beta^2*K/D ≤ esc^2)
    (hrem : remainder D ≤ beta/2)
    (hcount : ENNReal.ofReal (3/K)*uniformCount A μ D δ esc + ENNReal.ofReal (remainder D) ≤
      ENNReal.ofReal (beta/4))
    (hterm : TerminatesAS A μ D δ esc) :
    ∃ C : Book (localDimension D),
      ENNReal.ofReal (beta/16) ≤ klDiv
        (denseInput hD hDd hδ hδ1
          ((Real.rpow_pos_of_pos (by norm_num : (0 : ℝ)<2) _).trans_le hbetaCut)
          hbeta' (zero_lt_one.trans_le hK) hscore C).target
        (outputLaw A μ (denseInput hD hDd hδ hδ1
          ((Real.rpow_pos_of_pos (by norm_num : (0 : ℝ)<2) _).trans_le hbetaCut)
          hbeta' (zero_lt_one.trans_le hK) hscore C)) ∧
      ENNReal.ofReal (beta/16) ≤ klDiv
        (outputLaw A μ (denseInput hD hDd hδ hδ1
          ((Real.rpow_pos_of_pos (by norm_num : (0 : ℝ)<2) _).trans_le hbetaCut)
          hbeta' (zero_lt_one.trans_le hK) hscore C))
        (denseInput hD hDd hδ hδ1
          ((Real.rpow_pos_of_pos (by norm_num : (0 : ℝ)<2) _).trans_le hbetaCut)
          hbeta' (zero_lt_one.trans_le hK) hscore C).target := by
  have hm := localDimension_pos_of_threshold hD
  have hmd := localDimension_le_ambient_of_threshold hD hDd
  have hb : 0 < beta := (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ)<2) _).trans_le hbetaCut
  have hk : 0 < K := zero_lt_one.trans_le hK
  have : IsProbabilityMeasure (bookLaw (localDimension D)) := isProbabilityMeasure_bookLaw hm
  let I : Book (localDimension D) → Input d D δ esc := denseInput hD hDd hδ hδ1 hb hbeta' hk hscore
  let J : Input d D δ esc := referenceInput hD hDd hδ hδ1
  have hid : Measurable (fun p : Book (localDimension D) × Query d => (I p.1).oracle p.2) :=
    measurable_ambientDenseField hmd hm δ hb.le hbeta' K
  have hag : ∀ C : Book (localDimension D), ∀ q ∉ ambientRevealingSet hmd δ C beta K,
      (I C).oracle q = J.oracle q := fun C q hq =>
    ambientDenseField_agree hmd hm hδ C hb hbeta' hk q hq
  have hmass : ∀ C : Book (localDimension D), beta/2 ≤ (I C).target.real
      (ambientPrivateSet hmd δ C) := by
    intro C
    exact (by linarith : beta/2 ≤ beta-remainder D).trans
      (denseInput_target_private_mass hD hDd hδ hδ1 hb hbeta' hk hscore C)
  have hsmall : ENNReal.ofReal (3/K)*A.expectedCount J.oracle μ + ENNReal.ofReal (remainder D) ≤
      ENNReal.ofReal ((beta/2)/2) := by
    calc
      _ ≤ ENNReal.ofReal (3/K)*uniformCount A μ D δ esc + ENNReal.ofReal (remainder D) :=
        add_le_add (mul_le_mul_right (expectedCount_le_uniformCount A μ D δ esc J) _) le_rfl
      _ ≤ _ := by simpa only [div_div, show (2 : ℝ)*2=4 by norm_num] using hcount
  obtain ⟨C, hCf, hCr⟩ := A.reference_kl J.measurable_oracle hid
    (measurableSet_joint_ambientRevealingSet hmd hm δ beta K)
    (measurableSet_joint_ambientPrivateSet hmd δ) hag
    (ambientRevealingSet_prob_le hD hDd hbetaCut hbeta' hK)
    (ambientPrivateSet_prob_le hD hDd) (hterm J) (fun C => (I C).target)
    (by positivity : 0 ≤ beta/2) hmass hsmall
  refine ⟨C, ?_, ?_⟩
  · simpa only [div_div, show (2 : ℝ)*8=16 by norm_num, I, outputLaw] using hCf
  · simpa only [div_div, show (2 : ℝ)*8=16 by norm_num, I, outputLaw] using hCr

/-- Actual uniform KL lower bounds, using only scalar source hypotheses and the
model's almost-sure termination promise. No direction's risk is assumed small. -/
theorem dense_uniform_kl_lower_bounds
    (A : Algorithm Ω (Query d) (Euc d) (Euc d)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {D δ esc beta K : ℝ}
    (hD : dimensionThreshold ≤ D) (hDd : D ≤ d) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hbetaCut : (2 : ℝ)^(-(localDimension D : ℝ)/4) ≤ beta)
    (hbeta' : beta ≤ 1/2) (hK : 1 ≤ K)
    (hscore : scoreConstant*beta^2*K/D ≤ esc^2)
    (hrem : remainder D ≤ beta/2)
    (hcount : ENNReal.ofReal (3/K)*uniformCount A μ D δ esc + ENNReal.ofReal (remainder D) ≤
      ENNReal.ofReal (beta/4))
    (hterm : TerminatesAS A μ D δ esc) :
    ENNReal.ofReal (beta/16) ≤ uniformForwardKL A μ D δ esc ∧
      ENNReal.ofReal (beta/16) ≤ uniformReverseKL A μ D δ esc := by
  obtain ⟨C, hCf, hCr⟩ := dense_exists_kl_lower_bounds A μ hD hDd hδ hδ1
    hbetaCut hbeta' hK hscore hrem hcount hterm
  exact ⟨hCf.trans (forwardKL_le_uniform A μ D δ esc _),
    hCr.trans (reverseKL_le_uniform A μ D δ esc _)⟩

end
end DiffusionLower.Dense
