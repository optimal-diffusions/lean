import DiffusionLower.SquareRoot.Family
import DiffusionLower.Dense.Transfer

/-! # Actual ambient single-cloud inputs and transported private events

Source `lem:common-embedding` and `prop:pointwise-codebook` (i),(iii), in the
measurable-field scope. The reviewed contract was released by the coordinator
on 2026-10-17 after distinct statement review. All promises are proved for the
actual family; the existing physical Gaussian embedding is reused.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace DiffusionLower.SquareRoot
noncomputable section

def ambientPrior {m d : ℕ} {w : ℝ} (hmd : m ≤ d) (δ : ℝ) (h : Hidden m w) : Measure (Euc d) :=
  Dense.embeddedPrior hmd (Dense.inputScale δ) (hiddenPrior h)

def ambientField {m d : ℕ} {w : ℝ} (hmd : m ≤ d) (δ esc : ℝ) (h : Hidden m w) : Field d :=
  Dense.embeddedField hmd (Dense.inputScale δ) (hiddenOracle h Dense.terminalVariance esc)

def ambientPrivateSet {m d : ℕ} {w : ℝ} (hmd : m ≤ d) (δ : ℝ) (h : Hidden m w) : Set (Euc d) :=
  Dense.embeddedPrivateSet hmd (Dense.inputScale δ) (hiddenPrivateSet h Dense.terminalVariance)

def ambientRevealingSet {m d : ℕ} {w : ℝ} (hmd : m ≤ d) (δ esc : ℝ)
    (h : Hidden m w) : Set (Query d) :=
  Dense.embeddedRevealingSet hmd (Dense.inputScale δ)
    (hiddenRevealingSet h Dense.terminalVariance esc)

theorem measurable_ambientField {m d : ℕ} (hmd : m ≤ d) (hm : 1 ≤ m) (w δ esc : ℝ) :
    Measurable (fun p : Hidden m w × Query d => ambientField hmd δ esc p.1 p.2.1 p.2.2) :=
  Dense.embeddedField_joint_measurable hmd (Dense.inputScale δ)
    (fun h : Hidden m w => hiddenOracle h Dense.terminalVariance esc)
    (measurable_hiddenOracle hm w Dense.terminalVariance esc)

theorem measurableSet_joint_ambientPrivateSet {m d : ℕ} (hmd : m ≤ d) (w δ : ℝ) :
    MeasurableSet {p : Hidden m w × Euc d | p.2 ∈ ambientPrivateSet hmd δ p.1} :=
  Dense.measurableSet_joint_embeddedPrivateSet hmd (Dense.inputScale δ)
    (fun h : Hidden m w => hiddenPrivateSet h Dense.terminalVariance)
    (measurableSet_joint_hiddenPrivateSet m w Dense.terminalVariance)

theorem measurableSet_joint_ambientRevealingSet {m d : ℕ} (hmd : m ≤ d) (hm : 1 ≤ m)
    (w δ esc : ℝ) :
    MeasurableSet {p : Hidden m w × Query d | p.2 ∈ ambientRevealingSet hmd δ esc p.1} :=
  Dense.measurableSet_joint_embeddedRevealingSet hmd (Dense.inputScale δ)
    (fun h : Hidden m w => hiddenRevealingSet h Dense.terminalVariance esc)
    (measurableSet_joint_hiddenRevealingSet hm w Dense.terminalVariance esc)

theorem isAdmissibleField_ambientField {d : ℕ} {D δ esc w : ℝ}
    (hD : Dense.dimensionThreshold ≤ D) (hDd : D ≤ d) (hδ : 0 < δ)
    (hw : 0 ≤ w) (hesc : 0 < esc) (h : Hidden (Dense.localDimension D) w) :
    IsAdmissibleField d δ esc
      (ambientPrior (Dense.localDimension_le_ambient_of_threshold hD hDd) δ h)
      (ambientField (Dense.localDimension_le_ambient_of_threshold hD hDd) δ esc h) := by
  have hm := Dense.localDimension_pos_of_threshold hD
  have hmd := Dense.localDimension_le_ambient_of_threshold hD hDd
  have := isProbabilityMeasure_hiddenPrior hw h
  have hloc : IsAdmissibleField (Dense.localDimension D) Dense.terminalVariance esc
      (hiddenPrior h) (hiddenOracle h Dense.terminalVariance esc) :=
    isAdmissibleField_hiddenOracle hm hw h Dense.terminalVariance_pos hesc
  refine ⟨Dense.measurable_embeddedField hmd (Dense.inputScale δ) _ hloc.measurable, ?_⟩
  intro t htt
  change ENNReal.ofReal t * (∫⁻ x, ENNReal.ofReal
    (‖Dense.embeddedField hmd (Dense.inputScale δ) (hiddenOracle h Dense.terminalVariance esc) t x -
      exactScore (Dense.embeddedPrior hmd (Dense.inputScale δ) (hiddenPrior h)) t x‖^2)
    ∂smoothed (Dense.embeddedPrior hmd (Dense.inputScale δ) (hiddenPrior h)) t) ≤ _
  rw [Dense.embeddedField_energy_identity hmd (Dense.inputScale_pos hδ) (hδ.trans_le htt)
    (hiddenPrior h) (memLp_id_hiddenPrior hw h) (hiddenOracle h Dense.terminalVariance esc)
    hloc.measurable]
  exact hloc.score_error _ (Dense.terminalVariance_le_scaledVariance hδ htt)

/-- Every actual hidden cloud yields an actual admissible ambient input. -/
def cloudInput {d : ℕ} {D δ esc w : ℝ}
    (hD : Dense.dimensionThreshold ≤ D) (hDd : D ≤ d) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hw : 0 ≤ w) (hesc : 0 < esc) (h : Hidden (Dense.localDimension D) w) : Input d D δ esc where
  prior := ambientPrior (Dense.localDimension_le_ambient_of_threshold hD hDd) δ h
  field := ambientField (Dense.localDimension_le_ambient_of_threshold hD hDd) δ esc h
  prior_ok := by
    have := isProbabilityMeasure_hiddenPrior hw h
    exact Dense.isAdmissiblePrior_map_dilation hD hDd hδ hδ1
      (Dense.padding (Dense.localDimension_le_ambient_of_threshold hD hDd)) _
      (ae_norm_hiddenPrior_le h)
  field_ok := isAdmissibleField_ambientField hD hDd hδ hw hesc h

/-- Actual ambient scores equal the actual reference oracle outside R at every query. -/
theorem ambientField_agree {m d : ℕ} {w δ esc : ℝ} (hmd : m ≤ d) (hesc : 0 < esc)
    (h : Hidden m w) (q : Query d) (hq : q ∉ ambientRevealingSet hmd δ esc h) :
    (ambientField hmd δ esc h).onQueries q =
      (Dense.embeddedField hmd (Dense.inputScale δ) (referenceField m)).onQueries q := by
  exact Dense.embeddedField_agree hmd (Dense.inputScale δ) _ _ _
    (fun q hq => hiddenOracle_eq_reference_of_not_mem h Dense.terminalVariance_pos hesc q hq) q hq

theorem ambientRevealingSet_prob_le {m d : ℕ} {w δ esc : ℝ} (hmd : m ≤ d)
    (q : Query d) :
    hiddenLaw m w {h | q ∈ ambientRevealingSet hmd δ esc h} ≤
      hiddenLaw m w {h | Dense.localQuery hmd (Dense.inputScale δ) q ∈
        hiddenRevealingSet h Dense.terminalVariance esc} :=
  Dense.embeddedRevealingSet_prob_le _ _ _ _ q

/-- The two exact forms of the common witness tail have the same exponent. -/
theorem witness_tail_eq_exp (m : ℕ) :
    (2/Real.exp 1)^((m : ℝ)/2) = Real.exp (-Dense.witnessTailRate*m) := by
  rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 2/Real.exp 1),
    Real.log_div (by norm_num) (Real.exp_pos 1).ne', Real.log_exp]
  congr 1
  unfold Dense.witnessTailRate
  ring

theorem target_private_mass_sub_remainder {D w : ℝ} (hD : Dense.dimensionThreshold ≤ D)
    (hw : 0 ≤ w) (h : Hidden (Dense.localDimension D) w) :
    1-Dense.remainder D ≤ (smoothed (hiddenPrior h) Dense.terminalVariance).real
      (hiddenPrivateSet h Dense.terminalVariance) := by
  have := isProbabilityMeasure_hiddenPrior hw h
  have := isProbabilityMeasure_smoothed (hiddenPrior h) Dense.terminalVariance
  have hmass := hidden_private_mass_ge hw h Dense.terminalVariance_pos
  rw [witness_tail_eq_exp] at hmass
  have hn : 0 ≤ 1-Real.exp (-Dense.witnessTailRate*Dense.localDimension D) := by
    have he : Real.exp (-Dense.witnessTailRate*Dense.localDimension D) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Dense.witnessTailRate_pos, (Nat.cast_nonneg (Dense.localDimension D) : (0 : ℝ) ≤ Dense.localDimension D)])
    linarith
  have hr := ENNReal.toReal_mono (measure_ne_top _ _) hmass
  rw [ENNReal.toReal_ofReal hn] at hr
  have ht := Dense.witness_tail_le_remainder (Dense.dimensionThreshold_spec hD).1
  change 1-Dense.remainder D ≤ _
  change 1-Real.exp (-Dense.witnessTailRate*Dense.localDimension D) ≤ _ at hr
  unfold Measure.real
  linarith

/-- The actual single cloud has fewer words than the already proved common
blind-hit envelope. -/
theorem hiddenLaw_private_hit_le_remainder {D w : ℝ} (hD : Dense.dimensionThreshold ≤ D)
    (hw : 0 < w) (x : Euc (Dense.localDimension D)) :
    hiddenLaw (Dense.localDimension D) w {h | x ∈ hiddenPrivateSet h Dense.terminalVariance} ≤
      ENNReal.ofReal (Dense.remainder D) := by
  have hm := Dense.localDimension_pos_of_threshold hD
  have := isProbabilityMeasure_hiddenLaw hm w
  have hbase : Real.exp (Dense.localDimension D : ℝ) *
      (2*(2*Real.exp 1*Dense.terminalVariance)^((Dense.localDimension D : ℝ)/2)) ≤
      4*(32*Real.exp 1*Dense.terminalVariance)^((Dense.localDimension D : ℝ)/2) := by
    have ht0 := Dense.terminalVariance_pos
    have he : Real.exp (1 : ℝ) ≤ 4 := by have := Real.exp_one_lt_three; linarith
    have hexp : Real.exp (Dense.localDimension D : ℝ) =
        ((Real.exp 1)^(2 : ℕ)) ^ ((Dense.localDimension D : ℝ)/2) := by
      rw [Real.rpow_def_of_pos (sq_pos_of_pos (Real.exp_pos 1)), Real.log_pow, Real.log_exp]
      congr 1
      ring
    rw [hexp]
    have hmul : ((Real.exp 1)^(2 : ℕ)) ^ ((Dense.localDimension D : ℝ)/2) *
        (2*Real.exp 1*Dense.terminalVariance)^((Dense.localDimension D : ℝ)/2) ≤
        (32*Real.exp 1*Dense.terminalVariance)^((Dense.localDimension D : ℝ)/2) := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      apply Real.rpow_le_rpow (by positivity) _ (by positivity)
      have he2 : (Real.exp 1)^2 ≤ 16 := by nlinarith [Real.exp_pos 1]
      nlinarith [mul_le_mul_of_nonneg_right he2 (by positivity : (0 : ℝ) ≤ 2*Real.exp 1*Dense.terminalVariance)]
    nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 32*Real.exp 1*Dense.terminalVariance)
      ((Dense.localDimension D : ℝ)/2)]
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal (Dense.remainder_pos D).le]
  exact (hiddenLaw_private_hit_le hm hw Dense.terminalVariance_pos x).trans
    (hbase.trans (Dense.private_hit_le_remainder (Dense.dimensionThreshold_spec hD).1))

/-- The transported terminal private mass belongs to the actual ambient target. -/
theorem cloudInput_target_private_mass {d : ℕ} {D δ esc w : ℝ}
    (hD : Dense.dimensionThreshold ≤ D) (hDd : D ≤ d) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hw : 0 ≤ w) (hesc : 0 < esc) (h : Hidden (Dense.localDimension D) w) :
    1-Dense.remainder D ≤ (cloudInput hD hDd hδ hδ1 hw hesc h).target.real
      (ambientPrivateSet (Dense.localDimension_le_ambient_of_threshold hD hDd) δ h) := by
  have := isProbabilityMeasure_hiddenPrior hw h
  change 1-Dense.remainder D ≤
    (smoothed (Dense.embeddedPrior _ (Dense.inputScale δ) (hiddenPrior h)) δ).real
      (Dense.embeddedPrivateSet _ (Dense.inputScale δ) (hiddenPrivateSet h Dense.terminalVariance))
  have hpriv : MeasurableSet (hiddenPrivateSet h Dense.terminalVariance) := by
    have h' := (measurableSet_joint_hiddenPrivateSet (Dense.localDimension D) w Dense.terminalVariance).preimage
      (show Measurable (fun x : Euc (Dense.localDimension D) => (h,x)) from by fun_prop)
    exact h'
  unfold Measure.real
  rw [Dense.smoothed_embeddedPrivateSet _ (Dense.inputScale_pos hδ) hδ _ _ hpriv,
    Dense.localVariance_inputScale_terminal hδ]
  exact target_private_mass_sub_remainder hD hw h

theorem ambientPrivateSet_prob_le {d : ℕ} {D δ w : ℝ}
    (hD : Dense.dimensionThreshold ≤ D) (hDd : D ≤ d) (hw : 0 < w) (x : Euc d) :
    hiddenLaw (Dense.localDimension D) w {h | x ∈ ambientPrivateSet
      (Dense.localDimension_le_ambient_of_threshold hD hDd) δ h} ≤
      ENNReal.ofReal (Dense.remainder D) :=
  hiddenLaw_private_hit_le_remainder hD hw
    (Dense.localPoint (Dense.localDimension_le_ambient_of_threshold hD hDd) (Dense.inputScale δ) x)

end
end DiffusionLower.SquareRoot
