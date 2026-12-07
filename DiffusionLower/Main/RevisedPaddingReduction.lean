import DiffusionLower.Main.RevisedPadding
import DiffusionLower.Model.RevisedSimulation

/-! Actual one-query simulation and both KL data-processing inequalities. -/

open MeasureTheory InformationTheory
open scoped ENNReal

namespace DiffusionLower.RevisedPadding
noncomputable section

open DiffusionLower.Dense (projection padding embeddedField embeddedPrior localVariance localPoint)
variable {m d : ℕ} {D δ esc : ℝ}

def address (hmd : m ≤ d) (q : PositiveQuery d) : PositiveQuery m :=
  ⟨(q.val.1,projection hmd q.val.2),q.property⟩

theorem measurable_address (hmd : m ≤ d) : Measurable (address hmd) :=
  ((measurable_fst.comp measurable_subtype_coe).prodMk
    ((projection hmd).measurable.comp (measurable_snd.comp measurable_subtype_coe))).subtype_mk

def reply (hmd : m ≤ d) (p : PositiveQuery d × Euc m) : Euc d :=
  padding hmd p.2-(p.1.val.1)⁻¹ • (p.1.val.2-padding hmd (projection hmd p.1.val.2))

theorem measurable_reply (hmd : m ≤ d) : Measurable (reply hmd) := by
  have hq : Measurable (fun p : PositiveQuery d × Euc m => p.1.val) :=
    measurable_subtype_coe.comp measurable_fst
  have hx := measurable_snd.comp hq
  have ht := (measurable_fst.comp hq).inv
  have hP := (padding hmd).continuous.measurable
  exact (hP.comp measurable_snd).sub (ht.smul
    (hx.sub (hP.comp ((projection hmd).measurable.comp hx))))

variable {Ω : Type*} [MeasurableSpace Ω]
  (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))

def simulated (hmd : m ≤ d) : Algorithm Ω (PositiveQuery m) (Euc m) (Euc m) :=
  A.simulate (reply hmd) (address hmd) (measurable_address hmd) (measurable_reply hmd)
    (projection hmd) (projection hmd).measurable

variable (hmd : m ≤ d) (hm : 0 < m) (hδ : 0 < δ) (hδ' : δ ≤ 1)
  (hD : 1 ≤ D) (hmD : (m:ℝ) ≤ D)

theorem oracle_paddedInput (I : Input m m δ esc) (hI : fitsBall I) :
    (paddedInput hmd hm hδ hδ' hD hmD I hI).positiveOracle =
      fun q => reply hmd (q,I.positiveOracle (address hmd q)) := by
  funext q
  change embeddedField hmd 1 I.field q.val.1 q.val.2 = _
  simp only [embeddedField,ite_eq_left q.property,localVariance,localPoint,one_pow,div_one,
    inv_one,one_smul,reply,address,Input.positiveOracle,Input.oracle,Field.onQueries,Function.comp_def]

theorem output_simulated (μ : Measure Ω) (I : Input m m δ esc) (hI : fitsBall I) :
    positiveOutput (simulated A hmd) μ I =
      (positiveOutput A μ (paddedInput hmd hm hδ hδ' hD hmD I hI)).map (projection hmd) := by
  rw [positiveOutput, positiveOutput, Measure.map_map (projection hmd).measurable
    (A.measurable_result' (paddedInput hmd hm hδ hδ' hD hmD I hI).measurable_positiveOracle)]
  congr 1
  funext ω
  rw [simulated,A.result_simulate,← oracle_paddedInput hmd hm hδ hδ' hD hmD I hI]
  rfl

def pullbackClass (S : Set (Input d D δ esc)) : Set (Input m m δ esc) :=
  {I | ∃ hI : fitsBall I, paddedInput hmd hm hδ hδ' hD hmD I hI ∈ S}

variable (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Set (Input d D δ esc))

omit [IsProbabilityMeasure μ] in
theorem count_simulated_le :
    positiveCountOn (simulated A hmd) μ (pullbackClass hmd hm hδ hδ' hD hmD S) ≤
      positiveCountOn A μ S := by
  apply iSup_le
  intro I
  obtain ⟨hI,hmem⟩ := I.property
  change (simulated A hmd).expectedCount I.val.positiveOracle μ ≤ _
  rw [simulated,A.expectedCount_simulate,← oracle_paddedInput hmd hm hδ hδ' hD hmD I.val hI]
  exact positive_expectedCount_le_countOn A μ S ⟨_,hmem⟩

omit [IsProbabilityMeasure μ] in
theorem terminates_simulated (h : positiveTerminatesOn A μ S) :
    positiveTerminatesOn (simulated A hmd) μ (pullbackClass hmd hm hδ hδ' hD hmD S) := by
  intro I
  obtain ⟨hI,hmem⟩ := I.property
  have hh := h ⟨paddedInput hmd hm hδ hδ' hD hmD I.val hI,hmem⟩
  have he : {ω | (simulated A hmd).Halts I.val.positiveOracle ω} =
      {ω | A.Halts (paddedInput hmd hm hδ hδ' hD hmD I.val hI).positiveOracle ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq,simulated,A.halts_simulate,
      oracle_paddedInput hmd hm hδ hδ' hD hmD I.val hI]
  rw [he]
  exact hh

theorem forward_simulated_le :
    positiveForwardKLOn (simulated A hmd) μ (pullbackClass hmd hm hδ hδ' hD hmD S) ≤
      positiveForwardKLOn A μ S := by
  apply iSup_le
  intro I
  obtain ⟨hI,hmem⟩ := I.property
  let J : S := ⟨paddedInput hmd hm hδ hδ' hD hmD I.val hI,hmem⟩
  have h := klDiv_map_le J.val.target (positiveOutput A μ J.val) (projection hmd).measurable
  have hT : J.val.target.map (projection hmd) = I.val.target := projection_target hmd hδ I.val
  rw [hT,← output_simulated A hmd hm hδ hδ' hD hmD μ I.val hI] at h
  exact h.trans (positive_forwardKL_le_on A μ S J)

theorem reverse_simulated_le :
    positiveReverseKLOn (simulated A hmd) μ (pullbackClass hmd hm hδ hδ' hD hmD S) ≤
      positiveReverseKLOn A μ S := by
  apply iSup_le
  intro I
  obtain ⟨hI,hmem⟩ := I.property
  let J : S := ⟨paddedInput hmd hm hδ hδ' hD hmD I.val hI,hmem⟩
  have h := klDiv_map_le (positiveOutput A μ J.val) J.val.target (projection hmd).measurable
  have hT : J.val.target.map (projection hmd) = I.val.target := projection_target hmd hδ I.val
  rw [hT,← output_simulated A hmd hm hδ hδ' hD hmD μ I.val hI] at h
  exact h.trans (positive_reverseKL_le_on A μ S J)

end
end DiffusionLower.RevisedPadding
