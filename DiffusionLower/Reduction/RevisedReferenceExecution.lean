import DiffusionLower.Model.PositiveQueries
import DiffusionLower.Reduction.ReferenceExecution

/-! # Revised lower manuscript, Lemma 2.7 and Corollary 2.8

Both reference and hidden inputs belong to the same chosen admissible class.
The reference query law and the actual returned laws are averaged over the
algorithm's genuine private seeds. The reference-bound input is only its
actual expected paid count, not a substituted nominal schedule.
-/

noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion InformationTheory
open scoped ENNReal

namespace DiffusionLower

variable {d : ℕ} {D δ esc : ℝ}
variable {Ω C : Type*} [MeasurableSpace Ω] [MeasurableSpace C]
variable (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
variable (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure C) [IsProbabilityMeasure ν]
variable {S : Set (Input d D δ esc)}

/-- A genuine measurable family of priors gives a genuine target kernel after
adding independent noise at the requested physical variance. -/
def smoothFamily (K : Kernel C (Euc d)) (t : ℝ) : Kernel C (Euc d) :=
  (K ×ₖ Kernel.const C (stdGaussian (Euc d))).map
    (fun x : Euc d × Euc d => x.1 + Real.sqrt t • x.2)

theorem smoothFamily_apply (K : Kernel C (Euc d)) [IsMarkovKernel K] (t : ℝ) (c : C) :
    smoothFamily K t c = smoothed (K c) t := by
  rw [smoothFamily, Kernel.map_apply _ (by fun_prop), Kernel.prod_apply,
    Kernel.const_apply]
  rfl

instance (K : Kernel C (Euc d)) [IsMarkovKernel K] (t : ℝ) :
    IsMarkovKernel (smoothFamily K t) := by
  unfold smoothFamily
  exact Kernel.IsMarkovKernel.map _ (by fun_prop)

/-- The hidden family is an actual family of inputs, never new private coins. -/
def revisedFamilyOutput (I : C → S) : Kernel C (Euc d) :=
  A.referenceCoupledOutput μ (fun c => (I c).val.positiveOracle)

theorem revisedFamilyOutput_apply (I : C → S)
    (hI : Measurable fun p : C × PositiveQuery d => (I p.1).val.positiveOracle p.2) (c : C) :
    revisedFamilyOutput A μ I c = positiveOutput A μ (I c).val :=
  A.referenceCoupledOutput_apply μ hI c

theorem revisedFamilyOutput_isMarkov (I : C → S)
    (hI : Measurable fun p : C × PositiveQuery d => (I p.1).val.positiveOracle p.2) :
    IsMarkovKernel (revisedFamilyOutput A μ I) :=
  A.referenceCoupledOutput_isMarkov μ hI

/-- Revised Lemma 2.7, on the literal positive query domain, with exact actual
expected count on the common reference, then domination by the worst case in
the same restricted class. Retains valid extended-valued bounds. -/
theorem revised_reference_execution (I : C → S) (J : S)
    (hI : Measurable fun p : C × PositiveQuery d => (I p.1).val.positiveOracle p.2)
    (hterm : positiveTerminatesOn A μ S)
    {W : C → Set (PositiveQuery d)}
    (hW : MeasurableSet {p : C × PositiveQuery d | p.2 ∈ W p.1})
    {Γ : C → Set (Euc d)} (hΓ : MeasurableSet {p : C × Euc d | p.2 ∈ Γ p.1})
    (hagree : ∀ c, ∀ q ∉ W c, (I c).val.positiveOracle q = J.val.positiveOracle q)
    {ρ u : ℝ≥0∞}
    (hρ : ∀ q, ν {c | q ∈ W c} ≤ ρ) (hu : ∀ y, ν {c | y ∈ Γ c} ≤ u) :
    (∫⁻ c, (positiveOutput A μ (I c).val) (Γ c) ∂ν) ≤
        ρ * A.expectedCount J.val.positiveOracle μ + u ∧
      ρ * A.expectedCount J.val.positiveOracle μ + u ≤
        ρ * positiveCountOn A μ S + u := by
  let _ := revisedFamilyOutput_isMarkov A μ I hI
  have hmass := A.reference_recognition_mass J.val.measurable_positiveOracle
    hI hW hΓ hagree hρ hu (hterm J)
  change (ν ⊗ₘ revisedFamilyOutput A μ I) {p : C × Euc d | p.2 ∈ Γ p.1} ≤ _ at hmass
  rw [Measure.compProd_apply hΓ] at hmass
  simp_rw [revisedFamilyOutput_apply A μ I hI] at hmass
  refine ⟨hmass, ?_⟩
  exact add_le_add (mul_le_mul le_rfl (positive_expectedCount_le_countOn A μ S J)
    (zero_le) (zero_le)) le_rfl

/-- Revised Corollary 2.8: exact averaged Hellinger and a single actual input
certifying the TV supremum lower bound. `P` is the genuine target family
kernel, which makes the stated Hellinger average defined. The TV conclusion
does not require a measurable choice of a maximizer. -/
theorem revised_reference_event_error (I : C → S) (J : S)
    (hI : Measurable fun p : C × PositiveQuery d => (I p.1).val.positiveOracle p.2)
    (hterm : positiveTerminatesOn A μ S)
    {W : C → Set (PositiveQuery d)}
    (hW : MeasurableSet {p : C × PositiveQuery d | p.2 ∈ W p.1})
    {Γ : C → Set (Euc d)} (hΓ : MeasurableSet {p : C × Euc d | p.2 ∈ Γ p.1})
    (hagree : ∀ c, ∀ q ∉ W c, (I c).val.positiveOracle q = J.val.positiveOracle q)
    {ρ u : ℝ≥0∞}
    (hρ : ∀ q, ν {c | q ∈ W c} ≤ ρ) (hu : ∀ y, ν {c | y ∈ Γ c} ≤ u)
    (P : Kernel C (Euc d)) [IsMarkovKernel P] (hP : ∀ c, P c = (I c).val.target)
    {a b : ℝ} (hb : 0 ≤ b)
    (ha : ∀ c, a ≤ (I c).val.target.real (Γ c))
    (hcap : ρ * A.expectedCount J.val.positiveOracle μ + u ≤ ENNReal.ofReal b) :
    (max 0 (Real.sqrt a - Real.sqrt b)) ^ 2 ≤
        (∫ c, squaredHellinger (I c).val.target (positiveOutput A μ (I c).val) ∂ν) ∧
      (∃ c : C, max 0 (a - b) ≤
        totalVariationDistance (I c).val.target (positiveOutput A μ (I c).val)) := by
  let _ := revisedFamilyOutput_isMarkov A μ I hI
  have hmass := A.reference_recognition_mass J.val.measurable_positiveOracle
    hI hW hΓ hagree hρ hu (hterm J)
  change (ν ⊗ₘ revisedFamilyOutput A μ I) {p : C × Euc d | p.2 ∈ Γ p.1} ≤ _ at hmass
  have hreal := ENNReal.toReal_le_of_le_ofReal hb (hmass.trans hcap)
  have hp : ∀ c, a ≤ (P c).real
      (Prod.mk c ⁻¹' {p : C × Euc d | p.2 ∈ Γ p.1}) := by
    intro c
    rw [hP]
    exact ha c
  have hH := ConditionalHellinger.average_positive_root_gap ν P
    (revisedFamilyOutput A μ I) hΓ hp hreal
  simp_rw [hP, revisedFamilyOutput_apply A μ I hI] at hH
  obtain ⟨c, htv⟩ := A.reference_tv J.val.measurable_positiveOracle hI hW hΓ
    hagree hρ hu (hterm J) (fun c => (I c).val.target) hb ha hcap
  exact ⟨hH, ⟨c, max_le (totalVariationDistance_nonneg _ _) htv⟩⟩

/-- Under either fixed KL orientation, the source's normalized squared
Hellinger requirement holds pointwise on exactly the chosen class. -/
theorem revised_pointwise_squaredHellinger_of_uniform_kl
    {ε : ℝ} (hkl : positiveForwardKLOn A μ S ≤ ENNReal.ofReal (ε ^ 2) ∨
      positiveReverseKLOn A μ S ≤ ENNReal.ofReal (ε ^ 2)) (I : S) :
    squaredHellinger I.val.target (positiveOutput A μ I.val) ≤ ε ^ 2 := by
  have hex : ENNReal.ofReal (squaredHellinger I.val.target (positiveOutput A μ I.val)) ≤
      ENNReal.ofReal (ε ^ 2) := by
    rcases hkl with hkl | hkl
    · exact (ofReal_squaredHellinger_le_klDiv _ _).trans
        ((positive_forwardKL_le_on A μ S I).trans hkl)
    · rw [squaredHellinger_comm]
      exact (ofReal_squaredHellinger_le_klDiv _ _).trans
        ((positive_reverseKL_le_on A μ S I).trans hkl)
  rw [← ENNReal.toReal_ofReal (squaredHellinger_nonneg _ _)]
  exact ENNReal.toReal_le_of_le_ofReal (sq_nonneg ε) hex

/-- The manuscript's lower bound on b with the exact finite reference invoice,
not a caller-selected cap. The upper-cost coefficient is still paid on
the same reference execution from Lemma 2.7. -/
theorem revised_reference_accuracy_budget (I : C → S) (J : S)
    (hI : Measurable fun p : C × PositiveQuery d => (I p.1).val.positiveOracle p.2)
    (hterm : positiveTerminatesOn A μ S)
    {W : C → Set (PositiveQuery d)}
    (hW : MeasurableSet {p : C × PositiveQuery d | p.2 ∈ W p.1})
    {Γ : C → Set (Euc d)} (hΓ : MeasurableSet {p : C × Euc d | p.2 ∈ Γ p.1})
    (hagree : ∀ c, ∀ q ∉ W c, (I c).val.positiveOracle q = J.val.positiveOracle q)
    {ρ u : ℝ≥0∞}
    (hρ : ∀ q, ν {c | q ∈ W c} ≤ ρ) (hu : ∀ y, ν {c | y ∈ Γ c} ≤ u)
    (P : Kernel C (Euc d)) [IsMarkovKernel P] (hP : ∀ c, P c = (I c).val.target)
    {a ε : ℝ} (hε : 0 ≤ ε)
    (ha : ∀ c, a ≤ (I c).val.target.real (Γ c))
    (hfinite : ρ * A.expectedCount J.val.positiveOracle μ + u ≠ ⊤)
    (hacc : ∀ c, squaredHellinger (I c).val.target (positiveOutput A μ (I c).val) ≤ ε ^ 2) :
    (max 0 (Real.sqrt a - ε)) ^ 2 ≤ (ρ * A.expectedCount J.val.positiveOracle μ + u).toReal := by
  let _ := revisedFamilyOutput_isMarkov A μ I hI
  let b := (ρ * A.expectedCount J.val.positiveOracle μ + u).toReal
  have hb : 0 ≤ b := ENNReal.toReal_nonneg
  have hcap : ρ * A.expectedCount J.val.positiveOracle μ + u ≤ ENNReal.ofReal b :=
    le_of_eq (ENNReal.ofReal_toReal hfinite).symm
  have hgap := (revised_reference_event_error A μ ν I J hI hterm hW hΓ hagree hρ hu P hP hb ha hcap).1
  have hRead : ∀ c, squaredHellinger (P c) (revisedFamilyOutput A μ I c) =
      squaredHellinger (I c).val.target (positiveOutput A μ (I c).val) := by
    intro c
    simp only [hP c, revisedFamilyOutput_apply A μ I hI]
  apply ConditionalHellinger.budget_of_averaged_root_gap_and_uniform_accuracy ν P
    (revisedFamilyOutput A μ I) hb hε
  · simpa only [hRead] using hgap
  · simpa only [hRead] using hacc

end DiffusionLower
