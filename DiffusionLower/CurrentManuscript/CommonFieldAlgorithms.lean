import DiffusionLower.CurrentManuscript.CommonFieldRisk

/-! Sequential algorithm risks instantiate the same common-output predicate as arbitrary full-field functions. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace DiffusionLower.CurrentManuscript

private theorem positive_output_eq_of_same_field {d : ℕ} {D δ esc : ℝ}
    (P Q : Input d D δ esc) (hsame : P.field=Q.field)
    {Ω : Type*} [MeasurableSpace Ω] (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d)) (μ : Measure Ω) :
    positiveOutput A μ P=positiveOutput A μ Q := by
  have ho : P.positiveOracle=Q.positiveOracle := by
    funext q
    change P.field q.val.1 q.val.2=Q.field q.val.1 q.val.2
    rw [hsame]
  unfold positiveOutput
  rw [ho]

theorem pairTVGuarantee_of_algorithm {d : ℕ} {D δ esc ε : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
    (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Set (Input d D δ esc))
    (hacc : positiveTVOn A μ S ≤ ε) : PairTVGuarantee S ε := by
  intro P Q hP hQ hsame
  have hp := (positive_tv_le_on A μ S ⟨P,hP⟩).trans hacc
  have hq := (positive_tv_le_on A μ S ⟨Q,hQ⟩).trans hacc
  have he := positive_output_eq_of_same_field P Q hsame A μ
  simp only [← he] at hq
  exact ⟨⟨positiveOutput A μ P,inferInstance⟩,hp,hq⟩

theorem pairHellingerGuarantee_of_algorithm {d : ℕ} {D δ esc ε : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
    (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Set (Input d D δ esc))
    (hacc : positiveSquaredHellingerOn A μ S ≤ ε^2) : PairHellingerGuarantee S ε := by
  intro P Q hP hQ hsame
  have hp := (positive_squaredHellinger_le_on A μ S ⟨P,hP⟩).trans hacc
  have hq := (positive_squaredHellinger_le_on A μ S ⟨Q,hQ⟩).trans hacc
  have he := positive_output_eq_of_same_field P Q hsame A μ
  simp only [← he] at hq
  exact ⟨⟨positiveOutput A μ P,inferInstance⟩,hp,hq⟩

theorem PairHellingerGuarantee.toTV {d : ℕ} {D δ esc ε : ℝ}
    (S : Set (Input d D δ esc)) (hG : PairHellingerGuarantee S ε) (hε : 0 ≤ ε) : PairTVGuarantee S ε := by
  intro P Q hP hQ hsame
  obtain ⟨M,hp,hq⟩ := hG P Q hP hQ hsame
  refine ⟨M,?_,?_⟩
  · exact (SqrtDiffusion.totalVariationDistance_le_sqrt_squaredHellinger _ _).trans
      (Real.sqrt_le_iff.mpr ⟨hε,hp⟩)
  · exact (SqrtDiffusion.totalVariationDistance_le_sqrt_squaredHellinger _ _).trans
      (Real.sqrt_le_iff.mpr ⟨hε,hq⟩)

theorem PairTVGuarantee.mono_error {d : ℕ} {D δ esc ε η : ℝ}
    (S : Set (Input d D δ esc)) (hG : PairTVGuarantee S ε) (hεη : ε ≤ η) : PairTVGuarantee S η := by
  intro P Q hP hQ hsame
  obtain ⟨M,hp,hq⟩ := hG P Q hP hQ hsame
  exact ⟨M,hp.trans hεη,hq.trans hεη⟩

end DiffusionLower.CurrentManuscript
