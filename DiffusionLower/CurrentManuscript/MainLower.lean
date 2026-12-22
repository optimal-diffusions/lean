import DiffusionLower.CurrentManuscript.GeneralQueries

/-! The introductory lower theorem, with eta and the printed logarithm. -/

noncomputable section
open MeasureTheory SqrtDiffusion Set
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript

universe u

theorem main_lower_query :
    ∃ c : ℝ, 0 < c ∧
      ∀ (d : ℕ) (δ η esc : ℝ), 1 ≤ d → 0 < δ → δ ≤ 1 → 0 < η → η ≤ 1 →
        0 < esc → esc ≤ Real.sqrt η/10 →
      ∀ (Ω : Type u) [MeasurableSpace Ω]
        (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
        (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Set (Input d d δ esc)),
        allTimeScoreClass d d δ esc ⊆ S → positiveTerminatesOn A μ S →
        positiveSquaredHellingerOn A μ S ≤ (esc/Real.sqrt η)^2 →
        ENNReal.ofReal (c*max (Real.sqrt ((d:ℝ)/Real.log (Real.exp 1/esc))) ((d:ℝ)*η)) ≤
          positiveCountOn A μ S := by
  obtain ⟨c,hc,hgeneral⟩ := general_query_every_dimension.{u}
  refine ⟨c,hc,?_⟩
  intro d δ η esc hd hδ hδ' hη hη' he he' Ω _ A μ _ S hClass hTerm hAcc
  have hs : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη
  have hs1 : Real.sqrt η ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hη'
  have he1 : esc ≤ 1 := by linarith
  have hε : 0 < esc/Real.sqrt η := div_pos he hs
  have hε' : esc/Real.sqrt η ≤ 1/10 := by
    apply (div_le_iff₀ hs).mpr
    linarith
  have hb := hgeneral d δ esc (esc/Real.sqrt η) hd hδ hδ' he he1 hε hε' Ω A μ S hClass hTerm hAcc
  have hratio : (d:ℝ)*esc^2/(esc/Real.sqrt η)^2=(d:ℝ)*η := by
    rw [div_pow,Real.sq_sqrt hη.le]
    field_simp
  rw [hratio,currentScoreLog_eq esc he] at hb
  apply (ENNReal.ofReal_le_ofReal _).trans hb
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hc.le

end DiffusionLower.CurrentManuscript
