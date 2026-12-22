import DiffusionLower.CurrentManuscript.MainLower

/-! The introductory query theorem retains simultaneous score regularity in every dimension. -/

noncomputable section
open MeasureTheory SqrtDiffusion Set
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript

universe u

theorem main_lower_query_paired :
    ∃ c C : ℝ, 0 < c ∧ 258 ≤ C ∧
      ∀ (d : ℕ) (δ η esc : ℝ), 1 ≤ d → 0 < δ → δ ≤ 1 → 0 < η → η ≤ 1 →
        0 < esc → esc ≤ Real.sqrt η/10 →
      ∀ (Ω : Type u) [MeasurableSpace Ω]
        (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
        (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Set (Input d d δ esc)),
        allTimeBothScoresClass d d δ esc C ⊆ S → positiveTerminatesOn A μ S →
        positiveSquaredHellingerOn A μ S ≤ (esc/Real.sqrt η)^2 →
        ENNReal.ofReal (c*max (Real.sqrt ((d:ℝ)/Real.log (Real.exp 1/esc))) ((d:ℝ)*η)) ≤
          positiveCountOn A μ S := by
  obtain ⟨r,c,C,hr,hc,hC,hgeneral⟩ := general_query_paired.{u}
  have hr0 : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  let c' := min c (1/(4*r))
  refine ⟨c',C,lt_min hc (by positivity),hC,?_⟩
  intro d δ η esc hd hδ hδ' hη hη' he he' Ω _ A μ _ S hClass hTerm hAcc
  have hs : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη
  have hs1 : Real.sqrt η ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hη'
  have he1 : esc ≤ 1 := by linarith
  have hε : 0 < esc/Real.sqrt η := div_pos he hs
  have hε' : esc/Real.sqrt η ≤ 1/10 := by apply (div_le_iff₀ hs).mpr; linarith
  by_cases hdim : r ≤ d
  · have hb := hgeneral d δ esc (esc/Real.sqrt η) hdim hδ hδ' he he1 hε hε' Ω A μ S hClass hTerm hAcc
    have hratio : (d:ℝ)*esc^2/(esc/Real.sqrt η)^2=(d:ℝ)*η := by
      rw [div_pow,Real.sq_sqrt hη.le]
      field_simp
    rw [hratio,currentScoreLog_eq esc he] at hb
    apply (ENNReal.ofReal_le_ofReal _).trans hb
    calc
      _ ≤ c*max (Real.sqrt ((d:ℝ)/Real.log (Real.exp 1/esc))) ((d:ℝ)*η) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (le_max_of_le_left (Real.sqrt_nonneg _))
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) hc.le
  · have hfloor : ENNReal.ofReal (1/4) ≤ positiveCountOn A μ S := by
      apply constant_query_hellinger (by omega) (by exact_mod_cast hd) hδ hδ' he.le (by linarith : 1 ≤ C)
        A μ S hClass hTerm
      have heps2 : (esc/Real.sqrt η)^2 ≤ 1/100 := by nlinarith
      exact hAcc.trans (by linarith)
    have hdR : (1:ℝ) ≤ d := by exact_mod_cast hd
    have hdimR : (d:ℝ) ≤ r := by exact_mod_cast (le_of_lt (lt_of_not_ge hdim))
    have hLog : 1 ≤ Real.log (Real.exp 1/esc) := by
      rw [← currentScoreLog_eq esc he]
      dsimp [currentScoreLog]
      linarith [Real.log_nonpos he.le he1]
    have hratio : (d:ℝ)/Real.log (Real.exp 1/esc) ≤ d := by
      apply (div_le_iff₀ (by linarith : 0 < Real.log (Real.exp 1/esc))).mpr
      nlinarith
    have hroot : Real.sqrt ((d:ℝ)/Real.log (Real.exp 1/esc)) ≤ d := by
      apply (Real.sqrt_le_iff).mpr
      exact ⟨by positivity,hratio.trans (by nlinarith)⟩
    have hmax : max (Real.sqrt ((d:ℝ)/Real.log (Real.exp 1/esc))) ((d:ℝ)*η) ≤ r :=
      max_le (hroot.trans hdimR) ((mul_le_of_le_one_right (by positivity) hη').trans hdimR)
    apply (ENNReal.ofReal_le_ofReal _).trans hfloor
    calc
      _ ≤ (1/(4*r))*max (Real.sqrt ((d:ℝ)/Real.log (Real.exp 1/esc))) ((d:ℝ)*η) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (le_max_of_le_left (Real.sqrt_nonneg _))
      _ ≤ (1/(4*r))*r := mul_le_mul_of_nonneg_left hmax (by positivity)
      _ = 1/4 := by field_simp

end DiffusionLower.CurrentManuscript
