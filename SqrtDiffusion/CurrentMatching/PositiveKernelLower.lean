import SqrtDiffusion.CurrentMatching.PositiveKernelModel
import DiffusionLower.CurrentManuscript.FirstQuery
import DiffusionLower.CurrentManuscript.WindowPhysical

/-! The constant and square-root lower bounds for the literal manuscript
history-kernel model, with the same arbitrary input subclass in every promise. -/
noncomputable section
open MeasureTheory ProbabilityTheory Function
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript.PublicPolicy
open SqrtDiffusion.CurrentMatching.KernelCompiler

/-- Literal public-kernel version of the constant-query TV floor. -/
theorem constant_query_tv {d : ℕ} {D δ esc C : ℝ} (hd : 0 < d) (hD : 1 ≤ D)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (he : 0 ≤ esc) (hC : 1 ≤ C)
    (κ : Policy d) [IsMarkovKernel κ] (S : Set (Input d D δ esc))
    (hClass : allTimeBothScoresClass d D δ esc C ⊆ S)
    (hterm : terminatesOn κ S) (hTV : tvOn κ S hterm ≤ 1 / 8) :
    ENNReal.ofReal (1 / 4) ≤ countOn κ S := by
  obtain ⟨A,hA⟩ := exists_positive_realization κ
  obtain ⟨hcount,hst,hout⟩ := hA D δ esc S
  rw [← hcount]
  apply CurrentManuscript.constant_query_tv hd hD hδ hδ1 he hC A tapeLaw S hClass (hst.mpr hterm)
  rw [(hout hterm).2.1]
  exact hTV

/-- Literal public-kernel version of the constant-query Hellinger floor. -/
theorem constant_query_hellinger {d : ℕ} {D δ esc C : ℝ} (hd : 0 < d) (hD : 1 ≤ D)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (he : 0 ≤ esc) (hC : 1 ≤ C)
    (κ : Policy d) [IsMarkovKernel κ] (S : Set (Input d D δ esc))
    (hClass : allTimeBothScoresClass d D δ esc C ⊆ S)
    (hterm : terminatesOn κ S) (hH : squaredHellingerOn κ S hterm ≤ (1 / 8) ^ 2) :
    ENNReal.ofReal (1 / 4) ≤ countOn κ S := by
  obtain ⟨A,hA⟩ := exists_positive_realization κ
  obtain ⟨hcount,hst,hout⟩ := hA D δ esc S
  rw [← hcount]
  apply CurrentManuscript.constant_query_hellinger hd hD hδ hδ1 he hC A tapeLaw S hClass (hst.mpr hterm)
  rw [(hout hterm).2.2]
  exact hH

/-- The sharpened critical-window theorem for every original measurable
history kernel, including arbitrary allowed positive query variances. -/
theorem critical_window_query :
    ∃ d₀ : ℕ, ∃ c C : ℝ, 1 ≤ d₀ ∧ 0 < c ∧ 1 ≤ C ∧
      ∀ (d : ℕ) (δ esc : ℝ), d₀ ≤ d → 0 < δ → δ ≤ 1 → 0 < esc → esc ≤ 1 →
      ∀ (κ : Policy d) [IsMarkovKernel κ] (S : Set (Input d d δ esc)),
        allTimePointwiseBothScoresClass d d δ esc C ⊆ S →
        ∀ hterm : terminatesOn κ S, tvOn κ S hterm ≤ 49 / 100 →
        ENNReal.ofReal (c * Real.sqrt ((d : ℝ) / currentScoreLog esc)) ≤ countOn κ S := by
  obtain ⟨d₀,c,C,hd₀,hc,hC,hwin⟩ := CurrentManuscript.critical_window_query_allTime.{0}
  refine ⟨d₀,c,C,hd₀,hc,hC,?_⟩
  intro d δ esc hd hδ hδ1 he he1 κ _ S hClass hterm hTV
  obtain ⟨A,hA⟩ := exists_positive_realization κ
  obtain ⟨hcount,hst,hout⟩ := hA d δ esc S
  rw [← hcount]
  apply hwin d δ esc hd hδ hδ1 he he1 Tape A tapeLaw S hClass (hst.mpr hterm)
  rw [(hout hterm).2.1]
  exact hTV

end DiffusionLower.CurrentManuscript.PublicPolicy
