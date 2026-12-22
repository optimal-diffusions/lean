import DiffusionLower.CurrentManuscript.MainLowerPaired
import SqrtDiffusion.CurrentMatching.PositiveKernelLower

/-! The assembled current lower bounds for literal public history-kernel policies. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript.PublicPolicy
open SqrtDiffusion.CurrentMatching.KernelCompiler

theorem accuracy_dependent_query :
    ∃ c : ℝ, 0 < c ∧
      ∀ (d : ℕ) (δ esc eps : ℝ), 1 ≤ d → 0 < δ → δ ≤ 1 → 0 ≤ esc →
        0 < eps → eps ≤ 1/10 →
      ∀ (κ : Policy d) [IsMarkovKernel κ] (S : Set (Input d d δ esc)),
        allTimeScoreClass d d δ esc ⊆ S → ∀ hterm : terminatesOn κ S,
        squaredHellingerOn κ S hterm ≤ eps^2 →
        ENNReal.ofReal (c*((d:ℝ)*esc^2/eps^2)) ≤ countOn κ S := by
  obtain ⟨c,hc,hseed⟩ := CurrentManuscript.dense_physical_query_every_dimension.{0}
  refine ⟨c,hc,?_⟩
  intro d δ esc eps hd hδ hδ' he hε hε' κ _ S hClass hterm hH
  obtain ⟨A,hA⟩ := exists_positive_realization κ
  obtain ⟨hcount,hst,hout⟩ := hA d δ esc S
  rw [← hcount]
  apply hseed d δ esc eps hd hδ hδ' he hε hε' Tape A tapeLaw S hClass (hst.mpr hterm)
  rw [(hout hterm).2.2]
  exact hH

theorem general_query :
    ∃ c : ℝ, 0 < c ∧
      ∀ (d : ℕ) (δ esc eps : ℝ), 1 ≤ d → 0 < δ → δ ≤ 1 → 0 < esc → esc ≤ 1 →
        0 < eps → eps ≤ 1/10 →
      ∀ (κ : Policy d) [IsMarkovKernel κ] (S : Set (Input d d δ esc)),
        allTimeScoreClass d d δ esc ⊆ S → ∀ hterm : terminatesOn κ S,
        squaredHellingerOn κ S hterm ≤ eps^2 →
        ENNReal.ofReal (c*max 1 (max (Real.sqrt ((d:ℝ)/currentScoreLog esc))
          ((d:ℝ)*esc^2/eps^2))) ≤ countOn κ S := by
  obtain ⟨c,hc,hseed⟩ := CurrentManuscript.general_query_every_dimension.{0}
  refine ⟨c,hc,?_⟩
  intro d δ esc eps hd hδ hδ' he he' hε hε' κ _ S hClass hterm hH
  obtain ⟨A,hA⟩ := exists_positive_realization κ
  obtain ⟨hcount,hst,hout⟩ := hA d δ esc S
  rw [← hcount]
  apply hseed d δ esc eps hd hδ hδ' he he' hε hε' Tape A tapeLaw S hClass (hst.mpr hterm)
  rw [(hout hterm).2.2]
  exact hH

theorem general_query_paired :
    ∃ d₀ : ℕ, ∃ c C : ℝ, 4 ≤ d₀ ∧ 0 < c ∧ 258 ≤ C ∧
      ∀ (d : ℕ) (δ esc eps : ℝ), d₀ ≤ d → 0 < δ → δ ≤ 1 → 0 < esc → esc ≤ 1 →
        0 < eps → eps ≤ 1/10 →
      ∀ (κ : Policy d) [IsMarkovKernel κ] (S : Set (Input d d δ esc)),
        allTimeBothScoresClass d d δ esc C ⊆ S → ∀ hterm : terminatesOn κ S,
        squaredHellingerOn κ S hterm ≤ eps^2 →
        ENNReal.ofReal (c*max 1 (max (Real.sqrt ((d:ℝ)/currentScoreLog esc))
          ((d:ℝ)*esc^2/eps^2))) ≤ countOn κ S := by
  obtain ⟨d₀,c,C,hd₀,hc,hC,hseed⟩ := CurrentManuscript.general_query_paired.{0}
  refine ⟨d₀,c,C,hd₀,hc,hC,?_⟩
  intro d δ esc eps hd hδ hδ' he he' hε hε' κ _ S hClass hterm hH
  obtain ⟨A,hA⟩ := exists_positive_realization κ
  obtain ⟨hcount,hst,hout⟩ := hA d δ esc S
  rw [← hcount]
  apply hseed d δ esc eps hd hδ hδ' he he' hε hε' Tape A tapeLaw S hClass (hst.mpr hterm)
  rw [(hout hterm).2.2]
  exact hH

theorem main_lower_query :
    ∃ c : ℝ, 0 < c ∧
      ∀ (d : ℕ) (δ η esc : ℝ), 1 ≤ d → 0 < δ → δ ≤ 1 → 0 < η → η ≤ 1 →
        0 < esc → esc ≤ Real.sqrt η/10 →
      ∀ (κ : Policy d) [IsMarkovKernel κ] (S : Set (Input d d δ esc)),
        allTimeScoreClass d d δ esc ⊆ S → ∀ hterm : terminatesOn κ S,
        squaredHellingerOn κ S hterm ≤ (esc/Real.sqrt η)^2 →
        ENNReal.ofReal (c*max (Real.sqrt ((d:ℝ)/Real.log (Real.exp 1/esc))) ((d:ℝ)*η)) ≤ countOn κ S := by
  obtain ⟨c,hc,hseed⟩ := CurrentManuscript.main_lower_query.{0}
  refine ⟨c,hc,?_⟩
  intro d δ η esc hd hδ hδ' hη hη' he he' κ _ S hClass hterm hH
  obtain ⟨A,hA⟩ := exists_positive_realization κ
  obtain ⟨hcount,hst,hout⟩ := hA d δ esc S
  rw [← hcount]
  apply hseed d δ η esc hd hδ hδ' hη hη' he he' Tape A tapeLaw S hClass (hst.mpr hterm)
  rw [(hout hterm).2.2]
  exact hH

theorem main_lower_query_paired :
    ∃ c C : ℝ, 0 < c ∧ 258 ≤ C ∧
      ∀ (d : ℕ) (δ η esc : ℝ), 1 ≤ d → 0 < δ → δ ≤ 1 → 0 < η → η ≤ 1 →
        0 < esc → esc ≤ Real.sqrt η/10 →
      ∀ (κ : Policy d) [IsMarkovKernel κ] (S : Set (Input d d δ esc)),
        allTimeBothScoresClass d d δ esc C ⊆ S → ∀ hterm : terminatesOn κ S,
        squaredHellingerOn κ S hterm ≤ (esc/Real.sqrt η)^2 →
        ENNReal.ofReal (c*max (Real.sqrt ((d:ℝ)/Real.log (Real.exp 1/esc))) ((d:ℝ)*η)) ≤ countOn κ S := by
  obtain ⟨c,C,hc,hC,hseed⟩ := CurrentManuscript.main_lower_query_paired.{0}
  refine ⟨c,C,hc,hC,?_⟩
  intro d δ η esc hd hδ hδ' hη hη' he he' κ _ S hClass hterm hH
  obtain ⟨A,hA⟩ := exists_positive_realization κ
  obtain ⟨hcount,hst,hout⟩ := hA d δ esc S
  rw [← hcount]
  apply hseed d δ η esc hd hδ hδ' hη hη' he he' Tape A tapeLaw S hClass (hst.mpr hterm)
  rw [(hout hterm).2.2]
  exact hH

end DiffusionLower.CurrentManuscript.PublicPolicy
