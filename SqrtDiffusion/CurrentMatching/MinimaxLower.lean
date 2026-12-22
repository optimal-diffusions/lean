import SqrtDiffusion.CurrentMatching.Minimax
import SqrtDiffusion.CurrentMatching.PositiveKernelLower

/-! Current proved constant and critical-window lower bounds for the exact
public-kernel minimax quantity, with ordinary Hellinger feasibility. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript.PublicPolicy
open SqrtDiffusion

theorem feasible_tvOn_le {d : ℕ} {D δ esc ε : ℝ} {S : Set (Input d D δ esc)} [Nonempty S]
    (K : MarkovPolicy d) (hK : Feasible K ε S) :
    letI := K.property
    tvOn K.val S hK.terminates ≤ ε := by
  let : IsMarkovKernel K.val := K.property
  unfold tvOn
  apply ciSup_le
  intro I
  let : IsProbabilityMeasure (output K.val I.val) := output_probability _ _ (hK.terminates I)
  exact (totalVariationDistance_le_sqrt_squaredHellinger I.val.target (output K.val I.val)).trans (hK.accuracy I)

theorem feasible_squaredHellingerOn_le {d : ℕ} {D δ esc ε : ℝ} {S : Set (Input d D δ esc)} [Nonempty S]
    (K : MarkovPolicy d) (hK : Feasible K ε S) (hε : 0 ≤ ε) :
    letI := K.property
    squaredHellingerOn K.val S hK.terminates ≤ ε^2 := by
  let : IsMarkovKernel K.val := K.property
  unfold squaredHellingerOn
  apply ciSup_le
  intro I
  let : IsProbabilityMeasure (output K.val I.val) := output_probability _ _ (hK.terminates I)
  have hsq := (sq_le_sq₀ (Real.sqrt_nonneg _) hε).mpr (hK.accuracy I)
  rwa [Real.sq_sqrt (squaredHellinger_nonneg _ _)] at hsq

theorem queryComplexity_constant {d : ℕ} {D δ esc C ε : ℝ}
    (hd : 0 < d) (hD : 1 ≤ D) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (he : 0 ≤ esc) (hC : 1 ≤ C) (hε : 0 ≤ ε) (hε1 : ε ≤ 1/8)
    (S : Set (Input d D δ esc)) (hClass : allTimeBothScoresClass d D δ esc C ⊆ S) :
    ENNReal.ofReal (1/4) ≤ queryComplexity ε S := by
  let : Nonempty S := ⟨⟨literalSignInput (esc:=esc) hd hD hδ hδ1 false,
    hClass (literalSignInput_allTimeBoth hd hD hδ hδ1 he hC false)⟩⟩
  apply le_queryComplexity S
  intro K hK
  let : IsMarkovKernel K.val := K.property
  apply constant_query_hellinger hd hD hδ hδ1 he hC K.val S hClass hK.terminates
  exact (feasible_squaredHellingerOn_le K hK hε).trans (by nlinarith)

theorem queryComplexity_critical_window :
    ∃ d₀ : ℕ, ∃ c C : ℝ, 1 ≤ d₀ ∧ 0 < c ∧ 1 ≤ C ∧
      ∀ (d : ℕ) (δ esc ε : ℝ), d₀ ≤ d → 0 < δ → δ ≤ 1 → 0 < esc → esc ≤ 1 →
        0 ≤ ε → ε ≤ 49/100 → ∀ S : Set (Input d d δ esc),
        allTimePointwiseBothScoresClass d d δ esc C ⊆ S →
        ENNReal.ofReal (c*Real.sqrt ((d:ℝ)/currentScoreLog esc)) ≤ queryComplexity ε S := by
  obtain ⟨d₀,c,C,hd₀,hc,hC,h⟩ := critical_window_query
  refine ⟨d₀,c,C,hd₀,hc,hC,?_⟩
  intro d δ esc ε hd hδ hδ1 he he1 _hε hε1 S hClass
  have hdp : 0 < d := by omega
  have hdR : (1:ℝ) ≤ d := by exact_mod_cast (hd₀.trans hd)
  let I := literalSignInput (esc:=esc) hdp hdR hδ hδ1 false
  have hI : I ∈ allTimePointwiseBothScoresClass d d δ esc C :=
    ⟨literalSignInput_allTimePointwise hdp hdR hδ hδ1 he.le false,
      literalSignInput_allTimeBoth hdp hdR hδ hδ1 he.le hC false⟩
  let : Nonempty S := ⟨⟨I,hClass hI⟩⟩
  apply le_queryComplexity S
  intro K hK
  let : IsMarkovKernel K.val := K.property
  exact h d δ esc hd hδ hδ1 he he1 K.val S hClass hK.terminates
    ((feasible_tvOn_le K hK).trans hε1)

theorem ambient_queryComplexity_critical_window :
    ∃ d₀ : ℕ, ∃ c : ℝ, 1 ≤ d₀ ∧ 0 < c ∧
      ∀ (d : ℕ) (δ esc ε : ℝ), d₀ ≤ d → 0 < δ → δ ≤ 1 → 0 < esc → esc ≤ 1 →
        0 ≤ ε → ε ≤ 49/100 →
        ENNReal.ofReal (c*Real.sqrt ((d:ℝ)/currentScoreLog esc)) ≤ ambientQueryComplexity d δ esc ε := by
  obtain ⟨d₀,c,C,hd₀,hc,_,h⟩ := queryComplexity_critical_window
  refine ⟨d₀,c,hd₀,hc,?_⟩
  intro d δ esc ε hd hδ hδ1 he he1 hε hε1
  apply h d δ esc ε hd hδ hδ1 he he1 hε hε1 (allTimeScoreClass d d δ esc)
  intro I hI
  exact hI.2.1

end DiffusionLower.CurrentManuscript.PublicPolicy
