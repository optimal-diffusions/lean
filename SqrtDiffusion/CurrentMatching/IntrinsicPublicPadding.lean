import SqrtDiffusion.CurrentMatching.Minimax
import SqrtDiffusion.CurrentMatching.PositiveKernelInverse
import DiffusionLower.Main.RevisedPaddingReduction
import SqrtDiffusion.Probability.HellingerContraction

/-! Public-policy minimax monotonicity under literal zero padding. The
simulator pays exactly one local score evaluation for each ambient evaluation;
projection contracts ordinary unhalved Hellinger without changing stopping. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript.PublicPolicy
open RevisedPadding SqrtDiffusion.Probability
open SqrtDiffusion.CurrentMatching.KernelCompiler

variable {m d : ℕ} {D δ esc ε : ℝ}

private theorem simulated_feasible (hmd : m ≤ d) (hm : 0 < m) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hD : 1 ≤ D) (hmD : (m:ℝ) ≤ D) (S : Set (Input d D δ esc))
    (K : MarkovPolicy d) (hK : Feasible K ε S) :
    ∃ B : Algorithm Tape (PositiveQuery m) (Euc m) (Euc m),
      let T := pullbackClass hmd hm hδ hδ1 hD hmD S
      positiveTerminatesOn B tapeLaw T ∧
      (∀ I : T, Real.sqrt (squaredHellinger I.val.target (positiveOutput B tapeLaw I.val)) ≤ ε) ∧
      positiveCountOn B tapeLaw T ≤ count K S := by
  let := K.property
  obtain ⟨A,hA⟩ := exists_positive_realization K.val
  obtain ⟨hcount,hterm,hrisks⟩ := hA D δ esc S
  obtain ⟨hout,_,_⟩ := hrisks hK.terminates
  let B := simulated A hmd
  let T := pullbackClass hmd hm hδ hδ1 hD hmD S
  have htA : positiveTerminatesOn A tapeLaw S := hterm.mpr hK.terminates
  have htB : positiveTerminatesOn B tapeLaw T :=
    terminates_simulated A hmd hm hδ hδ1 hD hmD tapeLaw S htA
  refine ⟨B,htB,?_,?_⟩
  · intro I
    obtain ⟨hI,hmem⟩ := I.property
    let J : S := ⟨paddedInput hmd hm hδ hδ1 hD hmD I.val hI,hmem⟩
    have hp := squaredHellinger_map_le J.val.target (positiveOutput A tapeLaw J.val)
      (DiffusionLower.Dense.projection hmd) (DiffusionLower.Dense.projection hmd).measurable
    have hT : J.val.target.map (DiffusionLower.Dense.projection hmd) = I.val.target :=
      projection_target hmd hδ I.val
    have hO : (positiveOutput A tapeLaw J.val).map (DiffusionLower.Dense.projection hmd) =
        positiveOutput B tapeLaw I.val :=
      (output_simulated A hmd hm hδ hδ1 hD hmD tapeLaw I.val hI).symm
    have hp' : squaredHellinger I.val.target (positiveOutput B tapeLaw I.val) ≤
        squaredHellinger J.val.target (positiveOutput A tapeLaw J.val) := by
      simpa only [hT,hO] using hp
    exact (Real.sqrt_le_sqrt hp').trans (by simpa only [hout J] using hK.accuracy J)
  · exact (count_simulated_le A hmd hm hδ hδ1 hD hmD tapeLaw S).trans_eq hcount

theorem queryComplexity_padding_le (hmd : m ≤ d) (hm : 0 < m) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hD : 1 ≤ D) (hmD : (m:ℝ) ≤ D) (S : Set (Input d D δ esc)) :
    queryComplexity ε (pullbackClass hmd hm hδ hδ1 hD hmD S) ≤ queryComplexity ε S := by
  apply le_queryComplexity
  intro K hK
  obtain ⟨B,ht,hacc,hcount⟩ := simulated_feasible hmd hm hδ hδ1 hD hmD S K hK
  let T := pullbackClass hmd hm hδ hδ1 hD hmD S
  let L : MarkovPolicy m := ⟨ofAlgorithm B tapeLaw,inferInstance⟩
  have hL : Feasible L ε T := by
    refine ⟨(ofAlgorithm_terminatesOn B tapeLaw T).mpr ht,?_⟩
    intro I
    have he := ofAlgorithm_output B tapeLaw T ht I
    simpa only [L,he] using hacc I
  have hc : count L T = positiveCountOn B tapeLaw T := ofAlgorithm_countOn B tapeLaw T
  exact (queryComplexity_le_count T L hL).trans (hc.le.trans hcount)

end DiffusionLower.CurrentManuscript.PublicPolicy
