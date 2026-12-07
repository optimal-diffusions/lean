import SqrtDiffusion.Oracle.RandomAnchor

/-!
# Fixed-nominal posterior mean estimates under prescribed score errors

The exceptional sets use genuine Gaussian anchor and retained later-query
bounds. Prescribed score errors are imposed only in the outside-exception
implications, at the very same computed query points. Parameter substitution
and adaptive reached-history score-error probabilities are separate obligations.
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Oracle
noncomputable section
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

def anchorScoreError (field : ℝ → E → E) (u a : ℝ) (x g0 : E) : ℝ :=
  ‖field (u - Real.log (queryScale a)) (anchorQuery a x g0) -
    Channel.posteriorMean prior (u - Real.log (queryScale a)) (anchorQuery a x g0)‖

def estimateScoreError (field : ℝ → E → E) (u a : ℝ) (x g0 g1 : E) : ℝ :=
  let q := estimateQuery a x (anchorEstimate field u a x g0) g1
  ‖field (u + Real.log (queryScale a)) q - Channel.posteriorMean prior (u + Real.log (queryScale a)) q‖

def anchorErrorScale (a p D : ℝ) : ℝ := 5 * Real.sqrt (a * p) * D

lemma anchorEstimate_error_decomposition (field : ℝ → E → E) (u a : ℝ) (x g0 : E) :
    anchorEstimate field u a x g0 - Channel.posteriorMean prior u x =
      (anchorEstimate (Channel.posteriorMean prior) u a x g0 - Channel.posteriorMean prior u x) +
        queryScale a • (field (u - Real.log (queryScale a)) (anchorQuery a x g0) -
          Channel.posteriorMean prior (u - Real.log (queryScale a)) (anchorQuery a x g0)) := by
  unfold anchorEstimate
  module

lemma coarseEstimate_error_decomposition (field : ℝ → E → E) (u a : ℝ) (x g0 g1 : E) :
    coarseEstimate field u a x g0 g1 - Channel.posteriorMean prior u x =
      (exactEstimateAtAnchor prior u a x (anchorEstimate field u a x g0) g1 -
        Channel.posteriorMean prior u x) +
      (queryScale a)⁻¹ •
        (field (u + Real.log (queryScale a)) (estimateQuery a x (anchorEstimate field u a x g0) g1) -
          Channel.posteriorMean prior (u + Real.log (queryScale a))
            (estimateQuery a x (anchorEstimate field u a x g0) g1)) := by
  unfold coarseEstimate exactEstimateAtAnchor
  module

lemma norm_anchorEstimate_error_le (field : ℝ → E → E) (u a : ℝ) (ha : 0 < a) (x g0 : E) :
    ‖anchorEstimate field u a x g0 - Channel.posteriorMean prior u x‖ ≤
      ‖anchorEstimate (Channel.posteriorMean prior) u a x g0 - Channel.posteriorMean prior u x‖ +
        queryScale a * anchorScoreError prior field u a x g0 := by
  rw [anchorEstimate_error_decomposition prior field u a x g0]
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos (queryScale_pos ha), anchorScoreError] using
    norm_add_le (anchorEstimate (Channel.posteriorMean prior) u a x g0 - Channel.posteriorMean prior u x)
      (queryScale a • (field (u - Real.log (queryScale a)) (anchorQuery a x g0) -
        Channel.posteriorMean prior (u - Real.log (queryScale a)) (anchorQuery a x g0)))

lemma norm_coarseEstimate_error_le (field : ℝ → E → E) (u a : ℝ) (ha : 0 < a) (x g0 g1 : E) :
    ‖coarseEstimate field u a x g0 g1 - Channel.posteriorMean prior u x‖ ≤
      ‖exactEstimateAtAnchor prior u a x (anchorEstimate field u a x g0) g1 -
        Channel.posteriorMean prior u x‖ +
      (queryScale a)⁻¹ * estimateScoreError prior field u a x g0 g1 := by
  rw [coarseEstimate_error_decomposition prior field u a x g0 g1]
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (queryScale_pos ha)),
    estimateScoreError] using
    norm_add_le (exactEstimateAtAnchor prior u a x (anchorEstimate field u a x g0) g1 -
      Channel.posteriorMean prior u x)
      ((queryScale a)⁻¹ •
        (field (u + Real.log (queryScale a)) (estimateQuery a x (anchorEstimate field u a x g0) g1) -
          Channel.posteriorMean prior (u + Real.log (queryScale a))
            (estimateQuery a x (anchorEstimate field u a x g0) g1)))

/-- The source's single posterior statistic supplies the radial likelihood moment. -/
lemma radial_moment_of_matched_moment (u c K : ℝ) (x : E) (hc : 0 < c)
    (hexp : Integrable (fun y => Real.exp (c * Posterior.matchedMeanStatistic
      (x - Channel.posteriorMean prior u x) (Channel.posteriorFluctuation prior u x y)))
      (Channel.posterior prior u x))
    (hbound : ∫ y, Real.exp (c * Posterior.matchedMeanStatistic
      (x - Channel.posteriorMean prior u x) (Channel.posteriorFluctuation prior u x y))
      ∂Channel.posterior prior u x ≤ Real.exp K) :
    Integrable (fun y => Real.exp (c * ‖Channel.posteriorFluctuation prior u x y‖ ^ 2))
      (Channel.posterior prior u x) ∧
    (∫ y, Real.exp (c * ‖Channel.posteriorFluctuation prior u x y‖ ^ 2)
      ∂Channel.posterior prior u x) ≤ Real.exp K := by
  have hle (y : E) : Real.exp (c * ‖Channel.posteriorFluctuation prior u x y‖ ^ 2) ≤
      Real.exp (c * Posterior.matchedMeanStatistic (x - Channel.posteriorMean prior u x)
        (Channel.posteriorFluctuation prior u x y)) :=
    Real.exp_monotone (mul_le_mul_of_nonneg_left (Posterior.norm_sq_le_matchedMeanStatistic _ _) hc.le)
  have hi : Integrable (fun y => Real.exp (c * ‖Channel.posteriorFluctuation prior u x y‖ ^ 2))
      (Channel.posterior prior u x) := by
    apply hexp.mono' (by unfold Channel.posteriorFluctuation; fun_prop)
    exact Filter.Eventually.of_forall (fun y => by simpa only [Real.norm_of_nonneg (Real.exp_nonneg _)] using hle y)
  exact ⟨hi, (integral_mono hi hexp hle).trans hbound⟩

def fineOracleException (u a p D κ : ℝ) (x : E) : Set E :=
  {g0 | κ * anchorErrorScale a p D <
    ‖anchorEstimate (Channel.posteriorMean prior) u a x g0 - Channel.posteriorMean prior u x‖}

lemma measurableSet_fineOracleException (u a p D κ : ℝ) (x : E) :
    MeasurableSet (fineOracleException prior u a p D κ x) :=
  measurableSet_lt measurable_const
    ((measurable_anchorEstimate_fixed (measurable_posteriorMean prior) u a x).sub measurable_const).norm

def coarseOracleException (field : ℝ → E → E) (u a p c D R κ : ℝ) (x : E) : Set (E × E) :=
  (fineOracleException prior u a p D κ x ×ˢ Set.univ) ∪
    {g | g.1 ∈ anchorGoodSet prior u R x (anchorEstimate field u a x) ∧
      κ * likelihoodErrorScale prior u a p c R x <
        ‖exactEstimateAtAnchor prior u a x (anchorEstimate field u a x g.1) g.2 -
          Channel.posteriorMean prior u x‖}

lemma measurableSet_coarseOracleException (field : ℝ → E → E)
    (hfield : Measurable (Function.uncurry field)) (u a p c D R κ : ℝ) (x : E) :
    MeasurableSet (coarseOracleException prior field u a p c D R κ x) := by
  have hanchor := measurable_anchorEstimate_fixed hfield u a x
  have hgood : MeasurableSet {g : E × E | g.1 ∈ anchorGoodSet prior u R x (anchorEstimate field u a x)} :=
    (measurableSet_anchorGoodSet prior u R x hanchor).preimage measurable_fst
  have hbad : MeasurableSet {g : E × E | κ * likelihoodErrorScale prior u a p c R x <
      ‖exactEstimateAtAnchor prior u a x (anchorEstimate field u a x g.1) g.2 - Channel.posteriorMean prior u x‖} :=
    measurableSet_lt measurable_const (measurable_randomEstimate_error prior u a x hanchor).norm
  exact ((measurableSet_fineOracleException prior u a p D κ x).prod MeasurableSet.univ).union (hgood.inter hbad)

/-- Fine estimates: one fresh Gaussian and one score evaluation, with actual exception mass. -/
lemma fine_prescribed_estimate_accuracy (u a p c K D R κ δ0 : ℝ)
    (ha : 0 < a) (hp : 2 ≤ p) (hc : 0 < c) (hK1 : 1 ≤ K) (hDlower : 2 * K / c ≤ D)
    (hκ : 1 < κ) (hsmall : a * p * D ≤ 1 / 32)
    (hradius : κ * anchorErrorScale a p D ≤ R / 4) (hδ0 : queryScale a * δ0 ≤ R / 4)
    (x : E) (field : ℝ → E → E)
    (hexp : Integrable (fun y => Real.exp (c * Posterior.matchedMeanStatistic
      (x - Channel.posteriorMean prior u x) (Channel.posteriorFluctuation prior u x y)))
      (Channel.posterior prior u x))
    (hbound : ∫ y, Real.exp (c * Posterior.matchedMeanStatistic
      (x - Channel.posteriorMean prior u x) (Channel.posteriorFluctuation prior u x y))
      ∂Channel.posterior prior u x ≤ Real.exp K) :
    MeasurableSet (fineOracleException prior u a p D κ x) ∧
    (stdGaussian E) (fineOracleException prior u a p D κ x) ≤ ENNReal.ofReal κ ^ (-p) ∧
    ∀ g0, g0 ∉ fineOracleException prior u a p D κ x → anchorScoreError prior field u a x g0 ≤ δ0 →
      ‖anchorEstimate field u a x g0 - Channel.posteriorMean prior u x‖ ≤ κ * anchorErrorScale a p D + queryScale a * δ0 ∧
      ‖anchorEstimate field u a x g0 - Channel.posteriorMean prior u x‖ ≤ R / 2 := by
  have hnorm := (anchorEstimate_memLp_of_exponential_moment prior u a p c K D
    ha hp hc hK1 hDlower x hexp hbound hsmall).2
  have hD : 0 < D := by have hCD := (div_le_iff₀ hc).1 hDlower; nlinarith
  have hB : 0 < anchorErrorScale a p D := by unfold anchorErrorScale; positivity
  have htail := real_order_norm_tail (stdGaussian E)
    (fun g0 => anchorEstimate (Channel.posteriorMean prior) u a x g0 - Channel.posteriorMean prior u x)
    p (anchorErrorScale a p D) κ (by linarith) hB (by linarith) hnorm
  refine ⟨measurableSet_fineOracleException prior u a p D κ x, htail, ?_⟩
  intro g0 hg0 he0
  have hexa : ‖anchorEstimate (Channel.posteriorMean prior) u a x g0 - Channel.posteriorMean prior u x‖ ≤
      κ * anchorErrorScale a p D := le_of_not_gt hg0
  have herr := norm_anchorEstimate_error_le prior field u a ha x g0
  have hraw := mul_le_mul_of_nonneg_left he0 (queryScale_pos ha).le
  have hfull := herr.trans (add_le_add hexa hraw)
  exact ⟨hfull, hfull.trans (by linarith)⟩

/-- The coarse local implication, with both actual Gaussian exceptions and same-query errors. -/
lemma coarse_prescribed_estimate_accuracy (u a p c K D R κ δ0 δ1 : ℝ)
    (ha : 0 < a) (hp : 2 ≤ p) (hc : 0 < c) (hK1 : 1 ≤ K) (hDlower : 2 * K / c ≤ D)
    (hκ : 1 < κ) (hsmall : a * p * D ≤ 1 / 32) (hR : 0 ≤ R)
    (hlikelihood : a * p * R ^ 2 ≤ 1 / 4) (hcut : 8 * K / c ≤ R ^ 2)
    (hradius : κ * anchorErrorScale a p D ≤ R / 4) (hδ0 : queryScale a * δ0 ≤ R / 4)
    (x : E) (field : ℝ → E → E) (hfield : Measurable (Function.uncurry field))
    (hexp : Integrable (fun y => Real.exp (c * Posterior.matchedMeanStatistic
      (x - Channel.posteriorMean prior u x) (Channel.posteriorFluctuation prior u x y)))
      (Channel.posterior prior u x))
    (hbound : ∫ y, Real.exp (c * Posterior.matchedMeanStatistic
      (x - Channel.posteriorMean prior u x) (Channel.posteriorFluctuation prior u x y))
      ∂Channel.posterior prior u x ≤ Real.exp K) :
    MeasurableSet (coarseOracleException prior field u a p c D R κ x) ∧
    (freshGaussianLaw (ι := ι)) (coarseOracleException prior field u a p c D R κ x) ≤
      2 * ENNReal.ofReal κ ^ (-p) ∧
    ∀ g : E × E, g ∉ coarseOracleException prior field u a p c D R κ x →
      anchorScoreError prior field u a x g.1 ≤ δ0 → estimateScoreError prior field u a x g.1 g.2 ≤ δ1 →
      ‖anchorEstimate field u a x g.1 - Channel.posteriorMean prior u x‖ ≤ R / 2 ∧
      ‖(runEstimate .coarse field u a x g.1 g.2).value - Channel.posteriorMean prior u x‖ ≤
        κ * likelihoodErrorScale prior u a p c R x + (queryScale a)⁻¹ * δ1 := by
  have hfine := fine_prescribed_estimate_accuracy prior u a p c K D R κ δ0
    ha hp hc hK1 hDlower hκ hsmall hradius hδ0 x field hexp hbound
  have hrad := radial_moment_of_matched_moment prior u c K x hc hexp hbound
  have hret := retained_randomAnchor_likelihood_tail prior u a p c K R κ ha hp hc hK1 hR
    hlikelihood hcut hκ x (anchorEstimate field u a x)
    (measurable_anchorEstimate_fixed hfield u a x) hrad.1 hrad.2
  have hmass : (stdGaussian E) (anchorGoodSet prior u R x (anchorEstimate field u a x)) ≤ 1 := by
    simpa using (measure_mono (Set.subset_univ (anchorGoodSet prior u R x (anchorEstimate field u a x))) :
      (stdGaussian E) (anchorGoodSet prior u R x (anchorEstimate field u a x)) ≤ (stdGaussian E) Set.univ)
  have hret' : (freshGaussianLaw (ι := ι)) {g | g.1 ∈ anchorGoodSet prior u R x (anchorEstimate field u a x) ∧
      κ * likelihoodErrorScale prior u a p c R x <
        ‖exactEstimateAtAnchor prior u a x (anchorEstimate field u a x g.1) g.2 - Channel.posteriorMean prior u x‖} ≤
      ENNReal.ofReal κ ^ (-p) := by
    apply hret.trans
    calc
      _ ≤ ENNReal.ofReal κ ^ (-p) * 1 := by gcongr
      _ = _ := mul_one _
  have hlift : (freshGaussianLaw (ι := ι)) (fineOracleException prior u a p D κ x ×ˢ Set.univ) ≤
      ENNReal.ofReal κ ^ (-p) := by
    simpa only [freshGaussianLaw, Measure.prod_prod, measure_univ, mul_one] using hfine.2.1
  refine ⟨measurableSet_coarseOracleException prior field hfield u a p c D R κ x, ?_, ?_⟩
  · exact (measure_union_le _ _).trans ((add_le_add hlift hret').trans_eq (by ring))
  · intro g hg he0 he1
    have hg0 : g.1 ∉ fineOracleException prior u a p D κ x := fun h => hg (Or.inl ⟨h, Set.mem_univ _⟩)
    have hanchor := (hfine.2.2 g.1 hg0 he0).2
    have hgood : g.1 ∈ anchorGoodSet prior u R x (anchorEstimate field u a x) := by
      exact hanchor.trans (by linarith)
    have hexa : ‖exactEstimateAtAnchor prior u a x (anchorEstimate field u a x g.1) g.2 -
        Channel.posteriorMean prior u x‖ ≤ κ * likelihoodErrorScale prior u a p c R x := by
      apply le_of_not_gt
      intro h
      exact hg (Or.inr ⟨hgood, h⟩)
    have herr := norm_coarseEstimate_error_le prior field u a ha x g.1 g.2
    have hraw := mul_le_mul_of_nonneg_left he1 (inv_pos.mpr (queryScale_pos ha)).le
    exact ⟨hanchor, herr.trans (add_le_add hexa hraw)⟩

end
end SqrtDiffusion.Oracle
