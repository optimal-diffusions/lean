import SqrtDiffusion.Oracle.QueryLawTransfer
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Direct route, propagation: the weighted first prescribed-score failure (Markov and union over the queries)

Manuscript: proof of `prop:predictor-certificate` (ii).  The weighted probability that the first exception of a
local step is a failure of a prescribed score error bound is at most the sum, over the (`≲_log 1` many) score
evaluations `t` of the step, of the weighted Markov bound

  `E[w 1_{G_u} 1{|(m̂_u - m_u)(x^q)| > θ}] ≤ C_dom ε_sc² / θ²`,   `θ = c_cov √a_h L_h`,

where `G_u` is the event that evaluation `t` is reached, all earlier tests accepted and no earlier exception
occurred (the retained set), `w ∈ [0,1]` is carried by the finite measure `μ` of starting points, and
`C_dom` is the domination constant of the restricted query measure.

This module is the **generic assembly**: `dirProp_firstScoreFailure_le` takes the domination
`restrictedQueryLaw μ (retained t) (query t) ≤ C • ν t` of every stage as an explicit hypothesis
(`lem:propagation (d)`, `lem:fine-propagation`), together with the score error assumption
`∫ |m̂ - m|² dν ≤ budget` (`eq:score-assumption-normalized` at the dominating measure `ν t = q_{u_t}`).  The
domination, which needs the exact-score comparison of `prop:approximate-exact-counterpart` at `ρ_J` for the
nominal laws, is **not** derived here; nor is the arithmetic `C_dom ε_sc²/(c_cov² a_h L_h²) ≤ L₂^C h̄ ε_sc²/η`
(`eq:schedule`).
-/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace SqrtDiffusion.Algorithm.DirectApprox

/-- **Weighted first-failure bound, generic form.**  For every stage `t` of a finite family let `retained t`
be the retained set of histories, `query t` the (measurable) query point and `error t` the score error field.
If the restricted query law of every stage is dominated by `C ν t` and the score error has `L²(ν t)` budget
`budget`, the measure of the histories that reach some stage with a prescribed score error failure
(`‖error t (query t h)‖ > θ`) is at most `∑_t C · budget / θ²`.  No normalization of the restricted measure is
used. -/
theorem dirProp_firstScoreFailure_le {T H E' : Type*} [Fintype T] [MeasurableSpace H]
    [NormedAddCommGroup E'] [MeasurableSpace E'] [BorelSpace E'] (μ : Measure H)
    (retained : T → Set H) (query : T → H → E') (hq : ∀ t, Measurable (query t))
    (ν : T → Measure E') (C budget : ℝ≥0∞)
    (hdom : ∀ t, Oracle.restrictedQueryLaw μ (retained t) (query t) ≤ C • ν t)
    (error : T → E' → E') (he : ∀ t, Measurable (error t)) (θ : ℝ) (hθ : 0 < θ)
    (herr : ∀ t, (∫⁻ x, ENNReal.ofReal (‖error t x‖ ^ 2) ∂ν t) ≤ budget) :
    μ (⋃ t, retained t ∩ {h | θ < ‖error t (query t h)‖}) ≤
      ∑ _t : T, (C * budget) / ENNReal.ofReal (θ ^ 2) := by
  refine (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  rw [inter_comm]
  refine (Measure.le_restrict_apply _ _).trans ?_
  exact Oracle.restricted_query_error_probability μ (retained t) (query t) (hq t) (ν t) C budget (hdom t)
    (error t) (he t) θ hθ (herr t)

end SqrtDiffusion.Algorithm.DirectApprox
