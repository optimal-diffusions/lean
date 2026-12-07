import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLBoundaryStart
import SqrtDiffusion.Parameters.DirApproxV3BndGuide

/-! # `lem:boundary-step` for approximate scores: certificate, guiding premises, score error contribution

Manuscript: `main_upper_v3_sections/predictor_approximate_scores.tex`, `lem:boundary-step` (l. 577-), with
`eq:boundary-tolerances` `η_b = 1/2`, `R_b = C_clip √(𝔡₂/2)`, `E_b = √(𝔡₂/2)/𝔏₂`; used in `global_accuracy.tex`
l. 112-132.  The ingredients are the committed modules `DirApproxV3Bnd{Scales,Cert,Guide,Work,Execution,Consumer}`
(the boundary Euler step is the literal zero-round execution `finePredictorProgram … 0`: one physical score evaluation at
the starting point, whose normalized cache is `m̂_s^cache`).

This file adds the statement of the lemma as one theorem for `S : DirApproxSchedData`.  Let `0 < h ≤ h_f`, let `μ ≤ q_s` be
a restricted measure of starting points (`s ≤ u_max = -½ log δ`), let the score error assumption
`eq:score-assumption-normalized` hold, and let the boundary first exception at `(s,h)` be

  `cacheFailureSet ∪ startBad`  (`|m̂_s^cache - m_s(z)| > E_b`, or failure of the starting moment event `eq:local-moments`).

* **(certificate)** For every `z` outside it, at every `u ∈ [s,s+h]` the Euler predictor `Z^E(u) = z + (e^{u-s} - 1) m̂_s^cache`
  of the returned run is differentiable with derivative `e^{u-s} m̂_s^cache`, has covariance at most `D 𝔡₁`, the own-centered
  exponential moment bound at `(c_m/72, (18+c_m) C_m 𝔡₁)`, and residual at most `3E_b + A h 𝔡₁^{3/2} ≤ 4E_b`
  (`≤ 4 √𝔡₂/𝔏₂ ≪ √𝔡₂`), `A = fineLocalMeanTimeConstant ≤ 𝔏₁`.
* **(guiding premises)** the predictor-side premises of `prop:guiding-trajectory` with strength `η_b = 1/2`, `R² = 𝔡₂`,
  clipping radius `R_b` (`BndGuidingFacts`) for every residual bound `0 ≤ ε_res ≤ 4E_b`; and `η ≤ 1/2 = η_b`, so
  `1/η_b ≤ 1/η`.
* **(score error contribution)** `μ{|m̂_s^cache - m_s(z)| > E_b} ≤ 2𝔏₂² ε_sc²/𝔡₂` (the manuscript's "`2𝔏₂²esc²/d₂` per
  interval", by domination of the single evaluation by `q_s` and Markov), and `μ(startBad) ≤ e^{-𝔏₁}`.

Not in this file: `prop:guiding-trajectory` itself (corrector), the per-invocation allowance `poly(𝔏₁)` of the bounded-drift
sampler, the grid, and the identification of the marginals `q_u` under the strength switch (T2/T6).
-/
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLBoundary
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Predictor
  SqrtDiffusion.Algorithm.Execution
open SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3BndConsumer
open SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3BndExecution

variable (S : DirApproxSchedData)
local notation "E" => EuclideanSpace ℝ (Fin S.data.d)
variable (prior : Measure (EuclideanSpace ℝ (Fin S.data.d))) [IsProbabilityMeasure prior]

/-- The boundary first exception at `(s, h)`: a cache error above `E_b` or the failure of the starting moment event. -/
def boundaryException (score : ℝ → E → E) (s h : ℝ) : Set E :=
  cacheFailureSet S prior score s h ∪ startBad S prior s

theorem boundaryException_eq (score : ℝ → E → E) (s h : ℝ) :
    boundaryException S prior score s h =
      {z | S.bndE < ‖returnedCache S.sched.common.two_le_J score s h z -
        Channel.posteriorMean prior s z‖} ∪ startBad S prior s := rfl

/-- The boundary certificate with the refined residual `3E_b + 𝔏₁ h 𝔡₁^{3/2}` (the manuscript's `C(h 𝔡₁^{3/2} + E_b)`). -/
theorem certificate_refined (score : ℝ → E → E) (s h : ℝ) (hh : 0 < h) (hf : h ≤ S.hF) (z : E)
    (hm : LocalMoments prior s z S.X.cm S.X.Cm S.d1)
    (hgood : z ∉ cacheFailureSet S prior score s h) :
    ∀ u ∈ Icc s (s + h),
      ‖returnedVelocity S.sched.common.two_le_J score s h z u -
        Channel.posteriorMean prior u (returnedCurve S.sched.common.two_le_J score s h z u)‖ ≤
        3 * S.bndE + S.L1 * h * (S.d1 * Real.sqrt S.d1) := by
  have hcache : ‖Oracle.normalizedField score s z - Channel.posteriorMean prior s z‖ ≤ S.bndE := by
    have hn : ¬ S.bndE < ‖returnedCache S.sched.common.two_le_J score s h z -
        Channel.posteriorMean prior s z‖ := hgood
    simpa only [returnedCache_eq] using le_of_not_gt hn
  intro u hu
  obtain ⟨-, -, hres⟩ := DirApproxV3Bnd.bnd_certificate S prior s h z
    (Oracle.normalizedField score s z) hh hf hm hcache hu
  have hA := S.locA_le
  have hd : 0 ≤ h * (S.d1 * Real.sqrt S.d1) := by
    have := S.d1_pos
    positivity
  have h2 : fineLocalMeanTimeConstant S.X.cm S.X.Cm * h * (S.d1 * Real.sqrt S.d1) ≤
      S.L1 * h * (S.d1 * Real.sqrt S.d1) := by
    have := mul_le_mul_of_nonneg_right hA hd
    nlinarith
  simpa only [returnedCurve_eq, directEulerCurve, returnedVelocity_eq] using hres.trans (by linarith)

/-- `4 E_b ≤ 4 √𝔡₂/𝔏₂` (`≪ √𝔡₂`): the residual bound of the boundary predictor is small against the anchor radius. -/
theorem four_bndE_le : 4 * S.bndE ≤ 4 * Real.sqrt S.d2 / S.L2 := by
  have hL := S.L2_pos
  have hd := S.d2_pos
  have h1 : S.bndEps ≤ Real.sqrt S.d2 := Real.sqrt_le_sqrt (by linarith)
  unfold DirApproxSchedData.bndE
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) hL.le

/-- The strength of the schedule is at most `η_b = 1/2`, so `1/η_b ≤ 1/η`. -/
theorem eta_le_half : S.eta ≤ 1 / 2 := by
  have h1 := S.sched.retainedCal_n0_add_L1_le_d1
  have hL2 : (2 : ℝ) ≤ S.L2 := by
    have := S.L2_ge_big
    linarith
  have hd := S.d2_pos
  have hd1 := S.d1_pos
  show S.sched.eta ≤ 1 / 2
  unfold ReferenceSchedule.eta
  rw [div_le_iff₀ hd]
  have : S.d2 = S.L2 * S.d1 := rfl
  nlinarith

theorem inv_eta_b_le_inv_eta : (1 : ℝ) / (1 / 2) ≤ 1 / S.eta := by
  have := eta_le_half S
  have hη := S.sched.eta_pos
  rw [div_le_div_iff₀ (by norm_num) hη]
  linarith

/-- **`lem:boundary-step` (approximate scores).**  See the module docstring.  The guiding premises hold for every
residual bound `ε_res ∈ [0, 4E_b]`. -/
theorem boundary_step_approx (score : ℝ → E → E) (hscore : Measurable (Function.uncurry score))
    {umax εsc s h : ℝ} (hh : 0 < h) (hf : h ≤ S.hF)
    (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) umax εsc) (hs : s ≤ umax)
    (hcm : S.X.cm ≤ 1 / 32) (hCm : 512 * S.X.cm ≤ S.X.Cm) (hsδ : s ≤ -Real.log S.data.delta / 2)
    (hdim : Channel.intrinsicDimension (Fintype.card (Fin S.data.d)) S.data.delta prior.support ≤
      S.data.dstar)
    (μ : Measure E) (hμ : μ ≤ Channel.outputLaw prior s) :
    -- certificate outside the first exception
    (∀ z, z ∉ boundaryException S prior score s h →
      BoundaryCertificateAt S prior score s h z ∧
      ∀ u ∈ Icc s (s + h),
        ‖returnedVelocity S.sched.common.two_le_J score s h z u -
          Channel.posteriorMean prior u (returnedCurve S.sched.common.two_le_J score s h z u)‖ ≤
          3 * S.bndE + S.L1 * h * (S.d1 * Real.sqrt S.d1)) ∧
    -- the residual margin
    (4 * S.bndE ≤ 4 * Real.sqrt S.d2 / S.L2) ∧
    -- predictor-side premises of `prop:guiding-trajectory` with strength `η_b = 1/2`, radius `R_b`
    (∀ εres : ℝ, 0 ≤ εres → εres ≤ 4 * S.bndE → S.BndGuidingFacts h εres) ∧
    (S.eta ≤ 1 / 2) ∧
    -- score error contribution and starting moment failure
    MeasurableSet (cacheFailureSet S prior score s h) ∧
    μ (cacheFailureSet S prior score s h) ≤ ENNReal.ofReal (2 * S.L2 ^ 2 * εsc ^ 2 / S.d2) ∧
    μ (startBad S prior s) ≤ ENNReal.ofReal (Real.exp (-S.L1)) ∧
    μ (boundaryException S prior score s h) ≤
      ENNReal.ofReal (2 * S.L2 ^ 2 * εsc ^ 2 / S.d2) + ENNReal.ofReal (Real.exp (-S.L1)) := by
  have hc := cacheFailure_le S prior score hscore h hass hs μ hμ
  have hb := startBad_measure_le S prior hcm hCm hsδ hdim μ hμ
  refine ⟨?_, four_bndE_le S, fun εres h0 hε => S.bnd_guiding_facts hh hf h0 hε, eta_le_half S,
    measurableSet_cacheFailureSet S prior score hscore s h, hc, hb, ?_⟩
  · intro z hz
    have hz1 : z ∉ cacheFailureSet S prior score s h := fun h1 => hz (Or.inl h1)
    have hz2 : z ∉ startBad S prior s := fun h2 => hz (Or.inr h2)
    have hm : LocalMoments prior s z S.X.cm S.X.Cm S.d1 := by
      by_contra hn
      exact hz2 hn
    exact ⟨certificate S prior score s h hh hf z hm hz1,
      certificate_refined S prior score s h hh hf z hm hz1⟩
  · exact (measure_union_le _ _).trans (add_le_add hc hb)

/-- With the exact physical score the first exception is the failure of the starting moment event alone. -/
theorem boundaryException_exact (s h : ℝ) :
    boundaryException S prior (exactVarianceScore prior) s h = startBad S prior s := by
  simp [boundaryException, cacheFailureSet_exact]

end SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLBoundary
