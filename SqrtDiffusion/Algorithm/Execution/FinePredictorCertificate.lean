import SqrtDiffusion.Algorithm.Execution.FineDerivative
import SqrtDiffusion.Algorithm.Execution.ExactFinePredictorExecution
import SqrtDiffusion.Algorithm.Execution.ExactVarianceScore
import SqrtDiffusion.Parameters.DirectFineResidualBudget

/-! # The exact-score predictor certificate on fine intervals (T4 / F4)

Source: `prop:exact-predictor-certificate`, fine interval case, with `lem:single-panel-fine`:

* `|C_u(Z^P(u))|_F ≲ L_h` (`L_h = d₂ ≥ d₁`);
* the exponential moment bound `eq:exp-moment` at the real posteriors `ν_{u, Z^P(u)}`;
* the residual `|Ż^P(u) - m_u(Z^P(u))| ≤ ε_h` (here `≤ ε_h/4`, the margin of the coarse chain);
* the derivative bound `|Ż^P(u) - e^{u-s} m_s(z)| ≤ 𝔏₁^{C_Ω} h_f d₂^{3/2}` (here `C_Ω = 2`);
* both one-sided derivatives at the endpoints satisfy the same bounds;
* the conclusions are uniform over shortened boundary intervals `0 < h ≤ h_f`.

Hypotheses (nothing else is assumed): the starting point satisfies `eq:local-moments`
(`LocalMoments prior s z cm Cm d₁`), the prior has a finite second moment, and the constants satisfy the
constants-only calibration `DirectFineResidualCalibration` (`C_{𝔏₁}` large).

`FineCandidateCertificate` collects the conclusions for a curve `X`.  `fineCandidate_certificate_of_cube` proves them for the
canonical exact-score candidate under the cube condition `J³ h d₁ ≤ fineSmallness`;
`exactFineCandidate_certificate` specializes to the exact schedule (cube condition and margins from the calibration);
`exactFinePredictor_certificate` (namespace `SqrtDiffusion.Algorithm`) is the statement for the stored curve returned by
the actual executed program `exactFinePredictorProgram` with the exact score.
-/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory Set
open Predictor Posterior
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The conclusions of `prop:exact-predictor-certificate` for a candidate curve `X` on `[s, s+h]` started at `(s, z)`:
covariance bound `Lcov`, exponential moment bound `(θ, Dmom)`, residual bound `ε`, derivative bound `Ω`, a derivative
at every point, and both one-sided derivatives (with the same bounds) at every point, in particular at the endpoints. -/
structure FineCandidateCertificate (s h : ℝ) (z : EuclideanSpace ℝ ι) (X : ℝ → EuclideanSpace ℝ ι)
    (Lcov θ Dmom ε Ω : ℝ) : Prop where
  covariance : ∀ u ∈ Icc s (s + h),
    Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u (X u))) ≤ Lcov
  moment : ∀ u ∈ Icc s (s + h), PosteriorExpMoment prior u (X u) θ Dmom
  residual : ∀ u ∈ Icc s (s + h), ∀ d : EuclideanSpace ℝ ι, HasDerivAt X d u →
    ‖d - Channel.posteriorMean prior u (X u)‖ ≤ ε
  derivative : ∀ u ∈ Icc s (s + h), ∀ d : EuclideanSpace ℝ ι, HasDerivAt X d u →
    ‖d - Real.exp (u - s) • Channel.posteriorMean prior s z‖ ≤ Ω
  hasDeriv : ∀ u ∈ Icc s (s + h), ∃ d : EuclideanSpace ℝ ι, HasDerivAt X d u
  one_sided : ∀ u ∈ Icc s (s + h), ∃ d : EuclideanSpace ℝ ι,
    HasDerivWithinAt X d (Ici u) u ∧ HasDerivWithinAt X d (Iic u) u ∧
      ‖d - Channel.posteriorMean prior u (X u)‖ ≤ ε ∧
      ‖d - Real.exp (u - s) • Channel.posteriorMean prior s z‖ ≤ Ω

variable {prior}

/-- The certificate is monotone in its five bounds. -/
theorem FineCandidateCertificate.mono {s h : ℝ} {z : EuclideanSpace ℝ ι} {X : ℝ → EuclideanSpace ℝ ι}
    {Lcov θ Dmom ε Ω Lcov' Dmom' ε' Ω' : ℝ}
    (hX : FineCandidateCertificate prior s h z X Lcov θ Dmom ε Ω) (hL : Lcov ≤ Lcov')
    (hD : Dmom ≤ Dmom') (hε : ε ≤ ε') (hΩ : Ω ≤ Ω') :
    FineCandidateCertificate prior s h z X Lcov' θ Dmom' ε' Ω' where
  covariance u hu := (hX.covariance u hu).trans hL
  moment u hu := by
    obtain ⟨h1, h2⟩ := hX.moment u hu
    exact ⟨h1, h2.trans (Real.exp_le_exp.2 hD)⟩
  residual u hu d hd := (hX.residual u hu d hd).trans hε
  derivative u hu d hd := (hX.derivative u hu d hd).trans hΩ
  hasDeriv := hX.hasDeriv
  one_sided u hu := by
    obtain ⟨d, h1, h2, h3, h4⟩ := hX.one_sided u hu
    exact ⟨d, h1, h2, h3.trans hε, h4.trans hΩ⟩

section Generic
variable [DecidableEq ι]
variable {c C d1 h : ℝ}

/-- **The fine predictor certificate for the canonical exact-score candidate** `Z^P = Z^{[J]}` (`J = N + 1`
updates), under the cube condition (`FineDensityRegime`) and the starting-point moment bound. -/
theorem fineCandidate_certificate (hp : MemLp id 2 prior) {N : ℕ} (hJ : 2 ≤ N + 1) (hN : 0 < N)
    (s : ℝ) (z : EuclideanSpace ℝ ι) (reg : FineDensityRegime c C d1 h N)
    (hm : LocalMoments prior s z c C d1) :
    FineCandidateCertificate prior s h z (fun u => canonicalFinePicard prior hJ s h (N + 1) u z)
      (fineLocalCovConstant c C * d1) (c / 72) ((18 + c) * C * d1)
      (fineResidualBound c C d1 h N) (fineDerivativeBound c C d1 h N) := by
  have hderiv : ∀ u : ℝ, ∃ d : EuclideanSpace ℝ ι,
      HasDerivAt (fun t => canonicalFinePicard prior hJ s h (N + 1) t z) d u :=
    fun u => ⟨_, fineCandidate_hasDerivAt prior hJ s z N u⟩
  refine ⟨?_, ?_, ?_, ?_, fun u _ => hderiv u, ?_⟩
  · intro u hu
    exact (fineTrajectory_real_bounds prior hJ s z reg.toFineRegime hm (N + 1) hu).2.2.1
  · intro u hu
    exact (fineTrajectory_real_bounds prior hJ s z reg.toFineRegime hm (N + 1) hu).2.2.2
  · intro u hu d hd
    exact fineTrajectory_residual prior hJ s z hp hN reg hm u hu d hd
  · intro u hu d hd
    exact fineTrajectory_derivative_bound prior hJ s z hN reg.toFineRegime hm N u hu d hd
  · intro u hu
    obtain ⟨d, hd⟩ := hderiv u
    exact ⟨d, hd.hasDerivWithinAt, hd.hasDerivWithinAt,
      fineTrajectory_residual prior hJ s z hp hN reg hm u hu d hd,
      fineTrajectory_derivative_bound prior hJ s z hN reg.toFineRegime hm N u hu d hd⟩

/-- The same with `J` nodes and the cube condition `J³ h d₁ ≤ fineSmallness c C (J - 1)`. -/
theorem fineCandidate_certificate_of_cube (hp : MemLp id 2 prior) {J : ℕ} (hJ : 2 ≤ J)
    (s : ℝ) (z : EuclideanSpace ℝ ι) (hc : 0 < c) (hC : 1 ≤ C) (hd1 : 1 ≤ d1) (hh : 0 < h)
    (hx : (J : ℝ) ^ 3 * (h * d1) ≤ fineSmallness c C (J - 1))
    (hm : LocalMoments prior s z c C d1) :
    FineCandidateCertificate prior s h z (fun u => canonicalFinePicard prior hJ s h J u z)
      (fineLocalCovConstant c C * d1) (c / 72) ((18 + c) * C * d1)
      (fineResidualBound c C d1 h (J - 1)) (fineDerivativeBound c C d1 h (J - 1)) := by
  obtain ⟨N, rfl⟩ : ∃ N, J = N + 1 := ⟨J - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hx ⊢
  have hN : 0 < N := by omega
  exact fineCandidate_certificate hp hJ hN s z
    (fineDensityRegime_of_cube_le hc hC hd1 hh hN hx) hm

end Generic

end SqrtDiffusion.Algorithm.Execution

namespace SqrtDiffusion.Algorithm
open Execution ScoreProgram Predictor Parameters MeasureTheory Set Posterior
variable {c : Parameters.Constants} {data : Parameters.ProblemData}

/-- **Exact-score predictor certificate for the canonical fine candidate on the exact schedule.**  Hypotheses: the
calibration `DirectFineResidualCalibration` of the constants, the shortened step `0 < h ≤ h_f`, the moment bound
`eq:local-moments` at the starting point `(s, z)`.  Conclusions: covariance `≤ D L_h` (`L_h = p.tolerance h = d₂`), the
exponential moment bound with exponent `cm/72` and budget `(18+cm) Cm d₁`, residual `≤ ε_h/4`, derivative
`≤ 𝔏₁² h_f d₂^{3/2}`, and both one-sided derivatives. -/
theorem exactFineCandidate_certificate (p : Parameters.ExactSchedule c data) {cm Cm : ℝ}
    (hcal : DirectFineResidualCalibration p.common.constants cm Cm) (hcm : 0 < cm) (hCm : 1 ≤ Cm)
    (prior : Measure (EuclideanSpace ℝ (Fin data.d))) [IsProbabilityMeasure prior] (hp : MemLp id 2 prior)
    (s h : ℝ) (z : EuclideanSpace ℝ (Fin data.d)) (hh0 : 0 < h) (hh : h ≤ p.hF)
    (hm : LocalMoments prior s z cm Cm p.common.d1) :
    FineCandidateCertificate prior s h z
      (fun u => canonicalFinePicard prior p.common.two_le_J s h p.common.J u z)
      (fineLocalCovConstant cm Cm * p.tolerance h) (cm / 72) ((18 + cm) * Cm * p.common.d1)
      (p.epsilon h / 4) (p.common.L1 ^ 2 * p.hF * (p.common.d2 * Real.sqrt p.common.d2)) := by
  have hcert := fineCandidate_certificate_of_cube hp p.common.two_le_J s z hcm hCm
    p.common.one_lt_d1.le hh0 (p.directFine_cube_condition hcal hcm hCm hh) hm
  exact hcert.mono (p.directFine_covariance_budget hcm hCm hh) le_rfl
    (p.directFine_residual_budget hcal hcm hCm hh) (p.directFine_derivative_budget hcal hcm hCm hh)

section Executed
variable (schedule : Parameters.ExactSchedule c data) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ schedule.hC)
variable (v : ExactFinePredictorAddress schedule x hx0 hx1) (z : ExactControllerValue data)
variable (prior : Measure (ExactControllerValue data)) [IsProbabilityMeasure prior]

/-- The literal curve stored by the executed fine predictor program `exactFinePredictorProgram` when the score
evaluations are answered by the exact score: the Euler curve of the stored cache plus the stored correction
(`fineStoredEval` of the actually returned record). -/
def exactFineReturnedCurve (u : ℝ) : ExactControllerValue data :=
  fineStoredEval schedule.common.two_le_J ((exactGrid schedule x hx0 hx1).intervalView v.val).left
    ((exactGrid schedule x hx0 hx1).intervalView v.val).length z
    (run (exactVarianceScore prior) (exactFinePredictorProgram schedule x hx0 hx1 v z)).1.1
    (run (exactVarianceScore prior) (exactFinePredictorProgram schedule x hx0 hx1 v z)).1.2 u

/-- The returned curve is the canonical exact-score candidate `Z^{[J]}` of the fine step started at
`(s, z) = (interval.left, z)` with `h = interval.length`. -/
theorem exactFineReturnedCurve_eq :
    exactFineReturnedCurve schedule x hx0 hx1 v z prior =
      fun u => canonicalFinePicard prior schedule.common.two_le_J
        ((exactGrid schedule x hx0 hx1).intervalView v.val).left
        ((exactGrid schedule x hx0 hx1).intervalView v.val).length schedule.common.J u z := by
  funext u
  have h := (exactFinePredictor_result schedule x hx0 hx1 v z (exactVarianceScore prior)).2 u
  simp only [normalizedField_exactVarianceScore] at h
  exact h

/-- **Exact-score predictor certificate for the actually executed fine predictor** (`prop:exact-predictor-certificate`,
fine intervals).  For every fine address `v` (interval length `h ≤ h_f`, including shortened boundary intervals), every
starting value `z` satisfying `eq:local-moments` at `(interval.left, z)`, the curve returned by the executed program
satisfies the covariance bound `≤ D · L_h`, the exponential moment bound, the residual bound `ε_h/4`, the derivative bound
`𝔏₁² h_f d₂^{3/2}`, and both one-sided derivatives at every point of the interval, in particular at both endpoints. -/
theorem exactFinePredictor_certificate {cm Cm : ℝ}
    (hcal : DirectFineResidualCalibration schedule.common.constants cm Cm) (hcm : 0 < cm) (hCm : 1 ≤ Cm)
    (hp : MemLp id 2 prior)
    (hm : LocalMoments prior ((exactGrid schedule x hx0 hx1).intervalView v.val).left z cm Cm
      schedule.common.d1) :
    FineCandidateCertificate prior ((exactGrid schedule x hx0 hx1).intervalView v.val).left
      ((exactGrid schedule x hx0 hx1).intervalView v.val).length z
      (exactFineReturnedCurve schedule x hx0 hx1 v z prior)
      (fineLocalCovConstant cm Cm *
        schedule.tolerance ((exactGrid schedule x hx0 hx1).intervalView v.val).length)
      (cm / 72) ((18 + cm) * Cm * schedule.common.d1)
      (schedule.epsilon ((exactGrid schedule x hx0 hx1).intervalView v.val).length / 4)
      (schedule.common.L1 ^ 2 * schedule.hF *
        (schedule.common.d2 * Real.sqrt schedule.common.d2)) := by
  have hb := (exactGrid schedule x hx0 hx1).intervalView_bounds schedule.hF_pos (by decide : 1 ≤ 3) v.val
  have hh0 : 0 < ((exactGrid schedule x hx0 hx1).intervalView v.val).length := by
    dsimp [InitialCell.length]
    linarith [hb.2.1]
  rw [exactFineReturnedCurve_eq]
  exact exactFineCandidate_certificate schedule hcal hcm hCm prior hp _ _ z hh0 v.property hm

end Executed

end SqrtDiffusion.Algorithm
