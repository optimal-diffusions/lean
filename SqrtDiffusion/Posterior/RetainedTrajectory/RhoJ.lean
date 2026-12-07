import SqrtDiffusion.Posterior.RetainedTrajectory.Jeffreys

/-!
# The real-time control at `ρ_J = 1 + c_ρ/J`, `J = N + 1` (Track C, part 6)

The theorems of `Moments`/`Jeffreys` are stated for a generic `1 ≤ ρ ≤ 21/20`.  This file records
the instance of the retained construction at `ρ_J` (`Predictor.rhoJ`), whose range hypotheses
`1 ≤ ρ_J ≤ 21/20` follow from `0 ≤ c_ρ ≤ J/20`, with the auxiliary points built from `ρ_J^r`.
-/

noncomputable section

open MeasureTheory Set InformationTheory
open scoped BigOperators ENNReal

namespace SqrtDiffusion.Posterior

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {N M : ℕ} {hN : 0 < N} {s h Cstar cρ : ℝ} {x : Fin (M + 1) → ℝ}
variable {L D Q δ : ℝ}

/-- **Real-time posterior control at `ρ_J`.**  For the auxiliary points built with
`ρ_J = 1 + c_ρ/(N+1)`, `0 ≤ c_ρ ≤ (N+1)/20`, and real `u ∈ I_ι`: the exponential moment bound
`eq:exp-moment` at `(u, Z^{[k+1]}_u)`, the covariance bound `|C_u(Z_u)|_F ≤ 632 L` and the
time-resolved Jeffreys bound. -/
theorem retainedTraj_rhoJ_bounds (hm : Predictor.RetainedMeshHyp s h x) (hh : 0 < h)
    (h3 : 3 * h ≤ Real.log 2) (hC : 4 ≤ Cstar) (hc0 : 0 ≤ cρ)
    (hc1 : cρ ≤ ((N + 1 : ℕ) : ℝ) / 20) {i : Fin M} {z : EuclideanSpace ℝ ι}
    {F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {k : ℕ}
    (hT : RetainedTrajectoryTested prior hN s h Cstar (Predictor.rhoJ cρ (N + 1)) x i z F k L D Q δ)
    (hc : 64 * (17 * h ^ 2) * (positiveTrajectoryBudget L D Q δ +
      Real.log (16 / ((1 / 80) * min 1 L))) ≤ 1 / 80)
    {u : ℝ} (hu : u ∈ Icc (x i.castSucc) (x i.succ)) :
    PosteriorExpMoment prior u (retainedTrajIterate prior hN s x z F k u) (1 / 1920)
        (3 * (positiveTrajectoryBudget L D Q δ + Real.log 4) + (δ / Cstar) ^ 2) ∧
      Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u
        (retainedTrajIterate prior hN s x z F k u))) ≤ 632 * L ∧
      jeffreysDiv (Channel.posterior prior s z)
          (Channel.posterior prior u (retainedTrajIterate prior hN s x z F k u)) ≤
        ENNReal.ofReal ((2 / 3) * ((u - s) / h) * Q +
          1792 * (17 * (u - s) * h * positiveTrajectoryBudget L D Q δ / (1 / 80)) ^ 2) := by
  obtain ⟨hρ, hρ'⟩ := Predictor.rhoJ_range (J := N + 1) (cρ := cρ) (Nat.succ_pos N) hc0 hc1
  have hρ1 : 1 ≤ Predictor.rhoJ cρ (N + 1) := hρ
  have hρ2 : Predictor.rhoJ cρ (N + 1) ≤ 21 / 20 := hρ'
  exact ⟨retainedTraj_exp_moment prior hm hh h3 hρ1 hρ2 hC hT hc hu,
    retainedTraj_covariance prior hm hh h3 hρ1 hρ2 hC hT hc hu,
    (retainedTraj_jeffreys_le_time prior hm hh h3 hρ1 hρ2 hC hT hc hu).2⟩

end SqrtDiffusion.Posterior
