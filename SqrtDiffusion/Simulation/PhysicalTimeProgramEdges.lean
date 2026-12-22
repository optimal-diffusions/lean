import SqrtDiffusion.Simulation.PhysicalTimeSubdivisionProgram

/-! Fan's original delivery contained uncompiled regression statements.
This integration candidate has been strictly compiled against the pinned closure;
see its verification record. These regressions concern the additive physical program.
No stochastic interpretation, active-kernel switch or accuracy claim. -/

noncomputable section
open Set
namespace SqrtDiffusion.Simulation.PhysicalTime
open OneCoin (E Site StepSeed Record Seed valid acceptance)
open SqrtDiffusion.Algorithm.Execution ScoreProgram
attribute [local instance] Classical.propDecidable

/-- Invalid prechecks preserve the complete fresh-reference fallback and empty raw trace. -/
theorem run_invalid_full (d M : ℕ)
    (drift : ℝ → E d → ScoreProgram (Fin d) (E d))
    (score : ℝ → E d → E d) (eta alpha h : ℝ)
    (gamma : ℝ → E d) (q : Seed d M)
    (hv : ¬(valid d h (List.ofFn q.1) ∧ gaussianCoinValid q.2.2.1)) :
    run score (executeOracle d M drift eta alpha h gamma q) =
      ((false, gamma h + Real.sqrt (variance eta alpha h) • q.2.2.2,
        1, [], 0, []), []) := by
  rw [executeOracle_invalid d M drift eta alpha h gamma q hv]
  rfl

/-- No bad acceptance coin can trigger a drift call. -/
theorem bad_coin_exactCalls (d M : ℕ)
    (drift : ℝ → E d → ScoreProgram (Fin d) (E d))
    (eta alpha h : ℝ) (gamma : ℝ → E d) (q : Seed d M)
    (hc : ¬gaussianCoinValid q.2.2.1) :
    ExactCalls 0 (executeOracle d M drift eta alpha h gamma q) := by
  rw [executeOracle_invalid d M drift eta alpha h gamma q (fun hv => hc hv.2)]
  exact ExactCalls.done _

/-- Rejection changes only the endpoint: the computed weights, statistic and sites survive. -/
theorem run_rejection_full (d M : ℕ)
    (drift : ℝ → E d → ScoreProgram (Fin d) (E d))
    (score : ℝ → E d → E d) (eta alpha h : ℝ)
    (gamma : ℝ → E d) (q : Seed d M)
    (hv : valid d h (List.ofFn q.1) ∧ gaussianCoinValid q.2.2.1)
    (hr : ¬gaussianCoin q.2.2.1 ≤ acceptance
      (run score (skeletonOracle d drift eta alpha gamma q.2.1 h (List.ofFn q.1))).1.2.1) :
    run score (executeOracle d M drift eta alpha h gamma q) =
      ((false, gamma h + Real.sqrt (variance eta alpha h) • q.2.2.2,
        (run score (skeletonOracle d drift eta alpha gamma q.2.1 h (List.ofFn q.1))).1.2),
       (run score (skeletonOracle d drift eta alpha gamma q.2.1 h (List.ofFn q.1))).2) := by
  simp only [executeOracle, ite_eq_left hv, run_map]
  simp [hr]

/-- Two physical blocks use distinct chronological starts and the returned first endpoint.
The raw trace is first-block then second-block, including rejected skeleton calls. -/
theorem run_two_blocks (d M : ℕ)
    (drift : ℝ → E d → ScoreProgram (Fin d) (E d))
    (score : ℝ → E d → E d) (eta alpha δ a : ℝ)
    (gamma : ℝ → E d) (x : E d) (q0 q1 : Seed d M) :
    run score (executeSubdivisionListOracle d M drift eta alpha δ gamma a x [q0,q1]) =
      let head := run score
        (executeOracle d M (fun u y => drift (a + u) y) eta alpha δ
          (blockGuide d alpha gamma a x) q0)
      let second := run score
        (executeOracle d M (fun u y => drift ((a + δ) + u) y) eta alpha δ
          (blockGuide d alpha gamma (a + δ) head.1.2.1) q1)
      ((second.1.2.1, [head.1, second.1]), head.2 ++ second.2) := by
  simp only [executeSubdivisionListOracle, run_bind, run_map, run, List.append_nil]

/-- The reference endpoint at a zero horizon is the given local guide start. -/
theorem run_zero_depth_zero_time_endpoint (d : ℕ)
    (drift : ℝ → E d → ScoreProgram (Fin d) (E d))
    (score : ℝ → E d → E d) (eta alpha : ℝ)
    (gamma : ℝ → E d) (q : Seed d 0) :
    (run score (executeOracle d 0 drift eta alpha 0 gamma q)).1.2.1 = gamma 0 := by
  have hz : variance eta alpha 0 = 0 := by simp [variance]
  unfold executeOracle
  split_ifs <;>
    simp [List.ofFn_zero, skeletonOracle, run_map, run, hz]
  exact @ite_self _ _ _ _


/-- Every raw local seed has the same zero-time endpoint, including empty depth. -/
theorem run_zero_time_endpoint (d M : ℕ)
    (drift : ℝ → E d → ScoreProgram (Fin d) (E d))
    (score : ℝ → E d → E d) (eta alpha : ℝ)
    (gamma : ℝ → E d) (q : Seed d M) :
    (run score (executeOracle d M drift eta alpha 0 gamma q)).1.2.1 = gamma 0 := by
  cases M with
  | zero => exact run_zero_depth_zero_time_endpoint d drift score eta alpha gamma q
  | succ M =>
      rw [executeOracle_zero_horizon]
      have hz : variance eta alpha 0 = 0 := by simp [variance]
      simp only [run, hz, Real.sqrt_zero, zero_smul, add_zero]

/-- Zero-width blocks keep the supplied state and still retain their records. -/
theorem run_zero_width_subdivision_endpoint (d M : ℕ)
    (drift : ℝ → E d → ScoreProgram (Fin d) (E d))
    (score : ℝ → E d → E d) (eta alpha : ℝ)
    (gamma : ℝ → E d) (a : ℝ) (x : E d) (qs : List (Seed d M)) :
    (run score (executeSubdivisionListOracle d M drift eta alpha 0 gamma a x qs)).1.1 = x := by
  induction qs generalizing a x with
  | nil => rfl
  | cons q qs ih =>
      simp only [executeSubdivisionListOracle, run_bind, run_map]
      rw [ih]
      simpa only [blockGuide_zero] using
        run_zero_time_endpoint d M (fun u y => drift (a + u) y) score eta alpha
          (blockGuide d alpha gamma a x) q

/-- Total global zero-horizon regression: every raw seed leaves endpoint x. -/
theorem run_equalBlocks_zero_horizon_endpoint (d M k : ℕ)
    (drift : ℝ → E d → ScoreProgram (Fin d) (E d))
    (score : ℝ → E d → E d) (eta alpha : ℝ)
    (gamma : ℝ → E d) (x : E d) (q : Fin k → Seed d M) :
    (run score (equalBlocksProgram d M k drift eta alpha 0 gamma x q)).1.1 = x := by
  simpa only [equalBlocksProgram, executeSubdivisionOracle, zero_div] using
    run_zero_width_subdivision_endpoint d M drift score eta alpha gamma 0 x (List.ofFn q)


end SqrtDiffusion.Simulation.PhysicalTime

