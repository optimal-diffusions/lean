import SqrtDiffusion.Predictor.DirectResidual.DirResProgram
import SqrtDiffusion.Predictor.DirectResidual.DirResNodal
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxProgVirtual

/-! # Completeness (iii): the residual test of the executed program accepts

Deterministic part, residual validation.  `dirRes_coarse_accepts_of_exact` (`DirResNodal`) proves acceptance
of `ResidualTestAccepts` for the computed candidate `dirApproxCoarsePicard … (K+1)` from the exact-score nodal
residual `r`, the estimate errors and `hsum`.  Here it is read for the *executed* program:

* the candidate is the stored curve `coarseStoredEval … (dirApproxCoarseStoredRecurrence … (K+1))`, which is the
  per-round recurrence `dirApproxRowsCurve` with the realized round fields `dirApproxRowField`
  (`dirApproxCoarseCurve_eq_rows`) and hence `dirApproxCoarsePicard … (dirApproxRowField …) (K+1)`;
* the derivatives are the stored one-sided derivatives `dirApproxValDerivative`
  (`hasDerivWithinAt_dirApproxStored`), the estimates are `dirApproxGridValues` of the residual draws;
* acceptance is `approxAccepts … (approxResidualKappa C_L N_val) ε` (`dirApproxResidualAccepts_iff`).

Hypotheses (not proved here): the per-round nodal estimate errors `ε_e` (`hestn`), the Lipschitz bound `hLip`
between the exact-score and computed iterates, the exact-score residual `r` (`hexact`; exported without
weakening by `exactCoarseTrajectory_hexact`), the validation estimate errors (`hmval`), `hsum`.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory Set ScoreProgram Predictor Posterior
open SqrtDiffusion.DirRes

universe u

theorem dirApproxCoarsePicard_eq_rowsCurve {ι : Type u} [Fintype ι] {J : ℕ} (hJ : 2 ≤ J) (s h : ℝ)
    (z m : EuclideanSpace ℝ ι) (F : ℕ → ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (k : ℕ) :
    DirectApprox.dirApproxCoarsePicard hJ s h z m F k = dirApproxRowsCurve hJ s h z m F k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [DirectApprox.dirApproxCoarsePicard, dirApproxRowsCurve_succ, ih]


section Core
variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- **Residual validation of the executed program accepts** (completeness, `lem:residual-validation` /
`prop:predictor-certificate`(iii), residual stage).  `stored` is the curve after `K + 1` rounds of the actual
recurrence with cache `m'`; `F'` are the realized round fields.  The hypotheses are those of
`dirRes_coarse_accepts_of_exact`, read for the executed program. -/
theorem dirApproxResidual_accepts_of_exact {J Nv : ℕ} (hJ : 2 ≤ J) (hNv : 0 < Nv) (s h : ℝ)
    (hh : 0 < h) (z m' : EuclideanSpace ℝ ι) (a : ℝ)
    (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (rounds : ℕ → Fin J → Fin J → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
    (gres : Fin J → Fin (Nv + 1) → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (K : ℕ)
    {L εe r CL Cest ε εest : ℝ} (hL : 0 ≤ L) (hεe : 0 ≤ εe)
    (hm : ‖m' - Channel.posteriorMean prior s z‖ ≤ εe)
    (hestn : ∀ k ≤ K, ∀ i j : Fin J,
      ‖dirApproxRowField hJ s h a score rounds k (directCoarseNode hJ s h (i, j))
          (DirectApprox.dirApproxCoarsePicard hJ s h z m' (dirApproxRowField hJ s h a score rounds) k
            (directCoarseNode hJ s h (i, j))) -
        Channel.posteriorMean prior (directCoarseNode hJ s h (i, j))
          (DirectApprox.dirApproxCoarsePicard hJ s h z m' (dirApproxRowField hJ s h a score rounds) k
            (directCoarseNode hJ s h (i, j)))‖ ≤ εe)
    (hLip : ∀ k ≤ K + 1, ∀ u ∈ Icc s (s + h),
      ‖Channel.posteriorMean prior u (DirectApprox.dirApproxCoarsePicard hJ s h z m'
            (dirApproxRowField hJ s h a score rounds) k u) -
          Channel.posteriorMean prior u
            (directCoarsePicard hJ s h z (Channel.posteriorMean prior s z)
              (Channel.posteriorMean prior) k u)‖ ≤
        L * ‖DirectApprox.dirApproxCoarsePicard hJ s h z m' (dirApproxRowField hJ s h a score rounds) k u -
          directCoarsePicard hJ s h z (Channel.posteriorMean prior s z)
            (Channel.posteriorMean prior) k u‖)
    (hκ : 4 * h * L < 1)
    (hexact : ∀ q : Fin J, ∀ t ∈ directCoarsePanel J s h q, ∀ d : EuclideanSpace ℝ ι,
      HasDerivWithinAt (directCoarsePicard hJ s h z (Channel.posteriorMean prior s z)
        (Channel.posteriorMean prior) (K + 1)) d (directCoarsePanel J s h q) t →
      ‖d - Channel.posteriorMean prior t (directCoarsePicard hJ s h z (Channel.posteriorMean prior s z)
        (Channel.posteriorMean prior) (K + 1) t)‖ ≤ r)
    (hε : 0 < ε) (hCL : 1 ≤ CL * Real.log ((Nv : ℝ) + 1)) (hCest : 16 * CL ≤ Cest)
    (hest : εest ≤ ε / (Cest * Real.log ((Nv : ℝ) + 1)))
    (hsum : r + (Real.exp h * εe + lebesgueLog (J - 1) * ((1 + Real.exp h) * εe + L *
          (((Real.exp h - 1) * εe + 4 * h * (1 + Real.exp h) * εe) / (1 - 4 * h * L)))) +
        L * (((Real.exp h - 1) * εe + 4 * h * (1 + Real.exp h) * εe) / (1 - 4 * h * L)) ≤
      ε / (Cest * Real.log ((Nv : ℝ) + 1)))
    (hmval : ∀ i j,
      ‖dirApproxGridValues .coarse a (dirApproxValNode hNv s h)
          (dirApproxValPoint hJ hNv s h z m'
            (dirApproxCoarseStoredRecurrence hJ s h z m' a score rounds (K + 1))) score gres i j -
        Channel.posteriorMean prior (dirApproxValNode hNv s h i j)
          (dirApproxValPoint hJ hNv s h z m'
            (dirApproxCoarseStoredRecurrence hJ s h z m' a score rounds (K + 1)) i j)‖ ≤ εest) :
    approxAccepts (dirApproxResidualPotentialRecord hJ hNv s h z m'
      (dirApproxCoarseStoredRecurrence hJ s h z m' a score rounds (K + 1)) a score gres).statistic
      (approxResidualKappa CL Nv) ε = true := by
  obtain ⟨N, rfl⟩ : ∃ N, J = N + 1 := ⟨J - 1, by omega⟩
  have hN : 0 < N := by omega
  have hCL0 : 0 < CL := by
    have h1 : 0 < CL * Real.log ((Nv : ℝ) + 1) := by linarith
    have h2 : 0 < Real.log ((Nv : ℝ) + 1) := Real.log_pos (by
      have : (0 : ℝ) < Nv := by exact_mod_cast hNv
      linarith)
    exact (pos_iff_pos_of_mul_pos h1).2 h2
  set stored := dirApproxCoarseStoredRecurrence hJ s h z m' a score rounds (K + 1) with hstored
  set F' := dirApproxRowField hJ s h a score rounds with hF'
  have hcurve : coarseStoredEval hJ s h z m' stored =
      DirectApprox.dirApproxCoarsePicard hJ s h z m' F' (K + 1) := by
    rw [dirApproxCoarsePicard_eq_rowsCurve, ← dirApproxCoarseCurve_eq_rows hJ s h z m' a score hh]
    rfl
  have hacc := dirRes_coarse_accepts_of_exact prior hN hNv hJ hh m' F' hL hεe hm K hestn hLip hκ hexact
    hε hCL hCest hest hsum
    (dirApproxValDerivative hJ hNv s h m' stored)
    (dirApproxGridValues .coarse a (dirApproxValNode hNv s h) (dirApproxValPoint hJ hNv s h z m' stored)
      score gres)
    (fun q j => by
      have := hasDerivWithinAt_dirApproxStored hJ s h z m' stored hh q
        (u := dirApproxValNode hNv s h q j)
        (lobattoNode_mem (by omega : 2 ≤ Nv + 1) _ _
          (sub_pos.mp (directCoarsePanel_width_pos (N + 1) s hh q)).le j)
      rw [hcurve] at this
      exact this)
    (fun q j => by
      have := hmval q j
      simp only [dirApproxValPoint, hcurve] at this ⊢
      exact this)
  exact (dirApproxResidualAccepts_iff hNv CL ε hCL0 hε.le _ _).2 hacc


/-- **The residual decision of the virtual chain** (`dirApproxResidualDecision`, the residual stage of
`dirApprox_accepted_iff`) is `true`, from the hypotheses of `dirApproxResidual_accepts_of_exact` read at the
virtual cache `m̂_s^cache`, the realized rounds `sd.rounds` and the residual draws `sd.residual`.
`hκres` identifies the program's threshold with `approxResidualKappa C_L N_val`. -/
theorem dirApproxResidualDecision_of_exact (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval)
    (s h : ℝ) (hh : 0 < h) (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (z : EuclideanSpace ℝ ι) (sd : DirApproxCoarseSeeds P ι) (K : ℕ) (hK : P.K = K + 1)
    {L εe r CL Cest εest : ℝ} (hκres : P.κres = approxResidualKappa CL P.Nval)
    (hL : 0 ≤ L) (hεe : 0 ≤ εe)
    (hm : ‖dirApproxVCache P s score z sd - Channel.posteriorMean prior s z‖ ≤ εe)
    (hestn : ∀ k ≤ K, ∀ i j : Fin P.J,
      ‖dirApproxRowField hJ s h P.a score sd.rounds k (directCoarseNode hJ s h (i, j))
          (DirectApprox.dirApproxCoarsePicard hJ s h z (dirApproxVCache P s score z sd)
            (dirApproxRowField hJ s h P.a score sd.rounds) k (directCoarseNode hJ s h (i, j))) -
        Channel.posteriorMean prior (directCoarseNode hJ s h (i, j))
          (DirectApprox.dirApproxCoarsePicard hJ s h z (dirApproxVCache P s score z sd)
            (dirApproxRowField hJ s h P.a score sd.rounds) k (directCoarseNode hJ s h (i, j)))‖ ≤ εe)
    (hLip : ∀ k ≤ K + 1, ∀ u ∈ Icc s (s + h),
      ‖Channel.posteriorMean prior u (DirectApprox.dirApproxCoarsePicard hJ s h z
            (dirApproxVCache P s score z sd) (dirApproxRowField hJ s h P.a score sd.rounds) k u) -
          Channel.posteriorMean prior u
            (directCoarsePicard hJ s h z (Channel.posteriorMean prior s z)
              (Channel.posteriorMean prior) k u)‖ ≤
        L * ‖DirectApprox.dirApproxCoarsePicard hJ s h z (dirApproxVCache P s score z sd)
            (dirApproxRowField hJ s h P.a score sd.rounds) k u -
          directCoarsePicard hJ s h z (Channel.posteriorMean prior s z)
            (Channel.posteriorMean prior) k u‖)
    (hκ : 4 * h * L < 1)
    (hexact : ∀ q : Fin P.J, ∀ t ∈ directCoarsePanel P.J s h q, ∀ d : EuclideanSpace ℝ ι,
      HasDerivWithinAt (directCoarsePicard hJ s h z (Channel.posteriorMean prior s z)
        (Channel.posteriorMean prior) (K + 1)) d (directCoarsePanel P.J s h q) t →
      ‖d - Channel.posteriorMean prior t (directCoarsePicard hJ s h z (Channel.posteriorMean prior s z)
        (Channel.posteriorMean prior) (K + 1) t)‖ ≤ r)
    (hε : 0 < P.ε) (hCL : 1 ≤ CL * Real.log ((P.Nval : ℝ) + 1)) (hCest : 16 * CL ≤ Cest)
    (hest : εest ≤ P.ε / (Cest * Real.log ((P.Nval : ℝ) + 1)))
    (hsum : r + (Real.exp h * εe + lebesgueLog (P.J - 1) * ((1 + Real.exp h) * εe + L *
          (((Real.exp h - 1) * εe + 4 * h * (1 + Real.exp h) * εe) / (1 - 4 * h * L)))) +
        L * (((Real.exp h - 1) * εe + 4 * h * (1 + Real.exp h) * εe) / (1 - 4 * h * L)) ≤
      P.ε / (Cest * Real.log ((P.Nval : ℝ) + 1)))
    (hmval : ∀ i j,
      ‖dirApproxGridValues .coarse P.a (dirApproxValNode hNv s h)
          (dirApproxValPoint hJ hNv s h z (dirApproxVCache P s score z sd)
            (dirApproxCoarseStoredRecurrence hJ s h z (dirApproxVCache P s score z sd) P.a score
              sd.rounds (K + 1))) score sd.residual i j -
        Channel.posteriorMean prior (dirApproxValNode hNv s h i j)
          (dirApproxValPoint hJ hNv s h z (dirApproxVCache P s score z sd)
            (dirApproxCoarseStoredRecurrence hJ s h z (dirApproxVCache P s score z sd) P.a score
              sd.rounds (K + 1)) i j)‖ ≤ εest) :
    dirApproxResidualDecision P hJ hNv s h score z sd = true := by
  have h1 := dirApproxResidual_accepts_of_exact prior hJ hNv s h hh z (dirApproxVCache P s score z sd)
    P.a score sd.rounds sd.residual K hL hεe hm hestn hLip hκ hexact hε hCL hCest hest hsum hmval
  unfold dirApproxResidualDecision dirApproxVResidualStat dirApproxVStoredBefore
  rw [hK, hκres]
  exact h1

end Core
end SqrtDiffusion.Algorithm.Execution
