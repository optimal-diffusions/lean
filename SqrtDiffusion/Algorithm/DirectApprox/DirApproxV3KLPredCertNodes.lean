import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLPredCertIII

/-!
# `prop:predictor-certificate` (iii): the exact-score residual hypothesis at the validation nodes

`docs/implementation/T5-v3-predcert.md`.  The completeness chain of the residual test (`dirRes_coarse_nodal_residual_transfer`, `dirRes_coarse_accepts_of_exact`,
`dirKLResidual_accepts_of_exact`, `dirKL_residualDecision_of_good`, `dirKLAsm_completeness_exp`) assumes the exact-score residual `≤ r` at every point of every panel.  The manuscript
(`eq:completeness-hypotheses`) assumes it at the nodes only (`‖Ż^{P,⋆} - m(Z^{P,⋆})‖_nodes`, "including both one-sided residuals at shared endpoints").  The proofs use the hypothesis only at the
validation nodes; here the chain is restated with the hypothesis at the validation nodes `dirApproxValNode`.

* `dirRes_coarse_nodal_residual_transfer_nodes`, `dirRes_coarse_accepts_of_exact_nodes` (namespace `SqrtDiffusion.DirRes`);
* `dirKLResidual_accepts_of_exact_nodes`, `dirKL_residualDecision_of_good_nodes`, `dirKLAsm_completeness_exp_nodes`, `dirKLAsm_completeness_of_exact_derived_nodes`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 12800000
noncomputable section
open MeasureTheory ProbabilityTheory Set Classical InformationTheory
open scoped BigOperators RealInnerProductSpace ENNReal

namespace SqrtDiffusion.DirRes

open Posterior Predictor Algorithm.Execution Algorithm.DirectApprox

section Transfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}

/-- **Transfer of the exact-score residual to the computed residual, coarse, at a set of times `T q ⊆ panel q`** (`eq:picard-error-stability`).
Let `Ẑ = dirApproxCoarsePicard … m' F' (K+1)` and `Z* = directCoarsePicard … m F (K+1)` (exact cache `m`, exact
field `F`).  If every one-sided derivative of `Z*` within a panel has residual at most `r` at every point of the
panel, then every one-sided derivative `d'` of `Ẑ` within the panel satisfies
`‖d' - F_t(Ẑ(t))‖ ≤ r + [e^h ε + Λ_I((1 + e^h) ε + L D*)] + L D*`
(`Λ_I = 6 + 2 log N`, `D* = ((e^h - 1) ε + 4h(1 + e^h) ε)/(1 - 4hL)`). -/
theorem dirRes_coarse_nodal_residual_transfer_nodes (hN : 0 < N) (hJ : 2 ≤ N + 1) (s : ℝ) {h : ℝ}
    (hh : 0 < h) (z m m' : E) (F : ℝ → E → E) (F' : ℕ → ℝ → E → E) {L ε r : ℝ} (hL : 0 ≤ L)
    (hε : 0 ≤ ε) (hm : ‖m' - m‖ ≤ ε) (K : ℕ)
    (hest : ∀ k ≤ K, ∀ i j : Fin (N + 1),
      ‖F' k (directCoarseNode hJ s h (i, j))
          (dirApproxCoarsePicard hJ s h z m' F' k (directCoarseNode hJ s h (i, j))) -
        F (directCoarseNode hJ s h (i, j))
          (dirApproxCoarsePicard hJ s h z m' F' k (directCoarseNode hJ s h (i, j)))‖ ≤ ε)
    (hLip : ∀ k ≤ K + 1, ∀ u ∈ Icc s (s + h),
      ‖F u (dirApproxCoarsePicard hJ s h z m' F' k u) - F u (directCoarsePicard hJ s h z m F k u)‖ ≤
        L * ‖dirApproxCoarsePicard hJ s h z m' F' k u - directCoarsePicard hJ s h z m F k u‖)
    (hκ : 4 * h * L < 1) (T : Fin (N + 1) → Set ℝ) (hT : ∀ q, T q ⊆ directCoarsePanel (N + 1) s h q)
    (hexact : ∀ q : Fin (N + 1), ∀ t ∈ T q, ∀ d : E,
      HasDerivWithinAt (directCoarsePicard hJ s h z m F (K + 1)) d (directCoarsePanel (N + 1) s h q) t →
      ‖d - F t (directCoarsePicard hJ s h z m F (K + 1) t)‖ ≤ r) :
    ∀ q : Fin (N + 1), ∀ t ∈ T q, ∀ d' : E,
      HasDerivWithinAt (dirApproxCoarsePicard hJ s h z m' F' (K + 1)) d'
        (directCoarsePanel (N + 1) s h q) t →
      ‖d' - F t (dirApproxCoarsePicard hJ s h z m' F' (K + 1) t)‖ ≤
        r + (Real.exp h * ε + lebesgueLog N * ((1 + Real.exp h) * ε + L *
          (((Real.exp h - 1) * ε + 4 * h * (1 + Real.exp h) * ε) / (1 - 4 * h * L)))) +
        L * (((Real.exp h - 1) * ε + 4 * h * (1 + Real.exp h) * ε) / (1 - 4 * h * L)) := by
  intro q t ht d'' hd''
  have htp := hT q ht
  obtain ⟨hmean, hder⟩ := dirApproxCoarsePicard_final_stability_logfree hN hJ s hh
    z m m' F F' hL hε hm K hest hLip hκ
  obtain ⟨d', d, hd', hd, hdd⟩ := hder q htp
  have htI : t ∈ Icc s (s + h) := by
    have h1 : t ∈ ⋃ i : Fin (N + 1), directCoarsePanel (N + 1) s h i := mem_iUnion.mpr ⟨q, htp⟩
    rw [iUnion_directCoarsePanel hJ s hh] at h1
    have := directCoarseStartup_pos (N + 1) hh
    exact ⟨by linarith [h1.1], h1.2⟩
  have hab : directCoarseEndpoint (N + 1) s h q.castSucc < directCoarseEndpoint (N + 1) s h q.succ :=
    sub_pos.mp (directCoarsePanel_width_pos (N + 1) s hh q)
  have huniq : d'' = d' := (uniqueDiffOn_Icc hab t htp).eq_deriv _ hd'' hd'
  subst huniq
  have h1 := hexact q t ht d hd
  have h2 := hmean t htI
  calc ‖d'' - F t (dirApproxCoarsePicard hJ s h z m' F' (K + 1) t)‖
      = ‖(d - F t (directCoarsePicard hJ s h z m F (K + 1) t)) + (d'' - d) +
          (F t (directCoarsePicard hJ s h z m F (K + 1) t) -
            F t (dirApproxCoarsePicard hJ s h z m' F' (K + 1) t))‖ := by congr 1; abel
    _ ≤ ‖d - F t (directCoarsePicard hJ s h z m F (K + 1) t)‖ + ‖d'' - d‖ +
          ‖F t (directCoarsePicard hJ s h z m F (K + 1) t) -
            F t (dirApproxCoarsePicard hJ s h z m' F' (K + 1) t)‖ := norm_add₃_le
    _ ≤ _ := by
        have h3 : ‖F t (directCoarsePicard hJ s h z m F (K + 1) t) -
            F t (dirApproxCoarsePicard hJ s h z m' F' (K + 1) t)‖ ≤
            L * (((Real.exp h - 1) * ε + 4 * h * (1 + Real.exp h) * ε) / (1 - 4 * h * L)) := by
          rw [norm_sub_rev]; exact h2
        linarith

end Transfer

section CompleteExact

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {N Nv : ℕ} (hN : 0 < N) (hNv : 0 < Nv) {s h : ℝ} {z : EuclideanSpace ℝ ι}

include hN hNv in
/-- **Completeness for the computed coarse candidate from the exact-score residual at the validation nodes** (the completeness argument
of `prop:predictor-certificate`(iii)).  Let `Ẑ = dirApproxCoarsePicard … m' F' (K+1)` (cache `m'`, per-round estimated
fields `F'`), with estimate errors `ε_e`, `L`-Lipschitz exact field and `4hL < 1`.  If the exact-score candidate
`Z* = directCoarsePicard … (m_s(z)) m (K+1)` has residual at most `r` at every point of every panel (hypothesis: the
output of the `ρ_J`/`ρ_*` exact chain), and
`r + e^h ε_e + Λ_I((1 + e^h) ε_e + L D*) + L D* ≤ ε/(C_est log J_val)`, then the residual test accepts. -/
theorem dirRes_coarse_accepts_of_exact_nodes (hJ : 2 ≤ N + 1) (hh : 0 < h)
    (m' : EuclideanSpace ℝ ι) (F' : ℕ → ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    {L εe r CL Cest ε εest : ℝ} (hL : 0 ≤ L) (hεe : 0 ≤ εe)
    (hm : ‖m' - Channel.posteriorMean prior s z‖ ≤ εe) (K : ℕ)
    (hestn : ∀ k ≤ K, ∀ i j : Fin (N + 1),
      ‖F' k (directCoarseNode hJ s h (i, j))
          (dirApproxCoarsePicard hJ s h z m' F' k (directCoarseNode hJ s h (i, j))) -
        Channel.posteriorMean prior (directCoarseNode hJ s h (i, j))
          (dirApproxCoarsePicard hJ s h z m' F' k (directCoarseNode hJ s h (i, j)))‖ ≤ εe)
    (hLip : ∀ k ≤ K + 1, ∀ u ∈ Icc s (s + h),
      ‖Channel.posteriorMean prior u (dirApproxCoarsePicard hJ s h z m' F' k u) -
          Channel.posteriorMean prior u
            (directCoarsePicard hJ s h z (Channel.posteriorMean prior s z)
              (Channel.posteriorMean prior) k u)‖ ≤
        L * ‖dirApproxCoarsePicard hJ s h z m' F' k u -
          directCoarsePicard hJ s h z (Channel.posteriorMean prior s z)
            (Channel.posteriorMean prior) k u‖)
    (hκ : 4 * h * L < 1)
    (hexact : ∀ q : Fin (N + 1), ∀ j : Fin (Nv + 1), ∀ d : EuclideanSpace ℝ ι,
      HasDerivWithinAt (directCoarsePicard hJ s h z (Channel.posteriorMean prior s z)
        (Channel.posteriorMean prior) (K + 1)) d (directCoarsePanel (N + 1) s h q)
        (lobattoNode (Nv + 1) (by omega) (directCoarseEndpoint (N + 1) s h q.castSucc)
          (directCoarseEndpoint (N + 1) s h q.succ) j) →
      ‖d - Channel.posteriorMean prior (lobattoNode (Nv + 1) (by omega) (directCoarseEndpoint (N + 1) s h q.castSucc)
          (directCoarseEndpoint (N + 1) s h q.succ) j)
        (directCoarsePicard hJ s h z (Channel.posteriorMean prior s z)
        (Channel.posteriorMean prior) (K + 1) (lobattoNode (Nv + 1) (by omega)
          (directCoarseEndpoint (N + 1) s h q.castSucc) (directCoarseEndpoint (N + 1) s h q.succ) j))‖ ≤ r)
    (hε : 0 < ε) (hCL : 1 ≤ CL * Real.log ((Nv : ℝ) + 1)) (hCest : 16 * CL ≤ Cest)
    (hest : εest ≤ ε / (Cest * Real.log ((Nv : ℝ) + 1)))
    (hsum : r + (Real.exp h * εe + lebesgueLog N * ((1 + Real.exp h) * εe + L *
          (((Real.exp h - 1) * εe + 4 * h * (1 + Real.exp h) * εe) / (1 - 4 * h * L)))) +
        L * (((Real.exp h - 1) * εe + 4 * h * (1 + Real.exp h) * εe) / (1 - 4 * h * L)) ≤
      ε / (Cest * Real.log ((Nv : ℝ) + 1)))
    (dZ mval : Fin (N + 1) → Fin (Nv + 1) → EuclideanSpace ℝ ι)
    (hdZ : ∀ q j, HasDerivWithinAt (dirApproxCoarsePicard hJ s h z m' F' (K + 1)) (dZ q j)
      (directCoarsePanel (N + 1) s h q)
      (lobattoNode (Nv + 1) (by omega) (directCoarseEndpoint (N + 1) s h q.castSucc)
        (directCoarseEndpoint (N + 1) s h q.succ) j))
    (hmval : ∀ q j, ‖mval q j - Channel.posteriorMean prior
        (lobattoNode (Nv + 1) (by omega) (directCoarseEndpoint (N + 1) s h q.castSucc)
          (directCoarseEndpoint (N + 1) s h q.succ) j)
        (dirApproxCoarsePicard hJ s h z m' F' (K + 1)
          (lobattoNode (Nv + 1) (by omega) (directCoarseEndpoint (N + 1) s h q.castSucc)
            (directCoarseEndpoint (N + 1) s h q.succ) j))‖ ≤ εest) :
    ResidualTestAccepts CL ε Nv dZ mval := by
  have htr := dirRes_coarse_nodal_residual_transfer_nodes hN hJ s hh z (Channel.posteriorMean prior s z) m'
    (Channel.posteriorMean prior) F' hL hεe hm K hestn hLip hκ
    (fun q => {t | ∃ j : Fin (Nv + 1), t = lobattoNode (Nv + 1) (by omega)
      (directCoarseEndpoint (N + 1) s h q.castSucc) (directCoarseEndpoint (N + 1) s h q.succ) j})
    (fun q t ⟨j, hj⟩ => by
      have hab : directCoarseEndpoint (N + 1) s h q.castSucc <
          directCoarseEndpoint (N + 1) s h q.succ :=
        sub_pos.mp (directCoarsePanel_width_pos (N + 1) s hh q)
      rw [hj]
      exact lobattoNode_mem (by omega : 2 ≤ Nv + 1) _ _ hab.le j)
    (fun q t ⟨j, hj⟩ d hd => by
      subst hj
      exact hexact q j d hd)
  exact dirRes_coarse_accepts prior hN hNv (mhat := m') (F := F' K)
    (previous := dirApproxCoarsePicard hJ s h z m' F' K) hh hε hCL hCest hest dZ mval hdZ hmval
    (fun q j d hd => by
      have hab : directCoarseEndpoint (N + 1) s h q.castSucc <
          directCoarseEndpoint (N + 1) s h q.succ :=
        sub_pos.mp (directCoarsePanel_width_pos (N + 1) s hh q)
      have hnm := lobattoNode_mem (by omega : 2 ≤ Nv + 1)
        (directCoarseEndpoint (N + 1) s h q.castSucc) (directCoarseEndpoint (N + 1) s h q.succ)
        hab.le j
      exact (htr q _ ⟨j, rfl⟩ d hd).trans hsum)

end CompleteExact

end SqrtDiffusion.DirRes

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Predictor SqrtDiffusion.DirRes
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.RetainedAssembly
universe u

section ResidualAccept

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- **Residual validation of the executed v3 program accepts, from the exact-score residual at the validation nodes** (completeness, `lem:residual-validation`, residual stage).  `stored` is the curve
after `K + 1` rounds of the actual recurrence with the raw cache `m'`; the realized round fields are `dirApproxV3RowField`; the validation
estimates are `dirApproxV3GridValues` of the residual draws.  The hypotheses are those of `dirRes_coarse_accepts_of_exact`, read for the
executed program. -/
theorem dirKLResidual_accepts_of_exact_nodes {J Nv : ℕ} (hJ : 2 ≤ J) (hNv : 0 < Nv) (s h : ℝ)
    (hh : 0 < h) (z m' : EuclideanSpace ℝ ι) (a : ℝ)
    (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (rounds : ℕ → Fin J → Fin J → EuclideanSpace ℝ ι)
    (gres : Fin J → Fin (Nv + 1) → EuclideanSpace ℝ ι) (K : ℕ)
    {L εe r CL Cest ε εest : ℝ} (hL : 0 ≤ L) (hεe : 0 ≤ εe)
    (hm : ‖m' - Channel.posteriorMean prior s z‖ ≤ εe)
    (hestn : ∀ k ≤ K, ∀ i j : Fin J,
      ‖dirApproxV3RowField hJ s h m' a score rounds k (directCoarseNode hJ s h (i, j))
          (dirApproxRowsCurve hJ s h z m' (dirApproxV3RowField hJ s h m' a score rounds) k
            (directCoarseNode hJ s h (i, j))) -
        Channel.posteriorMean prior (directCoarseNode hJ s h (i, j))
          (dirApproxRowsCurve hJ s h z m' (dirApproxV3RowField hJ s h m' a score rounds) k
            (directCoarseNode hJ s h (i, j)))‖ ≤ εe)
    (hLip : ∀ k ≤ K + 1, ∀ u ∈ Icc s (s + h),
      ‖Channel.posteriorMean prior u (dirApproxRowsCurve hJ s h z m'
            (dirApproxV3RowField hJ s h m' a score rounds) k u) -
          Channel.posteriorMean prior u
            (directCoarsePicard hJ s h z (Channel.posteriorMean prior s z)
              (Channel.posteriorMean prior) k u)‖ ≤
        L * ‖dirApproxRowsCurve hJ s h z m' (dirApproxV3RowField hJ s h m' a score rounds) k u -
          directCoarsePicard hJ s h z (Channel.posteriorMean prior s z)
            (Channel.posteriorMean prior) k u‖)
    (hκ : 4 * h * L < 1)
    (hexact : ∀ q : Fin J, ∀ j : Fin (Nv + 1), ∀ d : EuclideanSpace ℝ ι,
      HasDerivWithinAt (directCoarsePicard hJ s h z (Channel.posteriorMean prior s z)
        (Channel.posteriorMean prior) (K + 1)) d (directCoarsePanel J s h q) (dirApproxValNode hNv s h q j) →
      ‖d - Channel.posteriorMean prior (dirApproxValNode hNv s h q j)
        (directCoarsePicard hJ s h z (Channel.posteriorMean prior s z)
        (Channel.posteriorMean prior) (K + 1) (dirApproxValNode hNv s h q j))‖ ≤ r)
    (hε : 0 < ε) (hCL : 1 ≤ CL * Real.log ((Nv : ℝ) + 1)) (hCest : 16 * CL ≤ Cest)
    (hest : εest ≤ ε / (Cest * Real.log ((Nv : ℝ) + 1)))
    (hsum : r + (Real.exp h * εe + lebesgueLog (J - 1) * ((1 + Real.exp h) * εe + L *
          (((Real.exp h - 1) * εe + 4 * h * (1 + Real.exp h) * εe) / (1 - 4 * h * L)))) +
        L * (((Real.exp h - 1) * εe + 4 * h * (1 + Real.exp h) * εe) / (1 - 4 * h * L)) ≤
      ε / (Cest * Real.log ((Nv : ℝ) + 1)))
    (hmval : ∀ i j,
      ‖dirApproxV3GridValues s m' a (dirApproxValNode hNv s h)
          (dirApproxValPoint hJ hNv s h z m'
            (dirApproxV3StoredRecurrence hJ s h z m' a score rounds (K + 1))) score gres i j -
        Channel.posteriorMean prior (dirApproxValNode hNv s h i j)
          (dirApproxValPoint hJ hNv s h z m'
            (dirApproxV3StoredRecurrence hJ s h z m' a score rounds (K + 1)) i j)‖ ≤ εest) :
    approxAccepts (dirApproxV3ResidualPotentialRecord hJ hNv s h z m'
      (dirApproxV3StoredRecurrence hJ s h z m' a score rounds (K + 1)) a score gres).statistic
      (approxResidualKappa CL Nv) ε = true := by
  obtain ⟨N, rfl⟩ : ∃ N, J = N + 1 := ⟨J - 1, by omega⟩
  have hN : 0 < N := by omega
  have hCL0 : 0 < CL := by
    have h1 : 0 < CL * Real.log ((Nv : ℝ) + 1) := by linarith
    have h2 : 0 < Real.log ((Nv : ℝ) + 1) := Real.log_pos (by
      have : (0 : ℝ) < Nv := by exact_mod_cast hNv
      linarith)
    exact (pos_iff_pos_of_mul_pos h1).2 h2
  set stored := dirApproxV3StoredRecurrence hJ s h z m' a score rounds (K + 1) with hstored
  set F' := dirApproxV3RowField hJ s h m' a score rounds with hF'
  have hcurve0 : coarseStoredEval hJ s h z m' stored = dirApproxRowsCurve hJ s h z m' F' (K + 1) :=
    dirApproxV3Curve_eq_rows hJ s h z m' a score hh rounds (K + 1)
  have hcurve : coarseStoredEval hJ s h z m' stored = dirApproxCoarsePicard hJ s h z m' F' (K + 1) := by
    rw [dirApproxCoarsePicard_eq_rowsCurve]; exact hcurve0
  have hacc := SqrtDiffusion.DirRes.dirRes_coarse_accepts_of_exact_nodes prior hN hNv hJ hh m' F' hL hεe hm K
    (by intro k hk i j; rw [dirApproxCoarsePicard_eq_rowsCurve]; exact hestn k hk i j)
    (by intro k hk u hu; rw [dirApproxCoarsePicard_eq_rowsCurve]; exact hLip k hk u hu) hκ hexact
    hε hCL hCest hest hsum
    (dirApproxValDerivative hJ hNv s h m' stored)
    (dirApproxV3GridValues s m' a (dirApproxValNode hNv s h) (dirApproxValPoint hJ hNv s h z m' stored) score gres)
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

end ResidualAccept

end SqrtDiffusion.Algorithm.DirectApprox

namespace SqrtDiffusion.RhoJ.ExpG
open SqrtDiffusion.Algorithm.DirectApprox
variable {ϑ : ℝ}
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Predictor SqrtDiffusion.DirRes
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.RetainedAssembly
universe u

section ResidualDecision

/-- **The residual decision of the executed program is `true`** (completeness of residual validation, program level): on a history before the
first exception at which every slot decision is `true`, from the induction output, the Lipschitz bound along the computed iterates
(`hLip`, `dirKL_displacement`), the exact-score residual `r` (`hexact`), the estimate errors, and the validation accuracy (derived,
`dirKL_val_estimates`).  `hκres` identifies the threshold with `approxResidualKappa C_L N_val`. -/
theorem dirKL_residualDecision_of_good_nodes {ι : Type} [Fintype ι]
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    {N : ℕ} (hN : 0 < N) {b d1 h cρ s CL Cest L r : ℝ} (P : DirApproxParams) (hPJ : P.J = N + 1)
    (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval)
    (p : CoarseTrajectoryScale ϑ (N + 1) b d1 h P.L P.Cstar) (hC : 32 ≤ P.Cstar) (hc0 : 0 ≤ cρ)
    (hc1 : cρ ≤ ((N + 1 : ℕ) : ℝ) / 20) (hκres : P.κres = approxResidualKappa CL P.Nval)
    (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (k : DirKLConsts) (kn kv : DirKLNodeConsts)
    (Ec εn : ℝ) (kl : DirKLKLParams) (hεn : 0 ≤ εn) (hKP : P.K = N + 1)
    (q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι)
    (hgood : q ∈ dirKLAsmGood prior P hJ hNv s h score k kn kv Ec kl)
    (hall : ∀ σ, q ∈ dirApproxV3KLDecisionSet P hJ s h score σ)
    (hr : DirKLRoundsOut ϑ prior hN b d1 h P.L P.Cstar cρ s Ec εn P.K q.1 (dirApproxV3Cache score s q.1)
      (dirKLRowField P hJ s h score q.1 (dirApproxV3KLToSeeds q.2))
      (dirKLPrev P hJ s h score q.1 (dirApproxV3KLToSeeds q.2)))
    (hcache : ‖dirApproxV3Cache score s q.1 - Channel.posteriorMean prior s q.1‖ ≤ εn)
    (hcacheEc : ‖dirApproxV3Cache score s q.1 - Channel.posteriorMean prior s q.1‖ ≤ Ec)
    (hEc : h ^ 2 * Ec ^ 2 ≤ 1 / b ^ 3)
    (hκv : 0 ≤ kv.κp) (hcv0 : 0 < kv.c) (hcv : kv.c ≤ (ϑ/90))
    (hKv : 3 * (((2*ϑ/15)) * (1 / 2 * Ec ^ 2) + Real.log 4 +
      retainedTrajCCBudget ϑ (12 * P.L) (16 * d1) (coarseTrajectoryQ (N + 1) b)
        (coarseTrajectoryDelta (N + 1) b h P.L P.Cstar) Ec) +
      (Ec + 4 * dirWireDataBound N b P.L Ec εn * h) ^ 2 ≤ kv.K)
    (hεv : dirKLNodeBoundAt P kv (632 * (12 * P.L)) ≤ εn)
    (hL : 0 ≤ L)
    (hLip : ∀ kk ≤ P.K, ∀ u ∈ Icc s (s + h),
      ‖Channel.posteriorMean prior u (dirKLPrev P hJ s h score q.1 (dirApproxV3KLToSeeds q.2) kk u) -
          Channel.posteriorMean prior u (directCoarsePicard hJ s h q.1 (Channel.posteriorMean prior s q.1)
            (Channel.posteriorMean prior) kk u)‖ ≤
        L * ‖dirKLPrev P hJ s h score q.1 (dirApproxV3KLToSeeds q.2) kk u -
          directCoarsePicard hJ s h q.1 (Channel.posteriorMean prior s q.1) (Channel.posteriorMean prior) kk u‖)
    (hκ : 4 * h * L < 1) (hh : 0 < h)
    (hexact : ∀ i : Fin P.J, ∀ j : Fin (P.Nval + 1), ∀ d : EuclideanSpace ℝ ι,
      HasDerivWithinAt (directCoarsePicard hJ s h q.1 (Channel.posteriorMean prior s q.1)
        (Channel.posteriorMean prior) P.K) d (directCoarsePanel P.J s h i) (dirApproxValNode hNv s h i j) →
      ‖d - Channel.posteriorMean prior (dirApproxValNode hNv s h i j)
        (directCoarsePicard hJ s h q.1 (Channel.posteriorMean prior s q.1)
        (Channel.posteriorMean prior) P.K (dirApproxValNode hNv s h i j))‖ ≤ r)
    (hε : 0 < P.ε) (hCL : 1 ≤ CL * Real.log ((P.Nval : ℝ) + 1)) (hCest : 16 * CL ≤ Cest)
    (hest : εn ≤ P.ε / (Cest * Real.log ((P.Nval : ℝ) + 1)))
    (hsum : r + (Real.exp h * εn + lebesgueLog (P.J - 1) * ((1 + Real.exp h) * εn + L *
          (((Real.exp h - 1) * εn + 4 * h * (1 + Real.exp h) * εn) / (1 - 4 * h * L)))) +
        L * (((Real.exp h - 1) * εn + 4 * h * (1 + Real.exp h) * εn) / (1 - 4 * h * L)) ≤
      P.ε / (Cest * Real.log ((P.Nval : ℝ) + 1))) :
    dirApproxV3KLResidualDecision P hJ hNv s h score q.1 (dirApproxV3KLToSeeds q.2) = true := by
  have hmval := fun i j => dirKL_val_estimates prior hN P hPJ hJ hNv p hC hc0 hc1 score k kn kv Ec εn kl hεn q hgood hall
    hr hcacheEc hEc hκv hcv0 hcv hKv hεv i j
  have hestn := hr.2.1
  set z := q.1 with hz
  set sd := dirApproxV3KLToSeeds q.2 with hsd
  set cache := dirApproxV3Cache score s z with hcache_def
  obtain ⟨J0, Jc, Kp, Nv, a, C, ρ0, L', κm, ℓ, κx, ε, κr⟩ := P
  dsimp only at hPJ hKP hκres hNv hε hCL hest hsum hexact hLip hmval hestn ⊢
  subst hPJ
  subst hKP
  subst hκres
  unfold dirApproxV3KLResidualDecision dirApproxV3ResidualDecision dirApproxV3VResidualStat dirApproxV3VStoredBefore
  exact SqrtDiffusion.Algorithm.DirectApprox.dirKLResidual_accepts_of_exact_nodes prior hJ hNv s h hh z cache a score sd.toV3.rounds sd.toV3.residual N
    (L := L) (εe := εn) (r := r) (CL := CL) (Cest := Cest) (ε := ε) (εest := εn) hL hεn hcache
    (fun kk hk i j => hestn kk (by omega) i j)
    (fun kk hk u hu => hLip kk hk u hu) hκ hexact hε hCL hCest hest hsum hmval

end ResidualDecision

end SqrtDiffusion.RhoJ.ExpG

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Predictor SqrtDiffusion.DirRes
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.RetainedAssembly DirApproxSchedData
open SqrtDiffusion.Algorithm.DirectApprox.KLSchedGuards
universe u

section Exp

variable (S : DirApproxSchedData) {h : ℝ} (prior : Measure (EuclideanSpace ℝ (Fin S.data.d)))
  [IsProbabilityMeasure prior] (μ : Measure (EuclideanSpace ℝ (Fin S.data.d))) (s : ℝ)
  (score : ℝ → EuclideanSpace ℝ (Fin S.data.d) → EuclideanSpace ℝ (Fin S.data.d)) {N : ℕ} {ϑ : ℝ}

/-- **Item (iii) with the residual hypothesis of the manuscript, at the validation nodes** (`eq:completeness-hypotheses`): `dirKLAsm_completeness_exp_eps` with the exact-score residual at the validation nodes `r ≤ ε_h/(C log J_val)`,
`C = 2 C_est` (instead of the unweakened prefactor `J³ √d₁/(26/25)^J`). -/
theorem dirKLAsm_completeness_exp_nodes (hB : DirApproxCompBounds S.A) (A : DirApproxV3KLAsmExpInputs S h prior μ s score N ϑ)
    (hlo : S.hF ≤ h) (hhi : h ≤ S.hC) (q : DirKLAsmΩ S h)
    (hgood : q ∈ dirKLAsmGood prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
      A.k A.kn A.kv (S.Ec h) A.kl)
    {c0' : ℝ}
    (hrej : q ∉ ⋃ σ, dirApproxV3KLReach (schedParams S h) (schedParams_two_le_J S h) s h score σ ∩
      dirKLAsmRejFlag prior (schedParams S h) (schedParams_two_le_J S h) s h score A.k (S.Ec h) σ)
    (hrejKL : q ∉ dirKLKLRejFlag prior (schedParams S h) s h score A.kl c0')
    (hCS : Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior s q.1)) ≤
      (schedParams S h).κmom * (schedParams S h).L / 4)
    (hAE : ∀ l : Fin ((schedParams S h).J + 1),
      Tests.approxMomTarget prior s (dirApproxV3KLScale (schedParams S h) h l.succ) (dirApproxV3Cache score s q.1)
        (dirApproxV3KLPoint (schedParams S h) h q.1 (dirApproxV3Cache score s q.1) l.succ) ≤
          (schedParams S h).κmom * (schedParams S h).L / 20)
    (hAA : ∀ (kk : Fin (schedParams S h).K) (pp : Posterior.HullIndex (schedParams S h).J),
      Tests.approxMomTarget prior s (Real.exp (3 * h)) (dirApproxV3Cache score s q.1)
        (dirApproxV3VAuxPoint (schedParams S h) (schedParams_two_le_J S h) s h score q.1
          (dirApproxV3KLToSeeds q.2).toV3 kk pp) ≤ (schedParams S h).κmom * (schedParams S h).L / 20)
    (hKLc : Tests.approxKLForward prior s h q.1 (dirApproxV3Cache score s q.1) ≤ c0') {r : ℝ}
    (hr : r ≤ S.eps h / (2 * S.A.Cest * Real.log (S.Jval : ℝ)))
    (hexact : ∀ i : Fin (schedParams S h).J, ∀ j : Fin ((schedParams S h).Nval + 1),
      ∀ d : EuclideanSpace ℝ (Fin S.data.d),
      HasDerivWithinAt (directCoarsePicard (schedParams_two_le_J S h) s h q.1 (Channel.posteriorMean prior s q.1)
        (Channel.posteriorMean prior) (schedParams S h).K) d (directCoarsePanel (schedParams S h).J s h i)
        (dirApproxValNode (schedParams_Nval_pos S h) s h i j) →
      ‖d - Channel.posteriorMean prior (dirApproxValNode (schedParams_Nval_pos S h) s h i j)
        (directCoarsePicard (schedParams_two_le_J S h) s h q.1
        (Channel.posteriorMean prior s q.1) (Channel.posteriorMean prior) (schedParams S h).K
        (dirApproxValNode (schedParams_Nval_pos S h) s h i j))‖ ≤ r) :
    (dirApproxV3KLCoarsePotential (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h q.1
      (dirApproxV3KLToSeeds q.2) score).accepted = true := by
  have hh : 0 < h := S.sched.hF_pos.trans_le hlo
  have hcomp : ∀ σ, q ∈ dirKLCompSet prior (schedParams S h) (schedParams_two_le_J S h) s h score σ := by
    intro σ
    cases σ with
    | cache => exact mem_univ _
    | startCov => exact hCS
    | eulerCov l => exact hAE l
    | node kk i j => exact mem_univ _
    | auxCov kk pp => exact hAA kk pp
    | validation i j => exact mem_univ _
  have hall := dirKL_all_decisions prior q hgood hrej hrejKL hcomp hKLc
  have hrounds := dirKLAsm_rounds_sched_exp S prior μ s score A hlo hhi q hgood hall
  have hcert := dirKLAsm_certificates_sched_exp S prior μ s score hB A hlo hhi q hgood hall
  have hN := dirKL_hN_exp S prior μ s score A
  have p0 : Parameters.CoarseTrajectoryScale (N + 1) S.L2 S.d1 h (S.tol h) S.X.Cstar := A.hNJ ▸ S.scale hlo hhi
  have p : SqrtDiffusion.RhoJ.ExpG.CoarseTrajectoryScale ϑ (N + 1) S.L2 S.d1 h (S.tol h) S.X.Cstar :=
    SqrtDiffusion.RhoJ.ExpG.CoarseTrajectoryScale.mk' p0 A.hϑlo A.hϑhi
  obtain ⟨hEc, -, -⟩ := S.margins hlo hhi
  have hEc' : h ^ 2 * S.Ec h ^ 2 ≤ 1 / S.L2 ^ 3 := hEc
  have hL0 : 0 ≤ 3 * max 1 (632 * (12 * S.tol h)) := by positivity
  have hLle : 3 * max 1 (632 * (12 * S.tol h)) ≤ 23000 * S.tol h := by
    have ht1 : (1 : ℝ) ≤ S.tol h := S.sched.retainedCal_one_le_tolerance hhi
    have : max 1 (632 * (12 * S.tol h)) = 632 * (12 * S.tol h) := max_eq_right (by linarith)
    rw [this]; linarith
  have hhL := S.h_mul_L_le_small' hh hLle
  have hNvcast : (((schedParams S h).Nval : ℝ) + 1) = (S.Jval : ℝ) := by
    show (((S.Jval - 1 : ℕ) : ℝ) + 1) = (S.Jval : ℝ)
    exact S.sched.retainedCal_Jval_cast
  have hCL : 1 ≤ S.A.CL * Real.log (((schedParams S h).Nval : ℝ) + 1) := by
    rw [hNvcast]; exact S.sched.retainedCal_one_le_CL_mul_log S.A S.retained hB.CL_ge
  have hest : S.epsN h ≤ S.eps h / (S.A.Cest * Real.log (((schedParams S h).Nval : ℝ) + 1)) := by
    rw [hNvcast]; exact S.sched.retainedCal_estimate_margin_div S.A S.retained h
  have hsum := S.hsum_of_eps_residual (N := S.J - 1) (Nv := (schedParams S h).Nval)
    (by have h2 : 2 ≤ S.J := S.sched.common.two_le_J; omega)
    (by have h2 : 2 ≤ S.Jval := S.sched.common.retainedCal_two_le_Jval; show S.Jval - 1 + 1 = S.Jval; omega) hh hhi hL0 hhL hr
  have hres := SqrtDiffusion.RhoJ.ExpG.dirKL_residualDecision_of_good_nodes prior hN (schedParams S h) A.hNJ (schedParams_two_le_J S h)
    (schedParams_Nval_pos S h) p S.X.Cstar_ge S.A.cRho_pos.le A.hcρJ rfl score A.k A.kn A.kv (S.Ec h) (S.epsN h) A.kl
    (S.epsN_nonneg h) A.hNJ q hgood hall hrounds (hcert.2.1.trans (S.Ec_le_epsN hB.Kest_ge hhi)) hcert.2.1 hEc' A.hκv
    A.hcv0 A.hcv A.hKv A.hεv hL0 hcert.2.2.2.2 (by linarith) hh hexact (S.sched.epsilon_pos h) hCL S.A.Cest_ge hest hsum
  rw [dirApproxV3KL_accepted_iff (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score q.1
    (dirApproxV3KLToSeeds q.2) (S.prec_pos h)]
  exact ⟨hall, hres⟩



/-- **`dirKLAsm_completeness_exp_of_exact_derived_mult` with the manuscript's residual hypothesis** `r' ≤ ε_h/(2 C_est log J_val)`. -/
theorem dirKLAsm_completeness_of_exact_derived_nodes (hB : DirApproxCompBounds S.A)
    (A : DirApproxV3KLAsmExpInputs S h prior μ s score N ϑ)
    (hlo : S.hF ≤ h) (hhi : h ≤ S.hC) (q : DirKLAsmΩ S h)
    (hgood : q ∈ dirKLAsmGood prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score
      A.k A.kn A.kv (S.Ec h) A.kl)
    {c0' : ℝ}
    (hrej : q ∉ ⋃ σ, dirApproxV3KLReach (schedParams S h) (schedParams_two_le_J S h) s h score σ ∩
      dirKLAsmRejFlag prior (schedParams S h) (schedParams_two_le_J S h) s h score A.k (S.Ec h) σ)
    (hrejKL : q ∉ dirKLKLRejFlag prior (schedParams S h) s h score A.kl c0')
    (X : DirKLExactCompMult prior (schedParams S h) (schedParams_two_le_J S h) s h score A.kl (S.Ec h) c0' q)
    (hxe : ∀ kk pp, X.xe kk pp = dirKLExactAux S prior s h q.1 kk pp)
    (hδa : (6 + 10 * S.X.Cstar * Real.exp S.A.cRho * (S.J : ℝ) ^ 2) * h * S.epsN h ≤ X.δa)
    {r' : ℝ} (hr : r' ≤ S.eps h / (2 * S.A.Cest * Real.log (S.Jval : ℝ)))
    (hexact : ∀ i : Fin (schedParams S h).J, ∀ j : Fin ((schedParams S h).Nval + 1),
      ∀ d : EuclideanSpace ℝ (Fin S.data.d),
      HasDerivWithinAt (directCoarsePicard (schedParams_two_le_J S h) s h q.1 (Channel.posteriorMean prior s q.1)
        (Channel.posteriorMean prior) (schedParams S h).K) d (directCoarsePanel (schedParams S h).J s h i)
        (dirApproxValNode (schedParams_Nval_pos S h) s h i j) →
      ‖d - Channel.posteriorMean prior (dirApproxValNode (schedParams_Nval_pos S h) s h i j)
        (directCoarsePicard (schedParams_two_le_J S h) s h q.1
        (Channel.posteriorMean prior s q.1) (Channel.posteriorMean prior) (schedParams S h).K
        (dirApproxValNode (schedParams_Nval_pos S h) s h i j))‖ ≤ r') :
    (dirApproxV3KLCoarsePotential (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h q.1
      (dirApproxV3KLToSeeds q.2) score).accepted = true := by
  have hh : 0 < h := S.sched.hF_pos.trans_le hlo
  obtain ⟨hcomp, hKLg⟩ := X.comp prior
    (fun kk pp hbef => by
      rw [hxe]
      exact (dirKLAsm_auxDisp_sched_exp S prior μ s score hB A hlo hhi q hgood kk pp hbef).trans hδa)
    hh (schedEc_nonneg S hhi A.hEcK) A.hkl.hκ A.hkl.hK0 A.hkl.h3κ hgood hrej hrejKL
  exact dirKLAsm_completeness_exp_nodes S prior μ s score hB A hlo hhi q hgood hrej hrejKL (hcomp .startCov)
    (fun l => hcomp (.eulerCov l)) (fun kk pp => hcomp (.auxCov kk pp)) hKLg hr hexact

end Exp

end SqrtDiffusion.Algorithm.DirectApprox
