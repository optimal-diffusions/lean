import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLAsmRej
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLAsmMain
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxCompResidual

/-!
# End-to-end assembly (v3, forward KL), item (iii): every test accepts

`docs/implementation/T5-v3-assembly.md`, Section 1 (iii).  Retarget of `DirApproxAsmComp.lean`.

* `dirKL_all_decisions`: on a history before the first exception, outside the false rejection events (second moment tests and forward KL
  test), under the comparison hypotheses at the computed points, every decision of the program is `true` (strong induction on the slots);
* `dirKLResidual_accepts_of_exact`: the residual test of the executed v3 program accepts (`dirRes_coarse_accepts_of_exact` for the stored
  candidate, the realized round fields `dirApproxV3RowField`, the validation estimates `dirApproxV3GridValues`);
* `dirKLAsm_completeness`: the coarse step is accepted (decisions, then the induction, `hLip`, the validation accuracy, then the residual test).
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 6400000
noncomputable section
open MeasureTheory ProbabilityTheory Set Classical InformationTheory
open scoped RealInnerProductSpace ENNReal BigOperators

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Predictor SqrtDiffusion.DirRes
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.RetainedAssembly
universe u

section Decisions

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {P : DirApproxParams} {hJ : 2 ≤ P.J} {hNv : 0 < P.Nval} {s h : ℝ}
  {score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {k : DirKLConsts} {kn kv : DirKLNodeConsts} {Ec : ℝ}
  {kl : DirKLKLParams}

/-- **Every test of the program accepts** (strong induction on the slots): on a history before the first exception and outside the false
rejection events of the second moment tests (`hrej`) and of the forward KL test (`hrejKL`), under the comparison hypotheses at the
computed points (`hcomp`: `‖C_s(z)‖_F ≤ κL/4` and `|A|_F ≤ κL/20` at every Euler and auxiliary point) and the forward KL bound `hKLc`. -/
theorem dirKL_all_decisions {c0' : ℝ} (q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι)
    (hgood : q ∈ dirKLAsmGood prior P hJ hNv s h score k kn kv Ec kl)
    (hrej : q ∉ ⋃ σ, dirApproxV3KLReach P hJ s h score σ ∩ dirKLAsmRejFlag prior P hJ s h score k Ec σ)
    (hrejKL : q ∉ dirKLKLRejFlag prior P s h score kl c0')
    (hcomp : ∀ σ, q ∈ dirKLCompSet prior P hJ s h score σ)
    (hKLc : Tests.approxKLForward prior s h q.1 (dirApproxV3Cache score s q.1) ≤ c0') :
    ∀ σ, q ∈ dirApproxV3KLDecisionSet P hJ s h score σ := by
  have hwf : WellFounded (fun a b : DirApproxV3KLSlot P => a < b) :=
    Finite.wellFounded_of_trans_of_irrefl _
  intro σ
  induction σ using hwf.induction with
  | _ σ ih =>
    have hreach : q ∈ dirApproxV3KLReach P hJ s h score σ := fun τ hτ => ih τ hτ
    have hside := (hgood σ hreach).1
    have hmom : q ∈ dirKLMomDecisionSet P hJ s h score σ := by
      by_contra hnm
      cases σ with
      | cache => exact hnm (dirKL_decision_cache q)
      | node kk i j => exact hnm (dirKL_decision_node q kk i j)
      | validation i j => exact hnm (dirKL_decision_validation q i j)
      | startCov =>
        exact hrej (mem_iUnion.2 ⟨.startCov, hreach,
          ⟨⟨dirKLAsmSide_subset_dirKLSide _ (by intro a b c; nofun) (by intro a b; nofun) hside, hnm⟩,
            hcomp .startCov⟩⟩)
      | eulerCov l =>
        exact hrej (mem_iUnion.2 ⟨.eulerCov l, hreach,
          ⟨⟨dirKLAsmSide_subset_dirKLSide _ (by intro a b c; nofun) (by intro a b; nofun) hside, hnm⟩,
            hcomp (.eulerCov l)⟩⟩)
      | auxCov kk p =>
        exact hrej (mem_iUnion.2 ⟨.auxCov kk p, hreach,
          ⟨⟨dirKLAsmSide_subset_dirKLSide _ (by intro a b c; nofun) (by intro a b; nofun) hside, hnm⟩,
            hcomp (.auxCov kk p)⟩⟩)
    have hkl : σ = .eulerCov (Fin.last P.J) →
        dirApproxV3KLVKLDecision P s h score q.1 (dirApproxV3KLToSeeds q.2) = true := by
      intro hσ
      subst hσ
      by_contra hk
      apply hrejKL
      refine ⟨⟨?_, dirKLAsmSide_last_klSide hside⟩, hKLc⟩
      simpa using hk
    exact dirKL_decision_of_mom σ hmom hkl

end Decisions


section ResidualAccept

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- **Residual validation of the executed v3 program accepts** (completeness, `lem:residual-validation`, residual stage).  `stored` is the curve
after `K + 1` rounds of the actual recurrence with the raw cache `m'`; the realized round fields are `dirApproxV3RowField`; the validation
estimates are `dirApproxV3GridValues` of the residual draws.  The hypotheses are those of `dirRes_coarse_accepts_of_exact`, read for the
executed program. -/
theorem dirKLResidual_accepts_of_exact {J Nv : ℕ} (hJ : 2 ≤ J) (hNv : 0 < Nv) (s h : ℝ)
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
  have hacc := dirRes_coarse_accepts_of_exact prior hN hNv hJ hh m' F' hL hεe hm K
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


section ResidualDecision

/-- **The residual decision of the executed program is `true`** (completeness of residual validation, program level): on a history before the
first exception at which every slot decision is `true`, from the induction output, the Lipschitz bound along the computed iterates
(`hLip`, `dirKL_displacement`), the exact-score residual `r` (`hexact`), the estimate errors, and the validation accuracy (derived,
`dirKL_val_estimates`).  `hκres` identifies the threshold with `approxResidualKappa C_L N_val`. -/
theorem dirKL_residualDecision_of_good {ι : Type} [Fintype ι]
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    {N : ℕ} (hN : 0 < N) {b d1 h cρ s CL Cest L r : ℝ} (P : DirApproxParams) (hPJ : P.J = N + 1)
    (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval)
    (p : CoarseTrajectoryScale (N + 1) b d1 h P.L P.Cstar) (hC : 32 ≤ P.Cstar) (hc0 : 0 ≤ cρ)
    (hc1 : cρ ≤ ((N + 1 : ℕ) : ℝ) / 20) (hκres : P.κres = approxResidualKappa CL P.Nval)
    (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (k : DirKLConsts) (kn kv : DirKLNodeConsts)
    (Ec εn : ℝ) (kl : DirKLKLParams) (hεn : 0 ≤ εn) (hKP : P.K = N + 1)
    (q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι)
    (hgood : q ∈ dirKLAsmGood prior P hJ hNv s h score k kn kv Ec kl)
    (hall : ∀ σ, q ∈ dirApproxV3KLDecisionSet P hJ s h score σ)
    (hr : DirKLRoundsOut prior hN b d1 h P.L P.Cstar cρ s Ec εn P.K q.1 (dirApproxV3Cache score s q.1)
      (dirKLRowField P hJ s h score q.1 (dirApproxV3KLToSeeds q.2))
      (dirKLPrev P hJ s h score q.1 (dirApproxV3KLToSeeds q.2)))
    (hcache : ‖dirApproxV3Cache score s q.1 - Channel.posteriorMean prior s q.1‖ ≤ εn)
    (hcacheEc : ‖dirApproxV3Cache score s q.1 - Channel.posteriorMean prior s q.1‖ ≤ Ec)
    (hEc : h ^ 2 * Ec ^ 2 ≤ 1 / b ^ 3)
    (hκv : 0 ≤ kv.κp) (hcv0 : 0 < kv.c) (hcv : kv.c ≤ 1 / 2880)
    (hKv : 3 * ((1 / 240) * (1 / 2 * Ec ^ 2) + Real.log 4 +
      retainedTrajCCBudget (12 * P.L) (16 * d1) (coarseTrajectoryQ (N + 1) b)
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
    (hexact : ∀ i : Fin P.J, ∀ t ∈ directCoarsePanel P.J s h i, ∀ d : EuclideanSpace ℝ ι,
      HasDerivWithinAt (directCoarsePicard hJ s h q.1 (Channel.posteriorMean prior s q.1)
        (Channel.posteriorMean prior) P.K) d (directCoarsePanel P.J s h i) t →
      ‖d - Channel.posteriorMean prior t (directCoarsePicard hJ s h q.1 (Channel.posteriorMean prior s q.1)
        (Channel.posteriorMean prior) P.K t)‖ ≤ r)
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
  exact dirKLResidual_accepts_of_exact prior hJ hNv s h hh z cache a score sd.toV3.rounds sd.toV3.residual N
    (L := L) (εe := εn) (r := r) (CL := CL) (Cest := Cest) (ε := ε) (εest := εn) hL hεn hcache
    (fun kk hk i j => hestn kk (by omega) i j)
    (fun kk hk u hu => hLip kk hk u hu) hκ hexact hε hCL hCest hest hsum hmval

end ResidualDecision

end SqrtDiffusion.Algorithm.DirectApprox
