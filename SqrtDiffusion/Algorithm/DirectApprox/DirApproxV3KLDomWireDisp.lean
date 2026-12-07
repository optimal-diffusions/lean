import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLDomWireFinal
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLAsmExpMain

/-!
# Wiring the domination of the query law into the v3 KL assembly: the displacement of the computed iterates from the exact-score iterates

`docs/implementation/T5-v3-dom-wire.md`, Section 1 (nodes and validation).

* `dirKL_displacement_of_rounds`: the displacement bound `‖Ẑ^{[k]}(u) − Z^{[k],⋆}(u)‖ ≤ (56/3) h ε_n` for `k ≤ K` from the induction output for `K` rounds
  (`DirKLRoundsOut … K`) alone: the proof of item 4 of `dirKLAsm_certificates` (startup certificate `dirKL_startup_cert_T0`, then `dirKL_displacement`) with no
  reference to the decisions of the later slots.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 6400000
noncomputable section
open MeasureTheory ProbabilityTheory Set Classical InformationTheory
open scoped RealInnerProductSpace ENNReal BigOperators

namespace SqrtDiffusion.RhoJ.ExpG
open SqrtDiffusion.Algorithm.DirectApprox
variable {ϑ : ℝ}
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Predictor SqrtDiffusion.DirRes
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.RetainedAssembly
universe u

section Disp

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {N : ℕ} (hN : 0 < N) {b d1 h L Cstar cρ s : ℝ}
variable (p : CoarseTrajectoryScale ϑ (N + 1) b d1 h L Cstar)

include p in
/-- **The displacement of the computed iterates from the exact-score iterates, from the induction output for `K` rounds.** -/
theorem dirKL_displacement_of_rounds (hC : 32 ≤ Cstar) (hc0 : 0 ≤ cρ) (hc1 : cρ ≤ ((N + 1 : ℕ) : ℝ) / 20)
    (Ec εn : ℝ) (hεn : 0 ≤ εn) (hEcn : Ec ≤ εn) (hh2 : h ≤ 1 / 2) (K : ℕ) (z mhat : EuclideanSpace ℝ ι)
    (F : ℕ → ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (prev : ℕ → ℝ → EuclideanSpace ℝ ι)
    (hprev0 : prev 0 = directEulerCurve s z mhat)
    (hprevS : ∀ k, prev (k + 1) = directCoarseUpdate (by omega : 2 ≤ N + 1) s h z mhat (F k) (prev k))
    (hr : DirKLRoundsOut ϑ prior hN b d1 h L Cstar cρ s Ec εn K z mhat F prev)
    (hcache : ‖mhat - Channel.posteriorMean prior s z‖ ≤ Ec) (hEc : h ^ 2 * Ec ^ 2 ≤ 1 / b ^ 3)
    {c Kn R' : ℝ} (hc : 0 < c) (hcn : c ≤ (ϑ / 90))
    (hKn : 3 * (((2 * ϑ / 15)) * (1 / 2 * Ec ^ 2) + Real.log 4 +
      retainedTrajCCBudget ϑ (12 * L) (16 * d1) (coarseTrajectoryQ (N + 1) b)
        (coarseTrajectoryDelta (N + 1) b h L Cstar) Ec) +
      (Ec + 4 * dirWireDataBound N b L Ec εn * h) ^ 2 ≤ Kn)
    (hd1 : 1 ≤ d1) (ht : directCoarseStartup (N + 1) h ≤ eulerTiltCommonRadius (ϑ) / (16 * d1))
    (hΔ : (Real.exp (directCoarseStartup (N + 1) h) - 1) * Ec ≤ eulerTiltCommonRadius (ϑ) / Real.sqrt (16 * d1))
    (hK1 : 1 ≤ Kn) (hR : 0 ≤ R') (hKR : Kn ≤ R' ^ 2)
    (hradius : Kn + 1 + Real.log (4 / c) ≤ c * R' ^ 2 / 2)
    (hD : 56 / 3 * h * εn * R' ≤ min (Real.log 2) (eulerTiltCommonRadius c))
    (hDq : (56 / 3 * h * εn) ^ 2 / c ≤ 1)
    (hκ : 4 * h * (3 * max 1 (632 * (12 * L))) ≤ 1 / 4) :
    ∀ k ≤ K, ∀ u ∈ Icc s (s + h),
      ‖prev k u - directCoarsePicard (by omega : 2 ≤ N + 1) s h z (Channel.posteriorMean prior s z)
        (Channel.posteriorMean prior) k u‖ ≤ 56 / 3 * h * εn := by
  have hEc0 : 0 ≤ Ec := (norm_nonneg _).trans hcache
  have hKn' : 3 * (((2 * ϑ / 15)) * (1 / 2 * Ec ^ 2) + Real.log 4 +
      retainedTrajCCBudget ϑ (12 * L) (16 * d1) (coarseTrajectoryQ (N + 1) b)
        (coarseTrajectoryDelta (N + 1) b h L Cstar) Ec) + Ec ^ 2 ≤ Kn := by
    have hB0 : 0 ≤ dirWireDataBound N b L Ec εn := by
      unfold dirWireDataBound
      have := Real.sqrt_nonneg (128 * interpolationRemainderConstant 2 * coarseTrajectoryQ (N + 1) b * (12 * L))
      linarith
    have : Ec ^ 2 ≤ (Ec + 4 * dirWireDataBound N b L Ec εn * h) ^ 2 := by
      have : 0 ≤ 4 * dirWireDataBound N b L Ec εn * h := by
        have hh0 : 0 ≤ h := p.step_pos.le
        positivity
      nlinarith
    linarith
  have hstartup := dirKL_startup_cert_T0 prior hN p hC hc0 hc1 Ec z mhat F prev hprev0 hprevS (hr.1 0 (Nat.zero_le _))
    hcache hEc hd1 ht hΔ (c := c) (Kn := Kn) hcn hKn'
  exact (dirKL_displacement prior hN p hC hc0 hc1 Ec εn hεn hEcn hh2 K z mhat F prev hprev0 hprevS hr hcache hEc hc hcn hKn
    (fun kk _ => hstartup kk) hK1 hR hKR hradius hD hDq hκ).1

end Disp

section PrevDisp

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- **The scalar hypotheses of `dirKL_displacement`** (the startup margins of the schedule, the guards of `lem:shift` at `D = (56/3) h ε_n`): the data of
`dirKLAsm_certificates` item 4 other than the chain `DirKLChain`. -/
structure DirKLDispHyp {N : ℕ} (ϑ b d1 h : ℝ) (P : DirApproxParams) (kn : DirKLNodeConsts) (Ec εn R' : ℝ) : Prop where
  hEcn : Ec ≤ εn
  hh2 : h ≤ 1 / 2
  hd1 : 1 ≤ d1
  ht : directCoarseStartup (N + 1) h ≤ eulerTiltCommonRadius ϑ / (16 * d1)
  hΔ : (Real.exp (directCoarseStartup (N + 1) h) - 1) * Ec ≤ eulerTiltCommonRadius ϑ / Real.sqrt (16 * d1)
  hK1 : 1 ≤ kn.K
  hR : 0 ≤ R'
  hKR : kn.K ≤ R' ^ 2
  hradius : kn.K + 1 + Real.log (4 / kn.c) ≤ kn.c * R' ^ 2 / 2
  hD : 56 / 3 * h * εn * R' ≤ min (Real.log 2) (eulerTiltCommonRadius kn.c)
  hDq : (56 / 3 * h * εn) ^ 2 / kn.c ≤ 1
  hκL : 4 * h * (3 * max 1 (632 * (12 * P.L))) ≤ 1 / 4

/-- **The computed iterates `dirKLPrev` are within `(56/3) h ε_n` of the exact-score iterates**, for `k ≤ K`, from the induction output for `K` rounds. -/
theorem dirKL_prev_displacement {N : ℕ} (hN : 0 < N) {b d1 h cρ s εn R' : ℝ} (P : DirApproxParams) (hJ : 2 ≤ P.J)
    (k : DirKLConsts) (kn : DirKLNodeConsts) (Ec : ℝ) (kl : DirKLKLParams)
    (C : DirKLChain (N := N) ϑ b d1 h cρ P k kn Ec εn kl) (Dh : DirKLDispHyp (N := N) ϑ b d1 h P kn Ec εn R')
    (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (z : EuclideanSpace ℝ ι) (sd : DirApproxV3KLSeeds P ι)
    (K : ℕ)
    (hr : DirKLRoundsOut ϑ prior hN b d1 h P.L P.Cstar cρ s Ec εn K z (dirApproxV3Cache score s z)
      (dirKLRowField P hJ s h score z sd) (dirKLPrev P hJ s h score z sd))
    (hcache : ‖dirApproxV3Cache score s z - Channel.posteriorMean prior s z‖ ≤ Ec) :
    ∀ k' ≤ K, ∀ u ∈ Icc s (s + h),
      ‖dirKLPrev P hJ s h score z sd k' u -
        directCoarsePicard hJ s h z (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) k' u‖ ≤
      56 / 3 * h * εn := by
  have hPJ := C.hPJ
  have p := C.p
  have hC := C.hC
  have hc0 := C.hc0
  have hc1 := C.hc1
  have hEc := C.hEc
  have hεn := C.hεn
  have hKn := C.hKn
  have hcn := C.hcn
  have hcn0 := C.hcn0
  set cache := dirApproxV3Cache score s z with hcache_def
  obtain ⟨J0, Jc, Kp, Nv, a, Cs, ρ0, L', κm, ℓ, κx, ε, κr⟩ := P
  dsimp only at hPJ
  subst hPJ
  expose_names
  dsimp only at p hC hEc hKn hr hJ ⊢
  exact dirKL_displacement_of_rounds prior hN p hC hc0 hc1 Ec εn hεn Dh.hEcn Dh.hh2 K z cache
    (dirKLRowField _ hJ s h score z sd) (dirKLPrev _ hJ s h score z sd) rfl (fun kk => rfl) hr hcache hEc hcn0 hcn hKn
    Dh.hd1 Dh.ht Dh.hΔ Dh.hK1 Dh.hR Dh.hKR Dh.hradius Dh.hD Dh.hDq Dh.hκL

end PrevDisp

section AuxDisp

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {N : ℕ} (hN : 0 < N) {b d1 h L Cstar cρ s : ℝ}
variable (p : CoarseTrajectoryScale ϑ (N + 1) b d1 h L Cstar)

include p in
/-- **The displacement of the auxiliary points of round `K` from their exact-score counterparts** (`dirDom_coarse_aux_displacement`), from the induction output for
`K` rounds and the nodal errors `≤ ε_n` of round `K`: the computed auxiliary point (computed cache, computed nodal data of round `K`) is within
`(6 + 10 C_* e^{c_ρ} J²) h ε_n` of the one formed with the exact cache and the exact nodal data of the exact-score iterate. -/
theorem dirKL_aux_displacement_of_rounds (hC : 32 ≤ Cstar) (hc0 : 0 ≤ cρ) (hc1 : cρ ≤ ((N + 1 : ℕ) : ℝ) / 20)
    (Ec εn : ℝ) (hεn : 0 ≤ εn) (hEcn : Ec ≤ εn) (hh6 : h ≤ 1 / 6) (K : ℕ) (z mhat : EuclideanSpace ℝ ι)
    (F : ℕ → ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (prev : ℕ → ℝ → EuclideanSpace ℝ ι)
    (hprev0 : prev 0 = directEulerCurve s z mhat)
    (hprevS : ∀ k, prev (k + 1) = directCoarseUpdate (by omega : 2 ≤ N + 1) s h z mhat (F k) (prev k))
    (hr : DirKLRoundsOut ϑ prior hN b d1 h L Cstar cρ s Ec εn K z mhat F prev)
    (hcache : ‖mhat - Channel.posteriorMean prior s z‖ ≤ Ec) (hEc : h ^ 2 * Ec ^ 2 ≤ 1 / b ^ 3)
    (hestK : ∀ q j' : Fin (N + 1), dirWireNodeErr prior hN s h (F K) (prev K) q j' ≤ εn)
    {c Kn R' : ℝ} (hc : 0 < c) (hcn : c ≤ (ϑ / 90))
    (hKn : 3 * (((2 * ϑ / 15)) * (1 / 2 * Ec ^ 2) + Real.log 4 +
      retainedTrajCCBudget ϑ (12 * L) (16 * d1) (coarseTrajectoryQ (N + 1) b)
        (coarseTrajectoryDelta (N + 1) b h L Cstar) Ec) +
      (Ec + 4 * dirWireDataBound N b L Ec εn * h) ^ 2 ≤ Kn)
    (hd1 : 1 ≤ d1) (ht : directCoarseStartup (N + 1) h ≤ eulerTiltCommonRadius (ϑ) / (16 * d1))
    (hΔ : (Real.exp (directCoarseStartup (N + 1) h) - 1) * Ec ≤ eulerTiltCommonRadius (ϑ) / Real.sqrt (16 * d1))
    (hK1 : 1 ≤ Kn) (hR : 0 ≤ R') (hKR : Kn ≤ R' ^ 2)
    (hradius : Kn + 1 + Real.log (4 / c) ≤ c * R' ^ 2 / 2)
    (hD : 56 / 3 * h * εn * R' ≤ min (Real.log 2) (eulerTiltCommonRadius c))
    (hDq : (56 / 3 * h * εn) ^ 2 / c ≤ 1)
    (hκ : 4 * h * (3 * max 1 (632 * (12 * L))) ≤ 1 / 4) (a : HullIndex (N + 1)) :
    ‖dirApproxAuxPoint (N + 1) s h Cstar (rhoJ cρ (N + 1)) z mhat
          (dirApproxCoefficient (directCoarseSamples (by omega : 2 ≤ N + 1) s h mhat (F K) (prev K))) a -
        dirApproxAuxPoint (N + 1) s h Cstar (rhoJ cρ (N + 1)) z (Channel.posteriorMean prior s z)
          (dirApproxCoefficient (directCoarseSamples (by omega : 2 ≤ N + 1) s h (Channel.posteriorMean prior s z)
            (Channel.posteriorMean prior)
            (directCoarsePicard (by omega : 2 ≤ N + 1) s h z (Channel.posteriorMean prior s z)
              (Channel.posteriorMean prior) K))) a‖ ≤
      (6 + 10 * Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2) * h * εn := by
  have hh : 0 < h := p.step_pos
  have hJ : 2 ≤ N + 1 := by omega
  have hEc0 : 0 ≤ Ec := (norm_nonneg _).trans hcache
  have hKn' : 3 * (((2 * ϑ / 15)) * (1 / 2 * Ec ^ 2) + Real.log 4 +
      retainedTrajCCBudget ϑ (12 * L) (16 * d1) (coarseTrajectoryQ (N + 1) b)
        (coarseTrajectoryDelta (N + 1) b h L Cstar) Ec) + Ec ^ 2 ≤ Kn := by
    have hB0 : 0 ≤ dirWireDataBound N b L Ec εn := by
      unfold dirWireDataBound
      have := Real.sqrt_nonneg (128 * interpolationRemainderConstant 2 * coarseTrajectoryQ (N + 1) b * (12 * L))
      linarith
    have : Ec ^ 2 ≤ (Ec + 4 * dirWireDataBound N b L Ec εn * h) ^ 2 := by
      have : 0 ≤ 4 * dirWireDataBound N b L Ec εn * h := by positivity
      nlinarith
    linarith
  have hstartup := dirKL_startup_cert_T0 prior hN p hC hc0 hc1 Ec z mhat F prev hprev0 hprevS (hr.1 0 (Nat.zero_le _))
    hcache hEc hd1 ht hΔ (c := c) (Kn := Kn) hcn hKn'
  have hcert := dirKL_cert_all prior hN p hC hc0 hc1 Ec εn K z mhat F prev hprev0 hprevS hr hεn hcache hEc hcn hKn
    (fun kk _ => hstartup kk)
  have hprev : ∀ k, prev k = dirApproxRowsCurve hJ s h z mhat F k := by
    intro k
    induction k with
    | zero => rw [hprev0]; rfl
    | succ k ih => rw [hprevS k, dirApproxRowsCurve_succ, ih]
  have hpic : ∀ k, dirApproxCoarsePicard hJ s h z mhat F k = prev k := by
    intro k
    rw [dirApproxCoarsePicard_eq_rowsCurve, hprev k]
  have hcert' : ∀ k < K + 1, ∀ u ∈ Icc s (s + h),
      PosteriorExpMoment prior u (dirApproxCoarsePicard hJ s h z mhat F k u) c Kn ∧
      Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u
        (dirApproxCoarsePicard hJ s h z mhat F k u))) ≤ 632 * (12 * L) := by
    intro k hk u hu
    rw [hpic k]
    exact hcert k (by omega) u hu
  have hest' : ∀ k < K + 1, ∀ i j : Fin (N + 1),
      ‖F k (directCoarseNode hJ s h (i, j)) (dirApproxCoarsePicard hJ s h z mhat F k (directCoarseNode hJ s h (i, j))) -
        Channel.posteriorMean prior (directCoarseNode hJ s h (i, j))
          (dirApproxCoarsePicard hJ s h z mhat F k (directCoarseNode hJ s h (i, j)))‖ ≤ εn := by
    intro k hk i j
    rw [hpic k]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | rfl
    · exact hr.2.1 k hk' i j
    · exact hestK i j
  have hm : ‖mhat - Channel.posteriorMean prior s z‖ ≤ εn := hcache.trans hEcn
  have haux := dirDom_coarse_aux_displacement prior hN hJ s hh z mhat F (le_trans (by norm_num) hC) hc0 hεn hh6 hm (K + 1) hest' hcert'
    hc hK1 hR hKR hradius hD hDq hκ K (Nat.lt_succ_self K) a
  rw [hpic K] at haux
  exact haux

end AuxDisp

end SqrtDiffusion.RhoJ.ExpG

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Predictor SqrtDiffusion.DirRes
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.RetainedAssembly
open SqrtDiffusion.RhoJ.ExpG (DirKLChain DirKLDispHyp)
universe u

section NodeDisp

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {P : DirApproxParams} {hJ : 2 ≤ P.J} {hNv : 0 < P.Nval} {s h : ℝ}
  {score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {k : DirKLConsts} {kn kv : DirKLNodeConsts} {Ec : ℝ}
  {kl : DirKLKLParams} {d1 : ℝ}

/-- **The nominal point of a retained Picard node is within `(56/3) h ε_n` of its exact-score counterpart** `Z^{[k],⋆}_u(z)`
(`canonicalCoarsePicard … k u`), and the exact counterpart is within `(56/3) h ε_n + 4 B h + (e^{3h} - 1) E_c` of `z + (e^{u-s} - 1) m_s(z)`.  Both are deterministic
consequences of the retention at the node: the induction output for the rounds `< k` (`dirKLGood_rounds_prefix`), the point form of the node
(`dirKLGood_node_point_form`) and the displacement `dirKL_prev_displacement`. -/
theorem dirKL_node_dist_retained {ϑ : ℝ} {N : ℕ} (hN : 0 < N) {b cρ εn R' : ℝ}
    (C : DirKLChain (N := N) ϑ b d1 h cρ P k kn Ec εn kl) (Dh : DirKLDispHyp (N := N) ϑ b d1 h P kn Ec εn R')
    {q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι} (kk : Fin P.K) (i j : Fin P.J)
    (hns : ¬ (i.val ≠ 0 ∧ j.val = 0))
    (hret : q ∈ dirKLAsmRetained prior P hJ hNv s h score k kn kv Ec kl (.node kk i j)) :
    ‖dirKLNodeNominal P hJ s h score q.1 (dirApproxV3KLToSeeds q.2) kk i j -
        canonicalCoarsePicard prior hJ s h kk.val (coarseNode hJ s h i j) q.1‖ ≤ 56 / 3 * h * εn ∧
      ‖canonicalCoarsePicard prior hJ s h kk.val (coarseNode hJ s h i j) q.1 -
          (q.1 + (Real.exp (coarseNode hJ s h i j - s) - 1) • Channel.posteriorMean prior s q.1)‖ ≤
        56 / 3 * h * εn + 4 * dirWireDataBound N b P.L Ec εn * h + (Real.exp (3 * h) - 1) * Ec := by
  have hh : 0 < h := C.p.step_pos
  have hcache := dirKLGood_retained_cache prior hret (dirKLGood_cache_lt_node kk i j)
  have hEc0 : 0 ≤ Ec := (norm_nonneg _).trans hcache
  have hr := SqrtDiffusion.RhoJ.ExpG.dirKLGood_rounds_prefix prior hN P C.hPJ hJ hNv C.p C.hC C.hc0 C.hc1 C.hρ C.hκ
    score k kn kv Ec εn kl C.hstart_exp C.hexp_chain C.hκn C.hcn0 C.hcn kk.val kk.2.le q
    (fun τ hτ => dirKLGood_retained_before prior hret (dirKLPre_lt_node τ hτ kk rfl i j))
    (fun τ hτ => dirKLGood_retained_decision prior hret (dirKLPre_lt_node τ hτ kk rfl i j))
    C.hEc C.hδ C.hrate C.hεn C.hKn C.hεnB
  have hdisp := SqrtDiffusion.RhoJ.ExpG.dirKL_prev_displacement prior hN P hJ k kn Ec kl C Dh score q.1
    (dirApproxV3KLToSeeds q.2) kk.val hr hcache
  obtain ⟨Δ', hpt, hΔ, hτ0, hτh⟩ := SqrtDiffusion.RhoJ.ExpG.dirKLGood_node_point_form hN P hJ kn k Ec εn kl C score
    q.1 (dirApproxV3KLToSeeds q.2) kk.val i j hns (dirKLGood_dataBound_nonneg C hEc0)
    (fun j' hj' q' j'' => hr.2.2 j' (by omega) q' j'')
  have hid := dirKL_node_identification (hJ := hJ) (s := s) (score := score) (z := q.1)
    (sd := dirApproxV3KLToSeeds q.2) hh kk i j
  rw [dirApproxOwner_of_unshared i j hns] at hid
  obtain ⟨-, hx, -⟩ := hid
  obtain ⟨hn1, hn2⟩ := dirApproxCoarseNode_mem' P s h hJ hh i j
  have hA := hdisp kk.val le_rfl (coarseNode hJ s h i j) ⟨hn1, hn2⟩
  have hA' : ‖dirKLNodeNominal P hJ s h score q.1 (dirApproxV3KLToSeeds q.2) kk i j -
      canonicalCoarsePicard prior hJ s h kk.val (coarseNode hJ s h i j) q.1‖ ≤ 56 / 3 * h * εn := by
    rw [hx]; exact hA
  refine ⟨hA', ?_⟩
  have hE : Real.exp (coarseNode hJ s h i j - s) ≤ Real.exp (3 * h) := Real.exp_le_exp.mpr (by linarith)
  have hE1 : 0 ≤ Real.exp (coarseNode hJ s h i j - s) - 1 := by
    have := Real.one_le_exp (show 0 ≤ coarseNode hJ s h i j - s by linarith)
    linarith
  have hsplit : canonicalCoarsePicard prior hJ s h kk.val (coarseNode hJ s h i j) q.1 -
      (q.1 + (Real.exp (coarseNode hJ s h i j - s) - 1) • Channel.posteriorMean prior s q.1) =
      (canonicalCoarsePicard prior hJ s h kk.val (coarseNode hJ s h i j) q.1 -
        dirKLNodeNominal P hJ s h score q.1 (dirApproxV3KLToSeeds q.2) kk i j) + Δ' +
      (Real.exp (coarseNode hJ s h i j - s) - 1) •
        (dirApproxV3Cache score s q.1 - Channel.posteriorMean prior s q.1) := by
    rw [hpt]; module
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ hΔ)) ?_)
  · rw [norm_sub_rev]; exact hA'
  · rw [norm_smul, Real.norm_of_nonneg hE1]
    exact mul_le_mul (by linarith) hcache (norm_nonneg _) (by
      have := Real.one_le_exp (show 0 ≤ 3 * h by linarith)
      linarith)

/-- **The nominal point of a retained validation node is within `(56/3) h ε_n` of the exact-score candidate** `Z^{[K_Pic],⋆}_u(z)`, which is within
`(56/3) h ε_n + 4 B h + (e^{3h} - 1) E_c` of `z + (e^{u-s} - 1) m_s(z)`. -/
theorem dirKL_val_dist_retained {ϑ : ℝ} {N : ℕ} (hN : 0 < N) {b cρ εn R' : ℝ}
    (C : DirKLChain (N := N) ϑ b d1 h cρ P k kn Ec εn kl) (Dh : DirKLDispHyp (N := N) ϑ b d1 h P kn Ec εn R')
    {q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι} (i : Fin P.J) (j : Fin (P.Nval + 1))
    (hret : q ∈ dirKLAsmRetained prior P hJ hNv s h score k kn kv Ec kl (.validation i j)) :
    ‖dirKLValNominal P hJ hNv s h score q.1 (dirApproxV3KLToSeeds q.2) i j -
        canonicalCoarsePicard prior hJ s h P.K (dirApproxValNode hNv s h i j) q.1‖ ≤ 56 / 3 * h * εn ∧
      ‖canonicalCoarsePicard prior hJ s h P.K (dirApproxValNode hNv s h i j) q.1 -
          (q.1 + (Real.exp (dirApproxValNode hNv s h i j - s) - 1) • Channel.posteriorMean prior s q.1)‖ ≤
        56 / 3 * h * εn + 4 * dirWireDataBound N b P.L Ec εn * h + (Real.exp (3 * h) - 1) * Ec := by
  have hh : 0 < h := C.p.step_pos
  have hcache := dirKLGood_retained_cache prior hret (dirKLGood_cache_lt_validation i j)
  have hEc0 : 0 ≤ Ec := (norm_nonneg _).trans hcache
  have hr := SqrtDiffusion.RhoJ.ExpG.dirKLGood_rounds_prefix prior hN P C.hPJ hJ hNv C.p C.hC C.hc0 C.hc1 C.hρ C.hκ
    score k kn kv Ec εn kl C.hstart_exp C.hexp_chain C.hκn C.hcn0 C.hcn P.K le_rfl q
    (fun τ hτ => dirKLGood_retained_before prior hret (dirKLPre_lt_validation τ hτ i j))
    (fun τ hτ => dirKLGood_retained_decision prior hret (dirKLPre_lt_validation τ hτ i j))
    C.hEc C.hδ C.hrate C.hεn C.hKn C.hεnB
  have hdisp := SqrtDiffusion.RhoJ.ExpG.dirKL_prev_displacement prior hN P hJ k kn Ec kl C Dh score q.1
    (dirApproxV3KLToSeeds q.2) P.K hr hcache
  obtain ⟨Δ', hpt, hΔ, hτ0, hτh⟩ := SqrtDiffusion.RhoJ.ExpG.dirKLGood_val_point_form hN P hJ hNv kn k Ec εn kl C score
    q.1 (dirApproxV3KLToSeeds q.2) i j (dirKLGood_dataBound_nonneg C hEc0)
    (fun j' hj' q' j'' => hr.2.2 j' (by omega) q' j'')
  have hx : dirKLValNominal P hJ hNv s h score q.1 (dirApproxV3KLToSeeds q.2) i j =
      dirKLPrev P hJ s h score q.1 (dirApproxV3KLToSeeds q.2) P.K (dirApproxValNode hNv s h i j) := by
    unfold dirKLValNominal dirApproxValPoint
    exact congrFun (dirKL_storedBefore_eval (sd := dirApproxV3KLToSeeds q.2) hh P.K) _
  obtain ⟨hn1, hn2⟩ := dirApproxValNode_mem P hNv s h hJ hh i j
  have hA := hdisp P.K le_rfl (dirApproxValNode hNv s h i j) ⟨hn1, hn2⟩
  have hA' : ‖dirKLValNominal P hJ hNv s h score q.1 (dirApproxV3KLToSeeds q.2) i j -
      canonicalCoarsePicard prior hJ s h P.K (dirApproxValNode hNv s h i j) q.1‖ ≤ 56 / 3 * h * εn := by
    rw [hx]; exact hA
  refine ⟨hA', ?_⟩
  have hE : Real.exp (dirApproxValNode hNv s h i j - s) ≤ Real.exp (3 * h) := Real.exp_le_exp.mpr (by linarith)
  have hE1 : 0 ≤ Real.exp (dirApproxValNode hNv s h i j - s) - 1 := by
    have := Real.one_le_exp (show 0 ≤ dirApproxValNode hNv s h i j - s by linarith)
    linarith
  have hsplit : canonicalCoarsePicard prior hJ s h P.K (dirApproxValNode hNv s h i j) q.1 -
      (q.1 + (Real.exp (dirApproxValNode hNv s h i j - s) - 1) • Channel.posteriorMean prior s q.1) =
      (canonicalCoarsePicard prior hJ s h P.K (dirApproxValNode hNv s h i j) q.1 -
        dirKLValNominal P hJ hNv s h score q.1 (dirApproxV3KLToSeeds q.2) i j) + Δ' +
      (Real.exp (dirApproxValNode hNv s h i j - s) - 1) •
        (dirApproxV3Cache score s q.1 - Channel.posteriorMean prior s q.1) := by
    rw [hpt]; module
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ hΔ)) ?_)
  · rw [norm_sub_rev]; exact hA'
  · rw [norm_smul, Real.norm_of_nonneg hE1]
    exact mul_le_mul (by linarith) hcache (norm_nonneg _) (by
      have := Real.one_le_exp (show 0 ≤ 3 * h by linarith)
      linarith)

end NodeDisp

end SqrtDiffusion.Algorithm.DirectApprox

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Predictor SqrtDiffusion.DirRes
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.RetainedAssembly
open SqrtDiffusion.RhoJ.ExpG (DirKLChain DirKLDispHyp)
universe u

section AuxRetained

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {P : DirApproxParams} {hJ : 2 ≤ P.J} {hNv : 0 < P.Nval} {s h : ℝ}
  {score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {k : DirKLConsts} {kn kv : DirKLNodeConsts} {Ec : ℝ}
  {kl : DirKLKLParams} {d1 : ℝ}

/-- **The generic displacement of an auxiliary point of round `K` from the exact potential point**, assembled in the destructured program form:
`dirApproxV3VAuxPoint` is `directComputedAuxPoint` of the coefficients of the nodal data of round `K` (`dirKL_roundData_eq`), the exact counterpart is
`RhoJ.coarsePotentialPoint` (`dirDom_exactAux_eq_potential`). -/
theorem dirKL_aux_dist_of_rounds {ϑ : ℝ} {N : ℕ} (hN : 0 < N) {b cρ εn R' : ℝ}
    (C : DirKLChain (N := N) ϑ b d1 h cρ P k kn Ec εn kl) (Dh : DirKLDispHyp (N := N) ϑ b d1 h P kn Ec εn R')
    [RhoJ.RhoJOK P.J cρ] (hKJ : P.K ≤ P.J) (hh6 : h ≤ 1 / 6)
    (z : EuclideanSpace ℝ ι) (sd : DirApproxV3KLSeeds P ι) (kk : Fin P.K) (pt : Posterior.HullIndex P.J)
    (hr : SqrtDiffusion.RhoJ.ExpG.DirKLRoundsOut ϑ prior hN b d1 h P.L P.Cstar cρ s Ec εn kk.val z
      (dirApproxV3Cache score s z) (dirKLRowField P hJ s h score z sd) (dirKLPrev P hJ s h score z sd))
    (hcache : ‖dirApproxV3Cache score s z - Channel.posteriorMean prior s z‖ ≤ Ec)
    (hestK : ∀ q j' : Fin (N + 1), dirWireNodeErr prior hN s h (dirKLRowField P hJ s h score z sd kk)
      (dirKLPrev P hJ s h score z sd kk) q j' ≤ εn) :
    ‖dirApproxV3VAuxPoint P hJ s h score z sd.toV3 kk pt -
      RhoJ.coarsePotentialPoint cρ hJ prior s h P.Cstar z (⟨kk.val, lt_of_lt_of_le kk.2 hKJ⟩, pt)‖ ≤
      (6 + 10 * P.Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2) * h * εn := by
  have hh : 0 < h := C.p.step_pos
  have hPJ := C.hPJ
  have hρ := C.hρ
  have p := C.p
  have hC := C.hC
  have hc0 := C.hc0
  have hc1 := C.hc1
  have hEc := C.hEc
  have hεn := C.hεn
  have hKn := C.hKn
  have hcn := C.hcn
  have hcn0 := C.hcn0
  have hkk := kk.2
  set cache := dirApproxV3Cache score s z with hcache_def
  obtain ⟨J0, Jc, Kp, Nv, a, Cs, ρ0, L', κm, ℓ, κx, ε, κr⟩ := P
  dsimp only at hPJ
  subst hPJ
  expose_names
  dsimp only at p hC hEc hKn hr hJ hρ hKJ ⊢
  subst hρ
  have hd := SqrtDiffusion.RhoJ.ExpG.dirKL_aux_displacement_of_rounds prior hN p hC hc0 hc1 Ec εn hεn Dh.hEcn hh6 kk.val z cache
    (dirKLRowField _ hJ s h score z sd) (dirKLPrev _ hJ s h score z sd) rfl (fun kk => rfl) hr hcache hEc hestK hcn0 hcn hKn
    Dh.hd1 Dh.ht Dh.hΔ Dh.hK1 Dh.hR Dh.hKR Dh.hradius Dh.hD Dh.hDq Dh.hκL pt
  have hcoef : ∀ (values : CoarseArray (N + 1) ι), coarseCoefficient hJ values = dirApproxCoefficient values := by
    intro values
    funext i r
    exact (dirApproxCoefficient_eq_coarseCoefficient hJ values i r).symm
  have hcomp : ∀ (m : EuclideanSpace ℝ ι) (d : Fin (N + 1) → Fin (N + 1) → EuclideanSpace ℝ ι),
      dirApproxAuxPoint (N + 1) s h Cs (rhoJ cρ (N + 1)) z m d pt =
        directComputedAuxPoint (N + 1) h Cs (rhoJ cρ (N + 1)) z m d pt := by
    intro m d
    unfold dirApproxAuxPoint directComputedAuxPoint directEulerCurve
    simp
  have e1 : dirApproxV3VAuxPoint _ hJ s h score z sd.toV3 kk pt =
      dirApproxAuxPoint (N + 1) s h Cs (rhoJ cρ (N + 1)) z cache
        (dirApproxCoefficient (directCoarseSamples hJ s h cache (dirKLRowField _ hJ s h score z sd kk)
          (dirKLPrev _ hJ s h score z sd kk))) pt := by
    unfold dirApproxV3VAuxPoint
    rw [dirApproxAuxQueryPoint_eq_directComputed, dirKL_roundData_eq hh kk.val, hcomp, hcoef]
  have e2 := dirDom_exactAux_eq_potential prior hJ s (h := h) z (cρ := cρ) Cs ⟨kk.val, lt_of_lt_of_le kk.2 hKJ⟩ pt
  rw [e1, ← e2]
  exact hd

/-- **The nominal point of a retained auxiliary slot is within `(6 + 10 C_* e^{c_ρ} J²) h ε_n` of its exact-score counterpart** `coarsePotentialPoint` (the point of
`RhoGood.aux`), and the exact counterpart is within `(6 + 10 C_* e^{c_ρ} J²) h ε_n + 2 C_* e^{c_ρ} J² h B + (e^{3h} - 1) E_c` of `z + (e^{3h} - 1) m_s(z)`. -/
theorem dirKL_aux_dist_retained {ϑ : ℝ} {N : ℕ} (hN : 0 < N) {b cρ εn R' : ℝ}
    (C : DirKLChain (N := N) ϑ b d1 h cρ P k kn Ec εn kl) (Dh : DirKLDispHyp (N := N) ϑ b d1 h P kn Ec εn R')
    [RhoJ.RhoJOK P.J cρ] (hKJ : P.K ≤ P.J) (hh6 : h ≤ 1 / 6)
    {q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι} (kk : Fin P.K) (pt : Posterior.HullIndex P.J)
    (hret : q ∈ dirKLAsmRetained prior P hJ hNv s h score k kn kv Ec kl (.auxCov kk pt)) :
    ‖dirApproxV3VAuxPoint P hJ s h score q.1 (dirApproxV3KLToSeeds q.2).toV3 kk pt -
      RhoJ.coarsePotentialPoint cρ hJ prior s h P.Cstar q.1 (⟨kk.val, lt_of_lt_of_le kk.2 hKJ⟩, pt)‖ ≤
      (6 + 10 * P.Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2) * h * εn ∧
    ‖RhoJ.coarsePotentialPoint cρ hJ prior s h P.Cstar q.1 (⟨kk.val, lt_of_lt_of_le kk.2 hKJ⟩, pt) -
        (q.1 + (Real.exp (3 * h) - 1) • Channel.posteriorMean prior s q.1)‖ ≤
      (6 + 10 * P.Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2) * h * εn +
        2 * P.Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2 * h * dirWireDataBound N b P.L Ec εn +
        (Real.exp (3 * h) - 1) * Ec := by
  have hh : 0 < h := C.p.step_pos
  have hcache := dirKLGood_retained_cache prior hret (dirKLGood_cache_lt_aux kk pt)
  have hEc0 : 0 ≤ Ec := (norm_nonneg _).trans hcache
  have hr := SqrtDiffusion.RhoJ.ExpG.dirKLGood_rounds_prefix prior hN P C.hPJ hJ hNv C.p C.hC C.hc0 C.hc1 C.hρ C.hκ
    score k kn kv Ec εn kl C.hstart_exp C.hexp_chain C.hκn C.hcn0 C.hcn kk.val kk.2.le q
    (fun τ hτ => dirKLGood_retained_before prior hret (dirKLPre_lt_aux τ hτ kk rfl pt))
    (fun τ hτ => dirKLGood_retained_decision prior hret (dirKLPre_lt_aux τ hτ kk rfl pt))
    C.hEc C.hδ C.hrate C.hεn C.hKn C.hεnB
  have herr := SqrtDiffusion.RhoJ.ExpG.dirKLGood_nodeErr_of_slots prior hN P hJ hNv kn kv k Ec εn kl C score q kk hcache
    (fun j hj => hr.1 j hj) (fun j hj => hr.2.1 j hj)
    (fun i j _ => dirKLGood_retained_before prior hret (dirKLGood_node_lt_aux kk i j pt))
  obtain ⟨Δ', hpt, hΔ⟩ := SqrtDiffusion.RhoJ.ExpG.dirKLGood_aux_point_form prior hN P hJ kn k Ec εn kl C score q.1
    (dirApproxV3KLToSeeds q.2) kk.val pt hcache (hr.1 kk.val le_rfl) herr
  have hA := dirKL_aux_dist_of_rounds prior hN C Dh hKJ hh6 q.1 (dirApproxV3KLToSeeds q.2) kk pt hr hcache herr
  refine ⟨hA, ?_⟩
  have hE1 : 0 ≤ Real.exp (3 * h) - 1 := by
    have := Real.one_le_exp (show 0 ≤ 3 * h by linarith)
    linarith
  have hsplit : RhoJ.coarsePotentialPoint cρ hJ prior s h P.Cstar q.1 (⟨kk.val, lt_of_lt_of_le kk.2 hKJ⟩, pt) -
      (q.1 + (Real.exp (3 * h) - 1) • Channel.posteriorMean prior s q.1) =
      (RhoJ.coarsePotentialPoint cρ hJ prior s h P.Cstar q.1 (⟨kk.val, lt_of_lt_of_le kk.2 hKJ⟩, pt) -
        dirApproxV3VAuxPoint P hJ s h score q.1 (dirApproxV3KLToSeeds q.2).toV3 kk pt) + Δ' +
      (Real.exp (3 * h) - 1) • (dirApproxV3Cache score s q.1 - Channel.posteriorMean prior s q.1) := by
    rw [hpt]; module
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ hΔ)) ?_)
  · rw [norm_sub_rev]; exact hA
  · rw [norm_smul, Real.norm_of_nonneg hE1]
    exact mul_le_mul le_rfl hcache (norm_nonneg _) hE1

end AuxRetained

end SqrtDiffusion.Algorithm.DirectApprox
