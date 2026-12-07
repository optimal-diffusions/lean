import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLGoodRounds

/-!
# The good event of the v3 KL assembly: the induction output from a prefix of good slots

`docs/implementation/T5-v3-good-event.md`.  `dirKL_rounds_of_good` (`ExpG`) needs `Good` at *every* slot.  Here the induction output
`DirKLRoundsOut ϑ … m` (the first `m ≤ K_Pic` rounds) is derived from the side conditions, the absence of a false decision and the acceptance at the
slots `DirKLPre m` only: the cache, the starting slot, the Euler slots, and the Picard node and auxiliary slots of the rounds `< m`.

* `DirKLPre m`: the slots read by the first `m` rounds;
* `dirKLGoodLoc`: the localization of the slot with, at the last Euler slot, only the forward moment at the look-ahead point (without `dirKLKLLocFull`);
* `dirKLGood_conclusion_slot`, `dirKLGood_KL_slot`: slot-wise forms of `dirKLAsm_conclusion_of_good`, `dirKLAsm_KL_of_good`;
* `dirKLGood_rounds_prefix` (namespace `RhoJ.ExpG`): the prefix form of `dirKL_rounds_of_good`.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
noncomputable section
open MeasureTheory ProbabilityTheory Set Classical InformationTheory
open scoped RealInnerProductSpace ENNReal BigOperators

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Predictor SqrtDiffusion.DirRes
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.RetainedAssembly
universe u

section Defs

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (k : DirKLConsts) (kl : DirKLKLParams)

/-- The slots read by the first `m` Picard rounds: the cache, the starting slot, the Euler slots, and the node and auxiliary slots of the rounds `< m`. -/
def DirKLPre (m : ℕ) : DirApproxV3KLSlot P → Prop
  | .cache => True
  | .startCov => True
  | .eulerCov _ => True
  | .node kk _ _ => kk.val < m
  | .auxCov kk _ => kk.val < m
  | .validation _ _ => False

local notation "Ω" => EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι

/-- **The localization of slot `σ` without the forward KL part**: `dirKLAsmLoc`, except that at the last Euler slot only the forward moment at the
look-ahead point is required (not `dirKLKLLocFull`, which contains the conclusion of the slot itself). -/
def dirKLGoodLoc : DirApproxV3KLSlot P → Set Ω
  | .eulerCov l => {q | PosteriorExpMoment prior (dirApproxV3KLTime P s h l.succ)
      (dirApproxV3KLPoint P h q.1 (dirApproxV3Cache score s q.1) l.succ) k.cf k.Kf}
  | σ => dirKLAsmLoc prior P hJ s h score k kl σ

/-- The localization is contained in the localization without the forward KL part. -/
theorem dirKLAsmLoc_subset_good (σ : DirApproxV3KLSlot P) :
    dirKLAsmLoc prior P hJ s h score k kl σ ⊆ dirKLGoodLoc prior P hJ s h score k kl σ := by
  cases σ with
  | eulerCov l => exact fun q hq => hq.1
  | cache => exact fun q hq => hq
  | startCov => exact fun q hq => hq
  | node _ _ _ => exact fun q hq => hq
  | auxCov _ _ => exact fun q hq => hq
  | validation _ _ => exact fun q hq => hq

end Defs

section Order

variable {P : DirApproxParams}

theorem dirKLGood_cache_lt_start : (.cache : DirApproxV3KLSlot P) < .startCov := by
  simp [dirApproxV3KL_lt_iff, dirApproxV3KLRank, dirApproxMkRank, Prod.Lex.toLex_lt_toLex]

theorem dirKLGood_cache_lt_euler (l : Fin (P.J + 1)) : (.cache : DirApproxV3KLSlot P) < .eulerCov l := by
  simp [dirApproxV3KL_lt_iff, dirApproxV3KLRank, dirApproxMkRank, Prod.Lex.toLex_lt_toLex]

theorem dirKLGood_start_lt_euler (l : Fin (P.J + 1)) : (.startCov : DirApproxV3KLSlot P) < .eulerCov l := by
  simp [dirApproxV3KL_lt_iff, dirApproxV3KLRank, dirApproxMkRank, Prod.Lex.toLex_lt_toLex]

theorem dirKLGood_euler_lt_euler {l l' : Fin (P.J + 1)} (h : l < l') :
    (.eulerCov l : DirApproxV3KLSlot P) < .eulerCov l' := by
  simp [dirApproxV3KL_lt_iff, dirApproxV3KLRank, dirApproxMkRank, Prod.Lex.toLex_lt_toLex, Fin.lt_def.1 h]

theorem dirKLGood_euler_lt_aux (l : Fin (P.J + 1)) (kk : Fin P.K) (p : Posterior.HullIndex P.J) :
    (.eulerCov l : DirApproxV3KLSlot P) < .auxCov kk p := by
  simp [dirApproxV3KL_lt_iff, dirApproxV3KLRank, dirApproxMkRank, Prod.Lex.toLex_lt_toLex]

theorem dirKLGood_euler_lt_validation (l : Fin (P.J + 1)) (i : Fin P.J) (j : Fin (P.Nval + 1)) :
    (.eulerCov l : DirApproxV3KLSlot P) < .validation i j := by
  simp [dirApproxV3KL_lt_iff, dirApproxV3KLRank, dirApproxMkRank, Prod.Lex.toLex_lt_toLex]

theorem dirKLGood_start_lt_validation (i : Fin P.J) (j : Fin (P.Nval + 1)) :
    (.startCov : DirApproxV3KLSlot P) < .validation i j := by
  simp [dirApproxV3KL_lt_iff, dirApproxV3KLRank, dirApproxMkRank, Prod.Lex.toLex_lt_toLex]

theorem dirKLGood_cache_lt_validation (i : Fin P.J) (j : Fin (P.Nval + 1)) :
    (.cache : DirApproxV3KLSlot P) < .validation i j := by
  simp [dirApproxV3KL_lt_iff, dirApproxV3KLRank, dirApproxMkRank, Prod.Lex.toLex_lt_toLex]

theorem dirKLGood_cache_lt_node (kk : Fin P.K) (i j : Fin P.J) :
    (.cache : DirApproxV3KLSlot P) < .node kk i j := by
  simp [dirApproxV3KL_lt_iff, dirApproxV3KLRank, dirApproxMkRank, Prod.Lex.toLex_lt_toLex]

theorem dirKLGood_start_lt_node (kk : Fin P.K) (i j : Fin P.J) :
    (.startCov : DirApproxV3KLSlot P) < .node kk i j := by
  simp [dirApproxV3KL_lt_iff, dirApproxV3KLRank, dirApproxMkRank, Prod.Lex.toLex_lt_toLex]

theorem dirKLGood_cache_lt_aux (kk : Fin P.K) (p : Posterior.HullIndex P.J) :
    (.cache : DirApproxV3KLSlot P) < .auxCov kk p := by
  simp [dirApproxV3KL_lt_iff, dirApproxV3KLRank, dirApproxMkRank, Prod.Lex.toLex_lt_toLex]

theorem dirKLGood_start_lt_aux (kk : Fin P.K) (p : Posterior.HullIndex P.J) :
    (.startCov : DirApproxV3KLSlot P) < .auxCov kk p := by
  simp [dirApproxV3KL_lt_iff, dirApproxV3KLRank, dirApproxMkRank, Prod.Lex.toLex_lt_toLex]

theorem dirKLGood_node_lt_node {j k : Fin P.K} (hjk : j < k) (a b c d : Fin P.J) :
    (.node j a b : DirApproxV3KLSlot P) < .node k c d := dirKL_node_lt_node hjk a b c d

theorem dirKLGood_node_lt_aux_of_lt {j k : Fin P.K} (hjk : j < k) (a b : Fin P.J) (p : Posterior.HullIndex P.J) :
    (.node j a b : DirApproxV3KLSlot P) < .auxCov k p := by
  simp [dirApproxV3KL_lt_iff, dirApproxV3KLRank, dirApproxMkRank, Prod.Lex.toLex_lt_toLex, hjk]

theorem dirKLGood_node_lt_aux (k : Fin P.K) (a b : Fin P.J) (p : Posterior.HullIndex P.J) :
    (.node k a b : DirApproxV3KLSlot P) < .auxCov k p := by
  simp [dirApproxV3KL_lt_iff, dirApproxV3KLRank, dirApproxMkRank, Prod.Lex.toLex_lt_toLex]

theorem dirKLGood_aux_lt_aux {j k : Fin P.K} (hjk : j < k) (p p' : Posterior.HullIndex P.J) :
    (.auxCov j p : DirApproxV3KLSlot P) < .auxCov k p' := by
  simp [dirApproxV3KL_lt_iff, dirApproxV3KLRank, dirApproxMkRank, Prod.Lex.toLex_lt_toLex, hjk]

theorem dirKLGood_aux_lt_node {j k : Fin P.K} (hjk : j < k) (p : Posterior.HullIndex P.J) (a b : Fin P.J) :
    (.auxCov j p : DirApproxV3KLSlot P) < .node k a b := by
  simp [dirApproxV3KL_lt_iff, dirApproxV3KLRank, dirApproxMkRank, Prod.Lex.toLex_lt_toLex, hjk]

theorem dirKLGood_node_lt_validation (k : Fin P.K) (a b : Fin P.J) (i : Fin P.J) (j : Fin (P.Nval + 1)) :
    (.node k a b : DirApproxV3KLSlot P) < .validation i j := dirKL_node_lt_validation k a b i j

theorem dirKLGood_aux_lt_validation (k : Fin P.K) (p : Posterior.HullIndex P.J) (i : Fin P.J) (j : Fin (P.Nval + 1)) :
    (.auxCov k p : DirApproxV3KLSlot P) < .validation i j := by
  simp [dirApproxV3KL_lt_iff, dirApproxV3KLRank, dirApproxMkRank, Prod.Lex.toLex_lt_toLex]

/-- Every slot read by the first `m` rounds precedes the node slots of round `m`. -/
theorem dirKLPre_lt_node {m : ℕ} (τ : DirApproxV3KLSlot P) (hτ : DirKLPre P m τ) (kk : Fin P.K) (hkk : kk.val = m)
    (i j : Fin P.J) : τ < .node kk i j := by
  cases τ with
  | cache => exact dirKLGood_cache_lt_node kk i j
  | startCov => exact dirKLGood_start_lt_node kk i j
  | eulerCov l => exact dirApproxV3KL_eulerCov_lt_node l kk i j
  | node jj a b => exact dirKL_node_lt_node (by simp only [DirKLPre] at hτ; exact Fin.lt_def.2 (by omega)) a b i j
  | auxCov jj p => exact dirKLGood_aux_lt_node (by simp only [DirKLPre] at hτ; exact Fin.lt_def.2 (by omega)) p i j
  | validation a b => exact absurd hτ (by simp [DirKLPre])

/-- Every slot read by the first `m` rounds precedes the auxiliary slots of round `m`. -/
theorem dirKLPre_lt_aux {m : ℕ} (τ : DirApproxV3KLSlot P) (hτ : DirKLPre P m τ) (kk : Fin P.K) (hkk : kk.val = m)
    (p : Posterior.HullIndex P.J) : τ < .auxCov kk p := by
  cases τ with
  | cache => exact dirKLGood_cache_lt_aux kk p
  | startCov => exact dirKLGood_start_lt_aux kk p
  | eulerCov l => exact dirKLGood_euler_lt_aux l kk p
  | node jj a b => exact dirKLGood_node_lt_aux_of_lt (by simp only [DirKLPre] at hτ; exact Fin.lt_def.2 (by omega)) a b p
  | auxCov jj p' => exact dirKLGood_aux_lt_aux (by simp only [DirKLPre] at hτ; exact Fin.lt_def.2 (by omega)) p' p
  | validation a b => exact absurd hτ (by simp [DirKLPre])

/-- Every slot read by all the rounds precedes every validation slot. -/
theorem dirKLPre_lt_validation (τ : DirApproxV3KLSlot P) (hτ : DirKLPre P P.K τ) (i : Fin P.J) (j : Fin (P.Nval + 1)) :
    τ < .validation i j := by
  cases τ with
  | cache => exact dirKLGood_cache_lt_validation i j
  | startCov => exact dirKLGood_start_lt_validation i j
  | eulerCov l => exact dirKLGood_euler_lt_validation l i j
  | node jj a b => exact dirKLGood_node_lt_validation jj a b i j
  | auxCov jj p => exact dirKLGood_aux_lt_validation jj p i j
  | validation a b => exact absurd hτ (by simp [DirKLPre])

end Order

section Slotwise

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {P : DirApproxParams} {hJ : 2 ≤ P.J} {hNv : 0 < P.Nval} {s h : ℝ}
  {score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {k : DirKLConsts} {kn kv : DirKLNodeConsts} {Ec : ℝ}
  {kl : DirKLKLParams}

/-- At a second moment slot, acceptance without a false decision gives the conclusion (slot-wise `dirKLAsm_conclusion_of_good`). -/
theorem dirKLGood_conclusion_slot {q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι} {σ : DirApproxV3KLSlot P}
    (hn : ∀ kk i j, σ ≠ .node kk i j) (hv : ∀ i j, σ ≠ .validation i j)
    (hb : q ∉ dirKLAsmBad prior P hJ hNv s h score kn kv Ec kl σ)
    (hd : q ∈ dirApproxV3KLDecisionSet P hJ s h score σ) :
    dirKLConclusion prior P hJ s h score Ec σ q.1 (dirApproxV3KLToSeeds q.2) := by
  by_contra hc
  apply hb
  cases σ with
  | node kk i j => exact absurd rfl (hn kk i j)
  | validation i j => exact absurd rfl (hv i j)
  | eulerCov l => exact ⟨hd, Or.inl hc⟩
  | cache => exact ⟨hd, hc⟩
  | startCov => exact ⟨hd, hc⟩
  | auxCov kk p => exact ⟨hd, hc⟩

/-- The forward KL certificate at the last Euler slot (slot-wise `dirKLAsm_KL_of_good`). -/
theorem dirKLGood_KL_slot {q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι}
    (hb : q ∉ dirKLAsmBad prior P hJ hNv s h score kn kv Ec kl (.eulerCov (Fin.last P.J)))
    (hd : q ∈ dirApproxV3KLDecisionSet P hJ s h score (.eulerCov (Fin.last P.J))) :
    dirKLKLConclusion prior s h score (kl.k0 P h) q.1 := by
  by_contra hc
  exact hb ⟨hd, Or.inr ⟨rfl, hc⟩⟩

end Slotwise

end SqrtDiffusion.Algorithm.DirectApprox

namespace SqrtDiffusion.RhoJ.ExpG
open SqrtDiffusion.Algorithm.DirectApprox
variable {ϑ : ℝ}
open MeasureTheory ProbabilityTheory Set Classical InformationTheory
open scoped RealInnerProductSpace ENNReal BigOperators
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Predictor SqrtDiffusion.DirRes
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.RetainedAssembly
universe u

/-- **The induction output for the first `m` rounds from a prefix of good slots** (the prefix form of `dirKL_rounds_of_good`).  Let `q = (z, f)` and
`m ≤ K_Pic`.  Suppose that at every slot read by the first `m` rounds (`DirKLPre m`) the side conditions hold, there is no false decision and the
decision is `true`.  Then `DirKLRoundsOut ϑ … m` holds: `T_k` for `k ≤ m`, the nodal errors `≤ ε_n` of the rounds `< m`, and the data bounds. -/
theorem dirKLGood_rounds_prefix {ι : Type u} [Fintype ι]
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    {N : ℕ} (hN : 0 < N) {b d1 h cρ s : ℝ} (P : DirApproxParams) (hPJ : P.J = N + 1) (hJ : 2 ≤ P.J)
    (hNv : 0 < P.Nval)
    (p : CoarseTrajectoryScale ϑ (N + 1) b d1 h P.L P.Cstar) (hC : 32 ≤ P.Cstar) (hc0 : 0 ≤ cρ)
    (hc1 : cρ ≤ ((N + 1 : ℕ) : ℝ) / 20) (hρ : P.ρ = rhoJ cρ (N + 1)) (hκ : P.κmom ≤ 3 / 11)
    (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (k : DirKLConsts) (kn kv : DirKLNodeConsts)
    (Ec εn : ℝ) (kl : DirKLKLParams)
    (hstart_exp : ϑ ≤ k.cs ∧ k.Ks ≤ 16 * d1) (hexp_chain : ϑ ≤ k.cf ∧ k.Kf ≤ 16 * d1)
    (hκn : 0 ≤ kn.κp) (hcn0 : 0 < kn.c) (hcn : kn.c ≤ (ϑ / 90))
    (m : ℕ) (hm : m ≤ P.K) (q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι)
    (hpre : ∀ τ, DirKLPre P m τ → q ∈ dirKLAsmSide prior P hJ hNv s h score k kn kv Ec kl τ ∧
      q ∉ dirKLAsmBad prior P hJ hNv s h score kn kv Ec kl τ)
    (hdec : ∀ τ, DirKLPre P m τ → q ∈ dirApproxV3KLDecisionSet P hJ s h score τ)
    (hEc : h ^ 2 * Ec ^ 2 ≤ 1 / b ^ 3)
    (hδ : (Real.exp (3 * h) - 1) * Ec +
        2 * P.Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2 * h * dirWireDataBound N b P.L Ec εn ≤
      coarseTrajectoryDelta (N + 1) b h P.L P.Cstar)
    (hrate : kl.k0 P h + 6 * (2 * P.Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2 * h *
          dirWireDataBound N b P.L Ec εn) * Real.sqrt (11 * (P.κmom * P.L)) +
        2 * (2 * P.Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2 * h * dirWireDataBound N b P.L Ec εn) * Ec ≤
      4 / b)
    (hεn : 0 ≤ εn)
    (hKn : 3 * (((2 * ϑ / 15)) * (1 / 2 * Ec ^ 2) + Real.log 4 +
      retainedTrajCCBudget ϑ (12 * P.L) (16 * d1) (coarseTrajectoryQ (N + 1) b)
        (coarseTrajectoryDelta (N + 1) b h P.L P.Cstar) Ec) +
      (Ec + 4 * dirWireDataBound N b P.L Ec εn * h) ^ 2 ≤ kn.K)
    (hεnB : dirKLNodeBoundAt P kn (632 * (12 * P.L)) ≤ εn) :
    DirKLRoundsOut ϑ prior hN b d1 h P.L P.Cstar cρ s Ec εn m q.1 (dirApproxV3Cache score s q.1)
      (dirKLRowField P hJ s h score q.1 (dirApproxV3KLToSeeds q.2))
      (dirKLPrev P hJ s h score q.1 (dirApproxV3KLToSeeds q.2)) := by
  classical
  have hh : 0 < h := p.step_pos
  set z := q.1 with hz
  set sd := dirApproxV3KLToSeeds q.2 with hsd
  set cache := dirApproxV3Cache score s z with hcache_def
  have hcacheC : ‖cache - Channel.posteriorMean prior s z‖ ≤ Ec := (hpre .cache trivial).1.2
  have hstartC : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ 3 * (P.κmom * P.L) :=
    dirKLGood_conclusion_slot prior (σ := .startCov) (by nofun) (by nofun) (hpre .startCov trivial).2
      (hdec .startCov trivial)
  have hEulerC := dirKL_conclusion_eulerLast P hJ s h score prior Ec hh.le z sd
    (dirKLGood_conclusion_slot prior (σ := .eulerCov (Fin.last P.J)) (by nofun) (by nofun)
      (hpre (.eulerCov (Fin.last P.J)) trivial).2 (hdec (.eulerCov (Fin.last P.J)) trivial))
  have hKLC : (klDiv (Channel.posterior prior s z) (Channel.posterior prior (s + 3 * h)
      (Tests.cachedEulerPoint z cache (Real.exp (3 * h))))).toReal ≤ kl.k0 P h :=
    dirKLGood_KL_slot prior (hpre (.eulerCov (Fin.last P.J)) trivial).2 (hdec (.eulerCov (Fin.last P.J)) trivial)
  have hAuxC : ∀ kk : Fin P.K, kk.val < m → ∀ pt : HullIndex P.J,
      Tests.approxMomTarget prior s (Real.exp (3 * h)) cache
        (dirApproxV3VAuxPoint P hJ s h score z sd.toV3 kk.val pt) ≤ 11 * (P.κmom * P.L) := fun kk hkk pt =>
    dirKLGood_conclusion_slot prior (σ := .auxCov kk pt) (by nofun) (by nofun) (hpre (.auxCov kk pt) hkk).2
      (hdec (.auxCov kk pt) hkk)
  -- localization
  have hlocStart : PosteriorExpMoment prior s z (ϑ) (16 * d1) :=
    ((hpre .startCov trivial).1.1.1.mono hstart_exp.1).mono_budget hstart_exp.2
  have hlocEuler : PosteriorExpMoment prior (s + 3 * h) (Tests.cachedEulerPoint z cache (Real.exp (3 * h)))
      (ϑ) (16 * d1) :=
    ((dirKL_loc_eulerLast P s h score prior hh.le z k.cf k.Kf
      (hpre (.eulerCov (Fin.last P.J)) trivial).1.1.1.1).mono hexp_chain.1).mono_budget hexp_chain.2
  have hlocAux : ∀ kk : Fin P.K, kk.val < m → ∀ pt : HullIndex P.J,
      PosteriorExpMoment prior (s + 3 * h) (dirApproxV3VAuxPoint P hJ s h score z sd.toV3 kk.val pt) (ϑ)
        (16 * d1) := fun kk hkk pt =>
    (((hpre (.auxCov kk pt) hkk).1.1.1).mono hexp_chain.1).mono_budget hexp_chain.2
  obtain ⟨J0, Jc, Kp, Nv, a, C, ρ0, L', κm, ℓ, κx, ε, κr⟩ := P
  dsimp only at hPJ
  subst hPJ
  expose_names
  dsimp only at hρ
  have hcoef : ∀ kk, coarseCoefficient hJ (dirApproxV3VRoundData _ hJ s h score z sd.toV3 kk) =
      dirPropArr hN s h cache (dirKLRowField _ hJ s h score z sd) (dirKLPrev _ hJ s h score z sd) (kk + 1) := by
    intro kk; funext i r
    rw [dirWire_coarseCoefficient_eq, dirKL_roundData_eq hh kk]; rfl
  have hpt : ∀ kk pt, dirApproxV3VAuxPoint _ hJ s h score z sd.toV3 kk pt =
      directComputedAuxPoint (N + 1) h C (rhoJ cρ (N + 1)) z cache
        (dirPropArr hN s h cache (dirKLRowField _ hJ s h score z sd) (dirKLPrev _ hJ s h score z sd) (kk + 1))
        pt := by
    intro kk pt
    unfold dirApproxV3VAuxPoint
    rw [SqrtDiffusion.Algorithm.DirectApprox.dirApproxAuxQueryPoint_eq_directComputed, hcoef kk]
    exact congrArg (fun r => directComputedAuxPoint (N + 1) h C r z cache _ pt) hρ
  refine dirKLGood_roundsOut prior hN p _ kn hκn hcn0 hcn hC hc0 hc1 z cache
    (dirKLRowField _ hJ s h score z sd) (dirKLPrev _ hJ s h score z sd) rfl (fun kk => rfl) _ Ec (kl.k0 _ h) εn m hκ
    hstartC hcacheC hEc hEulerC hKLC hlocStart hlocEuler ?hAuxA ?hexp hδ hrate hεn hKn hεnB ?hnode
  case hAuxA =>
    intro kk hk pt
    have := hAuxC ⟨kk, lt_of_lt_of_le hk hm⟩ hk pt
    rw [hpt kk pt] at this
    exact this
  case hexp =>
    intro kk hk pt
    have := hlocAux ⟨kk, lt_of_lt_of_le hk hm⟩ hk pt
    rw [hpt kk pt] at this
    exact this
  case hnode =>
    intro kk hk hloc q' j'
    have hkK : kk < Kp := lt_of_lt_of_le hk hm
    obtain ⟨ht, hx, he⟩ := dirKL_node_identification (hJ := hJ) (z := z) (sd := sd) hh kk q' j'
    have hg1 := hpre (.node ⟨kk, hkK⟩ (dirApproxOwner q' j').1 (dirApproxOwner q' j').2) hk
    have hns := dirApproxOwner_unshared hJ q' j'
    obtain ⟨⟨-, hanc⟩, hscoreN⟩ := hg1.1
    have hl : PosteriorExpMoment prior (coarseNode hJ s h (dirApproxOwner q' j').1 (dirApproxOwner q' j').2)
        (dirKLNodeNominal _ hJ s h score z sd kk (dirApproxOwner q' j').1 (dirApproxOwner q' j').2) kn.c kn.K := by
      rw [ht, hx]; exact hloc q' j'
    have hc : q ∈ dirKLNodeConclSet prior _ hJ s h score kn ⟨kk, hkK⟩ (dirApproxOwner q' j').1 (dirApproxOwner q' j').2 := by
      by_contra hc
      exact hg1.2 ⟨⟨hns, hl⟩, hc⟩
    have hdraw : q.2 (.node ⟨kk, hkK⟩ (dirApproxOwner q' j').1 (dirApproxOwner q' j').2) =
        sd.rounds kk (dirApproxOwner q' j').1 (dirApproxOwner q' j').2 :=
      (dirKL_toSeeds_rounds_node q.2 ⟨kk, hkK⟩ _ _).symm
    change ‖dirKLNodeEst _ hJ s h score z sd kk (dirApproxOwner q' j').1 (dirApproxOwner q' j').2
        (q.2 (.node ⟨kk, hkK⟩ (dirApproxOwner q' j').1 (dirApproxOwner q' j').2)) -
        Channel.posteriorMean prior (coarseNode hJ s h (dirApproxOwner q' j').1 (dirApproxOwner q' j').2)
          (dirKLNodeNominal _ hJ s h score z sd kk (dirApproxOwner q' j').1 (dirApproxOwner q' j').2)‖ ≤
      dirKLNodeBound prior _ kn (coarseNode hJ s h (dirApproxOwner q' j').1 (dirApproxOwner q' j').2)
        (dirKLNodeNominal _ hJ s h score z sd kk (dirApproxOwner q' j').1 (dirApproxOwner q' j').2) at hc
    rw [hdraw] at hc
    rw [ht, hx, ← he] at hc
    exact hc

end SqrtDiffusion.RhoJ.ExpG
