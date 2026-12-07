import SqrtDiffusion.Algorithm.DirectApprox.DirApproxAsmProgram
import SqrtDiffusion.Predictor.DirectResidual
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxDomLip
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxCompResidual

/-!
# End-to-end assembly, item (i): certificates before the first exception (deterministic part)

Manuscript: proof of `prop:predictor-certificate` (i), coarse intervals ("The posterior bounds are the real-time bounds of
Lemma `lem:propagation`(b) along the final iterate, after its own auxiliary tests, and `eq:predictor-bounds` is
Lemma `lem:coarse-residual`").  Plan: `docs/implementation/T5-assembly.md`.

* `DirAsmRounds`: the output of the ordered induction on a history (`T_0`, `T_j` at the executed auxiliary points, nodal
  errors `≤ ε_n`, nodal data bound `B`);
* `dirAsm_rounds_of_good`: that output on every history before the first exception (`dirAsmGood`) that reaches and
  accepts the slots of the first `K` rounds.  The hypothesis `hq` of `dirWire_rounds_tested` is derived: a false
  decision `dirAsmBad σ` does not depend on the side family.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
noncomputable section
open MeasureTheory ProbabilityTheory Set Classical
open scoped RealInnerProductSpace ENNReal BigOperators

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Predictor SqrtDiffusion.DirRes
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.RetainedAssembly
universe u

section Rounds

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

/-- **The output of the ordered induction on a history `q`** (for `K` rounds): `T_0` at the Euler look-ahead point,
`PositiveTrajectoryTested` with `(12 L_h, 16 d_1, Q, δ)` at the executed auxiliary points of every round `j < K`,
the nodal estimate errors `≤ ε_n` of the realized field along the iterate of every round `k < K`, and the nodal
data bound `B` (`dirWireDataBound`) of every round `k < K`. -/
def DirAsmRounds (N : ℕ) (b d1 : ℝ) (Ec εn : ℝ) (K : ℕ)
    (q : EuclideanSpace ℝ ι × DirApproxFlat P ι) : Prop :=
  PositiveTrajectoryTested prior s q.1 (hullTestedTime s h)
      (fun _ : HullIndex P.J => dirApproxVEulerPoint P s h score q.1 (dirApproxToSeeds q.2)) (12 * P.L) (16 * d1)
      (coarseTrajectoryQ (N + 1) b) (coarseTrajectoryDelta (N + 1) b h P.L P.Cstar) ∧
    (∀ j : ℕ, j < K → PositiveTrajectoryTested prior s q.1 (hullTestedTime s h)
      (fun pt => dirApproxVAuxPoint P hJ s h score q.1 (dirApproxToSeeds q.2) j pt) (12 * P.L) (16 * d1)
      (coarseTrajectoryQ (N + 1) b) (coarseTrajectoryDelta (N + 1) b h P.L P.Cstar)) ∧
    (∀ k : ℕ, k < K → ∀ i j : Fin P.J,
      ‖dirWireRowField P hJ s h score (dirApproxToSeeds q.2) k (coarseNode hJ s h i j)
          (dirWirePrev P hJ s h score q.1 (dirApproxToSeeds q.2) k (coarseNode hJ s h i j)) -
        Channel.posteriorMean prior (coarseNode hJ s h i j)
          (dirWirePrev P hJ s h score q.1 (dirApproxToSeeds q.2) k (coarseNode hJ s h i j))‖ ≤ εn) ∧
    (∀ k : ℕ, k < K → ∀ i j : Fin P.J,
      ‖dirApproxVRoundData P hJ s h score q.1 (dirApproxToSeeds q.2) k i j‖ ≤ dirWireDataBound N b P.L Ec εn)

variable {P hJ s h score}

theorem dirWireSide_of_not_node (km : DirPropConsts) (kn : DirWireNodeConsts)
    (mixedSide : Set (EuclideanSpace ℝ ι × DirApproxFlat P ι)) {σ : DirApproxSlot P}
    (hσ : ∀ k i j, σ ≠ .node k i j) :
    dirWireSide prior P hJ s h score km kn mixedSide σ = dirPropSide prior P hJ s h score km mixedSide σ := by
  cases σ with
  | node k i j => exact absurd rfl (hσ k i j)
  | _ => rfl

/-- **The ordered induction on a history before the first exception** (`dirWire_rounds_tested` with `hq`, `hside`
and `hscoreNode` derived from `dirAsmGood`).  For `P.J = N + 1`, `P.ρ = ρ_J`, the scale `p`, `km.K = 16 d_1`,
the side family level `K' ≤ km.K` and the numerical margins. -/
theorem dirAsm_rounds_of_good {N : ℕ} (hN : 0 < N) {b d1 cρ : ℝ} (hPJ : P.J = N + 1)
    (p : CoarseTrajectoryScale (N + 1) b d1 h P.L P.Cstar) (hC : 32 ≤ P.Cstar) (hc0 : 0 ≤ cρ)
    (hc1 : cρ ≤ ((N + 1 : ℕ) : ℝ) / 20) (hρ : P.ρ = rhoJ cρ (N + 1)) (hκ : P.κmom ≤ 3 / 11)
    (hNv : 0 < P.Nval) (km : DirPropConsts) (kmix : DirPropMixedConsts) (kn kv : DirWireNodeConsts) (Kloc : ℝ)
    (Ec j0 εn : ℝ) (K : ℕ) (hK : K ≤ P.K) (hkmK : km.K = 16 * d1) (hKloc : Kloc ≤ km.K) (hκn : 0 ≤ kn.κ)
    (hcn0 : 0 < kn.c) (hcn : kn.c ≤ 1 / 2880)
    (q : EuclideanSpace ℝ ι × DirApproxFlat P ι)
    (hgood : q ∈ dirAsmGood prior P hJ hNv s h score km kmix kn kv Kloc Ec j0)
    (hreach : ∀ σ, DirWireSlots P K σ → q ∈ dirApproxReach P hJ s h score σ)
    (hacc : ∀ σ, DirWireSlots P K σ → q ∈ dirApproxDecisionSet P hJ s h score σ)
    (hEc : h ^ 2 * Ec ^ 2 ≤ 1 / b ^ 3)
    (hδ : (Real.exp (3 * h) - 1) * Ec +
        2 * P.Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2 * h * dirWireDataBound N b P.L Ec εn ≤
      coarseTrajectoryDelta (N + 1) b h P.L P.Cstar)
    (hrate : j0 + 6 * (2 * P.Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2 * h * dirWireDataBound N b P.L Ec εn) *
          Real.sqrt (11 * (P.κmom * P.L)) +
        2 * (2 * P.Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2 * h * dirWireDataBound N b P.L Ec εn) * Ec ≤
      4 / b)
    (hεn : 0 ≤ εn)
    (hKn : 3 * ((1 / 240) * (1 / 2 * Ec ^ 2) + Real.log 4 +
      retainedTrajCCBudget (12 * P.L) (16 * d1) (coarseTrajectoryQ (N + 1) b)
        (coarseTrajectoryDelta (N + 1) b h P.L P.Cstar) Ec) +
      (Ec + 4 * dirWireDataBound N b P.L Ec εn * h) ^ 2 ≤ kn.K)
    (hεnB : kn.κ * (32 * (1 + 1 / kn.c) * Real.sqrt (P.a * kn.p) *
      (632 * (12 * P.L) + Real.exp (-kn.c * kn.R ^ 2 / 8))) + (Oracle.queryScale P.a)⁻¹ * kn.δ1 ≤ εn) :
    DirAsmRounds prior P hJ s h score N b d1 Ec εn K q := by
  have hq : q ∉ ⋃ σ, dirApproxReach P hJ s h score σ ∩
      dirWireFlag prior P hJ s h score kn Ec j0
        (dirWireSide prior P hJ s h score km kn (dirPropMixedSide prior P s h score kmix)) σ := by
    intro hmem
    obtain ⟨σ, hr, hfl⟩ := mem_iUnion.mp hmem
    exact (hgood σ hr).2 ⟨hfl.1.1, hfl.2⟩
  have hside : ∀ σ, DirWireSlots P K σ → (∀ k i j, σ ≠ .node k i j) →
      q ∈ dirPropSide prior P hJ s h score km (dirPropMixedSide prior P s h score kmix) σ := by
    intro σ hσ hn
    have h1 := dirAsmSide_subset_wire (prior := prior) (hNv := hNv) (kmix := kmix) (kn := kn) (kv := kv)
      hKloc σ (hgood σ (hreach σ hσ)).1
    rwa [dirWireSide_of_not_node prior km kn _ hn] at h1
  have hscoreNode : ∀ k : Fin P.K, k.val < K → ∀ i j : Fin P.J,
      DirWireNodeScore prior P kn (Oracle.normalizedField score) (coarseNode hJ s h i j)
        (dirWireNodeNominal P hJ s h score q.1 (dirApproxToSeeds q.2) k.val i j) (q.2 (.node k i j)) := by
    intro k hk i j
    have hσ : DirWireSlots P K (.node k i j) := Or.inr (Or.inr (Or.inr (Or.inl ⟨k, i, j, hk, rfl⟩)))
    exact (hgood _ (hreach _ hσ)).1.2
  exact dirWire_rounds_tested prior hN P hPJ hJ p hC hc0 hc1 hρ hκ score km kn Ec j0 εn K hK hkmK hκn hcn0 hcn q
    (dirPropMixedSide prior P s h score kmix) hq hreach hacc hside hscoreNode hEc hδ hrate hεn hKn hεnB


/-- **`T_k` in the form of the computed hull** (`directComputedAuxPoint` with the coefficient array `dirPropArr`): the
output `DirAsmRounds` of the induction, rewritten for every `k ≤ K` (the executed auxiliary points of round `j` are the
points of the array `dirPropArr (j+1)`; the Euler point is the point of the zero array). -/
theorem dirAsm_T_direct {N : ℕ} (hN : 0 < N) {b d1 cρ : ℝ} (hPJ : P.J = N + 1)
    (hρ : P.ρ = rhoJ cρ (N + 1)) (hh : 0 < h) (Ec εn : ℝ) (K : ℕ)
    (q : EuclideanSpace ℝ ι × DirApproxFlat P ι) (hr : DirAsmRounds prior P hJ s h score N b d1 Ec εn K q) :
    ∀ k ≤ K, PositiveTrajectoryTested prior s q.1 (hullTestedTime s h)
      (directComputedAuxPoint (N + 1) h P.Cstar (rhoJ cρ (N + 1)) q.1
        (dirApproxVCache P s score q.1 (dirApproxToSeeds q.2))
        (dirPropArr hN s h (dirApproxVCache P s score q.1 (dirApproxToSeeds q.2))
          (dirWireRowField P hJ s h score (dirApproxToSeeds q.2))
          (dirWirePrev P hJ s h score q.1 (dirApproxToSeeds q.2)) k))
      (12 * P.L) (16 * d1) (coarseTrajectoryQ (N + 1) b) (coarseTrajectoryDelta (N + 1) b h P.L P.Cstar) := by
  obtain ⟨hT0, hTj, -, -⟩ := hr
  obtain ⟨J0, Jc, Kp, Nv, a, C, ρ0, L', κm, ℓ, κx, ε, κr⟩ := P
  dsimp only at hPJ
  subst hPJ
  dsimp only at hρ
  intro k hk
  set z := q.1 with hz
  set sd := dirApproxToSeeds q.2 with hsd
  set cache := dirApproxVCache _ s score z sd with hcache_def
  have hcoef : ∀ k, coarseCoefficient hJ (dirApproxVRoundData _ hJ s h score z sd k) =
      dirPropArr hN s h cache (dirWireRowField _ hJ s h score sd) (dirWirePrev _ hJ s h score z sd) (k + 1) := by
    intro k; funext i r
    rw [dirWire_coarseCoefficient_eq, dirWire_roundData_eq hh k]; rfl
  have hpt : ∀ k pt, dirApproxVAuxPoint _ hJ s h score z sd k pt =
      directComputedAuxPoint (N + 1) h C (rhoJ cρ (N + 1)) z cache
        (dirPropArr hN s h cache (dirWireRowField _ hJ s h score sd) (dirWirePrev _ hJ s h score z sd) (k + 1))
        pt := by
    intro k pt
    unfold dirApproxVAuxPoint
    rw [dirApproxAuxQueryPoint_eq_directComputed, hcoef k]
    exact congrArg (fun r => directComputedAuxPoint (N + 1) h C r z cache _ pt) hρ
  have hzero : ∀ pt : HullIndex (N + 1), directComputedAuxPoint (N + 1) h C (rhoJ cρ (N + 1)) z cache
      (dirPropArr hN s h cache (dirWireRowField _ hJ s h score sd) (dirWirePrev _ hJ s h score z sd) 0) pt =
      dirApproxVEulerPoint _ s h score z sd := by
    intro pt
    rw [directComputedAuxPoint_eq_euler_add]
    simp [dirPropArr, dirCertAuxShift, dirApproxVEulerPoint]
    rfl
  cases k with
  | zero =>
    have e : directComputedAuxPoint (N + 1) h C (rhoJ cρ (N + 1)) z cache
        (dirPropArr hN s h cache (dirWireRowField _ hJ s h score sd) (dirWirePrev _ hJ s h score z sd) 0) =
        fun _ => dirApproxVEulerPoint _ s h score z sd := funext hzero
    rw [e]
    exact hT0
  | succ j =>
    have := hTj j (by omega)
    have e : (fun pt => dirApproxVAuxPoint _ hJ s h score z sd j pt) =
        directComputedAuxPoint (N + 1) h C (rhoJ cρ (N + 1)) z cache
          (dirPropArr hN s h cache (dirWireRowField _ hJ s h score sd) (dirWirePrev _ hJ s h score z sd)
            (j + 1)) := funext (hpt j)
    rw [e] at this
    exact this


/-- **Posterior bounds along the iterate `Z^{[k]}` at the real times of the panels** (`lem:propagation`(b),
`lem:computed-neighborhood`): for every `k ≤ K`, at every time `t` of every panel the exponential moment bound
`(c, K_n)` (`c ≤ 1/2880`) holds at `Z^{[k]}(t)` and `|C_t(Z^{[k]}(t))|_F ≤ 632 · 12 L_h`.  For `k = K_Pic` this is the
statement of `prop:predictor-certificate` (i) along the stored candidate on the panels. -/
theorem dirAsm_panel_cert {N : ℕ} (hN : 0 < N) {b d1 cρ : ℝ} (hPJ : P.J = N + 1)
    (p : CoarseTrajectoryScale (N + 1) b d1 h P.L P.Cstar) (hC : 32 ≤ P.Cstar) (hc0 : 0 ≤ cρ)
    (hc1 : cρ ≤ ((N + 1 : ℕ) : ℝ) / 20) (hρ : P.ρ = rhoJ cρ (N + 1)) (Ec εn : ℝ) (K : ℕ)
    (q : EuclideanSpace ℝ ι × DirApproxFlat P ι) (hr : DirAsmRounds prior P hJ s h score N b d1 Ec εn K q)
    (hεn : 0 ≤ εn)
    (hcache : ‖dirApproxVCache P s score q.1 (dirApproxToSeeds q.2) - Channel.posteriorMean prior s q.1‖ ≤ Ec)
    (hEc : h ^ 2 * Ec ^ 2 ≤ 1 / b ^ 3) {c Kn : ℝ} (hcn : c ≤ 1 / 2880)
    (hKn : 3 * ((1 / 240) * (1 / 2 * Ec ^ 2) + Real.log 4 +
      retainedTrajCCBudget (12 * P.L) (16 * d1) (coarseTrajectoryQ (N + 1) b)
        (coarseTrajectoryDelta (N + 1) b h P.L P.Cstar) Ec) +
      (Ec + 4 * dirWireDataBound N b P.L Ec εn * h) ^ 2 ≤ Kn) :
    ∀ k ≤ K, ∀ i : Fin (N + 1), ∀ t ∈ directCoarsePanel (N + 1) s h i,
      PosteriorExpMoment prior t (dirWirePrev P hJ s h score q.1 (dirApproxToSeeds q.2) k t) c Kn ∧
      Real.sqrt (frobeniusSq (channelCovarianceMatrix prior t
        (dirWirePrev P hJ s h score q.1 (dirApproxToSeeds q.2) k t))) ≤ 632 * (12 * P.L) := by
  have hh : 0 < h := p.step_pos
  have hT := dirAsm_T_direct (prior := prior) hN hPJ hρ hh Ec εn K q hr
  have hdata := hr.2.2.2
  intro k hk i t ht
  have hr' := Predictor.rhoJ_range (J := N + 1) (cρ := cρ) (Nat.succ_pos N) hc0 hc1
  obtain ⟨J0, Jc, Kp, Nv, a, C, ρ0, L', κm, ℓ, κx, ε, κr⟩ := P
  dsimp only at hPJ
  subst hPJ
  dsimp only at hρ
  set z := q.1 with hz
  set sd := dirApproxToSeeds q.2 with hsd
  set cache := dirApproxVCache _ s score z sd with hcache_def
  have hB0 : 0 ≤ dirWireDataBound N b L' Ec εn := by
    unfold dirWireDataBound
    have := Real.sqrt_nonneg (128 * interpolationRemainderConstant 2 * coarseTrajectoryQ (N + 1) b * (12 * L'))
    have hEc0 : 0 ≤ Ec := (norm_nonneg _).trans hcache
    linarith
  have hprevk := dirProp_prev_eq_hull hN hh z cache (dirWireRowField _ hJ s h score sd)
    (dirWirePrev _ hJ s h score z sd) rfl (fun k => rfl) k i ht
  have hdataB : ∀ j, k = j + 1 → ∀ q' j' : Fin (N + 1),
      ‖dirResData hN s h cache (dirWireRowField _ hJ s h score sd j) (dirWirePrev _ hJ s h score z sd j) q' j'‖ ≤
        dirWireDataBound N b L' Ec εn := by
    intro j hj q' j'
    have := hdata j (by omega) q' j'
    rw [dirWire_roundData_eq hh j] at this
    exact this
  have hdisp := dirWire_hull_displacement_le hN hh z cache (dirWireRowField _ hJ s h score sd)
    (dirWirePrev _ hJ s h score z sd) hB0 k hdataB i ht
  have hmom := dirWire_node_moment prior p hC hc0 hc1 (hT k hk) hcache hEc i ht hdisp hcn hKn
  rw [hprevk]
  exact hmom

end Rounds


section Residual

variable {ι : Type} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {P : DirApproxParams} (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) {s h : ℝ}
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

/-- **The first bound of `eq:predictor-bounds` for the stored candidate of the executed program**
(`lem:coarse-residual`, soundness): if the executed residual test accepts, then at every panel point `t` every
one-sided derivative `d` of the candidate `Z^P = Z^{[K_Pic]}` within the panel satisfies `|d - m_t(Z^P(t))| ≤ ε_h`.
From `dirRes_coarse_sound_stored` with `T_{K_Pic}` (`dirAsm_T_direct`), the data bound and the cache error of the
induction.  Hypotheses beyond the induction output: the startup margins, the validation grid margin `hgrid`, and the
accuracy `ε_est` of the validation estimates `hmval` (the validation stage). -/
theorem dirAsm_residual_bound {N : ℕ} (hN : 0 < N) {b d1 cρ CL Cest Cgrid Vb εest D : ℝ}
    (hPJ : P.J = N + 1) (hρ : P.ρ = rhoJ cρ (N + 1)) (hh : 0 < h)
    (p : CoarseTrajectoryScale (N + 1) b d1 h P.L P.Cstar) (hC : 32 ≤ P.Cstar) (hcρ : 0 < cρ) (hcρ1 : cρ ≤ 1)
    (hc1 : cρ ≤ ((N + 1 : ℕ) : ℝ) / 20) (hε : 0 < P.ε) (hKpos : 0 < P.K)
    (hκres : P.κres = approxResidualKappa CL P.Nval) (Ec εn : ℝ)
    (q : EuclideanSpace ℝ ι × DirApproxFlat P ι)
    (hr : DirAsmRounds prior P hJ s h score N b d1 Ec εn P.K q)
    (hcache : ‖dirApproxVCache P s score q.1 (dirApproxToSeeds q.2) - Channel.posteriorMean prior s q.1‖ ≤ Ec)
    (hEc : h ^ 2 * Ec ^ 2 ≤ 1 / b ^ 3)
    (hD : 1 ≤ D) (hDmom : PosteriorExpMoment prior s q.1 (1 / 32) D)
    (ht : directCoarseStartup (N + 1) h ≤ eulerTiltCommonRadius (1 / 32) / D)
    (hΔ : (Real.exp (directCoarseStartup (N + 1) h) - 1) * Ec ≤ eulerTiltCommonRadius (1 / 32) / Real.sqrt D)
    (hεstart : Real.exp (directCoarseStartup (N + 1) h) * Ec +
      coarseStartupMeanConstant * directCoarseStartup (N + 1) h * D * Real.sqrt D +
        36864 * ((Real.exp (directCoarseStartup (N + 1) h) - 1) * Ec) * D ≤ P.ε)
    (hVb : Real.exp cρ * ((6 + 2 * Real.log N) * dirWireDataBound N b P.L Ec εn) +
      2 * Real.sqrt (128 * interpolationRemainderConstant 2 * coarseTrajectoryQ (N + 1) b * (12 * P.L)) +
        2 * Ec ≤ Vb)
    (hCg : 48 / cρ ≤ Cgrid) (hCL : 1 ≤ CL * Real.log ((P.Nval : ℝ) + 1)) (hCest : 16 * CL ≤ Cest)
    (hgrid : Cgrid * ((N + 1 : ℕ) : ℝ) * Real.log (2 + Cgrid * ((N + 1 : ℕ) : ℝ) * Vb / P.ε) ≤
      (P.Nval : ℝ) + 1)
    (hest : εest ≤ P.ε / (Cest * Real.log ((P.Nval : ℝ) + 1)))
    (hmval : ∀ (i : Fin P.J) (j : Fin (P.Nval + 1)),
      ‖dirApproxGridValues .coarse P.a (dirApproxValNode hNv s h)
          (dirApproxValPoint hJ hNv s h q.1 (dirApproxVCache P s score q.1 (dirApproxToSeeds q.2))
            (dirApproxVStoredBefore P hJ s h score q.1 (dirApproxToSeeds q.2) P.K)) score
          (dirApproxToSeeds q.2).residual i j -
        Channel.posteriorMean prior (dirApproxValNode hNv s h i j)
          (dirApproxValPoint hJ hNv s h q.1 (dirApproxVCache P s score q.1 (dirApproxToSeeds q.2))
            (dirApproxVStoredBefore P hJ s h score q.1 (dirApproxToSeeds q.2) P.K) i j)‖ ≤ εest)
    (hacc : dirApproxResidualDecision P hJ hNv s h score q.1 (dirApproxToSeeds q.2) = true) :
    (∀ i : Fin (N + 1), ∀ t ∈ directCoarsePanel (N + 1) s h i, ∀ d : EuclideanSpace ℝ ι,
      HasDerivWithinAt (dirWirePrev P hJ s h score q.1 (dirApproxToSeeds q.2) P.K) d
        (directCoarsePanel (N + 1) s h i) t →
      ‖d - Channel.posteriorMean prior t
        (dirWirePrev P hJ s h score q.1 (dirApproxToSeeds q.2) P.K t)‖ ≤ P.ε) ∧
    (∀ t ∈ Icc s (s + h), ∀ d : EuclideanSpace ℝ ι,
      HasDerivAt (dirWirePrev P hJ s h score q.1 (dirApproxToSeeds q.2) P.K) d t →
      ‖d - Channel.posteriorMean prior t
        (dirWirePrev P hJ s h score q.1 (dirApproxToSeeds q.2) P.K t)‖ ≤ P.ε) := by
  have hT := dirAsm_T_direct (prior := prior) hN hPJ hρ hh Ec εn P.K q hr
  have hdata := hr.2.2.2
  obtain ⟨J0, Jc, Kp, Nv, a, C, ρ0, L', κm, ℓ, κx, ε, κr⟩ := P
  dsimp only at hPJ hKpos hκres hε hCL hgrid hest hmval hacc hρ hT ⊢
  subst hPJ
  subst hκres
  obtain ⟨K', rfl⟩ : ∃ K', Kp = K' + 1 := ⟨Kp - 1, by omega⟩
  set z := q.1 with hz
  set sd := dirApproxToSeeds q.2 with hsd
  set cache := dirApproxVCache _ s score z sd with hcache_def
  have hδ0 := p.delta_nonneg
  have hstored : dirApproxVStoredBefore _ hJ s h score z sd (K' + 1) =
      some (dirResData hN s h cache (dirWireRowField _ hJ s h score sd K') (dirWirePrev _ hJ s h score z sd K')) := by
    show some (dirApproxVRoundData _ hJ s h score z sd K') = _
    rw [dirWire_roundData_eq hh K']
    rfl
  have hB : ∀ q' j', ‖dirResData hN s h cache (dirWireRowField _ hJ s h score sd K') (dirWirePrev _ hJ s h score z sd K')
      q' j'‖ ≤ dirWireDataBound N b L' Ec εn := by
    intro q' j'
    have := hdata K' (Nat.lt_succ_self K') q' j'
    rw [dirWire_roundData_eq hh K'] at this
    exact this
  have hTK := hT (K' + 1) le_rfl
  have hCL0 : 0 < CL := by
    have h1 : 0 < CL * Real.log ((Nv : ℝ) + 1) := by linarith
    have h2 : 0 < Real.log ((Nv : ℝ) + 1) := Real.log_pos (by
      have : (0 : ℝ) < Nv := by exact_mod_cast hNv
      linarith)
    exact (pos_iff_pos_of_mul_pos h1).2 h2
  have hacc' : approxAccepts (approxResidualStatistic
      (dirApproxValDerivative hJ hNv s h cache (dirApproxVStoredBefore _ hJ s h score z sd (K' + 1)))
      (dirApproxGridValues .coarse a (dirApproxValNode hNv s h)
        (dirApproxValPoint hJ hNv s h z cache (dirApproxVStoredBefore _ hJ s h score z sd (K' + 1))) score
        sd.residual)) (approxResidualKappa CL Nv) ε = true := hacc
  have hres := (dirApproxResidualAccepts_iff hNv CL ε hCL0 hε.le _ _).1 hacc'
  rw [hstored] at hres hmval
  exact dirRes_coarse_sound_stored prior hN hNv p hh hC hcρ hcρ1 hc1 hε hδ0 le_rfl hTK hcache hEc hB hD hDmom ht hΔ
    hεstart hVb hCg hCL hCest hgrid hest _ hmval hres

end Residual


section Displacement

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {P : DirApproxParams} (hJ : 2 ≤ P.J) {s h : ℝ}
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

/-- **The certificate along the computed iterates at every real time** (`hcert` of `dirDom_coarse_displacement`): on the
panels from `dirAsm_panel_cert`, on the startup interval `[s, s + τ_0]` from the field `hstartup`
(the computed Euler curve; not delivered, plan mismatch 6). -/
theorem dirAsm_cert_all {N : ℕ} (hN : 0 < N) {b d1 cρ : ℝ} (hPJ : P.J = N + 1)
    (p : CoarseTrajectoryScale (N + 1) b d1 h P.L P.Cstar) (hC : 32 ≤ P.Cstar) (hc0 : 0 ≤ cρ)
    (hc1 : cρ ≤ ((N + 1 : ℕ) : ℝ) / 20) (hρ : P.ρ = rhoJ cρ (N + 1)) (Ec εn : ℝ) (K : ℕ)
    (q : EuclideanSpace ℝ ι × DirApproxFlat P ι) (hr : DirAsmRounds prior P hJ s h score N b d1 Ec εn K q)
    (hεn : 0 ≤ εn)
    (hcache : ‖dirApproxVCache P s score q.1 (dirApproxToSeeds q.2) - Channel.posteriorMean prior s q.1‖ ≤ Ec)
    (hEc : h ^ 2 * Ec ^ 2 ≤ 1 / b ^ 3) {c Kn : ℝ} (hcn : c ≤ 1 / 2880)
    (hKn : 3 * ((1 / 240) * (1 / 2 * Ec ^ 2) + Real.log 4 +
      retainedTrajCCBudget (12 * P.L) (16 * d1) (coarseTrajectoryQ (N + 1) b)
        (coarseTrajectoryDelta (N + 1) b h P.L P.Cstar) Ec) +
      (Ec + 4 * dirWireDataBound N b P.L Ec εn * h) ^ 2 ≤ Kn)
    (hstartup : ∀ k ≤ K, ∀ u ∈ Icc s (s + directCoarseStartup (N + 1) h),
      PosteriorExpMoment prior u (dirWirePrev P hJ s h score q.1 (dirApproxToSeeds q.2) k u) c Kn ∧
      Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u
        (dirWirePrev P hJ s h score q.1 (dirApproxToSeeds q.2) k u))) ≤ 632 * (12 * P.L)) :
    ∀ k ≤ K, ∀ u ∈ Icc s (s + h),
      PosteriorExpMoment prior u (dirWirePrev P hJ s h score q.1 (dirApproxToSeeds q.2) k u) c Kn ∧
      Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u
        (dirWirePrev P hJ s h score q.1 (dirApproxToSeeds q.2) k u))) ≤ 632 * (12 * P.L) := by
  have hh : 0 < h := p.step_pos
  have hpanel := dirAsm_panel_cert prior hN hPJ p hC hc0 hc1 hρ Ec εn K q hr hεn hcache hEc hcn hKn
  intro k hk u hu
  by_cases hus : u ≤ s + directCoarseStartup (N + 1) h
  · exact hstartup k hk u ⟨hu.1, hus⟩
  · have hu' : u ∈ ⋃ i : Fin (N + 1), directCoarsePanel (N + 1) s h i := by
      rw [iUnion_directCoarsePanel (by omega : 2 ≤ N + 1) s hh]
      exact ⟨le_of_not_ge hus, hu.2⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hu'
    exact hpanel k hk i u hi


/-- **The computed iterates are close to the exact-score iterates, and `hLip` holds** (`lem:propagation`(a), the
ordered induction resolving `hLip`): for every `k ≤ K_Pic` and every real time `u ∈ [s, s+h]`,
`|Ẑ^{[k]}(u) - Z^{[k],⋆}(u)| ≤ (56/3) h ε_n`, and `m_u` is `3 max(1, 632·12 L_h)`-Lipschitz between them
(`dirDom_coarse_displacement` for the rounds `< K_Pic`, `dirDom_lipschitz_of_cert` for the final iterate).  Inputs: the
induction output `DirAsmRounds`, the certificate on the startup interval and the `lem:shift` guards at
`D = (56/3) h ε_n`. -/
theorem dirAsm_displacement {N : ℕ} (hN : 0 < N) {b d1 cρ : ℝ} (hPJ : P.J = N + 1)
    (p : CoarseTrajectoryScale (N + 1) b d1 h P.L P.Cstar) (hC : 32 ≤ P.Cstar) (hc0 : 0 ≤ cρ)
    (hc1 : cρ ≤ ((N + 1 : ℕ) : ℝ) / 20) (hρ : P.ρ = rhoJ cρ (N + 1)) (Ec εn : ℝ) (hεn : 0 ≤ εn) (hEcn : Ec ≤ εn)
    (hh2 : h ≤ 1 / 2)
    (q : EuclideanSpace ℝ ι × DirApproxFlat P ι) (hr : DirAsmRounds prior P hJ s h score N b d1 Ec εn P.K q)
    (hcache : ‖dirApproxVCache P s score q.1 (dirApproxToSeeds q.2) - Channel.posteriorMean prior s q.1‖ ≤ Ec)
    (hEc : h ^ 2 * Ec ^ 2 ≤ 1 / b ^ 3) {c Kn R' : ℝ} (hc : 0 < c) (hcn : c ≤ 1 / 2880)
    (hKn : 3 * ((1 / 240) * (1 / 2 * Ec ^ 2) + Real.log 4 +
      retainedTrajCCBudget (12 * P.L) (16 * d1) (coarseTrajectoryQ (N + 1) b)
        (coarseTrajectoryDelta (N + 1) b h P.L P.Cstar) Ec) +
      (Ec + 4 * dirWireDataBound N b P.L Ec εn * h) ^ 2 ≤ Kn)
    (hstartup : ∀ k ≤ P.K, ∀ u ∈ Icc s (s + directCoarseStartup (N + 1) h),
      PosteriorExpMoment prior u (dirWirePrev P hJ s h score q.1 (dirApproxToSeeds q.2) k u) c Kn ∧
      Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u
        (dirWirePrev P hJ s h score q.1 (dirApproxToSeeds q.2) k u))) ≤ 632 * (12 * P.L))
    (hK1 : 1 ≤ Kn) (hR : 0 ≤ R') (hKR : Kn ≤ R' ^ 2)
    (hradius : Kn + 1 + Real.log (4 / c) ≤ c * R' ^ 2 / 2)
    (hD : 56 / 3 * h * εn * R' ≤ min (Real.log 2) (eulerTiltCommonRadius c))
    (hDq : (56 / 3 * h * εn) ^ 2 / c ≤ 1)
    (hκ : 4 * h * (3 * max 1 (632 * (12 * P.L))) ≤ 1 / 4) :
    (∀ k ≤ P.K, ∀ u ∈ Icc s (s + h),
      ‖dirApproxCoarsePicard hJ s h q.1 (dirApproxVCache P s score q.1 (dirApproxToSeeds q.2))
          (dirApproxRowField hJ s h P.a score (dirApproxToSeeds q.2).rounds) k u -
        directCoarsePicard hJ s h q.1 (Channel.posteriorMean prior s q.1) (Channel.posteriorMean prior) k u‖ ≤
        56 / 3 * h * εn) ∧
    (∀ k ≤ P.K, ∀ u ∈ Icc s (s + h),
      ‖Channel.posteriorMean prior u (dirApproxCoarsePicard hJ s h q.1
            (dirApproxVCache P s score q.1 (dirApproxToSeeds q.2))
            (dirApproxRowField hJ s h P.a score (dirApproxToSeeds q.2).rounds) k u) -
          Channel.posteriorMean prior u (directCoarsePicard hJ s h q.1 (Channel.posteriorMean prior s q.1)
            (Channel.posteriorMean prior) k u)‖ ≤
        3 * max 1 (632 * (12 * P.L)) *
          ‖dirApproxCoarsePicard hJ s h q.1 (dirApproxVCache P s score q.1 (dirApproxToSeeds q.2))
              (dirApproxRowField hJ s h P.a score (dirApproxToSeeds q.2).rounds) k u -
            directCoarsePicard hJ s h q.1 (Channel.posteriorMean prior s q.1) (Channel.posteriorMean prior) k u‖) := by
  have hh : 0 < h := p.step_pos
  have hcert := dirAsm_cert_all prior hJ score hN hPJ p hC hc0 hc1 hρ Ec εn P.K q hr hεn hcache hEc hcn hKn hstartup
  have hest := hr.2.2.1
  obtain ⟨J0, Jc, Kp, Nv, a, C, ρ0, L', κm, ℓ, κx, ε, κr⟩ := P
  dsimp only at hPJ hcert hest hcache ⊢
  subst hPJ
  set z := q.1 with hz
  set sd := dirApproxToSeeds q.2 with hsd
  set cache := dirApproxVCache _ s score z sd with hcache_def
  have hcert' : ∀ k < Kp, ∀ u ∈ Icc s (s + h),
      PosteriorExpMoment prior u (dirApproxCoarsePicard hJ s h z cache
        (dirApproxRowField hJ s h a score sd.rounds) k u) c Kn ∧
      Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u (dirApproxCoarsePicard hJ s h z cache
        (dirApproxRowField hJ s h a score sd.rounds) k u))) ≤ 632 * (12 * L') := by
    intro k hk u hu
    rw [dirApproxCoarsePicard_eq_rowsCurve]
    exact hcert k hk.le u hu
  have hest' : ∀ k < Kp, ∀ i j : Fin (N + 1),
      ‖dirApproxRowField hJ s h a score sd.rounds k (directCoarseNode hJ s h (i, j))
          (dirApproxCoarsePicard hJ s h z cache (dirApproxRowField hJ s h a score sd.rounds) k
            (directCoarseNode hJ s h (i, j))) -
        Channel.posteriorMean prior (directCoarseNode hJ s h (i, j))
          (dirApproxCoarsePicard hJ s h z cache (dirApproxRowField hJ s h a score sd.rounds) k
            (directCoarseNode hJ s h (i, j)))‖ ≤ εn := by
    intro k hk i j
    rw [dirApproxCoarsePicard_eq_rowsCurve]
    exact hest k hk i j
  have hm : ‖cache - Channel.posteriorMean prior s z‖ ≤ εn := hcache.trans hEcn
  have hdisp := dirDom_coarse_displacement prior hN hJ s hh z cache (dirApproxRowField hJ s h a score sd.rounds)
    hεn hh2 hm Kp hest' hcert' hc hK1 hR hKR hradius hD hDq hκ
  refine ⟨fun k hk u hu => hdisp.1 k hk u hu, fun k hk u hu => ?_⟩
  rcases hk.lt_or_eq with hk' | rfl
  · exact hdisp.2 k hk' u hu
  · have hex : PosteriorExpMoment prior u (dirApproxCoarsePicard hJ s h z cache
          (dirApproxRowField hJ s h a score sd.rounds) k u) c Kn ∧
        Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u (dirApproxCoarsePicard hJ s h z cache
          (dirApproxRowField hJ s h a score sd.rounds) k u))) ≤ 632 * (12 * L') := by
      rw [dirApproxCoarsePicard_eq_rowsCurve]
      exact hcert k le_rfl u hu
    have := dirDom_lipschitz_of_cert prior u c Kn R' (632 * (12 * L')) (56 / 3 * h * εn)
      (dirApproxCoarsePicard hJ s h z cache (dirApproxRowField hJ s h a score sd.rounds) k u)
      (directCoarsePicard hJ s h z (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) k u)
      hc hK1 hR hKR hradius hD hDq hex.1 hex.2
      (by have := hdisp.1 k le_rfl u hu; rwa [norm_sub_rev] at this)
    rw [norm_sub_rev, norm_sub_rev (dirApproxCoarsePicard hJ s h z cache (dirApproxRowField hJ s h a score sd.rounds) k u)]
    exact this

end Displacement

end SqrtDiffusion.Algorithm.DirectApprox
