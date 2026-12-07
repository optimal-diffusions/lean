import SqrtDiffusion.Algorithm.DirectApprox.DirApproxWireProgram

/-!
# Direct route, wiring (gaps A and B): the ordered stage induction on the executed coarse step

Manuscript: `predictor_approximate_scores.tex`, proof of `lem:propagation` ("Nodal estimates for the next update",
"New tests and certificates"), on the direct construction, for the actual run of `alg:approximate-coarse-step`.

`dirWire_rounds_tested` is the induction over the score evaluations in the order of computation, on the history
`q = (z, f)` (starting point and flat seeds) outside the false acceptance events:

* the tests of the prefix (starting, Euler look-ahead, mixed-time) and of the auxiliary points of rounds `< K` were
  reached and accepted, no false acceptance event of `dirWireFlag` (second moment tests, mixed-time test and the
  node stage) occurs at a reached slot (hypothesis `hq`), the localization and score side conditions hold at the
  test slots, and the prescribed score errors hold at the node queries;
* then the nodal estimates of every round `k < K` have error at most `ε_n` (the localization at the nodes is
  *derived* from the previous round, `dirWire_node_moment`), `T_k` holds for every `k ≤ K`
  (`PositiveTrajectoryTested` at the computed auxiliary points of the round `k - 1`), and the centered nodal data
  of every round are bounded by `B = 2 √(128 C(2) Q (12 L)) + 2 E_c + ε_n`.

The conclusion is stated for the program's own objects (`dirApproxVAuxPoint`, the realized field
`dirApproxRowField`, the data `dirApproxVRoundData`).  `P.J = N + 1` is obtained by destructuring the parameter
record.  Hypotheses that remain explicit: the false acceptance and reach events (their probability is the union
bound of `DirApproxWireUnion.lean`), the score side conditions (the first prescribed score failure, item (ii) of
`prop:predictor-certificate`), the localization side conditions at the *test* slots (gap C: they are imposed at
the computed points) and the numerical margins.  Nothing here is a statement about probability.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace BigOperators

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Predictor SqrtDiffusion.DirRes
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.RetainedAssembly
universe u

/-- The slots used by the first `K` rounds: the prefix tests, the Picard nodes of the rounds `< K` and the
auxiliary tests of the rounds `< K`. -/
def DirWireSlots (P : DirApproxParams) (K : ℕ) (σ : DirApproxSlot P) : Prop :=
  σ = .startCov ∨ σ = .eulerCov ∨ σ = .mixed ∨ (∃ k i j, k.val < K ∧ σ = .node k i j) ∨
    ∃ k p, k.val < K ∧ σ = .auxCov k p

section Good

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (kn : DirWireNodeConsts) (Ec j0 : ℝ)
  (side : DirApproxSlot P → Set (EuclideanSpace ℝ ι × DirApproxFlat P ι))

/-- **Acceptance (reach, side conditions) outside the false acceptance events gives the conclusion**, node
stage included. -/
theorem dirWire_conclusion_of_good (q : EuclideanSpace ℝ ι × DirApproxFlat P ι) (σ : DirApproxSlot P)
    (hreach : q ∈ dirApproxReach P hJ s h score σ) (hacc : q ∈ dirApproxDecisionSet P hJ s h score σ)
    (hside : q ∈ side σ)
    (hq : q ∉ ⋃ τ, dirApproxReach P hJ s h score τ ∩ dirWireFlag prior P hJ s h score kn Ec j0 side τ) :
    dirWireConclusion prior P hJ s h score kn Ec j0 σ q.1 (dirApproxToSeeds q.2) := by
  by_contra hc
  exact hq (Set.mem_iUnion.mpr ⟨σ, hreach, ⟨hacc, hside⟩, hc⟩)

end Good

/-- **The ordered stage induction on the executed coarse step** (gaps A and B; deterministic on a history
outside the false acceptance events).  Let `q = (z, f)` be a history at which the starting, Euler look-ahead,
mixed-time tests, the Picard nodes of the rounds `< K` and the auxiliary tests of the rounds `< K` were reached
and accepted (`hreach`, `hacc`), at which no false acceptance event `dirWireFlag` occurs at any reached slot
(`hq`), at which the localization and score side conditions hold at the test slots (`hside`: they are imposed at
the *computed* points, gap C) and the prescribed score errors hold at the node queries (`hscoreNode`).  Then, for
`P.J = N + 1`, `P.ρ = ρ_J`, `km.K = 16 𝔡₁`, and the numerical margins:
* `T_0`: the exact posteriors at the Euler look-ahead point satisfy `PositiveTrajectoryTested`;
* for every `j < K`, `PositiveTrajectoryTested` holds for the exact posteriors at the executed auxiliary points
  `dirApproxVAuxPoint … j` with `(12 L, 16 𝔡₁, Q, δ)`;
* for every round `k < K` the realized nodal estimates have error at most `ε_n`
  (the localization at the nodes is *derived* from the previous round);
* the centered nodal data of every round `k < K` are bounded by `dirWireDataBound`
  (the hypothesis `hB` of `dirRes_coarse_sound_stored`). -/
theorem dirWire_rounds_tested {ι : Type u} [Fintype ι]
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    {N : ℕ} (hN : 0 < N) {b d1 h cρ s : ℝ} (P : DirApproxParams) (hPJ : P.J = N + 1) (hJ : 2 ≤ P.J)
    (p : CoarseTrajectoryScale (N + 1) b d1 h P.L P.Cstar) (hC : 32 ≤ P.Cstar) (hc0 : 0 ≤ cρ)
    (hc1 : cρ ≤ ((N + 1 : ℕ) : ℝ) / 20) (hρ : P.ρ = rhoJ cρ (N + 1)) (hκ : P.κmom ≤ 3 / 11)
    (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (km : DirPropConsts) (kn : DirWireNodeConsts)
    (Ec j0 εn : ℝ) (K : ℕ) (hK : K ≤ P.K) (hkmK : km.K = 16 * d1) (hκn : 0 ≤ kn.κ) (hcn0 : 0 < kn.c)
    (hcn : kn.c ≤ 1 / 2880)
    (q : EuclideanSpace ℝ ι × DirApproxFlat P ι) (mixedSide : Set (EuclideanSpace ℝ ι × DirApproxFlat P ι))
    (hq : q ∉ ⋃ σ, dirApproxReach P hJ s h score σ ∩
      dirWireFlag prior P hJ s h score kn Ec j0 (dirWireSide prior P hJ s h score km kn mixedSide) σ)
    (hreach : ∀ σ, DirWireSlots P K σ → q ∈ dirApproxReach P hJ s h score σ)
    (hacc : ∀ σ, DirWireSlots P K σ → q ∈ dirApproxDecisionSet P hJ s h score σ)
    (hside : ∀ σ, DirWireSlots P K σ → (∀ k i j, σ ≠ .node k i j) →
      q ∈ dirPropSide prior P hJ s h score km mixedSide σ)
    (hscoreNode : ∀ k : Fin P.K, k.val < K → ∀ i j : Fin P.J,
      DirWireNodeScore prior P kn (Oracle.normalizedField score) (coarseNode hJ s h i j)
        (dirWireNodeNominal P hJ s h score q.1 (dirApproxToSeeds q.2) k.val i j) (q.2 (.node k i j)))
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
        ‖dirApproxVRoundData P hJ s h score q.1 (dirApproxToSeeds q.2) k i j‖ ≤
          dirWireDataBound N b P.L Ec εn) := by
  classical
  have hh : 0 < h := p.step_pos
  set z := q.1 with hz
  set sd := dirApproxToSeeds q.2 with hsd
  set cache := dirApproxVCache P s score z sd with hcache_def
  -- conclusions of the accepted tests outside the false acceptance events
  have hsideW : ∀ σ, DirWireSlots P K σ → (∀ k i j, σ ≠ .node k i j) →
      q ∈ dirWireSide prior P hJ s h score km kn mixedSide σ := by
    intro σ hσ hn
    cases σ with
    | node k i j => exact absurd rfl (hn k i j)
    | _ => exact hside _ hσ hn
  have hconcl : ∀ σ, DirWireSlots P K σ → (∀ k i j, σ ≠ .node k i j) →
      dirWireConclusion prior P hJ s h score kn Ec j0 σ q.1 (dirApproxToSeeds q.2) := fun σ hσ hn =>
    dirWire_conclusion_of_good prior P hJ s h score kn Ec j0
      (dirWireSide prior P hJ s h score km kn mixedSide) q σ (hreach σ hσ) (hacc σ hσ) (hsideW σ hσ hn) hq
  have hstartC : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ 3 * (P.κmom * P.L) ∧
      ‖cache - Channel.posteriorMean prior s z‖ ≤ Ec :=
    hconcl .startCov (Or.inl rfl) (by nofun)
  have heulerC : Tests.approxMomTarget prior s (Real.exp (3 * h)) cache
      (Tests.cachedEulerPoint z cache (Real.exp (3 * h))) ≤ 11 * (P.κmom * P.L) :=
    hconcl .eulerCov (Or.inr (Or.inl rfl)) (by nofun)
  have hmixedC : (jeffreysDiv (Channel.posterior prior s z) (Channel.posterior prior (s + 3 * h)
      (Tests.cachedEulerPoint z cache (Real.exp (3 * h))))).toReal ≤ j0 :=
    hconcl .mixed (Or.inr (Or.inr (Or.inl rfl))) (by nofun)
  have hauxC : ∀ k : Fin P.K, k.val < K → ∀ pt : HullIndex P.J,
      Tests.approxMomTarget prior s (Real.exp (3 * h)) cache
        (dirApproxVAuxPoint P hJ s h score z sd k.val pt) ≤ 11 * (P.κmom * P.L) := fun k hk pt =>
    hconcl (.auxCov k pt) (Or.inr (Or.inr (Or.inr (Or.inr ⟨k, pt, hk, rfl⟩)))) (by nofun)
  -- localization at the test slots
  have hlocStart : PosteriorExpMoment prior s z (1 / 32) (16 * d1) := by
    have := (hside .startCov (Or.inl rfl) (by nofun)).1
    rw [← hkmK]; exact this
  have hlocEuler : PosteriorExpMoment prior (s + 3 * h) (Tests.cachedEulerPoint z cache (Real.exp (3 * h)))
      (1 / 32) (16 * d1) := by
    have := (hside .eulerCov (Or.inr (Or.inl rfl)) (by nofun)).1
    rw [← hkmK]; exact this
  have hlocAux : ∀ k : Fin P.K, k.val < K → ∀ pt : HullIndex P.J,
      PosteriorExpMoment prior (s + 3 * h) (dirApproxVAuxPoint P hJ s h score z sd k.val pt) (1 / 32)
        (16 * d1) := fun k hk pt => by
    have := (hside (.auxCov k pt) (Or.inr (Or.inr (Or.inr (Or.inr ⟨k, pt, hk, rfl⟩)))) (by nofun)).1
    rw [← hkmK]; exact this

  obtain ⟨J0, Jc, Kp, Nv, a, C, ρ0, L', κm, ℓ, κx, ε, κr⟩ := P
  dsimp only at hPJ
  subst hPJ
  expose_names
  dsimp only at hρ
  have hr := Predictor.rhoJ_range (J := N + 1) (cρ := cρ) (Nat.succ_pos N) hc0 hc1
  have hδ0 := p.delta_nonneg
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
  have key := dirWire_rounds_nodes prior hN p _ kn hκn hcn0 hcn hC hc0 hc1 z cache
    (dirWireRowField _ hJ s h score sd) (dirWirePrev _ hJ s h score z sd) rfl (fun k => rfl) _ Ec j0 εn K hκ
    hstartC.1 hstartC.2 hEc heulerC hmixedC hlocStart hlocEuler ?hAuxA ?hexp hδ hrate hεn hKn hεnB ?hnode
  case hAuxA =>
    intro k hk pt
    have := hauxC ⟨k, lt_of_lt_of_le hk hK⟩ hk pt
    rw [hpt k pt] at this
    exact this
  case hexp =>
    intro k hk pt
    have := hlocAux ⟨k, lt_of_lt_of_le hk hK⟩ hk pt
    rw [hpt k pt] at this
    exact this
  case hnode =>
    intro k hk hloc q' j'
    have hkP : k < Kp := lt_of_lt_of_le hk hK
    obtain ⟨ht, hx, he⟩ := dirWire_node_identification (hJ := hJ) (z := z) (sd := sd) hh k q' j'
    have hr' := hreach (.node ⟨k, hkP⟩ (dirApproxOwner q' j').1 (dirApproxOwner q' j').2)
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, hk, rfl⟩))))
    have ha' := hacc (.node ⟨k, hkP⟩ (dirApproxOwner q' j').1 (dirApproxOwner q' j').2)
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, hk, rfl⟩))))
    have hl : PosteriorExpMoment prior (coarseNode hJ s h (dirApproxOwner q' j').1 (dirApproxOwner q' j').2)
        (dirWireNodeNominal _ hJ s h score z sd k (dirApproxOwner q' j').1 (dirApproxOwner q' j').2)
        kn.c kn.K := by
      rw [ht, hx]; exact hloc q' j'
    have hmem := (⟨hl, hscoreNode ⟨k, hkP⟩ hk (dirApproxOwner q' j').1 (dirApproxOwner q' j').2⟩ :
      q ∈ dirWireSide prior _ hJ s h score km kn mixedSide
        (.node ⟨k, hkP⟩ (dirApproxOwner q' j').1 (dirApproxOwner q' j').2))
    have hc := dirWire_conclusion_of_good prior _ hJ s h score kn Ec j0
      (dirWireSide prior _ hJ s h score km kn mixedSide) q _ hr' ha' hmem hq
    change ‖dirWireNodeEst _ hJ s h score z sd k (dirApproxOwner q' j').1 (dirApproxOwner q' j').2 -
        Channel.posteriorMean prior (coarseNode hJ s h (dirApproxOwner q' j').1 (dirApproxOwner q' j').2)
          (dirWireNodeNominal _ hJ s h score z sd k (dirApproxOwner q' j').1 (dirApproxOwner q' j').2)‖ ≤
      dirWireNodeBound prior _ kn (coarseNode hJ s h (dirApproxOwner q' j').1 (dirApproxOwner q' j').2)
        (dirWireNodeNominal _ hJ s h score z sd k (dirApproxOwner q' j').1 (dirApproxOwner q' j').2) at hc
    rw [ht, hx, ← he] at hc
    exact hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := key.1 0 (Nat.zero_le _)
    have e : directComputedAuxPoint (N + 1) h C (rhoJ cρ (N + 1)) z cache
        (dirPropArr hN s h cache (dirWireRowField _ hJ s h score sd) (dirWirePrev _ hJ s h score z sd) 0) =
        fun _ => dirApproxVEulerPoint _ s h score z sd := funext hzero
    rw [e] at this
    exact this
  · intro j hj
    have := key.1 (j + 1) hj
    have e : (fun pt => dirApproxVAuxPoint _ hJ s h score z sd j pt) =
        directComputedAuxPoint (N + 1) h C (rhoJ cρ (N + 1)) z cache
          (dirPropArr hN s h cache (dirWireRowField _ hJ s h score sd) (dirWirePrev _ hJ s h score z sd)
            (j + 1)) := funext (hpt j)
    rw [e]
    exact this
  · intro k hk i j
    exact key.2 k hk i j
  · intro k hk i j
    rw [dirWire_roundData_eq hh k]
    exact dirRes_data_bound_of_previous prior hN p.step_pos p.computed_three_h_le_log_two hC hr.1 hr.2
      (key.1 k hk.le) hstartC.2 (p.computed_tilt_guard hδ0 le_rfl hEc)
      (p.computed_epsilon_sq_guard hδ0 le_rfl hEc)
      (fun q t ht => dirProp_prev_eq_hull hN p.step_pos z cache (dirWireRowField _ hJ s h score sd)
        (dirWirePrev _ hJ s h score z sd) rfl (fun k => rfl) k q ht) (key.2 k hk) i j

end SqrtDiffusion.Algorithm.DirectApprox
