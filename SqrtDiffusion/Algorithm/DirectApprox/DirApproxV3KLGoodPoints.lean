import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLGoodPrefix

/-!
# The good event of the v3 KL assembly: the nominal points of the later slots are computed points

`docs/implementation/T5-v3-good-event.md`.  Deterministic form of the nominal points of the auxiliary, Picard node and validation slots, read off the
round induction `DirKLRoundsOut ϑ … m`: each is `z + (e^τ - 1) m̂ + Δ'` with an explicit bound on `‖Δ'‖`.

* `DirKLChain`: the hypotheses of the chain at the exponent `ϑ` (those of `dirKLGood_rounds_prefix`, as one record);
* `dirKLGood_aux_point_form`: the auxiliary point `(k, p)` is `z + (e^{3h} - 1) m̂ + Δ'`, `‖Δ'‖ ≤ 2 C_* e^{c_ρ} J² h B` (`B` the data bound), from `T_k`
  and the nodal errors of round `k`;
* `dirKLGood_node_point_form`: the nominal point of the node `(k, i, j)` at an unshared node is `z + (e^{t-s} - 1) m̂ + Δ'`, `‖Δ'‖ ≤ 4 B h`, from `T_k`
  and the data bound of the rounds `< k`;
* `dirKLGood_val_point_form`: the same for the validation node (the stored candidate `Z^{[K_Pic]}`).
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
noncomputable section
open MeasureTheory ProbabilityTheory Set Classical InformationTheory
open scoped RealInnerProductSpace ENNReal BigOperators

namespace SqrtDiffusion.RhoJ.ExpG
open SqrtDiffusion.Algorithm.DirectApprox
variable {ϑ : ℝ}
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Predictor SqrtDiffusion.DirRes
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.RetainedAssembly
universe u

/-- **The hypotheses of the round chain at the exponent `ϑ`** (those of `dirKLGood_rounds_prefix` that do not concern the history). -/
structure DirKLChain {N : ℕ} (ϑ b d1 h cρ : ℝ) (P : DirApproxParams) (k : DirKLConsts) (kn : DirKLNodeConsts)
    (Ec εn : ℝ) (kl : DirKLKLParams) : Prop where
  hPJ : P.J = N + 1
  p : CoarseTrajectoryScale ϑ (N + 1) b d1 h P.L P.Cstar
  hC : 32 ≤ P.Cstar
  hc0 : 0 ≤ cρ
  hc1 : cρ ≤ ((N + 1 : ℕ) : ℝ) / 20
  hρ : P.ρ = rhoJ cρ (N + 1)
  hκ : P.κmom ≤ 3 / 11
  hstart_exp : ϑ ≤ k.cs ∧ k.Ks ≤ 16 * d1
  hexp_chain : ϑ ≤ k.cf ∧ k.Kf ≤ 16 * d1
  hκn : 0 ≤ kn.κp
  hcn0 : 0 < kn.c
  hcn : kn.c ≤ ϑ / 90
  hEc : h ^ 2 * Ec ^ 2 ≤ 1 / b ^ 3
  hδ : (Real.exp (3 * h) - 1) * Ec +
        2 * P.Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2 * h * dirWireDataBound N b P.L Ec εn ≤
      coarseTrajectoryDelta (N + 1) b h P.L P.Cstar
  hrate : kl.k0 P h + 6 * (2 * P.Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2 * h *
          dirWireDataBound N b P.L Ec εn) * Real.sqrt (11 * (P.κmom * P.L)) +
        2 * (2 * P.Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2 * h * dirWireDataBound N b P.L Ec εn) * Ec ≤
      4 / b
  hεn : 0 ≤ εn
  hKn : 3 * (((2 * ϑ / 15)) * (1 / 2 * Ec ^ 2) + Real.log 4 +
      retainedTrajCCBudget ϑ (12 * P.L) (16 * d1) (coarseTrajectoryQ (N + 1) b)
        (coarseTrajectoryDelta (N + 1) b h P.L P.Cstar) Ec) +
      (Ec + 4 * dirWireDataBound N b P.L Ec εn * h) ^ 2 ≤ kn.K
  hεnB : dirKLNodeBoundAt P kn (632 * (12 * P.L)) ≤ εn

section Points

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- **The auxiliary point `(k, p)` is `z + (e^{3h} - 1) m̂ + Δ'`** with `‖Δ'‖ ≤ 2 C_* e^{c_ρ} J² h B`, from `T_k` and the nodal errors `≤ ε_n` of round `k`. -/
theorem dirKLGood_aux_point_form {N : ℕ} (hN : 0 < N) {b d1 h cρ s : ℝ} (P : DirApproxParams) (hJ : 2 ≤ P.J)
    (kn : DirKLNodeConsts) (k : DirKLConsts) (Ec εn : ℝ) (kl : DirKLKLParams)
    (C : DirKLChain (N := N) ϑ b d1 h cρ P k kn Ec εn kl)
    (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (z : EuclideanSpace ℝ ι) (sd : DirApproxV3KLSeeds P ι)
    (kk : ℕ) (pt : HullIndex P.J)
    (hcache : ‖dirApproxV3Cache score s z - Channel.posteriorMean prior s z‖ ≤ Ec)
    (hT : PositiveTrajectoryTested ϑ prior s z (hullTestedTime s h)
      (directComputedAuxPoint (N + 1) h P.Cstar (rhoJ cρ (N + 1)) z (dirApproxV3Cache score s z)
        (dirPropArr hN s h (dirApproxV3Cache score s z) (dirKLRowField P hJ s h score z sd)
          (dirKLPrev P hJ s h score z sd) kk))
      (12 * P.L) (16 * d1) (coarseTrajectoryQ (N + 1) b) (coarseTrajectoryDelta (N + 1) b h P.L P.Cstar))
    (hest : ∀ q j' : Fin (N + 1), dirWireNodeErr prior hN s h (dirKLRowField P hJ s h score z sd kk)
      (dirKLPrev P hJ s h score z sd kk) q j' ≤ εn) :
    ∃ Δ' : EuclideanSpace ℝ ι,
      dirApproxV3VAuxPoint P hJ s h score z sd.toV3 kk pt =
        z + (Real.exp (3 * h) - 1) • dirApproxV3Cache score s z + Δ' ∧
      ‖Δ'‖ ≤ 2 * P.Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2 * h * dirWireDataBound N b P.L Ec εn := by
  have hh : 0 < h := C.p.step_pos
  have hPJ := C.hPJ
  have hρ := C.hρ
  have p := C.p
  have hC := C.hC
  have hc0 := C.hc0
  have hc1 := C.hc1
  have hEc := C.hEc
  set cache := dirApproxV3Cache score s z with hcache_def
  obtain ⟨J0, Jc, Kp, Nv, a, Cs, ρ0, L', κm, ℓ, κx, ε, κr⟩ := P
  dsimp only at hPJ
  subst hPJ
  expose_names
  dsimp only at hρ hT hest p hC hEc ⊢
  have hshift := dirKLGood_aux_shift prior hN p hC hc0 hc1 z cache
    (dirKLRowField _ hJ s h score z sd) (dirKLPrev _ hJ s h score z sd) rfl (fun kk => rfl) Ec εn hcache hEc kk
    hT hest pt
  have hcoef : coarseCoefficient hJ (dirApproxV3VRoundData _ hJ s h score z sd.toV3 kk) =
      dirPropArr hN s h cache (dirKLRowField _ hJ s h score z sd) (dirKLPrev _ hJ s h score z sd) (kk + 1) := by
    funext i r
    rw [dirWire_coarseCoefficient_eq, dirKL_roundData_eq hh kk]; rfl
  have hpt : dirApproxV3VAuxPoint _ hJ s h score z sd.toV3 kk pt =
      directComputedAuxPoint (N + 1) h Cs (rhoJ cρ (N + 1)) z cache
        (dirPropArr hN s h cache (dirKLRowField _ hJ s h score z sd) (dirKLPrev _ hJ s h score z sd) (kk + 1))
        pt := by
    unfold dirApproxV3VAuxPoint
    rw [SqrtDiffusion.Algorithm.DirectApprox.dirApproxAuxQueryPoint_eq_directComputed, hcoef]
    exact congrArg (fun r => directComputedAuxPoint (N + 1) h Cs r z cache _ pt) hρ
  refine ⟨dirCertAuxShift (N + 1) h Cs (rhoJ cρ (N + 1))
    (dirPropArr hN s h cache (dirKLRowField _ hJ s h score z sd) (dirKLPrev _ hJ s h score z sd) (kk + 1)) pt, ?_, hshift⟩
  rw [hpt, directComputedAuxPoint_eq_euler_add]
  unfold Tests.cachedEulerPoint
  rfl

/-- A time in a panel lies in `[s, s + h]`. -/
theorem dirKLGood_panel_time_mem {N : ℕ} (hN : 0 < N) {s h : ℝ} (hh : 0 < h) (i : Fin (N + 1)) {t : ℝ}
    (ht : t ∈ directCoarsePanel (N + 1) s h i) : s ≤ t ∧ t ≤ s + h := by
  have hJ : 2 ≤ N + 1 := by omega
  have h1 : t ∈ ⋃ i : Fin (N + 1), directCoarsePanel (N + 1) s h i := mem_iUnion.mpr ⟨i, ht⟩
  rw [iUnion_directCoarsePanel hJ s hh] at h1
  have hst := directCoarseStartup_pos (N + 1) hh
  exact ⟨by linarith [h1.1], h1.2⟩

/-- **The nominal point of an unshared Picard node `(k, i, j)` is `z + (e^{t-s} - 1) m̂ + Δ'`**, `t` the node time, `‖Δ'‖ ≤ 4 B h`
(`B` the data bound of the rounds `< k`). -/
theorem dirKLGood_node_point_form {N : ℕ} (hN : 0 < N) {b d1 h cρ s : ℝ} (P : DirApproxParams) (hJ : 2 ≤ P.J)
    (kn : DirKLNodeConsts) (k : DirKLConsts) (Ec εn : ℝ) (kl : DirKLKLParams)
    (C : DirKLChain (N := N) ϑ b d1 h cρ P k kn Ec εn kl)
    (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (z : EuclideanSpace ℝ ι) (sd : DirApproxV3KLSeeds P ι)
    (kk : ℕ) (i j : Fin P.J) (hns : ¬ (i.val ≠ 0 ∧ j.val = 0))
    (hB0 : 0 ≤ dirWireDataBound N b P.L Ec εn)
    (hdata : ∀ j' : ℕ, kk = j' + 1 → ∀ q' j'' : Fin (N + 1), ‖dirResData hN s h (dirApproxV3Cache score s z)
      (dirKLRowField P hJ s h score z sd j') (dirKLPrev P hJ s h score z sd j') q' j''‖ ≤ dirWireDataBound N b P.L Ec εn) :
    ∃ Δ' : EuclideanSpace ℝ ι,
      dirKLNodeNominal P hJ s h score z sd kk i j =
        z + (Real.exp (coarseNode hJ s h i j - s) - 1) • dirApproxV3Cache score s z + Δ' ∧
      ‖Δ'‖ ≤ 4 * dirWireDataBound N b P.L Ec εn * h ∧ 0 ≤ coarseNode hJ s h i j - s ∧
        coarseNode hJ s h i j - s ≤ h := by
  have hh : 0 < h := C.p.step_pos
  have hPJ := C.hPJ
  have p := C.p
  have hρ := C.hρ
  have hid := dirKL_node_identification (hJ := hJ) (s := s) (score := score) (z := z) (sd := sd) hh kk i j
  rw [dirApproxOwner_of_unshared i j hns] at hid
  obtain ⟨-, hx, -⟩ := hid
  dsimp only at hx
  set cache := dirApproxV3Cache score s z with hcache_def
  obtain ⟨J0, Jc, Kp, Nv, a, Cs, ρ0, L', κm, ℓ, κx, ε, κr⟩ := P
  dsimp only at hPJ
  subst hPJ
  expose_names
  dsimp only at p hdata hB0 ⊢
  have hmem : coarseNode hJ s h i j ∈ directCoarsePanel (N + 1) s h i := by
    have hab : directCoarseEndpoint (N + 1) s h i.castSucc < directCoarseEndpoint (N + 1) s h i.succ :=
      sub_pos.mp (directCoarsePanel_width_pos (N + 1) s hh i)
    exact lobattoNode_mem (by omega : 2 ≤ N + 1) (directCoarseEndpoint (N + 1) s h i.castSucc)
      (directCoarseEndpoint (N + 1) s h i.succ) hab.le j
  obtain ⟨Δ', hΔ, hΔn⟩ := dirKLGood_node_displacement hN p z cache (dirKLRowField _ hJ s h score z sd)
    (dirKLPrev _ hJ s h score z sd) rfl (fun kk => rfl) _ hB0 kk hdata i hmem
  have ht := dirKLGood_panel_time_mem hN hh i hmem
  exact ⟨Δ', by rw [hx]; exact hΔ, hΔn, by linarith [ht.1], by linarith [ht.2]⟩

/-- **The nominal point of the validation node `(i, j)` is `z + (e^{t-s} - 1) m̂ + Δ'`** with `‖Δ'‖ ≤ 4 B h` (the stored candidate `Z^{[K_Pic]}`). -/
theorem dirKLGood_val_point_form {N : ℕ} (hN : 0 < N) {b d1 h cρ s : ℝ} (P : DirApproxParams) (hJ : 2 ≤ P.J)
    (hNv : 0 < P.Nval)
    (kn : DirKLNodeConsts) (k : DirKLConsts) (Ec εn : ℝ) (kl : DirKLKLParams)
    (C : DirKLChain (N := N) ϑ b d1 h cρ P k kn Ec εn kl)
    (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (z : EuclideanSpace ℝ ι) (sd : DirApproxV3KLSeeds P ι)
    (i : Fin P.J) (j : Fin (P.Nval + 1))
    (hB0 : 0 ≤ dirWireDataBound N b P.L Ec εn)
    (hdata : ∀ j' : ℕ, P.K = j' + 1 → ∀ q' j'' : Fin (N + 1), ‖dirResData hN s h (dirApproxV3Cache score s z)
      (dirKLRowField P hJ s h score z sd j') (dirKLPrev P hJ s h score z sd j') q' j''‖ ≤ dirWireDataBound N b P.L Ec εn) :
    ∃ Δ' : EuclideanSpace ℝ ι,
      dirKLValNominal P hJ hNv s h score z sd i j =
        z + (Real.exp (dirApproxValNode hNv s h i j - s) - 1) • dirApproxV3Cache score s z + Δ' ∧
      ‖Δ'‖ ≤ 4 * dirWireDataBound N b P.L Ec εn * h ∧ 0 ≤ dirApproxValNode hNv s h i j - s ∧
        dirApproxValNode hNv s h i j - s ≤ h := by
  have hh : 0 < h := C.p.step_pos
  have hPJ := C.hPJ
  have p := C.p
  have hx : dirKLValNominal P hJ hNv s h score z sd i j =
      dirKLPrev P hJ s h score z sd P.K (dirApproxValNode hNv s h i j) := by
    unfold dirKLValNominal dirApproxValPoint
    exact congrFun (dirKL_storedBefore_eval (sd := sd) hh P.K) _
  set cache := dirApproxV3Cache score s z with hcache_def
  obtain ⟨J0, Jc, Kp, Nv, a, Cs, ρ0, L', κm, ℓ, κx, ε, κr⟩ := P
  dsimp only at hPJ
  subst hPJ
  expose_names
  dsimp only at p hdata hB0 hx hNv ⊢
  have hmem : dirApproxValNode hNv s h i j ∈ directCoarsePanel (N + 1) s h i := by
    have hab : directCoarseEndpoint (N + 1) s h i.castSucc < directCoarseEndpoint (N + 1) s h i.succ :=
      sub_pos.mp (directCoarsePanel_width_pos (N + 1) s hh i)
    exact lobattoNode_mem (by omega : 2 ≤ Nv + 1) (directCoarseEndpoint (N + 1) s h i.castSucc)
      (directCoarseEndpoint (N + 1) s h i.succ) hab.le j
  obtain ⟨Δ', hΔ, hΔn⟩ := dirKLGood_node_displacement hN p z cache (dirKLRowField _ hJ s h score z sd)
    (dirKLPrev _ hJ s h score z sd) rfl (fun kk => rfl) _ hB0 Kp hdata i hmem
  have ht := dirKLGood_panel_time_mem hN hh i hmem
  exact ⟨Δ', by rw [hx]; exact hΔ, hΔn, by linarith [ht.1], by linarith [ht.2]⟩

end Points

end SqrtDiffusion.RhoJ.ExpG
