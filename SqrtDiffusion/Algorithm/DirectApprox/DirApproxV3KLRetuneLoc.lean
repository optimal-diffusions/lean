import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLRetune

/-!
# The forward KL localization at the exponent `1/131` (level `40 d₁ + 1218 ≤ C₀ D`)

`docs/implementation/T5-v3-kl-retune.md`, Section 6 (review finding D2).  The cap `1/10400` of `dirKLGood_last_locFull'` comes only from reusing
`ExpG.expMoment_at_point` (Jensen scaling to the level `16 d₁` of the side family).  The forward KL stage tolerates the level `C₀ D = 12 𝔡₂ = 12 𝔏₂ 𝔡₁`, so
`forwardPreserving_thirtyTwo` (exponent `1/131`, level `(5/2)(16 d₁) + 1218`, at a computed point with displacement `‖Δ‖ ≤ 1`) applies directly:

* `klRetune_loc_computed_point`, `klRetune_euler_loc`: the exponential moment `(1/131, 40 d₁ + 1218)` at the computed point and at every Euler quadrature point;
* `klRetune_last_locFull`: `dirKLGood_last_locFull'` with `hc0 : kl.c₀ ≤ 1/131`, `hD : 40 d₁ + 1218 ≤ kl.C₀ kl.D`;
* `klRetuneIncl_of_chain`, `dirKLGoodIncl_of_expInputs_retune131`: `DirKLGoodIncl` with the same hypotheses; at the schedule `c₀ = 1/131` is admissible
  (`schedKLGuardsExp` for every `c ∈ [10⁻⁶, 1/32]`, in particular `1/131`).
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
noncomputable section
open MeasureTheory ProbabilityTheory Set Classical InformationTheory
open scoped RealInnerProductSpace ENNReal BigOperators

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Predictor SqrtDiffusion.DirRes
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.RetainedAssembly DirApproxSchedData
universe u

section Moments

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- **Exponential moment bound `(1/131, 40 d₁ + 1218)` at the computed point** `z + (e^τ - 1) m̂ + Δ'`, from the starting event `(1/32, 16 d₁)` and the cache error
(`forwardPreserving_thirtyTwo` directly, with `‖Δ‖² ≤ 1`; no Jensen scaling to the level `16 d₁`). -/
theorem klRetune_loc_computed_point (s τ h : ℝ) (z Δ' mhat : EuclideanSpace ℝ ι) {d1 E δ' : ℝ}
    (hd1 : 1 ≤ d1) (hstart : PosteriorExpMoment prior s z (1 / 32) (16 * d1)) (hτ0 : 0 ≤ τ) (hτh : τ ≤ 3 * h)
    (h3e : Real.exp (3 * h) ≤ 1 + 1 / 2048) (hcache : ‖mhat - Channel.posteriorMean prior s z‖ ≤ E)
    (hΔ' : ‖Δ'‖ ≤ δ') (hsmall : (Real.exp τ - 1) * E + δ' ≤ 1) :
    PosteriorExpMoment prior (s + τ) (z + (Real.exp τ - 1) • mhat + Δ') (1 / 131) (5 / 2 * (16 * d1) + 1218 * 1) := by
  have hpt : z + (Real.exp τ - 1) • mhat + Δ' =
      channelEulerPoint prior s τ z ((Real.exp τ - 1) • (mhat - Channel.posteriorMean prior s z) + Δ') := by
    unfold channelEulerPoint
    module
  rw [hpt]
  have hΔ := dirKLGood_displacement_le prior s τ z Δ' mhat hτ0 hcache hΔ' hsmall
  have hΔ2 : ‖(Real.exp τ - 1) • (mhat - Channel.posteriorMean prior s z) + Δ'‖ ^ 2 ≤ 1 := by
    have := norm_nonneg ((Real.exp τ - 1) • (mhat - Channel.posteriorMean prior s z) + Δ')
    nlinarith
  exact forwardPreserving_thirtyTwo prior s τ h z _ (K₀ := 16 * d1) (A := 16) (d₁ := d1) (Dd := 1)
    (by linarith) le_rfl hstart hτ0 hτh h3e hΔ2

end Moments

section Euler131

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (P : DirApproxParams)

/-- **Exponential moment bound `(1/131, 40 d₁ + 1218)` at every Euler quadrature point.** -/
theorem klRetune_euler_loc (s h : ℝ) (z cache : EuclideanSpace ℝ ι) {d1 E : ℝ} (hd1 : 1 ≤ d1)
    (hstart : PosteriorExpMoment prior s z (1 / 32) (16 * d1)) (hcache : ‖cache - Channel.posteriorMean prior s z‖ ≤ E)
    (hh : 0 ≤ h) (h3e : Real.exp (3 * h) ≤ 1 + 1 / 2048) (hsmall : (Real.exp (3 * h) - 1) * E ≤ 1)
    (j : Fin (P.J + 2)) :
    PosteriorExpMoment prior (dirApproxV3KLTime P s h j) (dirApproxV3KLPoint P h z cache j) (1 / 131)
      (5 / 2 * (16 * d1) + 1218 * 1) := by
  obtain ⟨hl0, hlh, -, -⟩ := dirKLGood_euler_time_bounds P hh j
  have hE0 : 0 ≤ E := (norm_nonneg _).trans hcache
  have := klRetune_loc_computed_point prior s (Real.log (dirApproxV3KLScale P h j)) h z (0 : EuclideanSpace ℝ ι)
    cache hd1 hstart hl0 hlh h3e hcache (le_refl _) (dirKLGood_euler_small P hh hE0 hsmall j)
  rw [dirKLGood_euler_point_eq P hh z cache j] at this
  exact this

end Euler131

section Slots131

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {P : DirApproxParams} {hJ : 2 ≤ P.J} {hNv : 0 < P.Nval} {s h : ℝ}
  {score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {k : DirKLConsts} {kn kv : DirKLNodeConsts} {Ec : ℝ}
  {kl : DirKLKLParams} {d1 : ℝ}

/-- **The localization `dirKLKLLocFull` of the last Euler slot at the exponent `kl.c₀ ≤ 1/131`**: as `dirKLGood_last_locFull'`, with the exponential moment bound at every
quadrature point from `klRetune_euler_loc` (exponent `1/131`, level `40 d₁ + 1218`) instead of the Jensen-scaled `(ϑ, 16 d₁)`; the level condition is
`40 d₁ + 1218 ≤ kl.C₀ kl.D` (at the schedule `kl.C₀ kl.D = 12 𝔡₂`). -/
theorem klRetune_last_locFull (Num : DirKLGoodNum h d1 Ec k kn kv) {q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι}
    (hret : q ∈ dirKLAsmRetained prior P hJ hNv s h score k kn kv Ec kl (.eulerCov (Fin.last P.J)))
    (hlast : q ∈ dirKLConclSet prior P hJ s h score Ec (.eulerCov (Fin.last P.J)))
    (hκs : kl.κ ≤ k.cs) (hKs : k.Ks ≤ kl.K0)
    (hcache2 : Ec ^ 2 ≤ kl.d1) (hd1L : kl.d1 ≤ kl.L)
    (hcov : 3 * (P.κmom * P.L) ≤ kl.L) (hnodeL : 11 * (P.κmom * P.L) ≤ kl.L)
    (hc0 : kl.c0 ≤ 1 / 131)
    (hD : 5 / 2 * (16 * d1) + 1218 * 1 ≤ kl.C0 * kl.D)
    (hprec : ∀ j : Fin (P.J + 2), Tests.approxKLPrecision (Real.exp (3 * h)) P.a P.J j * 2 ^ 2 * kl.D ≤
      Posterior.conditioningPrecisionThreshold (kl.c0 / 2)
        (Posterior.conditioningRadiusCoefficient (kl.c0 / 2) (kl.C0 + kl.c0) kl.rate)) :
    dirKLKLLocFull prior P s h score kl.c0 kl.C0 kl.rate kl.D kl.L kl.κ kl.K0 kl.d1 q.1 := by
  have hcache := dirKLGood_retained_cache prior hret (dirKLGood_cache_lt_euler (Fin.last P.J))
  have hEc0 : 0 ≤ Ec := (norm_nonneg _).trans hcache
  have hstart := dirKLGood_retained_start prior hret (dirKLGood_start_lt_euler (Fin.last P.J)) Num
  have hstartLoc : PosteriorExpMoment prior s q.1 kl.κ kl.K0 :=
    (((dirKLGood_retained_before prior hret (dirKLGood_start_lt_euler (Fin.last P.J))).1.1.1).mono hκs).mono_budget hKs
  have hcache2' : ‖dirApproxV3Cache score s q.1 - Channel.posteriorMean prior s q.1‖ ^ 2 ≤ kl.d1 := by
    have h0 := norm_nonneg (dirApproxV3Cache score s q.1 - Channel.posteriorMean prior s q.1)
    nlinarith
  have hstartC : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s q.1)) ≤ 3 * (P.κmom * P.L) :=
    dirKLGood_conclusion_slot prior (σ := .startCov) (by nofun) (by nofun)
      (dirKLGood_retained_before prior hret (dirKLGood_start_lt_euler (Fin.last P.J))).2
      (dirKLGood_retained_decision prior hret (dirKLGood_start_lt_euler (Fin.last P.J)))
  have hnode : ∀ j : Fin (P.J + 2), j ≠ 0 →
      Tests.approxMomTarget prior s (Tests.approxKLScale (Real.exp (3 * h)) P.J j) (dirApproxV3Cache score s q.1)
        (Tests.approxKLPoint (Real.exp (3 * h)) P.J q.1 (dirApproxV3Cache score s q.1) j) ≤ kl.L := by
    intro j hj
    obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 hj
    by_cases hl : l = Fin.last P.J
    · subst hl
      have : Tests.approxMomTarget prior s (dirApproxV3KLScale P h (Fin.last P.J).succ) (dirApproxV3Cache score s q.1)
          (dirApproxV3KLPoint P h q.1 (dirApproxV3Cache score s q.1) (Fin.last P.J).succ) ≤ 11 * (P.κmom * P.L) := hlast
      exact this.trans hnodeL
    · have hlt : l < Fin.last P.J := lt_of_le_of_ne (Fin.le_last l) hl
      have hlt' : (.eulerCov l : DirApproxV3KLSlot P) < .eulerCov (Fin.last P.J) := dirKLGood_euler_lt_euler hlt
      have hc := dirKLGood_conclusion_slot prior (σ := .eulerCov l) (by nofun) (by nofun)
        (dirKLGood_retained_before prior hret hlt').2 (dirKLGood_retained_decision prior hret hlt')
      have : Tests.approxMomTarget prior s (dirApproxV3KLScale P h l.succ) (dirApproxV3Cache score s q.1)
          (dirApproxV3KLPoint P h q.1 (dirApproxV3Cache score s q.1) l.succ) ≤ 11 * (P.κmom * P.L) := hc
      exact this.trans hnodeL
  have hexp : ∀ j : Fin (P.J + 2), PosteriorExpMoment prior (s + Real.log (Tests.approxKLScale (Real.exp (3 * h)) P.J j))
      (Tests.cachedEulerPoint q.1 (dirApproxV3Cache score s q.1) (Tests.approxKLScale (Real.exp (3 * h)) P.J j))
      kl.c0 (kl.C0 * kl.D) := by
    intro j
    have := klRetune_euler_loc prior P s h q.1 (dirApproxV3Cache score s q.1) Num.hd1 hstart hcache Num.hh Num.h3e
      Num.hsmall j
    have e : dirApproxV3KLPoint P h q.1 (dirApproxV3Cache score s q.1) j =
        Tests.cachedEulerPoint q.1 (dirApproxV3Cache score s q.1) (Tests.approxKLScale (Real.exp (3 * h)) P.J j) := rfl
    exact (this.mono_exponent hc0).mono_budget hD
  have hvp2 : Real.exp (3 * h) ≤ 2 := by have := Num.h3e; linarith
  refine ⟨⟨fun j => dirKLGood_nodeMomentConditions' prior hcache2' hd1L (Real.one_le_exp (by linarith [Num.hh])) hvp2
    (hstartC.trans hcov) hnode hexp j, hprec⟩, hstartLoc, hcache2'⟩

end Slots131

section Incl131

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (k : DirKLConsts) (kn kv : DirKLNodeConsts) (Ec : ℝ)
  (kl : DirKLKLParams)

/-- **`DirKLGoodIncl` at the forward KL exponent `kl.c₀ ≤ 1/131`** (level `40 d₁ + 1218 ≤ kl.C₀ kl.D`): `dirKLGoodIncl_of_chain` with the last Euler slot discharged by
`klRetune_last_locFull`; the other slot classes are those of the chain.  The side family keeps its exponent `k.c_f ≤ 1/10400` (level `16 d₁`). -/
theorem klRetuneIncl_of_chain {ϑ : ℝ} {N : ℕ} (hN : 0 < N) {b d1 cρ εn : ℝ}
    (C : SqrtDiffusion.RhoJ.ExpG.DirKLChain (N := N) ϑ b d1 h cρ P k kn Ec εn kl)
    (Num : DirKLGoodNum h d1 Ec k kn kv)
    (hκs : kl.κ ≤ k.cs) (hKs : k.Ks ≤ kl.K0)
    (hcache2 : Ec ^ 2 ≤ kl.d1) (hd1L : kl.d1 ≤ kl.L)
    (hcov : 3 * (P.κmom * P.L) ≤ kl.L) (hnodeL : 11 * (P.κmom * P.L) ≤ kl.L)
    (hc0 : kl.c0 ≤ 1 / 131)
    (hD : 5 / 2 * (16 * d1) + 1218 * 1 ≤ kl.C0 * kl.D)
    (hprec : ∀ j : Fin (P.J + 2), Tests.approxKLPrecision (Real.exp (3 * h)) P.a P.J j * 2 ^ 2 * kl.D ≤
      Posterior.conditioningPrecisionThreshold (kl.c0 / 2)
        (Posterior.conditioningRadiusCoefficient (kl.c0 / 2) (kl.C0 + kl.c0) kl.rate)) :
    DirKLGoodIncl prior P hJ hNv s h score k kn kv Ec kl where
  startAnc q hret := by
    have hcache := dirKLGood_retained_cache prior hret dirKLGood_cache_lt_start
    have hEc0 : 0 ≤ Ec := (norm_nonneg _).trans hcache
    have := Num.hRs
    have h0 : 0 ≤ Real.sqrt (17 * d1) := Real.sqrt_nonneg _
    exact dirKLGood_start_anc prior hret (by linarith)
  euler l q hret := dirKLGood_euler_inc prior Num l hret
  last q hret hconc := klRetune_last_locFull prior Num hret hconc hκs hKs hcache2 hd1L hcov hnodeL hc0 hD hprec
  aux kk pt q hret := dirKLGood_aux_inc prior hN C Num kk pt hret
  node kk i j q hret := dirKLGood_node_anc prior hN C Num kk i j hret
  val i j q hret := dirKLGood_val_anc prior hN C Num i j hret

end Incl131

section Schedule131

variable (S : DirApproxSchedData) {h : ℝ}
  (prior : Measure (EuclideanSpace ℝ (Fin S.data.d))) [IsProbabilityMeasure prior]
  (μ : Measure (EuclideanSpace ℝ (Fin S.data.d))) (s : ℝ)
  (score : ℝ → EuclideanSpace ℝ (Fin S.data.d) → EuclideanSpace ℝ (Fin S.data.d)) {N : ℕ} {ϑ : ℝ}

/-- The level condition at the schedule: `(5/2)(16 d₁) + 1218 ≤ 12 𝔡₂` (`d₁ ≥ 104`, `𝔡₂ = 𝔏₂ d₁`, `𝔏₂ ≥ 16`). -/
theorem schedKLExp_level131 : 5 / 2 * (16 * S.d1) + 1218 * 1 ≤ 1 * (12 * S.d2) := by
  have h1 := schedKLExp_d1_ge S
  have h2 := S.sixteen_le_L2
  rw [S.d2_eq]
  nlinarith

/-- **`DirKLGoodIncl` at the retuned forward KL parameters with exponent up to `1/131`** (the sharper form of `dirKLGoodIncl_of_expInputs_retune`, review D2):
for `A.kl = schedKLParamsExp S h c ϑ_kl κ K₀ (E_c²)` with `c ∈ [10⁻⁶, 1/131]`, the exponent and level conditions are discharged (`schedKLExp_level131`), as are
the precision condition (`klPrecisionExp_ok`) and the numerical conditions on `kl`.  Remaining hypotheses: the chain scalars `Num` and `κ ≤ c_s`, `K_s ≤ K₀`. -/
theorem dirKLGoodIncl_of_expInputs_retune131 (A : DirApproxV3KLAsmExpInputs S h prior μ s score N ϑ) (hlo : S.hF ≤ h)
    (hhi : h ≤ S.hC) (Num : DirKLGoodNum h S.d1 (S.Ec h) A.k A.kn A.kv) {c ϑk κ K0 : ℝ}
    (hkl : A.kl = schedKLParamsExp S h c ϑk κ K0 (S.Ec h ^ 2))
    (hc : 1 / 10 ^ 6 ≤ c) (hc1 : c ≤ 1 / 131)
    (hκs : κ ≤ A.k.cs) (hKs : A.k.Ks ≤ K0) :
    DirKLGoodIncl prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score A.k A.kn A.kv
      (S.Ec h) A.kl := by
  have hL2 := S.L2_pos
  have ht := S.tol_pos h
  have hκ := S.X.κ_le
  have hEc := schedKLExp_Ec_sq_le S hhi
  have hprec : ∀ j : Fin ((schedParams S h).J + 2), Tests.approxKLPrecision (Real.exp (3 * h)) (schedParams S h).a
      (schedParams S h).J j * 2 ^ 2 * A.kl.D ≤
      Posterior.conditioningPrecisionThreshold (A.kl.c0 / 2)
        (Posterior.conditioningRadiusCoefficient (A.kl.c0 / 2) (A.kl.C0 + A.kl.c0) A.kl.rate) := by
    rw [hkl]
    exact fun j => S.klPrecisionExp_ok hc (by linarith) hlo hhi j
  refine klRetuneIncl_of_chain prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score A.k
    A.kn A.kv (S.Ec h) A.kl (dirKL_hN_exp S prior μ s score A) (dirKLGood_chain_of_expInputs S prior μ s score A hlo hhi) Num
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hprec
  · rw [hkl]; exact hκs
  · rw [hkl]; exact hKs
  · rw [hkl]; exact le_rfl
  · rw [hkl]; exact hEc
  · rw [hkl]; show 3 * (S.X.κ * S.tol h) ≤ 12 * S.tol h
    nlinarith
  · rw [hkl]; show 11 * (S.X.κ * S.tol h) ≤ 12 * S.tol h
    nlinarith
  · rw [hkl]; exact hc1
  · rw [hkl]; exact schedKLExp_level131 S

end Schedule131

end SqrtDiffusion.Algorithm.DirectApprox
