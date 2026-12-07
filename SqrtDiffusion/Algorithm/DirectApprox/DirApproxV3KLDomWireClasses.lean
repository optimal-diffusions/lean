import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLDomWireDom

/-!
# Wiring the domination of the query law into the v3 KL assembly: the retained-point conditions per evaluation class

`docs/implementation/T5-v3-dom-wire.md`, Section 1.  The retained-point conditions `DirKLRetPt` of `dirKL_eval_domination` for the evaluations of a
history retained at the slot:

* `dirKL_exactPoint_data`: at an exact-score nominal point `x̄` within `δ_x ≤ 1` of `z + (e^τ - 1) m_s(z)` (`0 ≤ τ ≤ 3h`), the rescaled cache `e^τ m̂` is within
  `e^τ E_c + 385 √(17 d₁)` of `m_{s+τ}(x̄)` and `a tr C_{s+τ}(x̄) ≤ a · 16 d₁/ϑ` (the forward moments `lem:forward-posterior-moments` at the exact point:
  `dirKLGood_{anc,loc}_computed_point` with the cache replaced by `m_s(z)`);
* `dirKL_start_retpt`: the starting probes (`T = id`, no displacement; the anchor is the cache, within `R` by the anchor accuracy of the slot, the trace from
  the starting moment event);
* `dirKL_retpt_of_exact`: every slot after the starting slot (the cache error `≤ E_c` and the starting event come from the retention);
* `dirKL_euler_retpt`: the Euler quadrature points (`T = eulerMap`, displacement `(v - 1)(m̂ - m_s(z))`: **derived**).
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Algorithm.Execution
open SqrtDiffusion.Algorithm.RetainedAssembly
universe u

section Exact

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The covariance trace as a matrix trace is controlled by the exponential moment bound. -/
theorem trace_channelCovarianceMatrix_le {u θ D : ℝ} {x : EuclideanSpace ℝ ι} (hθ : 0 < θ)
    (hm : PosteriorExpMoment prior u x θ D) : Matrix.trace (channelCovarianceMatrix prior u x) ≤ D / θ := by
  classical
  have h1 := (posteriorTrace_le_of_expMoment prior hθ hm).2
  have h2 := Posterior.trace_channelCovMat prior u x
  unfold channelCovMat at h2
  rw [h2]
  exact h1

/-- **The forward moments at an exact-score nominal point** (`lem:forward-posterior-moments`, as used in the proof of `lem:propagation`: "these conclusions also
hold at its exact counterpart"): for `x̄` within `δ_x ≤ 1` of `z + (e^τ - 1) m_s(z)`, `0 ≤ τ ≤ 3h`, the rescaled cache `e^τ m̂` is within `e^τ E_c + 385 √(17 d₁)` of
`m_{s+τ}(x̄)` and `tr C_{s+τ}(x̄) ≤ 16 d₁/ϑ`. -/
theorem dirKL_exactPoint_data (s τ h : ℝ) (z mhat xbar : EuclideanSpace ℝ ι) {d1 Ec δx ϑ : ℝ}
    (hd1 : 1 ≤ d1) (hstart : PosteriorExpMoment prior s z (1 / 32) (16 * d1)) (hτ0 : 0 ≤ τ) (hτh : τ ≤ 3 * h)
    (h3 : 3 * h ≤ 1 / 65) (h3e : Real.exp (3 * h) ≤ 1 + 1 / 2048)
    (hcache : ‖mhat - Channel.posteriorMean prior s z‖ ≤ Ec)
    (hx : ‖xbar - (z + (Real.exp τ - 1) • Channel.posteriorMean prior s z)‖ ≤ δx) (hδx : δx ≤ 1)
    (hϑ0 : 0 < ϑ) (hϑ : ϑ ≤ 1 / 131 * (16 * d1) / (5 / 2 * (16 * d1) + 1218 * 1)) :
    ‖Real.exp τ • mhat - Channel.posteriorMean prior (s + τ) xbar‖ ≤ Real.exp τ * Ec + 385 * Real.sqrt (17 * d1) ∧
      Matrix.trace (channelCovarianceMatrix prior (s + τ) xbar) ≤ 16 * d1 / ϑ := by
  set Δ' := xbar - (z + (Real.exp τ - 1) • Channel.posteriorMean prior s z) with hΔ'
  have hpt : z + (Real.exp τ - 1) • Channel.posteriorMean prior s z + Δ' = xbar := by
    rw [hΔ']; abel
  have hc0 : ‖Channel.posteriorMean prior s z - Channel.posteriorMean prior s z‖ ≤ 0 := by simp
  have hsmall : (Real.exp τ - 1) * 0 + δx ≤ 1 := by linarith
  have hanc := dirKLGood_anc_computed_point prior s τ h z Δ' (Channel.posteriorMean prior s z) hd1 hstart hτ0 hτh h3
    hc0 hx hsmall
  have hloc := dirKLGood_loc_computed_point prior s τ h z Δ' (Channel.posteriorMean prior s z) hd1 hstart hτ0 hτh h3e
    hc0 hx hsmall hϑ
  rw [hpt] at hanc hloc
  refine ⟨?_, trace_channelCovarianceMatrix_le prior hϑ0 hloc⟩
  have hE0 : 0 ≤ Real.exp τ := (Real.exp_pos τ).le
  calc ‖Real.exp τ • mhat - Channel.posteriorMean prior (s + τ) xbar‖
      = ‖Real.exp τ • (mhat - Channel.posteriorMean prior s z) +
          (Real.exp τ • Channel.posteriorMean prior s z - Channel.posteriorMean prior (s + τ) xbar)‖ := by
        congr 1; module
    _ ≤ ‖Real.exp τ • (mhat - Channel.posteriorMean prior s z)‖ +
          ‖Real.exp τ • Channel.posteriorMean prior s z - Channel.posteriorMean prior (s + τ) xbar‖ := norm_add_le _ _
    _ ≤ Real.exp τ * Ec + (385 * Real.sqrt (17 * d1) + 2 * 0) := by
        gcongr
        · rw [norm_smul, Real.norm_of_nonneg hE0]
          gcongr
    _ = Real.exp τ * Ec + 385 * Real.sqrt (17 * d1) := by ring

end Exact

section Retained

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {P : DirApproxParams} {hJ : 2 ≤ P.J} {hNv : 0 < P.Nval} {s h : ℝ}
  {score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {k : DirKLConsts} {kn kv : DirKLNodeConsts} {Ec : ℝ}
  {kl : DirKLKLParams} {d1 : ℝ}

local notation "Ω" => EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι
local notation "E" => EuclideanSpace ℝ ι

/-- The retained-point conditions are monotone in their constants. -/
theorem DirKLRetPt.mono {T : E → E} {S : Set E} {dΔ Rβ trB dΔ' Rβ' trB' : ℝ} {e : DirApproxV3KLEval P} {q : Ω}
    (hq : DirKLRetPt prior P hJ hNv s h score T S dΔ Rβ trB e q) (h1 : dΔ ≤ dΔ') (h2 : Rβ ≤ Rβ') (h3 : trB ≤ trB') :
    DirKLRetPt prior P hJ hNv s h score T S dΔ' Rβ' trB' e q :=
  ⟨hq.mem, hq.disp.trans h1, hq.anc.trans h2, hq.trace.trans h3⟩

/-- **The retained-point conditions of the starting probes** (`T = id`: the exact nominal point is the starting point, no displacement; the anchor is the cache,
within `R` by the anchor accuracy of the slot; the trace from the starting moment event). -/
theorem dirKL_start_retpt (hcs : 0 < k.cs) (ha0 : 0 ≤ P.a) (i : Fin (2 * P.Jcov)) {S : Set E} {dΔ : ℝ} (hdΔ : 0 ≤ dΔ)
    {q : Ω} (hqS : q.1 ∈ S) (hloc : q ∈ dirKLAsmLoc prior P hJ s h score k kl .startCov)
    (hanc : q ∈ dirKLAsmAnc prior P hJ hNv s h score k kn kv .startCov) :
    DirKLRetPt prior P hJ hNv s h score id S dΔ k.R (P.a * (k.Ks / k.cs)) ⟨.startCov, i⟩ q := by
  refine ⟨hqS, ?_, ?_, ?_⟩
  · show ‖q.1 - q.1‖ ≤ dΔ
    simpa using hdΔ
  · exact hanc
  · exact mul_le_mul_of_nonneg_left (trace_channelCovarianceMatrix_le prior hcs hloc) ha0

/-- **The retained-point conditions after the starting slot**: the cache error `≤ E_c` and the starting event come from the retention; the exact nominal point
`T z` is within `δ_x ≤ 1` of `z + (e^τ - 1) m_s(z)`; the anchor of the evaluation is `e^τ m̂`. -/
theorem dirKL_retpt_of_exact (Num : DirKLGoodNum h d1 Ec k kn kv) (hcfpos : 0 < k.cf) (ha0 : 0 ≤ P.a)
    {q : Ω} {e : DirApproxV3KLEval P} (hσ : (.startCov : DirApproxV3KLSlot P) < e.1)
    (hret : q ∈ dirKLAsmRetained prior P hJ hNv s h score k kn kv Ec kl e.1)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτh : τ ≤ 3 * h) (hu : dirApproxV3KLSlotTime P hJ hNv s h e.1 = s + τ)
    (hanchor : dirKLEvalAnchor P hJ hNv s h score e q = Real.exp τ • dirApproxV3Cache score s q.1)
    {T : E → E} {S : Set E} (hqS : q.1 ∈ S) {dΔ δx : ℝ}
    (hdisp : ‖dirKLEvalNominal P hJ hNv s h score e q - T q.1‖ ≤ dΔ)
    (hx : ‖T q.1 - (q.1 + (Real.exp τ - 1) • Channel.posteriorMean prior s q.1)‖ ≤ δx) (hδx : δx ≤ 1) :
    DirKLRetPt prior P hJ hNv s h score T S dΔ (Real.exp τ * Ec + 385 * Real.sqrt (17 * d1))
      (P.a * (16 * d1 / k.cf)) e q := by
  have hcache := dirKLGood_retained_cache prior hret (lt_trans dirKLGood_cache_lt_start hσ)
  have hstart := dirKLGood_retained_start prior hret hσ Num
  obtain ⟨hA, hT⟩ := dirKL_exactPoint_data prior s τ h q.1 (dirApproxV3Cache score s q.1) (T q.1) Num.hd1 hstart hτ0 hτh
    Num.h3 Num.h3e hcache hx hδx hcfpos Num.hcf
  refine ⟨hqS, hdisp, ?_, ?_⟩
  · rw [hu, hanchor]; exact hA
  · rw [hu]; exact mul_le_mul_of_nonneg_left hT ha0

/-- **The retained-point conditions of the Euler quadrature points** (`T = eulerMap prior s τ_l`, `τ_l = log v_{l+1}`; the displacement of the computed
point `z + (v - 1) m̂` from `z + (v - 1) m_s(z)` is `(v - 1)(m̂ - m_s(z))`, of norm at most `(e^{3h} - 1) E_c`: **derived**). -/
theorem dirKL_euler_retpt (Num : DirKLGoodNum h d1 Ec k kn kv) (hcfpos : 0 < k.cf) (ha0 : 0 ≤ P.a)
    (l : Fin (P.J + 1)) (i : Fin (2 * P.Jcov)) {q : Ω} {S : Set E} (hqS : q.1 ∈ S)
    (hret : q ∈ dirKLAsmRetained prior P hJ hNv s h score k kn kv Ec kl (.eulerCov l)) :
    DirKLRetPt prior P hJ hNv s h score
      (Posterior.eulerMap prior s (Real.log (dirApproxV3KLScale P h l.succ))) S
      ((Real.exp (3 * h) - 1) * Ec) (Real.exp (3 * h) * Ec + 385 * Real.sqrt (17 * d1))
      (P.a * (16 * d1 / k.cf)) ⟨.eulerCov l, i⟩ q := by
  have hcache := dirKLGood_retained_cache prior hret (dirKLGood_cache_lt_euler l)
  have hEc0 : 0 ≤ Ec := (norm_nonneg _).trans hcache
  obtain ⟨hl0, hlh, hv1, hv2⟩ := dirKLGood_euler_time_bounds P Num.hh l.succ
  have hexp : Real.exp (Real.log (dirApproxV3KLScale P h l.succ)) = dirApproxV3KLScale P h l.succ :=
    Real.exp_log (by linarith)
  have hpt : dirApproxV3KLPoint P h q.1 (dirApproxV3Cache score s q.1) l.succ =
      q.1 + (dirApproxV3KLScale P h l.succ - 1) • dirApproxV3Cache score s q.1 := by
    simp [dirApproxV3KLPoint, Tests.approxKLPoint, dirApproxV3KLScale]
  have hdisp : ‖dirKLEvalNominal P hJ hNv s h score ⟨.eulerCov l, i⟩ q -
      Posterior.eulerMap prior s (Real.log (dirApproxV3KLScale P h l.succ)) q.1‖ ≤ (Real.exp (3 * h) - 1) * Ec := by
    show ‖dirApproxV3KLPoint P h q.1 (dirApproxV3Cache score s q.1) l.succ -
      Posterior.eulerMap prior s (Real.log (dirApproxV3KLScale P h l.succ)) q.1‖ ≤ _
    rw [hpt]
    unfold Posterior.eulerMap
    rw [hexp]
    have : q.1 + (dirApproxV3KLScale P h l.succ - 1) • dirApproxV3Cache score s q.1 -
        (q.1 + (dirApproxV3KLScale P h l.succ - 1) • Channel.posteriorMean prior s q.1) =
        (dirApproxV3KLScale P h l.succ - 1) • (dirApproxV3Cache score s q.1 - Channel.posteriorMean prior s q.1) := by
      module
    rw [this, norm_smul, Real.norm_of_nonneg (by linarith)]
    exact mul_le_mul (by linarith) hcache (norm_nonneg _)
      (by have := Real.one_le_exp (show 0 ≤ 3 * h by linarith [Num.hh]); linarith)
  have hanchor : dirKLEvalAnchor P hJ hNv s h score ⟨.eulerCov l, i⟩ q =
      Real.exp (Real.log (dirApproxV3KLScale P h l.succ)) • dirApproxV3Cache score s q.1 := by
    rw [hexp]; rfl
  have hx0 : ‖Posterior.eulerMap prior s (Real.log (dirApproxV3KLScale P h l.succ)) q.1 -
      (q.1 + (Real.exp (Real.log (dirApproxV3KLScale P h l.succ)) - 1) • Channel.posteriorMean prior s q.1)‖ ≤ 0 := by
    unfold Posterior.eulerMap
    simp
  have hle : Real.exp (Real.log (dirApproxV3KLScale P h l.succ)) ≤ Real.exp (3 * h) := by
    exact Real.exp_le_exp.mpr hlh
  refine DirKLRetPt.mono prior (dirKL_retpt_of_exact prior (hJ := hJ) (hNv := hNv) (h := h) (kl := kl) Num hcfpos ha0
    (q := q) (e := ⟨.eulerCov l, i⟩) (dirKLGood_start_lt_euler l) hret hl0 hlh rfl hanchor hqS hdisp hx0
    (by norm_num)) le_rfl ?_ le_rfl
  nlinarith

end Retained

end SqrtDiffusion.Algorithm.DirectApprox
