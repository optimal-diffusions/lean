import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLDomWireClasses

/-!
# Wiring the domination of the query law into the v3 KL assembly: `hdomW` for every evaluation

`docs/implementation/T5-v3-dom-wire.md`, Sections 2-3.

`dirKL_hdomW_of_comparison`: for every evaluation `e` of `DirApproxV3KLEval P` (cache included), the restricted query law on the retained event
`dirKLGoodRetE … RetAll e` (`Retained ∩ Loc ∩ Anc ∩ RetAll`) is at most `C_dom q_{t_e}`, from

* the cache: `μ ≤ q_s` (`dirApproxV3KL_hdom_of_cache`);
* the starting probes: **derived** (`T = id`, anchor within `R` by the slot's anchor accuracy, trace from the starting moment event);
* the Euler quadrature points: **derived** except for the exact-score comparison `hnom` (`(μ.restrict S).map (eulerMap prior s τ_l) ≤ C₀ q_{s+τ_l}`; for
  every `τ ∈ [0, 3h]` this is `dirApproxR0_eulerMap_domination`) and the certified set `S` carrying the retained histories;
* the auxiliary points, the Picard nodes and the validation nodes: the exact-score comparison `hnom` for the exact maps `T_e`, the displacement `hdisp`
  of the computed point from `T_e z` and the closeness `hx` of `T_e z` to `z + (e^τ - 1) m_s(z)`;
* the margins `(d_Δ/√a + √a R_β)² ≤ c/L` and the constants `C_dom ≥ C₀ e^{1 + c/(2L) + T_r/2}`.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Predictor
open SqrtDiffusion.Algorithm.RetainedAssembly
universe u

section Time

variable (P : DirApproxParams) (hNv : 0 < P.Nval) (s h : ℝ)

/-- The validation nodes lie in `[s, s + h]`. -/
theorem dirApproxValNode_mem (hJ : 2 ≤ P.J) (hh : 0 < h) (i : Fin P.J) (j : Fin (P.Nval + 1)) :
    s ≤ dirApproxValNode hNv s h i j ∧ dirApproxValNode hNv s h i j ≤ s + h := by
  have hab : directCoarseEndpoint P.J s h i.castSucc < directCoarseEndpoint P.J s h i.succ :=
    sub_pos.mp (directCoarsePanel_width_pos P.J s hh i)
  have hmem : dirApproxValNode hNv s h i j ∈ directCoarsePanel P.J s h i :=
    lobattoNode_mem (by omega : 2 ≤ P.Nval + 1) _ _ hab.le j
  have h1 : dirApproxValNode hNv s h i j ∈ ⋃ i : Fin P.J, directCoarsePanel P.J s h i := mem_iUnion.mpr ⟨i, hmem⟩
  rw [iUnion_directCoarsePanel hJ s hh] at h1
  have hst := directCoarseStartup_pos P.J hh
  exact ⟨by linarith [h1.1], h1.2⟩

/-- The Picard nodes lie in `[s, s + h]`. -/
theorem dirApproxCoarseNode_mem' (hJ : 2 ≤ P.J) (hh : 0 < h) (i j : Fin P.J) :
    s ≤ coarseNode hJ s h i j ∧ coarseNode hJ s h i j ≤ s + h :=
  Predictor.directCoarseNode_mem hJ s hh (i, j)

end Time

section Master

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (k : DirKLConsts) (kn kv : DirKLNodeConsts) (Ec : ℝ)
  (kl : DirKLKLParams) (d1 : ℝ)

local notation "Ω" => EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι
local notation "E" => EuclideanSpace ℝ ι

/-- The slots after the Euler slots: the auxiliary points, the Picard nodes and the validation nodes. -/
def DirKLIsLate : DirApproxV3KLSlot P → Prop
  | .cache => False
  | .startCov => False
  | .eulerCov _ => False
  | .node _ _ _ => True
  | .auxCov _ _ => True
  | .validation _ _ => True

/-- **The constants `(d_Δ, R_β, T_r)` of the retained-point conditions of the evaluation `e`**: the starting probes (no displacement; the anchor radius `R`; the
trace of the starting event), the Euler points (`(e^{3h} - 1) E_c`; the forward moments at the exact point) and the later points (the displacement `d_late e`). -/
def dirKLRetConsts (dlate : DirApproxV3KLEval P → ℝ) : DirApproxV3KLEval P → ℝ × ℝ × ℝ
  | ⟨.cache, _⟩ => (0, 0, 0)
  | ⟨.startCov, _⟩ => (0, k.R, P.a * (k.Ks / k.cs))
  | ⟨.eulerCov _, _⟩ => ((Real.exp (3 * h) - 1) * Ec, Real.exp (3 * h) * Ec + 385 * Real.sqrt (17 * d1),
      P.a * (16 * d1 / k.cf))
  | e => (dlate e, Real.exp (3 * h) * Ec + 385 * Real.sqrt (17 * d1), P.a * (16 * d1 / k.cf))

end Master

section Retpt

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {P : DirApproxParams} {hJ : 2 ≤ P.J} {hNv : 0 < P.Nval} {s h : ℝ}
  {score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {k : DirKLConsts} {kn kv : DirKLNodeConsts} {Ec : ℝ}
  {kl : DirKLKLParams} {d1 : ℝ}

local notation "Ω" => EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι
local notation "E" => EuclideanSpace ℝ ι

/-- **The retained-point conditions of a late evaluation** (auxiliary point, Picard node, validation node): from the displacement `d_late` of the computed point
from `T z`, the closeness `δ_x ≤ 1` of `T z` to the Euler point of the exact cache, and the retention. -/
theorem dirKL_late_retpt (Num : DirKLGoodNum h d1 Ec k kn kv) (hcfpos : 0 < k.cf) (ha0 : 0 ≤ P.a) (hEc0 : 0 ≤ Ec)
    {q : Ω} {e : DirApproxV3KLEval P} (hσ : (.startCov : DirApproxV3KLSlot P) < e.1)
    (hret : q ∈ dirKLAsmRetained prior P hJ hNv s h score k kn kv Ec kl e.1)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτh : τ ≤ 3 * h) (hu : dirApproxV3KLSlotTime P hJ hNv s h e.1 = s + τ)
    (hanchor : dirKLEvalAnchor P hJ hNv s h score e q = Real.exp τ • dirApproxV3Cache score s q.1)
    {T : E → E} {S : Set E} (hqS : q.1 ∈ S) {dΔ δx : ℝ}
    (hdisp : ‖dirKLEvalNominal P hJ hNv s h score e q - T q.1‖ ≤ dΔ)
    (hx : ‖T q.1 - (q.1 + (Real.exp τ - 1) • Channel.posteriorMean prior s q.1)‖ ≤ δx) (hδx : δx ≤ 1) :
    DirKLRetPt prior P hJ hNv s h score T S dΔ (Real.exp (3 * h) * Ec + 385 * Real.sqrt (17 * d1))
      (P.a * (16 * d1 / k.cf)) e q := by
  refine DirKLRetPt.mono prior (dirKL_retpt_of_exact prior Num hcfpos ha0 hσ hret hτ0 hτh hu hanchor hqS hdisp hx hδx)
    le_rfl ?_ le_rfl
  have : Real.exp τ ≤ Real.exp (3 * h) := Real.exp_le_exp.mpr hτh
  nlinarith

end Retpt

section MasterThm

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (k : DirKLConsts) (kn kv : DirKLNodeConsts) (Ec : ℝ)
  (kl : DirKLKLParams) (d1 : ℝ)

local notation "Ω" => EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι
local notation "E" => EuclideanSpace ℝ ι

/-- **The retained-point conditions of every non-cache evaluation** on the retained event `dirKLGoodRetE … RetAll e`, with the constants `dirKLRetConsts`. -/
theorem dirKL_retpt_all (Num : DirKLGoodNum h d1 Ec k kn kv) (hh0 : 0 < h) (hcfpos : 0 < k.cf) (hcspos : 0 < k.cs)
    (ha0 : 0 ≤ P.a) (hEc0 : 0 ≤ Ec) (RetAll : Set Ω) (T : DirApproxV3KLEval P → E → E)
    (hTstart : ∀ e : DirApproxV3KLEval P, e.1 = .startCov → T e = id)
    (hTeuler : ∀ (l : Fin (P.J + 1)) (i : Fin (dirApproxV3KLEvalCount P (.eulerCov l))),
      T ⟨.eulerCov l, i⟩ = Posterior.eulerMap prior s (Real.log (dirApproxV3KLScale P h l.succ)))
    (S : DirApproxV3KLEval P → Set E) (dlate δx : DirApproxV3KLEval P → ℝ)
    (hqS : ∀ e : DirApproxV3KLEval P, e.1 ≠ .cache →
      ∀ q ∈ dirKLGoodRetE prior P hJ hNv s h score k kn kv Ec kl RetAll e, q.1 ∈ S e)
    (hdisp : ∀ e : DirApproxV3KLEval P, DirKLIsLate P e.1 →
      ∀ q ∈ dirKLGoodRetE prior P hJ hNv s h score k kn kv Ec kl RetAll e,
        ‖dirKLEvalNominal P hJ hNv s h score e q - T e q.1‖ ≤ dlate e)
    (hx : ∀ e : DirApproxV3KLEval P, DirKLIsLate P e.1 →
      ∀ q ∈ dirKLGoodRetE prior P hJ hNv s h score k kn kv Ec kl RetAll e,
        ‖T e q.1 - (q.1 + (Real.exp (dirApproxV3KLSlotTime P hJ hNv s h e.1 - s) - 1) •
          Channel.posteriorMean prior s q.1)‖ ≤ δx e)
    (hδx : ∀ e : DirApproxV3KLEval P, DirKLIsLate P e.1 → δx e ≤ 1)
    (e : DirApproxV3KLEval P) (he : e.1 ≠ .cache) (q : Ω)
    (hq : q ∈ dirKLGoodRetE prior P hJ hNv s h score k kn kv Ec kl RetAll e) :
    DirKLRetPt prior P hJ hNv s h score (T e) (S e) (dirKLRetConsts P h k Ec d1 dlate e).1
      (dirKLRetConsts P h k Ec d1 dlate e).2.1 (dirKLRetConsts P h k Ec d1 dlate e).2.2 e q := by
  have hq' := hq
  have hqS' := hqS e he q hq'
  obtain ⟨σ, i⟩ := e
  obtain ⟨⟨⟨hret, hloc⟩, hanc⟩, hall⟩ := hq
  cases σ with
  | cache => exact absurd rfl he
  | startCov =>
    rw [hTstart ⟨.startCov, i⟩ rfl]
    exact dirKL_start_retpt prior (kl := kl) hcspos ha0 i le_rfl hqS' hloc hanc
  | eulerCov l =>
    rw [hTeuler l i]
    exact dirKL_euler_retpt prior Num hcfpos ha0 l i hqS' hret
  | auxCov kk p =>
    have hτ : dirApproxV3KLSlotTime P hJ hNv s h (.auxCov kk p) - s = 3 * h := by
      show s + 3 * h - s = 3 * h
      ring
    have hx' := hx ⟨.auxCov kk p, i⟩ trivial q hq'
    rw [hτ] at hx'
    exact dirKL_late_retpt prior Num hcfpos ha0 hEc0 (dirKLGood_start_lt_aux kk p) hret (by linarith) le_rfl
      (by show s + 3 * h = s + 3 * h; rfl) rfl hqS' (hdisp ⟨.auxCov kk p, i⟩ trivial q hq') hx'
      (hδx ⟨.auxCov kk p, i⟩ trivial)
  | node kk i' j =>
    obtain ⟨hn1, hn2⟩ := dirApproxCoarseNode_mem' P s h hJ hh0 i' j
    have hx' := hx ⟨.node kk i' j, i⟩ trivial q hq'
    exact dirKL_late_retpt prior Num hcfpos ha0 hEc0 (dirKLGood_start_lt_node kk i' j) hret (by linarith)
      (by linarith) (by show coarseNode hJ s h i' j = s + (coarseNode hJ s h i' j - s); ring) rfl hqS'
      (hdisp ⟨.node kk i' j, i⟩ trivial q hq') hx' (hδx ⟨.node kk i' j, i⟩ trivial)
  | validation i' j =>
    obtain ⟨hn1, hn2⟩ := dirApproxValNode_mem P hNv s h hJ hh0 i' j
    have hx' := hx ⟨.validation i' j, i⟩ trivial q hq'
    exact dirKL_late_retpt prior Num hcfpos ha0 hEc0 (dirKLGood_start_lt_validation i' j) hret (by linarith)
      (by linarith) (by show dirApproxValNode hNv s h i' j = s + (dirApproxValNode hNv s h i' j - s); ring) rfl hqS'
      (hdisp ⟨.validation i' j, i⟩ trivial q hq') hx' (hδx ⟨.validation i' j, i⟩ trivial)

end MasterThm

end SqrtDiffusion.Algorithm.DirectApprox
