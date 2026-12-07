import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLDomWireEval

/-!
# Wiring the domination of the query law into the v3 KL assembly: the domination of one evaluation

`docs/implementation/T5-v3-dom-wire.md`, Sections 1-2.  For a non-cache evaluation `e` of `DirApproxV3KLEval P`, an exact-score nominal map `T`
(reading the starting point only) with `(μ.restrict S).map T ≤ C₀ q_{u_e}`, and a retained set `R_q` on which

* the starting point is in `S`, the computed nominal point is within `d_Δ` of `T z`, the anchor is within `R_β` of `m_{u_e}(T z)`, and
  `a tr C_{u_e}(T z) ≤ T_r` (`DirKLRetPt`);
* the Gaussian retention clause of the own draw holds (`DirKLRetOwn`: `‖ζ‖² ≤ c/L → ⟨g_e, ζ⟩ ≤ 1`);

the restricted query law of `e` on `R_q` is at most `C₀ e^{1 + c/(2L) + T_r/2} q_{u_e + log b}` (`dirKL_eval_domination`), provided
`(d_Δ/√a + √a R_β)² ≤ c/L`.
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

section Dom

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

local notation "Ω" => EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι
local notation "E" => EuclideanSpace ℝ ι

/-- **The likelihood shift `ζ_e = Δ_e/√a + √a (β_e − m_{u_e}(x̄_e))` of the evaluation `e`** at the history `q`, for the exact-score nominal map `T`
(`Oracle.queryComparisonShift`, `lem:gaussian-query`). -/
def dirKLEvalShift (T : E → E) (e : DirApproxV3KLEval P) (q : Ω) : E :=
  Oracle.queryComparisonShift P.a (dirKLEvalNominal P hJ hNv s h score e q - T q.1)
    (dirKLEvalAnchor P hJ hNv s h score e q)
    (Channel.posteriorMean prior (dirApproxV3KLSlotTime P hJ hNv s h e.1) (T q.1))

/-- **The Gaussian retention clause of the own draw of `e`**: if the likelihood shift is small, then `⟨g_e, ζ_e⟩ ≤ 1` (the event of `lem:gaussian-query` whose
complement has conditional probability `e^{-L/(2c)}`). -/
def DirKLRetOwn (T : E → E) (L c : ℝ) (e : DirApproxV3KLEval P) (q : Ω) : Prop :=
  ‖dirKLEvalShift prior P hJ hNv s h score T e q‖ ^ 2 ≤ c / L →
    ⟪dirKLEvalOwn P e (q.2 e.1), dirKLEvalShift prior P hJ hNv s h score T e q⟫ ≤ 1

/-- **The retained-point conditions of `lem:gaussian-query`** at a history `q` for the evaluation `e`: the starting point lies in the certified set `S`; the
computed nominal point is within `d_Δ` of its exact-score counterpart `T z`; the anchor is within `R_β` of the exact posterior mean at `T z`; and the trace
budget holds at `T z`. -/
structure DirKLRetPt (T : E → E) (S : Set E) (dΔ Rβ trB : ℝ) (e : DirApproxV3KLEval P) (q : Ω) : Prop where
  mem : q.1 ∈ S
  disp : ‖dirKLEvalNominal P hJ hNv s h score e q - T q.1‖ ≤ dΔ
  anc : ‖dirKLEvalAnchor P hJ hNv s h score e q -
    Channel.posteriorMean prior (dirApproxV3KLSlotTime P hJ hNv s h e.1) (T q.1)‖ ≤ Rβ
  trace : P.a * Matrix.trace (channelCovarianceMatrix prior (dirApproxV3KLSlotTime P hJ hNv s h e.1) (T q.1)) ≤ trB

/-- The likelihood shift is at most `‖Δ‖/√a + √a ‖β − m‖`. -/
theorem norm_queryComparisonShift_le {a : ℝ} (ha : 0 < a) (Δ β m : EuclideanSpace ℝ ι) :
    ‖Oracle.queryComparisonShift a Δ β m‖ ≤ ‖Δ‖ / Real.sqrt a + Real.sqrt a * ‖β - m‖ := by
  unfold Oracle.queryComparisonShift
  have hs : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le), Real.norm_of_nonneg hs.le, inv_mul_eq_div]

/-- **The domination of one evaluation** (see the module documentation). -/
theorem dirKL_eval_domination (hscore : Measurable (Function.uncurry score)) (μ : Measure E) [IsFiniteMeasure μ]
    (e : DirApproxV3KLEval P) (he : e.1 ≠ .cache) (ha : 0 < P.a)
    (L c C0 trB dΔ Rβ : ℝ) (hL : 0 < L) (hc : 0 < c) (hC0 : 0 ≤ C0) (hT0 : 0 ≤ trB)
    {S : Set E} (hS : MeasurableSet S) {T : E → E} (hT : Measurable T)
    (hnom : (μ.restrict S).map T ≤
      ENNReal.ofReal C0 • Channel.outputLaw prior (dirApproxV3KLSlotTime P hJ hNv s h e.1))
    (hmargin : (dΔ / Real.sqrt P.a + Real.sqrt P.a * Rβ) ^ 2 ≤ c / L)
    (Rq : Set Ω)
    (hRq : ∀ q ∈ Rq, DirKLRetPt prior P hJ hNv s h score T S dΔ Rβ trB e q ∧
      DirKLRetOwn prior P hJ hNv s h score T L c e q) :
    Oracle.restrictedQueryLaw (μ.prod (dirApproxV3KLSeedLaw P ι)) Rq (dirKLAsmEvalQuery P hJ hNv s h score e) ≤
      ENNReal.ofReal (C0 * Real.exp (1 + c / (2 * L) + trB / 2)) •
        Channel.outputLaw prior (dirApproxV3KLSlotTime P hJ hNv s h e.1 + Real.log (Oracle.queryScale P.a)) := by
  set σ := e.1 with hσ
  set u := dirApproxV3KLSlotTime P hJ hNv s h σ with hu
  have hdepN : DirKLDepBefore P σ (fun q : Ω => dirKLEvalNominal P hJ hNv s h score e q - T q.1) := by
    intro x f f' hff
    simp only
    rw [dirKLEvalNominal_dep P hJ hNv s h score e x f f' hff]
  have hdepB : DirKLDepBefore P σ (dirKLEvalAnchor P hJ hNv s h score e) :=
    dirKLEvalAnchor_dep P hJ hNv s h score e
  have hmN : Measurable (fun q : Ω => dirKLEvalNominal P hJ hNv s h score e q - T q.1) :=
    (measurable_dirKLEvalNominal P hJ hNv s h score hscore e).sub (hT.comp measurable_fst)
  have hmB := measurable_dirKLEvalAnchor P hJ hNv s h score hscore e
  set Δ' := dirKLHistFn P σ (fun q : Ω => dirKLEvalNominal P hJ hNv s h score e q - T q.1) with hΔ'
  set β' := dirKLHistFn P σ (dirKLEvalAnchor P hJ hNv s h score e) with hβ'
  have hΔm : Measurable Δ' := measurable_dirKLHistFn P σ hmN
  have hβm : Measurable β' := measurable_dirKLHistFn P σ hmB
  let μH : Measure (E × ApproxAsmPast (DirApproxV3KLFiber P ι) σ) :=
    μ.prod (approxAsmPastLaw (dirApproxV3KLLaw P ι) σ)
  have hmu : μH.map Prod.fst ≤ μ := by
    show (μ.prod (approxAsmPastLaw (dirApproxV3KLLaw P ι) σ)).map Prod.fst ≤ μ
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hz : Measurable (Prod.fst : E × ApproxAsmPast (DirApproxV3KLFiber P ι) σ → E) := measurable_fst
  have hmP : Measurable (fun x : E × ApproxAsmPast (DirApproxV3KLFiber P ι) σ => Channel.posteriorMean prior u (T x.1)) :=
    (Channel.measurable_posteriorMean prior).comp (measurable_const.prodMk (hT.comp measurable_fst))
  let Rh : Set (E × ApproxAsmPast (DirApproxV3KLFiber P ι) σ) :=
    {x | x.1 ∈ S ∧ ‖Δ' x‖ ≤ dΔ ∧ ‖β' x - Channel.posteriorMean prior u (T x.1)‖ ≤ Rβ ∧
      P.a * Matrix.trace (channelCovarianceMatrix prior u (T x.1)) ≤ trB}
  have hRm : MeasurableSet Rh := by
    refine ((hS.preimage measurable_fst).inter ?_ )
    refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
    · exact measurableSet_le (f := fun x : E × ApproxAsmPast (DirApproxV3KLFiber P ι) σ => ‖Δ' x‖)
        (g := fun _ => dΔ) hΔm.norm measurable_const
    · exact measurableSet_le (f := fun x : E × ApproxAsmPast (DirApproxV3KLFiber P ι) σ =>
        ‖β' x - Channel.posteriorMean prior u (T x.1)‖) (g := fun _ => Rβ) (hβm.sub hmP).norm measurable_const
    · exact measurableSet_le (f := fun x : E × ApproxAsmPast (DirApproxV3KLFiber P ι) σ =>
        P.a * Matrix.trace (channelCovarianceMatrix prior u (T x.1))) (g := fun _ => trB)
        (((measurable_trace_channelCovarianceMatrix prior u).comp (hT.comp measurable_fst)).const_mul P.a) measurable_const
  have hshift : ∀ x ∈ Rh, ‖Oracle.estimateHistoryShift prior u P.a (T ∘ Prod.fst) Δ' β' x‖ ^ 2 ≤ c / L := by
    intro x hx
    have h1 := norm_queryComparisonShift_le ha (Δ' x) (β' x) (Channel.posteriorMean prior u (T x.1))
    have hr : ‖Oracle.estimateHistoryShift prior u P.a (T ∘ Prod.fst) Δ' β' x‖ ≤
        dΔ / Real.sqrt P.a + Real.sqrt P.a * Rβ := by
      refine h1.trans ?_
      have hs : 0 < Real.sqrt P.a := Real.sqrt_pos.mpr ha
      have := hx.2.1
      have h3 := hx.2.2.1
      gcongr
    refine le_trans (pow_le_pow_left₀ (norm_nonneg _) hr 2) hmargin
  refine dirKL_estimate_evalDomination prior μH (μ.prod (dirApproxV3KLSeedLaw P ι)) (dirKLPair P e)
    (dirKLPair_mp P μ e he) u P.a L c C0 trB ha hL hc hC0 hT0 Prod.fst hz μ hmu hS hT
    hnom Δ' β' hΔm hβm Rh hRm (fun x hx => hx.1) hshift
    (fun x hx => hx.2.2.2) Rq ?_ (dirKLAsmEvalQuery P hJ hNv s h score e) ?_
  · intro q hq
    obtain ⟨hpt, hown⟩ := hRq q hq
    have hΔq : Δ' (approxAsmHist σ q) = dirKLEvalNominal P hJ hNv s h score e q - T q.1 :=
      dirKLHistFn_apply P hdepN q
    have hβq : β' (approxAsmHist σ q) = dirKLEvalAnchor P hJ hNv s h score e q := dirKLHistFn_apply P hdepB q
    have hmem : (dirKLPair P e q).1 ∈ Rh := by
      refine ⟨hpt.mem, ?_, ?_, hpt.trace⟩
      · show ‖Δ' (approxAsmHist σ q)‖ ≤ dΔ
        rw [hΔq]; exact hpt.disp
      · show ‖β' (approxAsmHist σ q) - Channel.posteriorMean prior u (T q.1)‖ ≤ Rβ
        rw [hβq]; exact hpt.anc
    refine ⟨hmem, ?_⟩
    have hζq : Oracle.estimateHistoryShift prior u P.a (T ∘ Prod.fst) Δ' β' (approxAsmHist σ q) =
        dirKLEvalShift prior P hJ hNv s h score T e q := by
      unfold Oracle.estimateHistoryShift dirKLEvalShift
      rw [hΔq, hβq]
      rfl
    show ⟪dirKLEvalOwn P e (q.2 σ), Oracle.estimateHistoryShift prior u P.a (T ∘ Prod.fst) Δ' β'
      (approxAsmHist σ q)⟫ ≤ 1
    rw [hζq]
    refine hown ?_
    rw [← hζq]
    exact hshift _ hmem
  · intro q
    rw [dirKLAsmEvalQuery_eq P hJ hNv s h score e he q]
    have hΔq : Δ' (approxAsmHist σ q) = dirKLEvalNominal P hJ hNv s h score e q - T q.1 :=
      dirKLHistFn_apply P hdepN q
    have hβq : β' (approxAsmHist σ q) = dirKLEvalAnchor P hJ hNv s h score e q := dirKLHistFn_apply P hdepB q
    unfold Oracle.displacedEstimateQuery
    show _ = Oracle.estimateQuery P.a ((T ∘ Prod.fst) (approxAsmHist σ q) + Δ' (approxAsmHist σ q))
      (β' (approxAsmHist σ q)) (dirKLEvalOwn P e (q.2 σ))
    rw [hΔq, hβq]
    simp [approxAsmHist]
    rfl

end Dom

end SqrtDiffusion.Algorithm.DirectApprox
