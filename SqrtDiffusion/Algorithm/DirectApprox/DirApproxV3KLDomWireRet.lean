import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLDomWireDom

/-!
# Wiring the domination of the query law into the v3 KL assembly: the canonical retention and the density-ratio exceptional event `hEval`

`docs/implementation/T5-v3-dom-wire.md`, Section 2.

`RetAll` of `dirKL_probGood_compl_le_split` is an abstract event; the domination of the evaluations holds on it.  The canonical choice is the retention clause
of every own draw, `DirKLRetOwn`: "if the likelihood shift `ζ_e` is small, then `⟨g_e, ζ_e⟩ ≤ 1`" (the event of `lem:gaussian-query` whose complement has
conditional probability `e^{-L/(2c)}`).  Because the smallness is part of the clause, the exceptional probability bound
`Oracle.gaussian_translation_exception_bound` applies pointwise in the history and no almost sure smallness of the shift is needed.

* `dirKLRetOwnAll`: the event that every non-cache evaluation satisfies its clause;
* `dirKL_retOwn_compl_le`: the complement of one clause has mass at most `μ(univ) e^{-L/(2c)}`;
* `dirKL_retOwnAll_compl_le`: the complement of all clauses has mass at most `card(Eval) · μ(univ) e^{-L/(2c)}`.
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

section Ret

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

local notation "Ω" => EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι
local notation "E" => EuclideanSpace ℝ ι

/-- **The canonical retention event of the own draws**: every non-cache evaluation satisfies its Gaussian retention clause `DirKLRetOwn`. -/
def dirKLRetOwnAll (T : DirApproxV3KLEval P → E → E) (L c : ℝ) : Set Ω :=
  {q | ∀ e : DirApproxV3KLEval P, e.1 ≠ .cache → DirKLRetOwn prior P hJ hNv s h score (T e) L c e q}

theorem measurable_dirKLEvalShift (hscore : Measurable (Function.uncurry score)) (T : E → E) (hT : Measurable T)
    (e : DirApproxV3KLEval P) : Measurable (dirKLEvalShift prior P hJ hNv s h score T e) := by
  have hmN : Measurable (fun q : Ω => dirKLEvalNominal P hJ hNv s h score e q - T q.1) :=
    (measurable_dirKLEvalNominal P hJ hNv s h score hscore e).sub (hT.comp measurable_fst)
  have hmB := measurable_dirKLEvalAnchor P hJ hNv s h score hscore e
  have hmP : Measurable (fun q : Ω => Channel.posteriorMean prior (dirApproxV3KLSlotTime P hJ hNv s h e.1) (T q.1)) :=
    (Channel.measurable_posteriorMean prior).comp (measurable_const.prodMk (hT.comp measurable_fst))
  unfold dirKLEvalShift Oracle.queryComparisonShift
  exact (hmN.const_smul (Real.sqrt P.a)⁻¹).add ((hmB.sub hmP).const_smul (Real.sqrt P.a))

theorem dirKLEvalShift_dep (T : E → E) (e : DirApproxV3KLEval P) :
    DirKLDepBefore P e.1 (dirKLEvalShift prior P hJ hNv s h score T e) := by
  intro x f f' hff
  unfold dirKLEvalShift
  rw [dirKLEvalNominal_dep P hJ hNv s h score e x f f' hff, dirKLEvalAnchor_dep P hJ hNv s h score e x f f' hff]

/-- **The complement of one retention clause has mass at most `μ(univ) e^{-L/(2c)}`.** -/
theorem dirKL_retOwn_compl_le (hscore : Measurable (Function.uncurry score)) (μ : Measure E) [IsFiniteMeasure μ]
    (T : E → E) (hT : Measurable T) (L c : ℝ) (hL : 0 < L) (hc : 0 < c) (e : DirApproxV3KLEval P)
    (he : e.1 ≠ .cache) :
    (μ.prod (dirApproxV3KLSeedLaw P ι)) {q : Ω | ¬ DirKLRetOwn prior P hJ hNv s h score T L c e q} ≤
      μ univ * ENNReal.ofReal (Real.exp (-L / (2 * c))) := by
  set σ := e.1 with hσ
  set ζ' := dirKLHistFn P σ (dirKLEvalShift prior P hJ hNv s h score T e) with hζ'
  have hζm : Measurable ζ' :=
    measurable_dirKLHistFn P σ (measurable_dirKLEvalShift prior P hJ hNv s h score hscore T hT e)
  have hdep := dirKLEvalShift_dep prior P hJ hNv s h score T e
  have hset : {q : Ω | ¬ DirKLRetOwn prior P hJ hNv s h score T L c e q} =
      {q : Ω | ‖ζ' (dirKLPair P e q).1‖ ^ 2 ≤ c / L ∧ 1 < ⟪(dirKLPair P e q).2, ζ' (dirKLPair P e q).1⟫} := by
    ext q
    have hq : ζ' (dirKLPair P e q).1 = dirKLEvalShift prior P hJ hNv s h score T e q := dirKLHistFn_apply P hdep q
    simp only [Set.mem_ofPred_eq, hq, DirKLRetOwn, not_imp, not_le]
    rfl
  rw [hset]
  have hmp := dirKLPair_mp P μ e he
  have := dirKL_ownException_mass (μ.prod (approxAsmPastLaw (dirApproxV3KLLaw P ι) σ)) (μ.prod (dirApproxV3KLSeedLaw P ι))
    (dirKLPair P e) hmp ζ' hζm L c hL hc
  refine this.trans (le_of_eq ?_)
  have hu : (μ.prod (approxAsmPastLaw (dirApproxV3KLLaw P ι) σ)) univ = μ univ := by
    have := Measure.prod_prod (μ := μ) (ν := approxAsmPastLaw (dirApproxV3KLLaw P ι) σ) univ univ
    simpa [measure_univ] using this
  rw [hu]

/-- **The complement of all retention clauses**: at most `card(Eval) · μ(univ) e^{-L/(2c)}`. -/
theorem dirKL_retOwnAll_compl_le (hscore : Measurable (Function.uncurry score)) (μ : Measure E) [IsFiniteMeasure μ]
    (T : DirApproxV3KLEval P → E → E) (hT : ∀ e, Measurable (T e)) (L c : ℝ) (hL : 0 < L) (hc : 0 < c) :
    (μ.prod (dirApproxV3KLSeedLaw P ι)) (dirKLRetOwnAll prior P hJ hNv s h score T L c)ᶜ ≤
      (Fintype.card (DirApproxV3KLEval P) : ℝ≥0∞) * (μ univ * ENNReal.ofReal (Real.exp (-L / (2 * c)))) := by
  classical
  have hsub : (dirKLRetOwnAll prior P hJ hNv s h score T L c)ᶜ ⊆
      ⋃ e : DirApproxV3KLEval P, {q : Ω | e.1 ≠ .cache ∧ ¬ DirKLRetOwn prior P hJ hNv s h score (T e) L c e q} := by
    intro q hq
    by_contra hcon
    apply hq
    intro e he
    by_contra hne
    exact hcon (mem_iUnion.mpr ⟨e, he, hne⟩)
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  calc ∑ e : DirApproxV3KLEval P, (μ.prod (dirApproxV3KLSeedLaw P ι))
        {q : Ω | e.1 ≠ .cache ∧ ¬ DirKLRetOwn prior P hJ hNv s h score (T e) L c e q}
      ≤ ∑ _e : DirApproxV3KLEval P, μ univ * ENNReal.ofReal (Real.exp (-L / (2 * c))) := by
        refine Finset.sum_le_sum fun e _ => ?_
        by_cases he : e.1 = .cache
        · have : {q : Ω | e.1 ≠ .cache ∧ ¬ DirKLRetOwn prior P hJ hNv s h score (T e) L c e q} = ∅ := by
            ext q; simp [he]
          rw [this, measure_empty]; exact zero_le
        · refine le_trans (measure_mono ?_) (dirKL_retOwn_compl_le prior P hJ hNv s h score hscore μ (T e) (hT e) L c hL hc e he)
          intro q hq
          exact hq.2
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Ret

section Margin

/-- **The margin of `lem:gaussian-query` from its two parts**: `L_1 |Δ|²/a ≤ c/4` and `a L_1 |β − m_u(x̄)|² ≤ c/4` give `(|Δ|/√a + √a |β − m|)² ≤ c/L_1`. -/
theorem dirKL_margin_of_parts {a L c dΔ Rβ : ℝ} (ha : 0 < a) (hL : 0 < L) (h1 : L * dΔ ^ 2 ≤ a * (c / 4))
    (h2 : L * a * Rβ ^ 2 ≤ c / 4) :
    (dΔ / Real.sqrt a + Real.sqrt a * Rβ) ^ 2 ≤ c / L := by
  have hs : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hs2 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  have hx : (dΔ / Real.sqrt a) ^ 2 ≤ c / (4 * L) := by
    rw [div_pow, hs2, div_le_div_iff₀ ha (by positivity)]
    nlinarith
  have hy : (Real.sqrt a * Rβ) ^ 2 ≤ c / (4 * L) := by
    rw [mul_pow, hs2, le_div_iff₀ (by positivity)]
    nlinarith
  have hsum : (dΔ / Real.sqrt a + Real.sqrt a * Rβ) ^ 2 ≤
      2 * (dΔ / Real.sqrt a) ^ 2 + 2 * (Real.sqrt a * Rβ) ^ 2 := by
    nlinarith [sq_nonneg (dΔ / Real.sqrt a - Real.sqrt a * Rβ)]
  calc (dΔ / Real.sqrt a + Real.sqrt a * Rβ) ^ 2 ≤ 2 * (dΔ / Real.sqrt a) ^ 2 + 2 * (Real.sqrt a * Rβ) ^ 2 := hsum
    _ ≤ 2 * (c / (4 * L)) + 2 * (c / (4 * L)) := by linarith
    _ = c / L := by field_simp; ring

end Margin

end SqrtDiffusion.Algorithm.DirectApprox
