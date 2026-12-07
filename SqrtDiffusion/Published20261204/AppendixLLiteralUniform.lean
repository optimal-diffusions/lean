import SqrtDiffusion.Published20261204.AppendixLLiteral
import SqrtDiffusion.Published20261204.AppendixLNativeCount

/-! The literal Appendix L.1 rare sampler selected before the prior
or score oracle; the numerical inputs include a valid bound on (2.6). -/

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
open SqrtDiffusion.Algorithm.Execution ScoreProgram
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.Algorithm.V3Sampler
open SqrtDiffusion.Digestion SqrtDiffusion.NovemberGridPadding.SinglePath
open scoped ENNReal

namespace SqrtDiffusion.Published20261204
local notation "V[" d "]" => EuclideanSpace ℝ (Fin d)
set_option maxRecDepth 4000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1600000

/-- A measurable upper bound on the rare program's executed query count.
It controls the expectation without imposing a deterministic cap on
the auxiliary tape. -/
private theorem literalCoin_majorant {U W : Type*} [MeasurableSpace U] [MeasurableSpace W]
    {d : ℕ} (Q : Measure U) (F : Measure W) [IsProbabilityMeasure Q]
    (θ : ℝ) (main : U → ScoreProgram (Fin d) (V[d])) (aux : W → ScoreProgram (Fin d) (V[d]))
    (score : ℝ → V[d] → V[d]) (cap K : ℝ) (auxBound : W → ℝ≥0∞)
    (hm : ∀ w, ((ScoreProgram.run score (main w)).2.length:ℝ) ≤ cap)
    (hf : Measurable auxBound) (hraw : ∀ w, ((ScoreProgram.run score (aux w)).2.length:ℝ≥0∞) ≤ auxBound w)
    (hmean : (∫⁻ w, auxBound w ∂F) ≤ ENNReal.ofReal K) :
    ∃ budget : U ⊕ W → ℝ≥0∞, Measurable budget ∧
      (∀ w, ((ScoreProgram.run score (paidBranchProgram main aux w)).2.length:ℝ≥0∞) ≤ budget w) ∧
      (∫⁻ w, budget w ∂paidBranchInput Q F θ) ≤
        ENNReal.ofReal (1-θ)*ENNReal.ofReal cap+ENNReal.ofReal θ*ENNReal.ofReal K := by
  refine ⟨Sum.elim (fun _ : U => ENNReal.ofReal cap) auxBound,
    measurable_const.sumElim hf, ?_, ?_⟩
  · intro w
    cases w with
    | inl u =>
      change ((ScoreProgram.run score (main u)).2.length:ℝ≥0∞) ≤ ENNReal.ofReal cap
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (hm u)
    | inr v => exact hraw v
  · rw [paidBranch_lintegral Q F θ _ _ measurable_const hf]
    simp only [lintegral_const,measure_univ,mul_one]
    gcongr

/-- A total counted primary purely in the numerical paper parameters.
The fallback is outside the calibrated cases used by the paper. -/
def appendixLLiteralNumericMain (p : Parameters) (d : ℕ) : CountedSampler d := by
  classical
  let c := p.config d
  exact if h : c.a < c.b ∧ 0 < p.gridCount d ∧ 0 < c.m ∧ 2*c.r^2 ≤ c.m then
    c.nativeCountedSamplerRight d (p.gridCount d) (p.scaleCount d) (p.selectorCount d)
      h.1 h.2.1 h.2.2.1 h.2.2.2
  else
    { Tape := PUnit
      tapeMeasurable := inferInstance
      tapeLaw := Measure.dirac PUnit.unit
      tapeProbability := inferInstance
      program := fun _ => .done 0
      measurableOutput := fun _ _ => measurable_const }

theorem appendixLLiteralNumericMain_eq (p : Parameters) (d : ℕ)
    (ha : (p.config d).a < (p.config d).b) (hN : 0 < p.gridCount d)
    (hm : 0 < (p.config d).m) (hr : 2*(p.config d).r^2 ≤ (p.config d).m) :
    appendixLLiteralNumericMain p d =
      (p.config d).nativeCountedSamplerRight d (p.gridCount d) (p.scaleCount d) (p.selectorCount d)
        ha hN hm hr := by
  have h : (p.config d).a < (p.config d).b ∧ 0 < p.gridCount d ∧
      0 < (p.config d).m ∧ 2*(p.config d).r^2 ≤ (p.config d).m := ⟨ha,hN,hm,hr⟩
  unfold appendixLLiteralNumericMain
  rw [dite_eq_left h]

/-- Forward KL, an upper expected count and the high-probability
main-branch budget, for one counted program and oracle input. -/
theorem published_theorem_L1_literal_uniform :
    ∃ Cstar K : ℝ, 0 < Cstar ∧ 0 < K ∧
      ∀ (d : ℕ), 1 ≤ d →
      ∀ (s : ℝ), 1 ≤ s → s ≤ d →
      ∀ (ε δ η : ℝ), 0 < ε → ε < 1 → 0 < δ → δ ≤ 1 → 0 < η → η ≤ 1 →
      let ell := Cstar * Real.log (2*(d:ℝ)/(η*δ*ε))
      let cap := (Real.sqrt s+η*s)*ell^6
      ∃ A : CountedSampler d,
        ∀ (π : Measure (V[d])) [IsProbabilityMeasure π],
          (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂π) ≤ ENNReal.ofReal (d:ℝ) →
          intrinsic π δ ≤ s →
        ∀ (εsc : ℝ), 0 ≤ εsc →
        ∀ (score : ℝ → V[d] → V[d]), Measurable (Function.uncurry score) →
        HeatScoreRisk π δ score εsc →
        (∀ w y tr, Replies (A.program w) y tr → ∀ e ∈ tr, δ ≤ e.1.variance) ∧
        klDiv (gaussianVarianceTarget π δ) (A.outputLaw score) ≤
          ENNReal.ofReal (K*ell*(ε^2+ell^6/η*εsc^2)) ∧
        A.tapeLaw {w | cap < ((run score (A.program w)).2.length:ℝ)} ≤
          ENNReal.ofReal (ε^2) ∧
        (let : MeasurableSpace A.Tape := A.tapeMeasurable
         let N := fun w : A.Tape => (run score (A.program w)).2.length
         Measurable N ∧ Integrable (fun w => (N w : ℝ)) A.tapeLaw ∧
         (∫ w, (N w : ℝ) ∂A.tapeLaw) ≤ K*cap ∧
         (∫⁻ w, (N w : ℝ≥0∞) ∂A.tapeLaw) ≤ ENNReal.ofReal (K*cap) ∧
         ∃ majorant : A.Tape → ℝ≥0∞, Measurable majorant ∧
          (∀ w, ((run score (A.program w)).2.length:ℝ≥0∞) ≤ majorant w) ∧
          (∫⁻ w, majorant w ∂A.tapeLaw) ≤ ENNReal.ofReal (K*cap)) := by
  obtain ⟨table,C₁,hC₁,hprimary⟩ := paper_revised_counted_sampler_Hellinger
  obtain ⟨K₀,hK₀,hAuxAll⟩ := exists_published_theorem_L2_literal
  let Cstar := max C₁ (logConstant 0)
  let K := max (16+K₀) (1+2*K₀)
  have hC : 0 < Cstar := hC₁.trans_le (le_max_left _ _)
  have hK : 0 < K := (show 0 < 16+K₀ by linarith).trans_le (le_max_left _ _)
  refine ⟨Cstar,K,hC,hK,?_⟩
  intro d hd s hs hsd ε δ η hε hε1 hδ hδ1 hη hη1 ell cap
  have hdR : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hden : 0 < η*δ*ε := by positivity
  have hden1 : η*δ*ε ≤ 1 := by
    calc
      η*δ*ε ≤ 1*1*1 :=
        mul_le_mul (mul_le_mul hη1 hδ1 hδ.le zero_le_one) hε1.le hε.le (by norm_num)
      _ = 1 := by norm_num
  have harg : 1 ≤ 2*(d:ℝ)/(η*δ*ε) := by
    apply (le_div_iff₀ hden).2
    linarith only [hden1,hdR]
  have hlog0 := Real.log_nonneg harg
  have hLaux : paperLog 0 d η δ ε ≤ ell :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hlog0
  obtain ⟨hL1,hLg⟩ := appendixL_paperLog_zero_bounds hdR hη hη1 hδ hδ1 hε hε1.le
  have hL : 1 ≤ ell := hL1.trans hLaux
  have hL0 : 0 ≤ ell := zero_le_one.trans hL
  have hθlog := (appendixL_log_reciprocal_le hs hsd hη hη1 hδ hδ1 hε hε1.le).trans
    (mul_le_mul_of_nonneg_left (hLg.trans hLaux) (by norm_num))
  have hLogLe := hLg.trans hLaux
  have hT : appendixLHeatWidth d δ ε ≤ ell :=
    (appendixLHeatLog_bounds hd hη hη1 hδ hδ1 hε hε1.le hLogLe).1
  obtain ⟨aux,auxBudget,hauxMeas,hauxMean,hauxRaw,hauxDomain,haux⟩ :=
    hAuxAll d hd s η δ ε ell hs hsd hη hη1 hδ hδ1 hε hε1.le hL hLogLe
  let θ := appendixLTheta s ε
  obtain ⟨hθ0,_,hθh⟩ := appendixLTheta_bounds hs hε hε1.le
  have hθ1 : θ ≤ 1 := hθh.trans (by norm_num)
  let p := table.install C₁ s ε δ η
  refine ⟨appendixLCoinSampler (appendixLLiteralNumericMain p d) aux θ hθ0.le hθ1, ?_⟩
  intro π _ hm hin εsc hsc score hscore hrisk
  obtain ⟨hab,hN,hm₀,hr,hprim,hH,_,_⟩ :=
    hprimary d hd π hm ε δ η εsc hε hε1 hδ hδ1 hη hη1 hsc s hin hsd score hscore hrisk
  rw [appendixLLiteralNumericMain_eq p d hab hN hm₀ hr]
  let c := p.config d
  let main := c.nativeCountedSamplerRight d (p.gridCount d) (p.scaleCount d) (p.selectorCount d)
    hab hN hm₀ hr
  let : IsProbabilityMeasure (main.outputLaw score) := main.outputProbability score hscore
  have hpL0 : 0 ≤ p.ell d := mul_nonneg hC₁.le hlog0
  have hpL : p.ell d ≤ ell :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hlog0
  have hb : 0 ≤ Real.sqrt s+η*s := by positivity
  have hcapm (w y tr) (h : Replies (main.program w) y tr) : (tr.length:ℝ) ≤ cap :=
    (hprim w y tr h).1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpL0 hpL 6) hb)
  have hmainDomain (w y tr) (h : Replies (main.program w) y tr) :=
    (hprim w y tr h).2
  have hsc0 : 0 ≤ εsc/Real.sqrt η := div_nonneg hsc (Real.sqrt_nonneg _)
  have hsq : (εsc/Real.sqrt η*(p.ell d)^3)^2 ≤ (εsc/Real.sqrt η*ell^3)^2 :=
    pow_le_pow_left₀ (mul_nonneg hsc0 (pow_nonneg hpL0 _))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpL0 hpL 3) hsc0) 2
  have hsq' : (εsc/Real.sqrt η*ell^3)^2 = ell^6/η*εsc^2 := by
    rw [mul_pow,div_pow,Real.sq_sqrt hη.le]
    ring
  have hmainH : squaredHellinger (gaussianVarianceTarget π δ) (main.outputLaw score) ≤
      ε^2+ell^6/η*εsc^2 :=
    hH.trans (add_le_add (le_refl _) (hsq.trans_eq hsq'))
  obtain ⟨hauxKL,hauxOrd,_⟩ := haux π hm hin score hscore εsc hrisk
  have hdom := appendixLCoinSampler_legal main aux θ hθ0.le hθ1 δ hmainDomain hauxDomain
  let : MeasurableSpace main.Tape := main.tapeMeasurable
  let : MeasurableSpace aux.Tape := aux.tapeMeasurable
  let : IsProbabilityMeasure main.tapeLaw := main.tapeProbability
  let : IsProbabilityMeasure aux.tapeLaw := aux.tapeProbability
  have hmainRun (w : main.Tape) : ((ScoreProgram.run score (main.program w)).2.length:ℝ) ≤ cap :=
    hcapm w _ _ (run_replies score _)
  have hmi := appendixL_branch_KL_and_query_tail main.tapeLaw aux.tapeLaw
    (gaussianVarianceTarget π δ) main.program aux.program score (main.measurableOutput score hscore)
    (aux.measurableOutput score hscore) hs hη hη1 hL hT hε hε1.le hK₀.le hθlog hmainH hauxKL hmainRun
  obtain ⟨m,hm,hge,he⟩ := literalCoin_majorant main.tapeLaw aux.tapeLaw θ
    main.program aux.program score cap (K₀*(s*ell^2+ell^3)) auxBudget hmainRun
    hauxMeas (hauxRaw score) hauxMean
  have hcharge := appendixL_expected_charge hs hη.le hL hε hε1.le hK₀.le
  have hcap0 : 0 ≤ cap := mul_nonneg hb (pow_nonneg hL0 6)
  have hfinal : (∫⁻ w, m w ∂paidBranchInput main.tapeLaw aux.tapeLaw θ) ≤
      ENNReal.ofReal (K*cap) :=
    (he.trans hcharge).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_right (16+K₀) (1+2*K₀)) hcap0))
  let A := appendixLCoinSampler main aux θ hθ0.le hθ1
  let : MeasurableSpace A.Tape := A.tapeMeasurable
  have hmainMeas : Measurable (fun w : main.Tape => (run score (main.program w)).2.length) :=
    c.nativeProgramRight_count_measurable hab hN hm₀ hr score hscore
  have hMeas := appendixLCoinSampler_count_measurable main aux θ hθ0.le hθ1 score
    hmainMeas hauxOrd.1
  have hLin : (∫⁻ w, ((run score (A.program w)).2.length : ℝ≥0∞) ∂A.tapeLaw) ≤
      ENNReal.ofReal (K*cap) := (lintegral_mono hge).trans hfinal
  have hOrd := appendixL_count_integrable_and_expect A.tapeLaw
    (fun w => (run score (A.program w)).2.length)
    (mul_nonneg hK.le hcap0) hMeas hLin
  refine ⟨hdom, ?_, hmi.2.2, hMeas, hOrd.1, hOrd.2, hLin, m, hm, hge, hfinal⟩
  have hKLfactor : 0 ≤ ell*(ε^2+ell^6/η*εsc^2) :=
    mul_nonneg hL0 (add_nonneg (sq_nonneg ε)
      (mul_nonneg (div_nonneg (pow_nonneg hL0 6) hη.le) (sq_nonneg εsc)))
  have hKLconstant := mul_le_mul_of_nonneg_right (le_max_left (16+K₀) (1+2*K₀)) hKLfactor
  exact hmi.2.1.trans (ENNReal.ofReal_le_ofReal (by
    simpa only [mul_assoc] using hKLconstant))

end SqrtDiffusion.Published20261204
