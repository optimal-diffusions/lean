import SqrtDiffusion.CurrentMatching.Upper
import SqrtDiffusion.CurrentMatching.CountedPublic
import SqrtDiffusion.CurrentMatching.Minimax
import DiffusionLower.Companion.InputBridge

/-! The concrete matching upper witness in the literal public-history
minimax model, with the same actual score-evaluation count. -/
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal
open SqrtDiffusion.Digestion SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.Execution.ScoreProgram
open SqrtDiffusion.NovemberGridPadding.SinglePath
namespace SqrtDiffusion.CurrentMatching
open DiffusionLower DiffusionLower.Companion DiffusionLower.CurrentManuscript
set_option synthInstance.maxSize 2048
set_option maxRecDepth 4000

theorem input_heatScoreRisk {d : ℕ} {D δ esc : ℝ} (I : Input d D δ esc) (hδ : 0 < δ) :
    HeatScoreRisk I.prior δ I.field esc := by
  intro r hr
  have ht : 0 < r := hδ.trans_le hr
  have hlaw : Oracle.physicalOutputLaw I.prior (heatClock r) = smoothed I.prior r := by
    rw [physicalOutputLaw_eq_smoothed,noiseVariance_heatClock ht]
  have hscore (x : Euc d) : heatScore I.prior r x = exactScore I.prior r x := by
    rw [heatScore_eq_physicalScore,physicalScore_eq_exactScore I.prior (input_memLp I),noiseVariance_heatClock ht]
  simpa only [hlaw,hscore] using I.field_ok.score_error r hr

theorem input_counted_upper {d : ℕ} {s δ ε esc C : ℝ}
    (A : CountedSampler d) (hOp : Operational A)
    (hA : ∀ (π : Measure (Euc d)) [IsProbabilityMeasure π],
      (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂π) ≤ ENNReal.ofReal (d:ℝ) → intrinsic π δ ≤ s →
      ∀ (score : ℝ → Euc d → Euc d) (hm : Measurable (Function.uncurry score)),
        HeatScoreRisk π δ score esc →
        letI := A.outputProbability score hm
        (∀ w y tr, Replies (A.program w) y tr → ∀ e ∈ tr, δ ≤ e.1.variance) ∧
        squaredHellinger (gaussianVarianceTarget π δ) (A.outputLaw score) ≤ ε^2 ∧
        (letI := A.tapeMeasurable
          let N := fun w => (ScoreProgram.run score (A.program w)).2.length
          Measurable N ∧ Integrable (fun w => (N w:ℝ)) A.tapeLaw ∧
            (∫ w, (N w:ℝ) ∂A.tapeLaw) ≤ C))
    (hδ : 0 < δ) (hε : 0 ≤ ε) (S : Set (Input d s δ esc)) :
    PublicPolicy.Feasible ⟨countedPolicy A hOp,inferInstance⟩ ε S ∧
      PublicPolicy.count ⟨countedPolicy A hOp,inferInstance⟩ S ≤ ENNReal.ofReal C := by
  have hInput (I : Input d s δ esc) := hA I.prior
    (by simpa only [ENNReal.ofReal_natCast] using I.prior_ok.second_moment)
    (by simpa only [intrinsic,Fintype.card_fin] using I.prior_ok.intrinsic)
    I.field (input_score_measurable I) (input_heatScoreRisk I hδ)
  constructor
  · refine ⟨countedPolicy_terminatesOn A hOp S,?_⟩
    intro I
    let : IsProbabilityMeasure (A.outputLaw I.val.field) := A.outputProbability _ (input_score_measurable I.val)
    have hH := Real.sqrt_le_sqrt (hInput I.val).2.1
    rw [Real.sqrt_sq hε] at hH
    simpa only [countedPolicy_output,Input.target,gaussianVarianceTarget,smoothed] using hH
  · change PublicPolicy.countOn (countedPolicy A hOp) S ≤ _
    rw [countedPolicy_countOn]
    let : MeasurableSpace A.Tape := A.tapeMeasurable
    unfold countedCountOn
    apply iSup_le
    intro I
    obtain ⟨_,hIntegr,hMean⟩ := (hInput I.val).2.2
    calc
      _ = ∫⁻ w, ENNReal.ofReal (((ScoreProgram.run I.val.field (A.program w)).2.length):ℝ) ∂A.tapeLaw := by simp
      _ = ENNReal.ofReal (∫ w, (((ScoreProgram.run I.val.field (A.program w)).2.length):ℝ) ∂A.tapeLaw) :=
        (ofReal_integral_eq_lintegral_ofReal hIntegr (Filter.Eventually.of_forall fun w => Nat.cast_nonneg _)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hMean

/-- One concrete public policy is chosen before the unknown input and
before any selected subclass; no empty-infimum argument supplies the upper. -/
theorem public_hellinger_matching_upper :
    ∃ g C : ℝ, 0 < g ∧ 0 < C ∧
      ∀ (d : ℕ), 1 ≤ d → ∀ (s δ ε esc : ℝ), 1 ≤ s → s ≤ d →
        0 < δ → δ ≤ 1 → 0 < ε → ε ≤ 1/16 → 0 ≤ esc →
        let L := Real.log (d/(δ*ε))
        esc ≤ g*ε/Real.sqrt L →
        ∃ K : PublicPolicy.MarkovPolicy d, ∀ S : Set (Input d s δ esc),
          PublicPolicy.Feasible K ε S ∧
            PublicPolicy.count K S ≤ ENNReal.ofReal (C*L^12*max (Real.sqrt s) (s*esc^2/ε^2)) := by
  obtain ⟨g,C,hg,hC,h⟩ := hellinger_matching_upper_operational
  refine ⟨g,C,hg,hC,?_⟩
  intro d hd s δ ε esc hs hsd hδ hδ1 hε hε1 he L hgate
  obtain ⟨A,hOp,hA⟩ := h d hd s δ ε esc hs hsd hδ hδ1 hε hε1 he hgate
  exact ⟨⟨countedPolicy A hOp,inferInstance⟩,fun S => input_counted_upper A hOp hA hδ hε.le S⟩

theorem ambient_queryComplexity_upper :
    ∃ g C : ℝ, 0 < g ∧ 0 < C ∧
      ∀ (d : ℕ), 1 ≤ d → ∀ (δ ε esc : ℝ), 0 < δ → δ ≤ 1 →
        0 < ε → ε ≤ 1/16 → 0 ≤ esc →
        let L := Real.log (d/(δ*ε))
        esc ≤ g*ε/Real.sqrt L →
        PublicPolicy.ambientQueryComplexity d δ esc ε ≤
          ENNReal.ofReal (C*L^12*max (Real.sqrt d) (d*esc^2/ε^2)) := by
  obtain ⟨g,C,hg,hC,h⟩ := public_hellinger_matching_upper
  refine ⟨g,C,hg,hC,?_⟩
  intro d hd δ ε esc hδ hδ1 hε hε1 he L hgate
  obtain ⟨K,hK⟩ := h d hd d δ ε esc (by exact_mod_cast hd) le_rfl hδ hδ1 hε hε1 he hgate
  obtain ⟨hFeas,hCount⟩ := hK (allTimeScoreClass d d δ esc)
  exact (PublicPolicy.queryComplexity_le_count _ K hFeas).trans hCount

end SqrtDiffusion.CurrentMatching
