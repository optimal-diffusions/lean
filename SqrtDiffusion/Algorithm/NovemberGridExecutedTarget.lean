import SqrtDiffusion.Algorithm.NovemberGridExecutedPanel
import SqrtDiffusion.Algorithm.NovemberGridBadCount
import SqrtDiffusion.Algorithm.NovemberGridGaussianInitialization

/-! Seeded physical endpoint versus the actual smoothed target at the paper's
two clock values. The exact history does not occur in the assumptions: numerical
exceptions are charged at their actual raw visit law at each deterministic site. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Algorithm.V3Sampler
open scoped ENNReal
namespace SqrtDiffusion.NovemberGridPadding.SinglePath
variable {N J d : ℕ} {A W U : Type} [MeasurableSpace A] [MeasurableSpace W] [MeasurableSpace U]
local notation "V" => EuclideanSpace ℝ (Fin d)

abbrev executedStart (D ξ : ℝ) : ℝ := -(1/2:ℝ)*Real.log (D/ξ^2)
abbrev executedEnd (δ : ℝ) : ℝ := -Real.log δ/2

instance gaussianVarianceTarget_probability (prior : Measure V) [IsProbabilityMeasure prior] (δ : ℝ) :
    IsProbabilityMeasure (gaussianVarianceTarget prior δ) :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_fst.add (measurable_snd.const_smul (Real.sqrt δ))).aemeasurable).mpr inferInstance

private theorem replace_left {P Q R : Measure V} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure R] (h : P=Q) : squaredHellinger Q R = squaredHellinger P R := by subst Q; rfl

set_option maxHeartbeats 3200000 in
/-- At the prescribed clocks, for any Borel seeded selector/predictor and the
actual computed physical corrector kernel, from an independent standard Gaussian
initializer, the numerical floor, raw weighted score MSE, and site-by-site
exception bounds give the displayed H² against the true smoothed data law.
The hypotheses do not request any local H² comparison, marginal matching,
joint corrector readout measurability, or expected global score/bad-count. -/
theorem executedPanel_physicalTarget_le [MeasurableSpace.CountablyGenerated A]
    (F : ExecutedRowPlan d N J A) (prior : Measure V) [IsProbabilityMeasure prior]
    {D ξ δ η C ε pMom εsc Bbad : ℝ} (hD : 1 ≤ D) (hξ : 0 < ξ) (hξhi : ξ < 1)
    (hδ : 0 < δ) (hδhi : δ ≤ 1)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal D)
    (hN : 0 < N) (hη : 0 < η) (hη1 : η ≤ 1) (hpMom : 2 ≤ pMom) (hC : 512 ≤ C)
    (hε : 0 < ε) (hεhi : ε < 1/4) (hB : 0 ≤ Bbad)
    (μ : Measure W) [IsProbabilityMeasure μ] (ν : Measure U) [IsProbabilityMeasure ν]
    (pick : State N V × W → Level J) (predict : (State N V × Level J) × U → A)
    (hPick : Measurable pick) (hPredict : Measurable predict) (pad : Draw J A)
    (score : ℝ → V → V) (hscore : Measurable (Function.uncurry score))
    (hraw : ∀ t ∈ Ioc (executedStart D ξ) (executedEnd δ),
      ENNReal.ofReal (Oracle.noiseVariance t) *
        (∫⁻ x,ENNReal.ofReal (‖score (Oracle.noiseVariance t) x - Oracle.physicalScore prior t x‖^2)
          ∂Oracle.physicalOutputLaw prior t) ≤ ENNReal.ofReal (εsc^2))
    (hc : ∀ k,Measurable (F.cache k)) (ho : ∀ k j,Measurable (fun q : (V × A) × V => F.node k q.1 j q.2))
    (G : Site N → Level J → Set (V × A)) (hG : ∀ s j,MeasurableSet (G s j))
    (hready : ∀ k : Addr N J,k.1.val < N → ∀ x ∈ G k.1 k.2,
      admissible k.1 k.2 ∧ F.Ready prior (executedStart D ξ) (executedEnd δ) η ε pMom k x)
    (uBad : Site N → ℝ≥0∞)
    (hsite : let a := executedStart D ξ
      let b := executedEnd δ
      let hab : a ≤ b := by
        have ho' := (paper_initialClock_lt_terminalClock hD hδ hδhi hξ hξhi).le
        dsimp only [a,b,executedStart,executedEnd]; linarith only [ho']
      let P := analyticPanelGridLaw prior (by linarith only [hD] : 0 ≤ D) hm hη.le hab N
      let Dr := seededRound pick predict
      let T := Measure.infinitePi (fun _ : ℕ => μ.prod ν)
      ∀ s : Site N,s.val < N → rawVisitLaw Dr pad P T N s (rawBadRow Dr G s) ≤ uBad s)
    (hsum : (∑ s : Site N,uBad s) ≤ ENNReal.ofReal Bbad) :
    let a := executedStart D ξ
    let b := executedEnd δ
    let step := F.executedKernel a b η C ε score
      (fun k => F.measurable_readEndpoint a b η C ε score hscore k (hc k) (ho k))
    let runLaw := implLaw (seededReadout μ pick hPick) (seededReadout ν predict hPredict) pad step (stdGaussian V) N
    let _ : IsProbabilityMeasure (runLaw.map (fun h => Real.sqrt δ • (stateAt N h).2)) := by
      apply (Measure.isProbabilityMeasure_map_iff _).mpr (by infer_instance)
      exact ((measurable_snd.comp (measurable_stateAt N)).const_smul (Real.sqrt δ)).aemeasurable
    squaredHellinger (gaussianVarianceTarget prior δ) (runLaw.map (fun h => Real.sqrt δ • (stateAt N h).2)) ≤
      ξ^2 + 4*((N:ℝ)*(180*Real.exp 1*(16:ℝ)^(-pMom)+4*ε) + 2*Bbad +
        (4*(1+η)^2/η)*((b-a)*εsc^2)) := by
  let a := executedStart D ξ
  let b := executedEnd δ
  have hD0 : 0 < D := by linarith only [hD]
  have hab : a < b := by
    have h' := paper_initialClock_lt_terminalClock hD hδ hδhi hξ hξhi
    dsimp only [a,b,executedStart,executedEnd]; linarith only [h']
  let S := seededReadout μ pick hPick
  let P := seededReadout ν predict hPredict
  let Dr := seededRound pick predict
  let T := Measure.infinitePi (fun _ : ℕ => μ.prod ν)
  let hmeas := fun k => F.measurable_readEndpoint a b η C ε score hscore k (hc k) (ho k)
  let step := F.executedKernel a b η C ε score hmeas
  let out := fun x : V => Real.sqrt δ • x
  have hout : Measurable out := (measurable_const : Measurable (fun _ : V => Real.sqrt δ)).smul (measurable_id : Measurable (id : V → V))
  have hDr : Measurable Dr := measurable_seededRound pick predict hPick hPredict
  have hT : FreshCuts T (μ.prod ν) := freshCuts_infinitePi _
  have hrow : ∀ x : State N V,x.1.val < N → (μ.prod ν).map (fun q => Dr (x,q)) = (S ⊗ₖ P) x :=
    fun x _ => seededRound_joint_row μ ν pick predict hPick hPredict x
  have hscore' : ∀ t ∈ Ioc a b, (∫⁻ z,posteriorScoreError prior (Oracle.normalizedField score) (t,z)
      ∂Channel.outputLaw prior t) ≤ ENNReal.ofReal (εsc^2) := fun t ht =>
    (recordedMSE_eq_variance_mul_raw prior score t).le.trans (hraw t ht)
  have hbad' := analyticPanel_exactLaw_badCount_eq_sum_raw_bad Dr pad hDr T (μ.prod ν) hT S P hrow
    prior hD0.le hm hη.le hab.le hN N G hG
  dsimp only at hbad' hsite
  have hglob := analyticPanel_output_hellinger_le_score_bad_budget Dr pad hDr T (μ.prod ν) hT S P hrow
    prior hD0.le hm hη.le hab.le hN N (rowGood G) (measurableSet_rowGood G hG)
    (Oracle.normalizedField score) (Oracle.measurable_normalizedField hscore) hscore' step (stdGaussian V)
    out hout (d := 180*Real.exp 1*(16:ℝ)^(-pMom)+4*ε) (c := 4*(1+η)^2/η) (Bbad := Bbad)
    (by positivity) (by positivity) hB
    (fun i p ha hg => by
      obtain ⟨had,hr⟩ := hready ((liftedInput i p).1.1,p.2.1) ha ((liftedInput i p).1.2,p.2.2) hg
      exact executed_good_record F prior hD0.le hm hab hN hη hη1 hpMom hC hε hεhi score hscore hmeas
        i p ha had hr)
    (hbad'.le.trans ((Finset.sum_le_sum (fun s _ => by
      by_cases h : s.val < N
      · simpa only [h,ite_true,Dr,T,a,b] using hsite s h
      · simp [h])).trans hsum))
  have hinit := four_mul_squaredHellinger_analyticPanelGrid_paper_initial_le prior hD0 hξ hm hη.le hab.le hN
  have htarget := analyticPanel_seeded_terminal_gaussianVarianceTarget μ ν pick predict hPick hPredict pad
    hN (le_refl N) prior hD0.le hm hη.le hδ hab.le
  dsimp only
  refine (replace_left htarget).le.trans (hglob.trans ?_)
  exact add_le_add_left hinit _

end SqrtDiffusion.NovemberGridPadding.SinglePath
