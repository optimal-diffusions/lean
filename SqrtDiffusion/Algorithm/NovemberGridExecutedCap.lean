import SqrtDiffusion.Algorithm.NovemberGridCappedPhysicalTarget
import SqrtDiffusion.Algorithm.NovemberGridScoreHistory

/-! Quantitative common-history cap on the literal seeded physical corrector.
Only an exact-path nonterminal probability remains to be bounded by the
separate occupation/counting argument. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Algorithm.V3Sampler
open scoped ENNReal
namespace SqrtDiffusion.NovemberGridPadding.SinglePath
variable {N J d : ℕ} {A W U : Type} [MeasurableSpace A] [MeasurableSpace W] [MeasurableSpace U]
local notation "V" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 3200000 in
theorem executedPanel_cappedPhysicalTarget_le [MeasurableSpace.CountablyGenerated A]
    (F : ExecutedRowPlan d N J A) (prior : Measure V) [IsProbabilityMeasure prior]
    {D ξ δ η C ε pMom εsc Bbad : ℝ} (hD : 1 ≤ D) (hξ : 0 < ξ) (hξhi : ξ < 1)
    (hδ : 0 < δ) (hδhi : δ ≤ 1)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal D)
    (hN : 0 < N) (m : ℕ) (hη : 0 < η) (hη1 : η ≤ 1) (hpMom : 2 ≤ pMom) (hC : 512 ≤ C)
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
    (hsite : let a := executedStart D ξ
      let b := executedEnd δ
      let hab : a ≤ b := by
        have h' := (paper_initialClock_lt_terminalClock hD hδ hδhi hξ hξhi).le
        dsimp only [a,b,executedStart,executedEnd]; linarith only [h']
      let P := analyticPanelGridLaw prior (by linarith only [hD] : 0 ≤ D) hm hη.le hab N
      let Dr := seededRound pick predict
      let T := Measure.infinitePi (fun _ : ℕ => μ.prod ν)
      (∑ s : Site N,if s.val < N then rawVisitLaw Dr pad P T m s (rawBadRow Dr G s) else 0) ≤
        ENNReal.ofReal Bbad) :
    let a := executedStart D ξ
    let b := executedEnd δ
    let step := F.executedKernel a b η C ε score
      (fun k => F.measurable_readEndpoint a b η C ε score hscore k (hc k) (ho k))
    let runLaw := implLaw (seededReadout μ pick hPick) (seededReadout ν predict hPredict) pad step (stdGaussian V) m
    let _ : IsProbabilityMeasure (runLaw.map (capOutput m δ)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_capOutput m δ).aemeasurable).mpr inferInstance
    let hab : a ≤ b := by
      have h' := (paper_initialClock_lt_terminalClock hD hδ hδhi hξ hξhi).le
      dsimp only [a,b,executedStart,executedEnd]; linarith only [h']
    let P := analyticPanelGridLaw prior (by linarith only [hD] : 0 ≤ D) hm hη.le hab N
    let Dr := seededRound pick predict
    let T := Measure.infinitePi (fun _ : ℕ => μ.prod ν)
    squaredHellinger (gaussianVarianceTarget prior δ) (runLaw.map (capOutput m δ)) ≤
      2*(ξ^2 + 4*((m:ℝ)*(180*Real.exp 1*(16:ℝ)^(-pMom)+4*ε) + 2*Bbad +
        (4*(1+η)^2/η)*((b-a)*εsc^2))) +
        4*(P.prod T).real {v | siteRun Dr pad v m ≠ terminal N} := by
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
  have hDr : Measurable Dr := measurable_seededRound pick predict hPick hPredict
  have hT : FreshCuts T (μ.prod ν) := freshCuts_infinitePi _
  have hrow : ∀ x : State N V,x.1.val < N → (μ.prod ν).map (fun q => Dr (x,q)) = (S ⊗ₖ P) x :=
    fun x _ => seededRound_joint_row μ ν pick predict hPick hPredict x
  have hscore' : ∀ t ∈ Ioc a b, (∫⁻ z,posteriorScoreError prior (Oracle.normalizedField score) (t,z)
      ∂Channel.outputLaw prior t) ≤ ENNReal.ofReal (εsc^2) := fun t ht =>
    (recordedMSE_eq_variance_mul_raw prior score t).le.trans (hraw t ht)
  have hbad' := analyticPanel_exactLaw_badCount_eq_sum_raw_bad Dr pad hDr T (μ.prod ν) hT S P hrow
    prior hD0.le hm hη.le hab.le hN m G hG
  dsimp only at hbad' hsite
  have hglob := analyticPanel_history_hellinger_le_score_bad_budget Dr pad hDr T (μ.prod ν) hT S P hrow
    prior hD0.le hm hη.le hab.le hN m (rowGood G) (measurableSet_rowGood G hG)
    (Oracle.normalizedField score) (Oracle.measurable_normalizedField hscore) hscore' step (stdGaussian V)
    (d := 180*Real.exp 1*(16:ℝ)^(-pMom)+4*ε) (c := 4*(1+η)^2/η) (Bbad := Bbad)
    (by positivity) (by positivity) hB
    (fun i p ha hg => by
      obtain ⟨had,hr⟩ := hready ((liftedInput i p).1.1,p.2.1) ha ((liftedInput i p).1.2,p.2.2) hg
      exact executed_good_record F prior hD0.le hm hab hN hη hη1 hpMom hC hε hεhi score hscore hmeas
        i p ha had hr)
    (hbad'.le.trans hsite)
  have hinit := four_mul_squaredHellinger_analyticPanelGrid_paper_initial_le prior hD0 hξ hm hη.le hab.le hN
  let P0 := analyticPanelGridLaw prior hD0.le hm hη.le hab.le N
  let K := analyticPanelGridKernel prior (a := a) (b := b) hD0.le hm hη.le N
  let HE := exactLaw S P pad (pairRows K) (initialMarginal P0) m
  let Q := implLaw S P pad step (stdGaussian V) m
  have hcap := analyticPanel_cap_transfer Dr pad hDr T (μ.prod ν) hT S P hrow prior hD0.le hm
    hη.le hδ hab.le hN m Q
  dsimp only at hcap
  have hass : (P0.prod T).map (recorded Dr pad · m) = HE :=
    recorded_law_eq_exactLaw Dr pad hDr P0 T (μ.prod ν) hT K
      (analyticPanelGrid_markov prior hD0.le hm hη.le hab.le hN)
      (analyticPanelGrid_diagonal prior hD0.le hm hη.le hab.le hN) S P hrow m
  have hlate : HE.real {h | (stateAt m h).1 ≠ terminal N} =
      (P0.prod T).real {v |siteRun Dr pad v m ≠ terminal N} := by
    have hset : MeasurableSet {h : History N J V A m | (stateAt m h).1 ≠ terminal N} :=
      ((measurableSet_singleton (terminal N)).preimage (measurable_fst.comp (measurable_stateAt m))).compl
    rw [← hass,measureReal_def,Measure.map_apply (measurable_recorded Dr pad hDr m) hset]
    congr 2
    ext v
    simp [stateAt_recorded,current,readState]
  let L := (m:ℝ)*(180*Real.exp 1*(16:ℝ)^(-pMom)+4*ε)+2*Bbad+
        (4*(1+η)^2/η)*((b-a)*εsc^2)
  have Hnum : squaredHellinger HE Q ≤ ξ^2+4*L := hglob.trans (add_le_add_left hinit _)
  dsimp only
  refine hcap.trans ?_
  change 2*squaredHellinger HE Q + 4*HE.real _ ≤ 2*(ξ^2+4*L) + 4*(P0.prod T).real _
  rw [hlate]
  exact add_le_add_left (mul_le_mul_of_nonneg_left Hnum (by norm_num : (0:ℝ)≤2)) _

end SqrtDiffusion.NovemberGridPadding.SinglePath
