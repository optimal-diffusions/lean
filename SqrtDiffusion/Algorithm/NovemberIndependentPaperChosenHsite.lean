import SqrtDiffusion.Algorithm.NovemberIndependentPaperUniformHsite

/-! Use the single pre-input choice on the executed clock. All deterministic
gates, raw-score clocks, predictor mesh assumptions, and local reserves are
discharged. Only physical data hypotheses remain. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Diffusion
open SqrtDiffusion.Algorithm.UniformDyadicSelector
open SqrtDiffusion.NovemberGridPadding.GaussianSelector
open SqrtDiffusion.Predictor.NovemberCausal SqrtDiffusion.Predictor.NovemberCausal.SelectedMargins
open scoped ENNReal
namespace SqrtDiffusion.NovemberGridPadding.SinglePath
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι
local instance chosenPaperHsiteAllowed (N J i j : ℕ) : Decidable (Allowed N J i j) := by
  unfold Allowed
  infer_instance

set_option maxHeartbeats 3500000 in
theorem paper_chosen_predata_hsite (B : PaperUniversalPredata)
    {d ds η δ ξ εsc : ℝ}
    (hd : 2 ≤ d) (hds : 1 ≤ ds) (hdsd : ds ≤ d) (hη : 0 < η) (hη1 : η ≤ 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hξ : 0 < ξ) (hξ4 : ξ < 1/4)
    (prior : Measure E) [IsProbabilityMeasure prior]
    (hmom : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂prior) ≤ ENNReal.ofReal d)
    (hintr : Channel.intrinsicDimension (Fintype.card ι) δ prior.support ≤ ds)
    (score : ℝ → E → E) (hscore : Measurable (Function.uncurry score))
    (hraw : ∀ t ∈ Icc (executedStart d ξ) (executedEnd δ), ENNReal.ofReal (Oracle.noiseVariance t) *
        (∫⁻ z, ENNReal.ofReal (‖score (Oracle.noiseVariance t) z - Oracle.physicalScore prior t z‖^2)
          ∂Oracle.physicalOutputLaw prior t) ≤ ENNReal.ofReal (εsc^2)) :
    let a := executedStart d ξ
    let b := executedEnd δ
    let L := paperQueryLog d η δ ξ
    let T := paperQueryHorizon d δ ξ
    let D := ds+L
    let x := B.C*L
    let κ := 16+B.C
    let P := B.schedule.source
    let ch := P.step
    let σ := ch/(4*x)
    let N := paperGridCount T D σ
    let J := paperGridDepth T D σ η
    let K := Nat.ceil (paperFixedPicard*x)
    let q := Nat.ceil (1*x)
    let m := paperPaidRows B.Cr B.Cm η
    let Jp := paperPaidDepth B.CJ η
    let r := Nat.ceil (B.Cr*Real.log (Real.exp 1/η))
    let hmP : 0 < m := (B.mesh hη hη1).2.2.1
    let hr : 2*r^2 ≤ m := (B.mesh hη hη1).2.2.2.1
    let hf := (b-a)/(N:ℝ)
    let oracle := Function.uncurry (Oracle.normalizedField score)
    let ell := paperFixedSpacing*x
    let Rt := candidateRetainedSet (N := N) (J := J) prior a b D κ (32*κ) σ (1/16) (P.amp*ell) ell K
    let eps := fun (j : Level J) => Real.sqrt (η*(4*σ/step hf j.val))
    let PG₀ := gridPredictorTapeGood (Jp := Jp) prior a b η B.ca hmP hr oracle
      (fun _ j => eps j/1024) (fun _ j => eps j/256) (fun _ j => ENNReal.ofReal ((eps j/256)^2))
    let Good := goodAtAdmissibleOnly (retainedPredictorGood Rt
      (fun s j => if Allowed N J s.val j.val then PG₀ s j else univ))
    let μ := probeLaw (ι := ι) q
    let ν := predictorTapeLaw (ι := ι) m Jp
    let pick := select (N := N) (J := J) (q := q) (uniformClock a b) hf η σ oracle
    let Dr := seededRound pick (recordPredictorTape (ι := ι) (V := Fin (fullHorizonPaidCount m Jp) → E))
    let CB := deterministicScoreBase 1 ch*B.C*((paperPredictorCubic B.CJ B.Cr B.Cm+1)+B.C)*(3+1/Real.log 2)
    ∀ (pad : Draw J (Fin (fullHorizonPaidCount m Jp) → E)) (n : ℕ),
      (∀ s j, MeasurableSet (Good s j)) ∧
      ∀ (hD : 0 ≤ d) (hη0 : 0 ≤ η) (hab : a ≤ b),
      let Pgrid := analyticPanelGridLaw prior hD hmom hη0 hab N
      let tape := Measure.infinitePi (fun _ : ℕ => μ.prod ν)
      (∑ s : Site N, if s.val < N then rawVisitLaw Dr pad Pgrid tape n s (rawBadRow Dr Good s) else 0) ≤
        ENNReal.ofReal (ξ^2+CB*L^6/η*(εsc^2)) := by
  have hc1 : 1 ≤ B.C := le_trans (by norm_num : (1:ℝ) ≤ 512) B.C_large
  have hd1 : 1 ≤ d := by linarith only [hd]
  have hL := (paper_query_log_bounds hd1 hη hη1 hδ hδ1 hξ hξ4).1
  obtain ⟨sp,cp,cj,cr,_⟩ := paper_fixed_predictor_margins
  have hLocal := B.schedule.localMargins
  have hM := B.mesh hη hη1
  obtain ⟨rPos,jPos,mPos,rFits,stencil,jCut,rCut,tilt⟩ := hM
  have hF := B.schedule.selectorFloor (d := d) (ds := ds) (r := Real.sqrt δ)
    (L := paperQueryLog d η δ ξ) hL hη (by linarith only [hL,hds]) hd1 hdsd
    (Real.sqrt_pos.mpr hδ) (by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hδ1)
    hξ (by linarith only [hξ4]) rfl
  have H := paperExecuted_hsite_given_uniform_history (ι := ι) (amp := 1/512) (γ := 1/16)
    (CJ := B.CJ) (Cr := B.Cr) (Cm := B.Cm) (cs := 1) (c := 1) (floor := 1) (rate := 1)
    hc1 (Cq := 1) (by norm_num) (Csp := paperFixedSpacing) (by norm_num) (by norm_num) (by norm_num)
    B.history (by norm_num) (by norm_num) (by norm_num) (by norm_num) B.ca_pos
    (cj := 1/16) (by norm_num) (cr := 1) (by norm_num) cj cr (by norm_num) (by norm_num) sp (CPic := paperFixedPicard) cp
    hd hds hdsd hη hη1 hδ hδ1 hξ hξ4 prior hmom hintr score hscore hraw B.schedule.source
    hLocal.step_one B.schedule.inverseStep B.schedule.selectorUnit B.schedule.selectorPrec B.schedule.selectorBank
    hF B.bankLarge mPos jPos rFits tilt rPos stencil jCut rCut
    hLocal.kt_one hLocal.r0_nonneg hLocal.rL_nonneg hLocal.tube hLocal.radialSquare
    hLocal.forwardTime hLocal.spatial hLocal.quad hLocal.predictorTilt hLocal.predictorGauss
    hLocal.radiusTail hLocal.radiusCut hLocal.radiusAnchor hLocal.short hLocal.shift hLocal.localized
  simpa only [one_mul] using H

end SqrtDiffusion.NovemberGridPadding.SinglePath
