import SqrtDiffusion.CurrentMatching.Picard.SourceSchedule
import SqrtDiffusion.CurrentMatching.Picard.RegularityCoefficient

/-! The current installed table supplies every standalone source Picard
parameter. Its dimension, mesh and confidence retain their actual values. -/
noncomputable section
open Real MeasureTheory Set
namespace SqrtDiffusion.CurrentMatching.Picard
open SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.CurrentUpper

set_option maxHeartbeats 1200000 in
theorem calibrated_parameters (cal : SelectorCalibration) {d : ℕ}
    (hd : 1≤d) {ds ε δ η : ℝ} (hds : 1≤ds) (hdsd : ds≤d)
    (hε : 0<ε) (hε1 : ε≤1) (hδ : 0<δ) (hδ1 : δ≤1) (hη : 0<η) (hη1 : η≤1)
    (hReserve : cal.pre.tuning.sigmaScale≤sourceSigmaReserve cal.pre.tuning.analytic.amp)
    {h γ : ℝ} (hh : 0<h) (hγ : 0<γ) (hγ1 : γ≤1/16) :
    let p:=cal.pre.tuning.nativeTable.install cal.Cstar ds ε δ η
    let c:=p.config d
    c.sigma/(2*c.D)≤h → h≤c.sigma/max (sqrt c.D) (η*c.D) →
    ∃ P : Parameters, P.D=c.D ∧ P.L=4*c.sigma/h ∧ P.h=h ∧ P.γ=γ ∧
      P.p=cal.pre.tuning.analytic.amp*(paperFixedSpacing*p.ell d) ∧
      P.κ=paperFixedSpacing*p.ell d ∧ P.τ=min h (1/(P.p*P.D)) ∧ P.cA=1/128 ∧
      P.p*P.h*P.L≤transportReserve ∧ P.p*P.h*sqrt P.D≤transportReserve := by
  intro p c hLower hUpper
  let T:=cal.pre.tuning
  have hC : 2≤p.Cstar := by change 2≤cal.Cstar; linarith only [cal.confidence.large]
  have g:=p.gridSetup hd hds hη hη1 hδ hδ1 hε hε1 T.sigmaScale_pos T.sigmaScale_le_half hC
  have sizes:=p.uniform_ledger_sizes g hd hdsd hη hη1 hδ hδ1 hε hε1
    T.sigmaScale_pos T.sigmaScale_le_half T.hCJ.le T.hCr.le T.hCm.le (by change (1:ℝ)≤1; rfl)
    (by norm_num [paperFixedSpacing] : 2≤paperFixedSpacing) (by norm_num : (0:ℝ)≤paperFixedPicard)
    cal.confidence.retained
  have hell : 2≤p.ell d := by
    obtain ⟨hBase,_,_,_,_,_,_,_⟩:=p.literal_log_geometry hd hη hη1 hδ hδ1 hε hε1
    have hC0 : 0≤p.Cstar := by linarith
    have H:=mul_le_mul_of_nonneg_left hBase hC0
    have hLarge : 64≤p.Cstar := cal.confidence.large
    change p.Cstar*(1/2)≤p.ell d at H
    linarith
  let P:=installedParameters T p g rfl hell sizes.bankLog hReserve hh hγ hγ1 hLower hUpper
  have hFields:=installedParameters_fields T p g rfl hell sizes.bankLog hReserve hh hγ hγ1 hLower hUpper
  have hMargins:=installed_transport_reserves T p g rfl hell sizes.bankLog hReserve hh hγ hγ1 hLower hUpper
  exact ⟨P,hFields.1,hFields.2.1,hFields.2.2.1,hFields.2.2.2.1,hFields.2.2.2.2.1,
    hFields.2.2.2.2.2.1,hFields.2.2.2.2.2.2.1,hFields.2.2.2.2.2.2.2,hMargins.1,hMargins.2.1⟩

/-- Source parameters and the literal deterministic-time bound are
simultaneously available for the actual current table. -/
theorem calibrated_transport (cal : SelectorCalibration) {d : ℕ}
    (hd : 1≤d) {ds ε δ η : ℝ} (hds : 1≤ds) (hdsd : ds≤d)
    (hε : 0<ε) (hε1 : ε≤1) (hδ : 0<δ) (hδ1 : δ≤1) (hη : 0<η) (hη1 : η≤1)
    (hReserve : cal.pre.tuning.sigmaScale≤sourceSigmaReserve cal.pre.tuning.analytic.amp)
    {h γ : ℝ} (hh : 0<h) (hγ : 0<γ) (hγ1 : γ≤1/16)
    (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior]
    (hprior : MemLp id 2 prior) (s : ℝ) :
    let p:=cal.pre.tuning.nativeTable.install cal.Cstar ds ε δ η
    let c:=p.config d
    c.sigma/(2*c.D)≤h → h≤c.sigma/max (sqrt c.D) (η*c.D) →
    let pp:=cal.pre.tuning.analytic.amp*(paperFixedSpacing*p.ell d)
    let κ:=paperFixedSpacing*p.ell d
    let τ:=min h (1/(pp*c.D))
    let L:=4*c.sigma/h
    ∀ k : ℕ, ∀ t∈centeredPicardTimeDomain h γ τ,
      Integrable (fun z => exp (picardStartScore prior s pp k t z))
        ((SqrtDiffusion.Channel.outputLaw prior s).restrict
          (picardRetainedStart prior (initialSet prior s c.D 128 L) s h γ τ pp κ k)) ∧
      (∫ z in picardRetainedStart prior (initialSet prior s c.D 128 L) s h γ τ pp κ k,
        exp (picardStartScore prior s pp k t z) ∂SqrtDiffusion.Channel.outputLaw prior s)≤transportConstant := by
  intro p c hLower hUpper pp κ τ L k t ht
  obtain ⟨P,hPD,hPL,hPh,hPγ,hPp,hPκ,hPτ,hPA,hPLreserve,hPDreserve⟩:=
    calibrated_parameters cal hd hds hdsd hε hε1 hδ hδ1 hη hη1 hReserve hh hγ hγ1 hLower hUpper
  have hTau : P.τ=τ := by rw [hPτ,hPp,hPD]
  have htP : t∈P.domain := by simpa only [Parameters.domain,hPh,hPγ,hTau] using ht
  have H:=integral_exp_potential prior P s hprior hPA.le hPLreserve hPDreserve
    (by rw [hPτ]; exact min_le_right _ _) k htP
  simpa only [retainedSet,hPD,hPL,hPh,hPγ,hTau,hPp,hPκ] using H

end SqrtDiffusion.CurrentMatching.Picard
