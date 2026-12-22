import SqrtDiffusion.CurrentUpper.PersistenceCalibration
import SqrtDiffusion.CurrentUpper.OccupationLaw

/-! Exact source covariance persistence, including arbitrary deterministic
comparison times and transfer to every original continuous reverse solution. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set Filter
open SqrtDiffusion.November SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.Algorithm.Digestion
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Posterior
open scoped ENNReal

/-- The actual Frobenius covariance along a continuous path, at a fixed time. -/
def pathCovarianceAt {d : ℕ} (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior]
    {a b : ℝ} (hab : a≤b) (u : ℝ) (w : VectorPath a b (Fin d)) : ℝ :=
  Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u (forcingExtension hab w u)))

theorem continuous_pathCovarianceAt {d : ℕ}
    (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior]
    {a b D : ℝ} (hab : a≤b) (u : ℝ)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal D) :
    Continuous (pathCovarianceAt prior hab u) := by
  have hx : Continuous (fun w : VectorPath a b (Fin d) => forcingExtension hab w u) := by
    change Continuous (fun w : VectorPath a b (Fin d) => w (projIcc a b hab u))
    exact continuous_id.eval continuous_const
  have hp : Continuous (fun w : VectorPath a b (Fin d) => (u,forcingExtension hab w u)) :=
    continuous_const.prodMk hx
  have h := (occupation_continuous_F prior (memLp_prior_of_nn_moment prior hm)).comp hp
  unfold pathCovarianceAt
  simp_rw [current_covarianceEnergy_eq]
  convert h using 1
  funext w
  rfl

set_option maxHeartbeats 1400000 in
/-- Literal deterministic-time covariance comparison on the canonical source
law. The comparison includes t=s+h and uses the exact current Frobenius matrix. -/
theorem covariance_two_times_canonical (S : SourcePredictorCalibration) {d : ℕ}
    (hd : 1≤d) {ds ε δ η : ℝ} (hds : 1≤ds) (hdsd : ds≤d)
    (hε : 0<ε) (hε1 : ε≤1) (hδ : 0<δ) (hδ1 : δ≤1) (hη : 0<η) (hη1 : η≤1)
    (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior]
    (hIntr : Channel.intrinsicDimension d δ prior.support≤ds)
    {Dprior a b s t h : ℝ} (hDprior : 0≤Dprior)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal Dprior)
    (hab : a≤b) (hend : b≤-Real.log δ/2) (hh : 0<h)
    (hs : a≤s) (hst : s<t) (ht : t≤s+h) (hfit : s+h≤b) :
    let p := S.source.tuning.nativeTable.install S.Cstar ds ε δ η
    let c := p.config d
    c.sigma/(2*c.D)≤h → h≤c.sigma/max (Real.sqrt c.D) (η*c.D) →
    let L := 4*c.sigma/h
    let P := analyticPanelBase prior hab
    let Z := reverseSolutionPath prior hDprior hm hη.le hab
    P.real {w | pathCovarianceAt prior hab s (Z w)≤L ∧
      sourcePersistenceConstant*L<pathCovarianceAt prior hab t (Z w)}≤sourcePersistenceFailure (p.ell d) := by
  intro p c hlo hhi L P Z
  have hp := source_persistence_calibrated S hd hds hdsd hε hε1 hδ hδ1 hη hη1 prior hIntr
    hDprior hm hab hend hh hh hlo hhi
  have hσ : 0<c.sigma := div_pos S.source.tuning.sigmaScale_pos
    (zero_lt_one.trans_le (p.gridSetup hd hds hη hη1 hδ hδ1 hε hε1
      S.source.tuning.sigmaScale_pos S.source.tuning.sigmaScale_le_half
      (by change 2≤S.Cstar; linarith only [S.confidence.large])).confidence)
  have htime : 4*c.sigma/L=h := by dsimp [L]; field_simp
  have H := hp s t L le_rfl le_rfl hs hst (by rw [htime]; exact ht) (by rw [htime]; exact hfit)
  simpa only [pathCovarianceAt,current_covarianceEnergy_eq,visitCovariance] using H

set_option maxHeartbeats 1400000 in
/-- Source lemma 2968 on an arbitrary continuous solution. The original joint
initial/Brownian law and literal SDE imply the needed path-law identity. -/
theorem covariance_two_times_solution (S : SourcePredictorCalibration) {d : ℕ}
    (hd : 1≤d) {ds ε δ η : ℝ} (hds : 1≤ds) (hdsd : ds≤d)
    (hε : 0<ε) (hε1 : ε≤1) (hδ : 0<δ) (hδ1 : δ≤1) (hη : 0<η) (hη1 : η≤1)
    (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior]
    (hIntr : Channel.intrinsicDimension d δ prior.support≤ds)
    {Dprior a b s t h : ℝ} (hDprior : 0≤Dprior)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal Dprior)
    (hab : a≤b) (hend : b≤-Real.log δ/2) (hh : 0<h)
    (hs : a≤s) (hst : s<t) (ht : t≤s+h) (hfit : s+h≤b)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (initial : Ω → EuclideanSpace ℝ (Fin d)) (B X : Ω → VectorPath a b (Fin d))
    (mSeed : Measurable (fun ω => (initial ω,B ω)))
    (hSeed : μ.map (fun ω => (initial ω,B ω))=analyticPanelBase prior hab)
    (hEq : ∀ᵐ ω ∂μ,∀ u : Icc a b,X ω u=initial ω+Real.sqrt (2*η) •
      (B ω u-B ω ⟨a,le_rfl,hab⟩)+∫ r in a..(u:ℝ),reverseDrift prior η r (forcingExtension hab (X ω) r)) :
    let p := S.source.tuning.nativeTable.install S.Cstar ds ε δ η
    let c := p.config d
    c.sigma/(2*c.D)≤h → h≤c.sigma/max (Real.sqrt c.D) (η*c.D) →
    let L := 4*c.sigma/h
    μ.real {ω | pathCovarianceAt prior hab s (X ω)≤L ∧
      sourcePersistenceConstant*L<pathCovarianceAt prior hab t (X ω)}≤sourcePersistenceFailure (p.ell d) := by
  intro p c hlo hhi L
  let seed := fun ω => (initial ω,B ω)
  let Z := reverseSolutionPath prior hDprior hm hη.le hab
  let event := {w | pathCovarianceAt prior hab s (Z w)≤L ∧
    sourcePersistenceConstant*L<pathCovarianceAt prior hab t (Z w)}
  have hpath : ∀ᵐ ω ∂μ,X ω=Z (seed ω) := by
    filter_upwards [hEq] with ω hω
    exact ((reverse_sde_deterministic_start prior hDprior hm hη.le hab (initial ω)).2.2 (B ω)).2.2.2 (X ω) hω
  have hZ : Measurable Z := measurable_reverseSolutionPath prior hDprior hm hη.le hab
  have hmeas : MeasurableSet event :=
    (measurableSet_le ((continuous_pathCovarianceAt prior hab s hm).measurable.comp hZ) measurable_const).inter
      (measurableSet_lt measurable_const ((continuous_pathCovarianceAt prior hab t hm).measurable.comp hZ))
  have he : {ω | pathCovarianceAt prior hab s (X ω)≤L ∧
      sourcePersistenceConstant*L<pathCovarianceAt prior hab t (X ω)}=ᵐ[μ] seed ⁻¹' event := by
    filter_upwards [hpath] with ω hω
    change (_ ∧ _) = (_ ∧ _)
    rw [hω]
  rw [measureReal_congr he,← map_measureReal_apply mSeed hmeas,hSeed]
  exact covariance_two_times_canonical S hd hds hdsd hε hε1 hδ hδ1 hη hη1 prior hIntr hDprior hm
    hab hend hh hs hst ht hfit hlo hhi

end SqrtDiffusion.CurrentUpper
