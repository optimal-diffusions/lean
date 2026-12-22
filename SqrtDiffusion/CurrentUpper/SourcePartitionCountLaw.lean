import SqrtDiffusion.CurrentUpper.SourcePartitionCount

/-! The same Borel event on paths controls every arbitrary original reverse
solution. Its preimage depends only on that solution, before any partition. -/
noncomputable section
set_option maxHeartbeats 1600000
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set Filter
open SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.Algorithm.UniformDyadicSelector
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal

/-- Actual path-event probabilities follow from the original equation and
initial/Brownian law, even if only the initial/driver pair is assumed measurable. -/
theorem reverse_path_event_transfer {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior]
    {D η a b : ℝ} (hD : 0≤D) (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal D)
    (hη : 0≤η) (hab : a≤b) (initial : Ω → EuclideanSpace ℝ (Fin d)) (B X : Ω → VectorPath a b (Fin d))
    (mSeed : Measurable (fun ω => (initial ω,B ω)))
    (hSeed : μ.map (fun ω => (initial ω,B ω))=analyticPanelBase prior hab)
    (hEq : ∀ᵐ ω ∂μ,∀ u : Icc a b,X ω u=initial ω+Real.sqrt (2*η) •
      (B ω u-B ω ⟨a,le_rfl,hab⟩)+∫ r in a..(u:ℝ),reverseDrift prior η r (forcingExtension hab (X ω) r))
    (event : Set (VectorPath a b (Fin d))) (hmeas : MeasurableSet event) :
    μ.real (X ⁻¹' event)=((analyticPanelBase prior hab).map (reverseSolutionPath prior hD hm hη hab)).real event := by
  let seed := fun ω => (initial ω,B ω)
  let Z := reverseSolutionPath prior hD hm hη hab
  have hZ : Measurable Z := measurable_reverseSolutionPath prior hD hm hη hab
  have hpath : ∀ᵐ ω ∂μ,X ω=Z (seed ω) := by
    filter_upwards [hEq] with ω hω
    exact ((reverse_sde_deterministic_start prior hD hm hη hab (initial ω)).2.2 (B ω)).2.2.2 (X ω) hω
  have he : X ⁻¹' event=ᵐ[μ] seed ⁻¹' (Z ⁻¹' event) := by
    filter_upwards [hpath] with ω hω
    change (X ω∈event)=(Z (seed ω)∈event)
    rw [hω]
  rw [measureReal_congr he,← map_measureReal_apply mSeed (hZ hmeas),hSeed,
    map_measureReal_apply hZ hmeas]

/-- Literal source counting conclusion on any original continuous solution.
The event is a Borel path event, and therefore measurable on every usual
measurable-process realization; its outer-probability conclusion is stronger. -/
theorem source_partition_count_solution (S : SourcePredictorCalibration) {d : ℕ}
    (hd : 1≤d) {ds ε δ η : ℝ} (hds : 1≤ds) (hdsd : ds≤d)
    (hε : 0<ε) (hε1 : ε≤1) (hδ : 0<δ) (hδ1 : δ≤1) (hη : 0<η) (hη1 : η≤1)
    (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior]
    (hIntr : Channel.intrinsicDimension d δ prior.support≤ds)
    {Dprior : ℝ} (hDprior : 0≤Dprior)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal Dprior) :
    let p := S.source.tuning.nativeTable.install S.Cstar ds ε δ η
    let c := p.config d
    ∀ (hab : c.a≤c.b),∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
    ∀ (initial : Ω → EuclideanSpace ℝ (Fin d)) (B X : Ω → VectorPath c.a c.b (Fin d)),
    Measurable (fun ω => (initial ω,B ω)) →
    μ.map (fun ω => (initial ω,B ω))=analyticPanelBase prior hab →
    (∀ᵐ ω ∂μ,∀ u : Icc c.a c.b,X ω u=initial ω+Real.sqrt (2*η) •
      (B ω u-B ω ⟨c.a,le_rfl,hab⟩)+∫ r in c.a..(u:ℝ),reverseDrift prior η r (forcingExtension hab (X ω) r)) →
    ∃ bad : Set (VectorPath c.a c.b (Fin d)),MeasurableSet bad ∧
      μ.real (X ⁻¹' bad)≤sourceCountFailureCoefficient S*(p.ell d)^3*c.D*Real.exp (-(4*p.ell d)) ∧
      ∀ ω,ω∉X ⁻¹' bad → ∀ K (partition : PermittedPartition (p.gridCount d) (p.scaleCount d) K),
      (∀ k<K,(∃ j,Allowed (p.gridCount d) (p.scaleCount d) (partition.start k) j ∧ partition.level k<j) →
        c.sigma/(4*step (c.hf (p.gridCount d)) (partition.level k))<
          pathCovarianceAt prior hab (site c.a (c.hf (p.gridCount d)) (partition.start k)) (X ω)) →
      (K:ℝ)≤sourceCountConstant*((c.b-c.a)/c.hc (p.gridCount d) (p.scaleCount d)+
        p.scaleCount d+pathCovarianceOccupation prior hab (X ω)/c.sigma) := by
  intro p c hab Ω _ μ _ initial B X mSeed hSeed hEq
  obtain ⟨_,bad,hMeas,hMass,hCount⟩ := source_partition_count_canonical S hd hds hdsd hε hε1 hδ hδ1 hη hη1
    prior hIntr hDprior hm
  refine ⟨bad,hMeas,?_,?_⟩
  · rw [reverse_path_event_transfer μ prior hDprior hm hη.le hab initial B X mSeed hSeed hEq bad hMeas]
    exact hMass
  · intro ω hω K partition hshort
    exact hCount (X ω) hω K partition hshort

end SqrtDiffusion.CurrentUpper
