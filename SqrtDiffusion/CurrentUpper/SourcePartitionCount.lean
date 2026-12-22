import SqrtDiffusion.CurrentUpper.PartitionOccupation
import SqrtDiffusion.CurrentUpper.CovariancePathField

/-! Exact source counting event on continuous paths, fixed simultaneously for
all permitted partitions of the installed grid. -/
noncomputable section
set_option maxHeartbeats 1600000
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.November SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.Algorithm.UniformDyadicSelector
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal

def sourceCountGuard : ℕ := 4000001

def sourceCountConstant : ℝ := 2*(2*sourceCountGuard+3)

def sourceCountFailureCoefficient (S : SourcePredictorCalibration) : ℝ :=
  6*(1+1/S.source.tuning.nativeTable.cSigma)*(2+6*(Real.exp 1+1))

/-- Source lemma 3016 on the actual canonical path law. The Borel event is on
paths alone and precedes every partition quantifier. No selector-generated
partition or accuracy premise is present. -/
theorem source_partition_count_canonical (S : SourcePredictorCalibration) {d : ℕ}
    (hd : 1≤d) {ds ε δ η : ℝ} (hds : 1≤ds) (hdsd : ds≤d)
    (hε : 0<ε) (hε1 : ε≤1) (hδ : 0<δ) (hδ1 : δ≤1) (hη : 0<η) (hη1 : η≤1)
    (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior]
    (hIntr : Channel.intrinsicDimension d δ prior.support≤ds)
    {Dprior : ℝ} (hDprior : 0≤Dprior)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal Dprior) :
    let p := S.source.tuning.nativeTable.install S.Cstar ds ε δ η
    let c := p.config d
    ∃ hab : c.a<c.b,
      let hf := c.hf (p.gridCount d)
      let P := analyticPanelBase prior hab.le
      let Z := reverseSolutionPath prior hDprior hm hη.le hab.le
      ∃ bad : Set (VectorPath c.a c.b (Fin d)),MeasurableSet bad ∧
        (P.map Z).real bad≤sourceCountFailureCoefficient S*(p.ell d)^3*c.D*Real.exp (-(4*p.ell d)) ∧
        ∀ w,w∉bad → ∀ K (partition : PermittedPartition (p.gridCount d) (p.scaleCount d) K),
        (∀ k<K,(∃ j,Allowed (p.gridCount d) (p.scaleCount d) (partition.start k) j ∧ partition.level k<j) →
          c.sigma/(4*step hf (partition.level k))<pathCovarianceAt prior hab.le (site c.a hf (partition.start k)) w) →
        (K:ℝ)≤sourceCountConstant*((c.b-c.a)/c.hc (p.gridCount d) (p.scaleCount d)+
          p.scaleCount d+pathCovarianceOccupation prior hab.le w/c.sigma) := by
  intro p c
  let T := S.source.tuning
  have hσ : 0<p.cSigma := T.sigmaScale_pos
  have hσhalf : p.cSigma≤1/2 := T.sigmaScale_le_half
  have hC : 2≤p.Cstar := by change 2≤S.Cstar; linarith only [S.confidence.large]
  let g := p.gridSetup hd hds hη hη1 hδ hδ1 hε hε1 hσ hσhalf hC
  refine ⟨g.time,?_⟩
  intro hf P Z
  let N := p.gridCount d
  let J := p.scaleCount d
  let field := fun u w => pathCovarianceAt prior g.time.le u w
  let pathLaw := P.map Z
  have hZ : Measurable Z := measurable_reverseSolutionPath prior hDprior hm hη.le g.time.le
  let : IsProbabilityMeasure pathLaw := (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
  have hField : Continuous (Function.uncurry field) := continuous_pathCovarianceField prior g.time.le hm
  have hN : (N:ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt g.count)
  have hSpan : (N:ℝ)*hf=c.b-c.a := by
    change (N:ℝ)*((c.b-c.a)/(N:ℝ))=c.b-c.a
    exact mul_div_cancel₀ _ hN
  have hEnd : site c.a hf N=c.b := by
    change c.a+(N:ℝ)*hf=c.b
    rw [hSpan]
    ring
  have hPers := source_persistence_calibrated S hd hds hdsd hε hε1 hδ hδ1 hη hη1 prior hIntr
    hDprior hm g.time.le (show c.b≤-Real.log δ/2 from le_rfl) g.fine_pos g.coarse_pos g.fine_lower g.coarse_upper
  have hRows : TwoTimePersistence pathLaw field c.a c.b hf (step hf J) c.sigma
      sourcePersistenceConstant (sourcePersistenceFailure (p.ell d)) := by
    intro r s L hlo hhi har hrs hlag hfit
    have hmeas : MeasurableSet {w | field r w≤L ∧ sourcePersistenceConstant*L<field s w} :=
      (measurableSet_le ((hField.measurable.comp (measurable_const.prodMk measurable_id))) measurable_const).inter
        (measurableSet_lt measurable_const (hField.measurable.comp (measurable_const.prodMk measurable_id)))
    rw [map_measureReal_apply hZ hmeas]
    change P.real {w | field r (Z w)≤L ∧ sourcePersistenceConstant*L<field s (Z w)}≤_
    have H := hPers r s L hlo hhi har hrs hlag hfit
    simpa only [field,pathCovarianceAt,current_covarianceEnergy_eq,visitCovariance] using H
  have hRows' : TwoTimePersistence pathLaw field c.a (site c.a hf N) hf (step hf J) c.sigma
      sourcePersistenceConstant (sourcePersistenceFailure (p.ell d)) := by simpa only [hEnd] using hRows
  have hint : ∀ w,IntegrableOn (fun u => field u w) (Icc c.a (site c.a hf N)) := by
    intro w
    exact (hField.comp (continuous_id.prodMk continuous_const)).integrableOn_Icc
  have hpos : ∀ w u,u∈Icc c.a (site c.a hf N) → 0≤field u w := fun _ _ _ => Real.sqrt_nonneg _
  have hA : 16*sourcePersistenceConstant<sourceCountGuard := by norm_num [sourcePersistenceConstant,sourceCountGuard]
  have hFail : 0≤sourcePersistenceFailure (p.ell d) := by unfold sourcePersistenceFailure; positivity
  obtain ⟨hMeas,hMass,hCount⟩ := physical_partition_occupation pathLaw field hField.measurable N J sourceCountGuard
    c.a hf c.sigma sourcePersistenceConstant (sourcePersistenceFailure (p.ell d)) g.fine_pos g.step
    (by norm_num [sourcePersistenceConstant]) hA hFail hint hpos hRows'
  refine ⟨physicalGridBad field N J sourceCountGuard c.a hf c.sigma,hMeas,?_,?_⟩
  · have hsp : 2≤paperFixedSpacing := by norm_num [paperFixedSpacing]
    have hpic : 0≤paperFixedPicard := by norm_num [paperFixedPicard]
    have sizes := p.uniform_ledger_sizes g hd hdsd hη hη1 hδ hδ1 hε hε1 hσ hσhalf
      T.hCJ.le T.hCr.le T.hCm.le (by norm_num : (1:ℝ)≤1) hsp hpic S.confidence.retained
    have hProd : ((N*(J+1):ℕ):ℝ)≤3*(1+1/p.cSigma)*c.D*(p.ell d)^3 := by
      have H := mul_le_mul sizes.fineCount sizes.depth (by positivity : (0:ℝ)≤(p.scaleCount d:ℝ)+1)
        (by have hD := g.dimension; have he := g.confidence; positivity : 0≤(1+1/p.cSigma)*c.D*(p.ell d)^2)
      push_cast
      convert H using 1; ring
    calc
      _≤((N*(J+1):ℕ):ℝ)*(2*sourcePersistenceFailure (p.ell d)) := hMass
      _≤(3*(1+1/p.cSigma)*c.D*(p.ell d)^3)*(2*sourcePersistenceFailure (p.ell d)) :=
        mul_le_mul_of_nonneg_right hProd (by positivity)
      _=sourceCountFailureCoefficient S*(p.ell d)^3*c.D*Real.exp (-(4*p.ell d)) := by
        unfold sourceCountFailureCoefficient sourcePersistenceFailure
        change _=6*(1+1/p.cSigma)*(2+6*(Real.exp 1+1))*(p.ell d)^3*c.D*Real.exp (-(4*p.ell d))
        ring
  · intro w hw K partition hshort
    have H := hCount w hw K partition hshort
    rw [hEnd,hSpan,occupation_eq_pathCovarianceOccupation prior g.time.le] at H
    have hOne : 1≤(c.b-c.a)/c.hc N J := (one_le_div g.coarse_pos).2 g.coarse_horizon
    have hOcc : 0≤pathCovarianceOccupation prior g.time.le w := by
      unfold pathCovarianceOccupation
      exact intervalIntegral.integral_nonneg g.time.le (fun _ _ => Real.sqrt_nonneg _)
    change (K:ℝ)≤(2*(sourceCountGuard:ℝ)+3)*(1+(c.b-c.a)/c.hc N J+J+(1/c.sigma)*pathCovarianceOccupation prior g.time.le w) at H
    unfold sourceCountConstant
    change (K:ℝ)≤2*(2*(sourceCountGuard:ℝ)+3)*((c.b-c.a)/c.hc N J+J+pathCovarianceOccupation prior g.time.le w/c.sigma)
    simp only [div_eq_mul_inv,one_mul] at H hOne ⊢
    norm_num only [sourceCountGuard,Nat.cast_ofNat] at H ⊢
    nlinarith only [H,hOne,mul_nonneg (inv_nonneg.mpr g.step.le) hOcc,Nat.cast_nonneg (α := ℝ) J]

end SqrtDiffusion.CurrentUpper
