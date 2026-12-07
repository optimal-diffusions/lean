import SqrtDiffusion.November.PersistenceGuideReplicas
import SqrtDiffusion.November.PersistenceRealRetention
open MeasureTheory ProbabilityTheory Real Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem isClosed_persistenceRealGuide (π₀ : Measure E) [IsProbabilityMeasure π₀] {D : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D)
    (s H η V C : ℝ) (hh : 0≤H) : IsClosed {z | PersistenceRealGuide π₀ hD hm s H η V C hh z} := by
  have hπ := memLp_prior_of_nn_moment π₀ hm
  have mean (u : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (posteriorMean π₀ u) :=
    (contDiff_posteriorMean_joint π₀).comp (contDiff_const.prodMk contDiff_id)
  have cov (u : ℝ) : Continuous (posteriorCovariance π₀ u) := by
    rw [show posteriorCovariance π₀ u = fderiv ℝ (posteriorMean π₀ u) from funext (fun z => (fderiv_posteriorMean π₀ hπ u z).symm)]
    exact (mean u).continuous_fderiv (by simp)
  have energy (u : ℝ) : Continuous (covarianceEnergy π₀ u) :=
    (show Continuous (fun C : E →L[ℝ] E => operatorTrace (C.comp C)) by fun_prop).comp (cov u)
  simp only [PersistenceRealGuide,ofPred_forall,ofPred_and]
  refine isClosed_iInter (fun v => isClosed_iInter (fun _ => IsClosed.inter ?_ ?_))
  · exact isClosed_le ((((mean (s+v)).continuous.comp (continuous_startFlow_start π₀ hD hm s H hh v)).sub
      ((mean s).continuous.const_smul (exp v))).norm) continuous_const
  · exact isClosed_le (((energy (s+v)).comp (continuous_startFlow_start π₀ hD hm s H hh v)).sqrt) continuous_const

private theorem row_transfer {Ω X Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure Ω) [IsProbabilityMeasure P] (Zr : Ω → X) (Zs : Ω → Y)
    (hr : Measurable Zr) (hs : Measurable Zs)
    (q : Measure X) [IsProbabilityMeasure q] (exactStep : Kernel X Y) [IsMarkovKernel exactStep]
    (joint : P.map (fun ω ↦ (Zr ω, Zs ω)) = q ⊗ₘ exactStep)
    (start : Set X) (high : Set Y) (reg : Set X)
    (hstart : MeasurableSet start) (hhigh : MeasurableSet high) (hreg : MeasurableSet reg)
    (C : ℝ) (hC : 0≤C) (row : ∀ z∈start∩reg,(exactStep z).real high≤C) :
    P.real {ω | Zr ω ∈ start ∧ Zs ω ∈ high} ≤ q.real (start \ reg)+C := by
  let law := q ⊗ₘ exactStep
  have good : law.real ((start ∩ reg) ×ˢ high) ≤ C := by
    have H : law ((start ∩ reg) ×ˢ high) ≤ ENNReal.ofReal C := by
      rw [show law = q ⊗ₘ exactStep from rfl, Measure.compProd_apply_prod (hstart.inter hreg) hhigh]
      calc
        _ ≤ ∫⁻ _ in start ∩ reg, ENNReal.ofReal C ∂q := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem (μ := q) (hstart.inter hreg)] with z hz
          exact (ofReal_measureReal (μ := exactStep z)).symm.le.trans (ENNReal.ofReal_le_ofReal (row z hz))
        _ = ENNReal.ofReal C * q (start ∩ reg) := setLIntegral_const _ _
        _ ≤ ENNReal.ofReal C * 1 := by gcongr; exact prob_le_one
        _ = _ := mul_one _
    simpa only [measureReal_def, ENNReal.toReal_ofReal hC] using ENNReal.toReal_mono ENNReal.ofReal_ne_top H
  have bad : law.real ((start \ reg) ×ˢ univ) = q.real (start \ reg) := by
    simp only [law,measureReal_def,Measure.compProd_apply_prod (hstart.diff hreg) MeasurableSet.univ,
      measure_univ,setLIntegral_one]
  have split : start ×ˢ high ⊆ ((start \ reg) ×ˢ univ) ∪ ((start ∩ reg) ×ˢ high) := by
    intro x hx
    by_cases hin : x.1 ∈ reg
    · exact Or.inr ⟨⟨hx.1,hin⟩,hx.2⟩
    · exact Or.inl ⟨⟨hx.1,hin⟩,mem_univ _⟩
  have H := (measureReal_mono (μ := law) split).trans (measureReal_union_le _ _)
  rw [bad] at H
  have heq : P.real {ω | Zr ω ∈ start ∧ Zs ω ∈ high} = law.real (start ×ˢ high) := by
    rw [show law = P.map (fun ω ↦ (Zr ω,Zs ω)) from joint.symm,
      map_measureReal_apply (hr.prodMk hs) (hstart.prod hhigh)]
    rfl
  rw [heq]
  exact H.trans (add_le_add le_rfl good)

theorem persistence_real_guide_window_exclusion (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {a b D s η p ch L Cclip Cn Cd cA Cf K₀ D2 B d1 T A : ℝ} (hD : 0≤D)
    (hm : (∫⁻ t,ENNReal.ofReal (‖t‖^2) ∂π₀)≤ENNReal.ofReal D)
    (hp : 1≤p) (hc : ch∈Ioc 0 (1/128:ℝ)) (hL : 1≤L) (he : η∈Ioc 0 1)
    (hK₀ : 1≤K₀) (hB : 0≤B) (coarse : η*d1≤L) (upper : D2≤B*d1)
    (tune : 72*ch*B≤1) (offset : (Cd*(cA*sqrt L))^2≤D2)
    (hN : 0≤Cn) (hV : 0≤Cd*cA) (hC : 0<Cclip) (hA : 0≤A)
    (clip : 16*(162*Cn*sqrt ch+6*(Cd*cA))≤Cclip) (energy : 3*ch*Cclip^2≤2)
    (har : a≤s) (hT : 0<T) :
    let γ : ℝ := 1/4096
    let h := 4*(ch/(4*p))/L
    let K := 4*K₀+128*(h*(Cd*(cA*sqrt L)))^2
    16*K≤γ*D2 → 3*sqrt (2*(exp 1*Cf^2+16/γ^2))≤Cn → 8*exp 3*(exp 1*Cf^2+16/γ^2)≤(A/16)^2 →
    ∀ (lag : T≤h) (endTime : s+h≤b),
    let hh := (hT.trans_le lag).le
    let st : s≤s+h := le_add_of_nonneg_right hh
    let hab := (har.trans st).trans endTime
    let reg := startP1 π₀ s K₀ ∩ {z | PersistenceRealGuide π₀ hD hm s h η (Cd*(cA*sqrt L)) (Cf*L) hh z}
    let low := {z | sqrt (covarianceEnergy π₀ s z)≤L}
    let q := visitStateLaw π₀ hD hm he.1.le har
    let P := (outputLaw π₀ a).prod (vectorPathLaw hab ι)
    P.real {ω | let Z := reverseSolutionPath π₀ hD hm he.1.le hab ω
      Z ⟨s,har,st.trans endTime⟩∈low ∧ A*L/16<sqrt (covarianceEnergy π₀ (s+T) (Z ⟨s+T,by linarith,by linarith⟩))}≤
      q.real (low \ reg)+6*(exp 1+1)*exp (-p) := by
  intro γ h K lower cn cal lag endTime hh st hab reg low q P
  let high := {w : VectorPath s (s+h) ι | A*L/16<sqrt (covarianceEnergy π₀ (s+T) (w ⟨s+T,by linarith,by linarith⟩))}
  have ml : MeasurableSet low := measurableSet_le (measurable_covarianceEnergy π₀ s).sqrt measurable_const
  have mh : MeasurableSet high := measurableSet_lt measurable_const
    (((measurable_covarianceEnergy π₀ (s+T)).comp (ContinuousMap.measurable_eval _)).sqrt)
  have mr := (measurableSet_startP1 π₀ s K₀).inter (isClosed_persistenceRealGuide π₀ hD hm s h η (Cd*(cA*sqrt L)) (Cf*L) hh).measurableSet
  exact row_transfer P
    (fun p ↦ reverseSolutionPath π₀ hD hm he.1.le hab p ⟨s,har,st.trans endTime⟩)
    (fun p ↦ forcingRestriction har endTime (reverseSolutionPath π₀ hD hm he.1.le hab p))
    (measurable_reverseSolutionPath_eval π₀ hD hm he.1.le hab _)
    ((measurable_forcingRestriction har endTime).comp (measurable_reverseSolutionPath π₀ hD hm he.1.le hab))
    q (reversePathKernel π₀ hD hm he.1.le st) (physical_persistence_segment_law π₀ hD hm he.1.le har st endTime)
    low high reg ml mh mr _ (by positivity) (fun z hz => persistence_guide_reverse_high_of_replicas π₀ hD hm hp hc hL he hK₀ hB
      coarse upper tune offset hN hV hC hA clip energy z hz.2.1 hT lower cn cal lag hz.2.2)
end SqrtDiffusion.November
