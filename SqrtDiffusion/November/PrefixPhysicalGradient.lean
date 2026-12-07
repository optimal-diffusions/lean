import SqrtDiffusion.November.PersistenceAbsolutePrefix
import SqrtDiffusion.November.ProgressiveOccupationClock
import SqrtDiffusion.November.ForwardGaussianEnergy
import SqrtDiffusion.November.CompactSpacetimeTest
import SqrtDiffusion.Diffusion.ReversePathMoments

set_option warningAsError true
open MeasureTheory ProbabilityTheory Set Real Filter
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Diffusion.ProgressiveAverage
open scoped ENNReal InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November.SamePathPrefix
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

def ChannelMarginal (π₀ : Measure E) [IsProbabilityMeasure π₀] {D η a b : ℝ}
    (hD : 0≤D) (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D)
    (hη : 0≤η) (hab : a≤b) : Prop :=
  ∀ u : Icc a b, ((outputLaw π₀ a).prod (vectorPathLaw hab ι)).map
    (fun ω ↦ reverseSolutionPath π₀ hD hm hη hab ω u)=outputLaw π₀ u

theorem channel_start_two (π₀ : Measure E) [IsProbabilityMeasure π₀] (h₂ : MemLp id 2 π₀) (a : ℝ) :
    MemLp id 2 (outputLaw π₀ a) := by
  change MemLp id 2 ((π₀.prod (stdGaussian E)).map (fun z : E × E ↦ exp a • z.1+z.2))
  rw [memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)]
  exact ((h₂.comp_fst (stdGaussian E)).const_smul (exp a)).add
    ((IsGaussian.memLp_two_id (μ:=stdGaussian E)).comp_snd π₀)

theorem same_path_clock (π₀ : Measure E) [IsProbabilityMeasure π₀] {D η a b : ℝ}
    (hD : 0≤D) (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D)
    (hη : 0≤η) (hab : a≤b) (u : Icc a b) (ω : E × VectorPath a b ι) :
    let z := reverseHistoryExtendedValue π₀ hD hm hη hab (id : E → E)
    let x := reverseSolutionPath π₀ hD hm hη hab ω
    let F := fun (j : Icc a b) w ↦ sqrt (covarianceEnergy π₀ j (reverseHistoryValue π₀ hD hm hη hab id j w))
    let f := rebuiltPhysicalFields π₀ hD hm hη hab (sqrt (1-1/64))
    (∀ r,z r ω=forcingExtension hab x r) ∧
      progressiveOccupation F u ω=(∫ r in 0..(u.val-a),f.speed r ω) := by
  intro z x F f
  refine ⟨fun _ ↦ rfl,?_⟩
  let speed := fun t : ℝ ↦ sqrt (covarianceEnergy π₀ t (forcingExtension hab x t))
  have absClock : progressiveOccupation F u ω = ∫ r in a..u.val,speed r := by
    apply intervalIntegral.integral_congr
    intro r hr
    have mem : r∈Icc a b := (uIcc_of_le u.2.1 ▸ hr : r∈Icc a u.val) |>.imp_right (fun h ↦ h.trans u.2.2)
    simp only [intervalZero,mem,dite_true,speed,forcingExtension_of_mem hab _ mem]
    rfl
  rw [absClock]
  change _ = ∫ r in 0..(u.val-a),speed (a+r)
  simpa only [add_zero,add_sub_cancel] using
    (intervalIntegral.integral_comp_add_left (a:=0) (b:=u.val-a) speed a).symm

/-- Joint square-integrability of the spatial potential gradient on this exact
reverse experiment, using only its separately specified one-time marginals. -/
theorem gradient_two (π₀ : Measure E) [IsProbabilityMeasure π₀] {D η a b : ℝ}
    (hD : 0≤D) (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D)
    (hη : 0≤η) (hab : a≤b) (ε s : ℝ) :
    let P := (outputLaw π₀ a).prod (vectorPathLaw hab ι)
    let Z := reverseHistoryExtendedValue π₀ hD hm hη hab (id : E→E)
    let T := volume.restrict (Icc a b)
    (∀ u : Icc a b,P.map (fun ω ↦ reverseSolutionPath π₀ hD hm hη hab ω u)=outputLaw π₀ u) →
    MemLp (fun p : ℝ × (E × VectorPath a b ι) ↦
      -posteriorSteinVector π₀ p.1 (Z p.1 p.2)-(ε⁻¹-1) • noisierMeanOffset π₀ s p.1 (Z p.1 p.2)) 2 (T.prod P) := by
  intro P Z T marg
  have h₂ := memLp_prior_of_nn_moment π₀ hm
  let σ := T.prod P
  have mz : Measurable (Function.uncurry Z) := measurable_reverseHistoryExtendedValue π₀ hD hm hη hab id measurable_id
  have time : ∀ᵐ p : ℝ × (E × VectorPath a b ι) ∂σ,p.1∈Icc a b :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ:=volume) measurableSet_Icc)
  have law : ∀ᵐ u ∂T,P.map (Z u)=outputLaw π₀ u :=
    (ae_restrict_mem (μ:=volume) measurableSet_Icc).mono fun u hu ↦ persistence_marginal_clock π₀ hD hm hη hab marg u hu
  have sv := integrable_path_steinVector_sq P T π₀ h₂ Z mz law
  have ms := (measurable_posteriorSteinVector π₀).comp (measurable_fst.prodMk mz)
  have sl := (memLp_two_iff_integrable_sq_norm ms.aestronglyMeasurable).mpr sv
  let zmax := fun p : ℝ × (E × VectorPath a b ι) ↦ ‖reverseSolutionPath π₀ hD hm hη hab p.2‖
  have sm : MemLp zmax 2 σ :=
    (memLp_reverseHistoryPath π₀ hD hm hη hab _ measurable_id (channel_start_two π₀ h₂ a)).norm.comp_snd T
  have post (c t : ℝ) : MemLp (fun p : ℝ × (E × VectorPath a b ι) ↦
      posteriorMean π₀ (p.1+t) (c • Z p.1 p.2)) 2 σ := by
    have cm := (contDiff_posteriorMean_joint π₀).continuous.measurable.comp
      ((measurable_fst.add_const t).prodMk (mz.const_smul c))
    apply ((((sm.const_mul ‖c‖).add (memLp_const (signalGrowthRadius (b+t) D))).add (memLp_const (1:ℝ))).const_mul 6).mono' cm.aestronglyMeasurable
    filter_upwards [time] with p hp
    apply (posteriorMean_linear_growth π₀ hD hm (b+t) (by change p.1+t≤b+t; linarith only [hp.2]) (c • Z p.1 p.2)).trans
    rw [norm_smul]
    have le := mul_le_mul_of_nonneg_left (forcingExtension_norm_le hab (reverseSolutionPath π₀ hD hm hη hab p.2) p.1) (norm_nonneg c)
    change _ ≤ 6*(‖c‖*zmax p+signalGrowthRadius (b+t) D+1)
    change ‖c‖*‖Z p.1 p.2‖ ≤ ‖c‖*zmax p at le
    linarith only [le]
  have mean := post 1 0
  simp only [one_smul,add_zero] at mean
  exact sl.neg.sub ((((post s (log s)).const_smul s⁻¹).sub mean).const_smul (ε⁻¹-1))

end SqrtDiffusion.November.SamePathPrefix
