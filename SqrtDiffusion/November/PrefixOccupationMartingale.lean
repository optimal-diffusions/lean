import SqrtDiffusion.November.PrefixOccupationEnergy
import SqrtDiffusion.November.PrefixPhysicalL2Limit

open MeasureTheory ProbabilityTheory Filter Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal Topology
noncomputable section
namespace SqrtDiffusion.November.SamePathPrefix
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The actual centered generator compensation of the occupation potential
is a continuous square-integrable martingale on the original reverse filtration. -/
theorem reverse_occupation_dynkin_martingale (π₀ : Measure E) [IsProbabilityMeasure π₀] {D η a b : ℝ}
    (hD : 0≤D) (hm : (∫⁻ z, ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D) (hη : 0≤η) (hab : a≤b) (marg : ChannelMarginal π₀ hD hm hη hab)
    (ε s : ℝ) (hs : 0<s) (hε : ε≠0) (hprec : s^2=1-ε) :
    let V := fun y : ℝ × E ↦ occupationPotential π₀ ε s y.1 y.2
    let P := (outputLaw π₀ a).prod (vectorPathLaw hab ι)
    let M := reverseDynkinProcess π₀ hD hm hη hab (id : E → E) V (occupationGenerator π₀ η ε s)
    Martingale M (brownianHistoryFiltration hab) P ∧ (∀ t, MemLp (M t) 2 P) ∧
      ∀ ω, Continuous (fun t ↦ M t ω) := by
  intro V P M
  let ℱ := brownianHistoryFiltration (H := E) (ι := ι) hab
  have h₂ := memLp_prior_of_nn_moment π₀ hm
  have hx := channel_start_two π₀ h₂ a
  have hv : ContDiff ℝ 2 V := (occupation_contDiff_potential π₀ h₂ ε s).of_le (by simp)
  have cg := continuous_occupationGenerator π₀ h₂ η ε s
  let C := dynkinCut V
  let G := fun n ↦ spacetimeGenerator π₀ η (C n)
  let N := fun n ↦ reverseDynkinProcess π₀ hD hm hη hab (id : E → E) (C n) (G n)
  have cut := dynkinCut_smooth V hv
  have ma n : Martingale (N n) ℱ P :=
    reverse_smooth_compact_martingale π₀ hD hm hη hab id _ measurable_id hx (C n) (cut n).1 (cut n).2
  have ad : StronglyAdapted ℱ M := reverseDynkinProcess_adapted π₀ hD hm hη hab id measurable_id V _
    hv.continuous.measurable cg.measurable
  have sq n t : MemLp (N n t) 2 P := by
    have hg := spacetimeGenerator_continuous_compact π₀ h₂ η (C n) (cut n).1 (cut n).2
    obtain ⟨A,hA⟩ := (cut n).1.continuous.bounded_above_of_compact_support (cut n).2
    obtain ⟨B,hB⟩ := hg.1.bounded_above_of_compact_support hg.2
    apply MemLp.of_bound ((ma n).integrable t).aestronglyMeasurable (A+A+B*|t.val-a|)
    filter_upwards with ω
    unfold N reverseDynkinProcess dynkinIncrement
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add (hA _) (hA _))) ?_)
    exact intervalIntegral.norm_integral_le_of_norm_le_const (fun u _ ↦ hB _)
  obtain ⟨F,iF,dom⟩ := reverse_occupation_cut_energy_bound π₀ hD hm hη hab marg ε s hs hε hprec
  have bd (t : Icc a b) : ∃ B : ℝ, ∀ n, (∫ ω, (N n t ω)^2 ∂P)≤B := by
    let T := volume.restrict (Ioc a t.val)
    let σ := (volume.restrict (Icc a b)).prod P
    have sub : T.prod P ≤ σ := Measure.prod_mono (Measure.restrict_mono_set volume
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl t.2.2))) le_rfl
    refine ⟨∫ p, F p ∂T.prod P,fun n ↦ ?_⟩
    rw [show (∫ ω, (N n t ω)^2 ∂P)=_ from reverse_compact_dynkin_isometry π₀ hD hm hη hab id _
      measurable_id hx (C n) (cut n).1 (cut n).2 t]
    apply integral_mono_of_nonneg _ (iF.mono_measure sub) ((dom n).filter_mono (ae_mono sub))
    filter_upwards with p
    dsimp only [dynkinEnergy,Pi.zero_apply]
    positivity
  have lim (t : Icc a b) : ∀ᵐ ω ∂P, Tendsto (fun n ↦ N n t ω) atTop (𝓝 (M t ω)) := by
    filter_upwards with ω
    apply tendsto_const_nhds.congr'
    filter_upwards [dynkinIncrement_eventually_eq π₀ η V hv.continuous hab (reverseHistoryPath π₀ hD hm hη hab id ω)] with n hn
    exact (hn ⟨a,le_rfl,hab⟩ t).symm
  have result := dynkin_martingale_limit P ℱ N M ma ad sq bd lim
  refine ⟨result.1,result.2,fun ω ↦ ?_⟩
  let z := reverseHistoryPath π₀ hD hm hη hab (id : E → E) ω
  have g : Continuous (fun u ↦ occupationGenerator π₀ η ε s (u,forcingExtension hab z u)) :=
    cg.comp (continuous_id.prodMk (forcingExtension hab z).continuous)
  exact ((hv.continuous.comp (continuous_subtype_val.prodMk z.continuous)).sub continuous_const).sub
    ((intervalIntegral.differentiable_integral_of_continuous (a := a) g).continuous.comp continuous_subtype_val)

end SqrtDiffusion.November.SamePathPrefix
