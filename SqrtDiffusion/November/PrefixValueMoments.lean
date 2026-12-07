import SqrtDiffusion.November.OccupationNoiseRatio
import SqrtDiffusion.November.PrefixPhysicalSpeed

open MeasureTheory ProbabilityTheory Set Real
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Diffusion.ProgressiveAverage
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November.SamePathPrefix
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
local notation "E" => EuclideanSpace ℝ ι

theorem occupation_integrable_of_marginals (π₀ : Measure E) [IsProbabilityMeasure π₀]
    (P : Measure Ω) [IsProbabilityMeasure P] (T : Measure ℝ) [IsFiniteMeasure T]
    (Z : ℝ → Ω → E) (mz : Measurable Z.uncurry) (law : ∀ᵐ u ∂T, P.map (Z u)=outputLaw π₀ u)
    (f : ℝ × E → ℝ) (mf : Measurable f) (hi : ∀ u, Integrable (fun z ↦ f (u,z)) (outputLaw π₀ u))
    (K : ℝ) (bd : ∀ u, (∫ z, ‖f (u,z)‖ ∂outputLaw π₀ u)≤K) :
    Integrable (fun p : ℝ × Ω ↦ f (p.1,Z p.1 p.2)) (T.prod P) := by
  have m := mf.comp (measurable_fst.prodMk mz)
  apply (integrable_prod_iff m.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [law] with u hu
    have h := hi u
    rw [←hu] at h
    exact h.comp_measurable (mz.comp measurable_prodMk_left)
  · refine (integrable_const K).mono' m.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards [law] with u hu
    have mu (u : ℝ) : Measurable (fun z ↦ ‖f (u,z)‖) := (mf.comp measurable_prodMk_left).norm
    have mzu : Measurable (Z u) := mz.comp measurable_prodMk_left
    change ‖∫ ω, ‖f (u,Z u ω)‖ ∂P‖≤K
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),←integral_map
      (f := fun z ↦ ‖f (u,z)‖) mzu.aemeasurable (mu u).aestronglyMeasurable,hu]
    exact bd u

theorem occupation_potential_L2 (π₀ : Measure E) [IsProbabilityMeasure π₀] (h₂ : MemLp id 2 π₀)
    (ε s : ℝ) (hs : 0<s) (hs1 : s≤1) :
    let V := fun p : ℝ × E ↦ occupationPotential π₀ ε s p.1 p.2
    ∃ K : ℝ, ∀ u, MemLp (fun z ↦ V (u,z)) 2 (outputLaw π₀ u) ∧ (∫ z, (V (u,z))^2 ∂outputLaw π₀ u)≤K := by
  intro V
  let B := (s^(Module.finrank ℝ E))⁻¹
  let c := 4*(ε⁻¹)^2
  let A := ∫ g : E, ‖g‖^4 ∂stdGaussian E
  refine ⟨2*A+c*B,fun u ↦ ?_⟩
  let μ := outputLaw π₀ u
  let R := occupationNoiseRatio π₀ s u
  let Q := posteriorNoisePower π₀ 4 u
  have ir : Integrable R μ := Integrable.of_integral_ne_zero (by
    rw [show (∫ z, R z ∂μ)=B from occupation_ratio_integral π₀ s u hs]; dsimp [B]; positivity)
  have iq : Integrable Q μ := integrable_posterior_noise_moment π₀ u 4
  have mv : Measurable (fun z ↦ V (u,z)) := (occupation_contDiff_potential π₀ h₂ ε s).continuous.measurable.comp measurable_prodMk_left
  have dom z : V (u,z)^2≤2*Q z+c*R z := occupationPotential_sq_le_noise π₀ ε s u hs hs1 z
  have imajor : Integrable (fun z ↦ 2*Q z+c*R z) μ := (iq.const_mul 2).add (ir.const_mul c)
  have iv : Integrable (fun z ↦ V (u,z)^2) μ := imajor.mono' (mv.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun z ↦ by simpa only [Real.norm_of_nonneg (sq_nonneg _)] using dom z)
  refine ⟨(memLp_two_iff_integrable_sq mv.aestronglyMeasurable).mpr iv, (integral_mono iv imajor dom).trans_eq ?_⟩
  rw [integral_add (f := fun z ↦ 2*Q z) (g := fun z ↦ c*R z) (iq.const_mul 2) (ir.const_mul c),
    integral_const_mul,integral_const_mul,show (∫ z, Q z ∂μ)=A from integral_posterior_noise_moment π₀ u 4,
    show (∫ z, R z ∂μ)=B from occupation_ratio_integral π₀ s u hs]

theorem occupation_path_law (π₀ : Measure E) [IsProbabilityMeasure π₀] {D η a b : ℝ}
    (hD : 0≤D) (hm : (∫⁻ z, ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D) (hη : 0≤η) (hab : a≤b) (marg : ChannelMarginal π₀ hD hm hη hab) :
    let P := (outputLaw π₀ a).prod (vectorPathLaw hab ι)
    let Z := reverseHistoryExtendedValue π₀ hD hm hη hab (id : E → E)
    ∀ u : Icc a b, P.map (Z u.val)=outputLaw π₀ u := by
  intro P Z u
  have eq : Z u.val=reverseHistoryValue π₀ hD hm hη hab id u :=
    funext (reverseHistoryExtendedValue_of_mem π₀ hD hm hη hab id u.2)
  rw [eq]
  exact marg u

theorem reverse_occupation_value_moments (π₀ : Measure E) [IsProbabilityMeasure π₀] {D η a b : ℝ}
    (hD : 0≤D) (hm : (∫⁻ z, ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D) (hη : 0≤η) (hab : a≤b) (marg : ChannelMarginal π₀ hD hm hη hab)
    (ε s : ℝ) (hs : 0<s) (hs1 : s≤1) (rate q : ℝ) :
    let V := fun p : ℝ × E ↦ occupationPotential π₀ ε s p.1 p.2
    let P := (outputLaw π₀ a).prod (vectorPathLaw hab ι)
    let Z := reverseHistoryExtendedValue π₀ hD hm hη hab (id : E → E)
    let F := fun (u : Icc a b) ω ↦ sqrt (covarianceEnergy π₀ u (Z u ω))
    let w := prefixOccupationSpeed F rate q
    let σ := (volume.restrict (Icc a b)).prod P
    let v := fun p : ℝ × (E × VectorPath a b ι) ↦ V (p.1,Z p.1 p.2)
    (∀ u : Icc a b, MemLp (fun ω ↦ v (u.val,ω)) 2 P) ∧ MemLp v 2 σ ∧
      Integrable (fun p ↦ intervalZero w p.1 p.2*v p) σ := by
  intro V P Z F w σ v
  have h₂ := memLp_prior_of_nn_moment π₀ hm
  obtain ⟨K,bnd⟩ := occupation_potential_L2 π₀ h₂ ε s hs hs1
  have mv : Measurable V := (occupation_contDiff_potential π₀ h₂ ε s).continuous.measurable
  have mz := measurable_reverseHistoryExtendedValue π₀ hD hm hη hab (id : E → E) measurable_id
  have law := occupation_path_law π₀ hD hm hη hab marg
  have time : ∀ᵐ u ∂volume.restrict (Icc a b), u ∈ Icc a b := ae_restrict_mem measurableSet_Icc
  have L : MemLp v 2 σ := by
    apply (memLp_two_iff_integrable_sq (mv.comp (measurable_fst.prodMk mz)).aestronglyMeasurable).mpr
    exact occupation_integrable_of_marginals π₀ P _ Z mz (time.mono fun u hu ↦ law ⟨u,hu⟩) (fun p ↦ V p^2)
      (mv.pow_const 2) (fun u ↦ (bnd u).1.integrable_sq) K (fun u ↦ by simpa only [Real.norm_of_nonneg (sq_nonneg _)] using (bnd u).2)
  have eq : F=fun (u : Icc a b) ω ↦ sqrt (covarianceEnergy π₀ u (reverseHistoryValue π₀ hD hm hη hab id u ω)) := by
    funext u ω; dsimp only [F,Z];rw [reverseHistoryExtendedValue_of_mem π₀ hD hm hη hab id u.2]
  have lw : MemLp (fun p : ℝ × (E × VectorPath a b ι) ↦ intervalZero w p.1 p.2) 2 σ := by
    dsimp only [w];rw [eq];exact (reverse_occupation_speed_L2 π₀ hD hm hη hab marg rate q).2
  refine ⟨fun u ↦ ?_,L,((lw.mul L : MemLp _ 1 σ)).integrable le_rfl⟩
  have h := (bnd u.val).1
  rw [←law u] at h
  exact h.comp_of_map (mz.comp measurable_prodMk_left).aemeasurable

end SqrtDiffusion.November.SamePathPrefix
