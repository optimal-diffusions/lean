import DiffusionLower.CurrentManuscript.OccupationStoppedEstimate
import SqrtDiffusion.November.RebuiltPrefixEnergy

/-! Actual channel suppliers for the first stopped-energy inequality. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.November
namespace DiffusionLower.CurrentManuscript
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
set_option maxHeartbeats 650000

theorem occupation_stopped_channel_suppliers {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) {a t δ D q : ℝ} (ht : 0≤t) (hδ : 0<δ)
    (hEnd : a+t≤-log δ/2) (hD : intrinsicDimension (Fintype.card ι) δ μ.support≤D) (hq : 0≤q)
    (Z : ℝ → Ω → E) (mZ : Measurable (Function.uncurry Z))
    (law : ∀u∈Icc 0 t,P.map (Z u)=outputLaw μ (a+u)) :
    let F := fun u ω => sqrt (covarianceEnergy μ (a+u) (Z u ω))
    let G := fun u ω => physicalOccupationGamma μ (a+u) (Z u ω)
    Integrable (Function.uncurry F) ((volume.restrict (uIoc 0 t)).prod P) ∧
    Integrable (Function.uncurry G) ((volume.restrict (uIoc 0 t)).prod P) ∧
    ∀u∈Icc 0 t,∀V : Ω → ℝ,Measurable V → (∀ω,0≤V ω) →
      (∀ω,V ω≤exp (3*q)) → (∫ω,V ω*G u ω ∂P)≤
        (67108864*(D+q))*(∫ω,V ω*F u ω ∂P)+1 := by
  intro F G
  let T := volume.restrict (uIoc 0 t)
  let geo : ℝ × Ω → ℝ × E := fun p => (a+p.1,Z p.1 p.2)
  have mg : Measurable geo := (measurable_const.add measurable_fst).prodMk mZ
  have nraw (n : ℕ) : Integrable
      (fun p : ℝ × Ω => posteriorNoisePower μ n (a+p.1) (Z p.1 p.2)) (T.prod P) := by
    let X := fun u ω => posteriorNoisePower μ n (a+u) (Z u ω)
    have mX : Measurable (Function.uncurry X) := by
      change Measurable ((fun p : ℝ × E => posteriorNoisePower μ n p.1 p.2) ∘ geo)
      exact (measurable_posteriorNoisePower μ n).comp mg
    have hp u ω : 0≤X u ω := integral_nonneg (fun _ => pow_nonneg (norm_nonneg _) _)
    have row u (hu : u∈Icc 0 t) : Integrable (X u) P ∧
        (∫ω,X u ω ∂P)≤∫g : E,‖g‖^n ∂stdGaussian E := by
      have mu : Measurable (Z u) := mZ.comp measurable_prodMk_left
      have mn : Measurable (posteriorNoisePower μ n (a+u)) := by
        change Measurable ((fun p : ℝ × E => posteriorNoisePower μ n p.1 p.2) ∘ fun x : E => (a+u,x))
        exact (measurable_posteriorNoisePower μ n).comp measurable_prodMk_left
      have hi := integrable_posterior_noise_moment μ (a+u) n
      have hiMap : Integrable (posteriorNoisePower μ n (a+u)) (P.map (Z u)) := (law u hu) ▸ hi
      refine ⟨hiMap.comp_measurable mu,?_⟩
      rw [←integral_map mu.aemeasurable mn.aestronglyMeasurable,law u hu]
      exact (integral_posterior_noise_moment μ (a+u) n).le
    have hh := (rebuilt_spacetime_budget P t ht X mX
      (fun _ => ∫g : E,‖g‖^n ∂stdGaussian E) intervalIntegrable_const
      (fun u _ ω => hp u ω) row).1
    have hEq : Function.uncurry X=(fun p : ℝ × Ω => posteriorNoisePower μ n (a+p.1) (Z p.1 p.2)) := rfl
    rw [hEq] at hh
    simpa only [T,uIoc_of_le ht] using hh
  have mF : Measurable (Function.uncurry F) := by
    change Measurable ((fun p : ℝ × E => sqrt (covarianceEnergy μ p.1 p.2)) ∘ geo)
    exact (occupation_continuous_F μ hμ).measurable.comp mg
  have gd := physical_gamma_moments μ hμ
  have mG : Measurable (Function.uncurry G) := by
    change Measurable ((fun p : ℝ × E => physicalOccupationGamma μ p.1 p.2) ∘ geo)
    exact gd.1.comp mg
  have iF : Integrable (Function.uncurry F) (T.prod P) := by
    apply (nraw 2).mono' mF.aestronglyMeasurable
    filter_upwards [] with p
    change ‖sqrt (covarianceEnergy μ (a+p.1) (Z p.1 p.2))‖≤_
    rw [Real.norm_of_nonneg (sqrt_nonneg _),←occupation_observable_mean μ (a+p.1) (Z p.1 p.2)]
    apply le_trans _ (trace_posteriorCovariance_le_noise_sq μ _ _)
    rw [←integral_posteriorFluctuation_norm_sq]
    exact integral_mono_of_nonneg (ae_of_all _ fun x => (occupation_observable_bounds μ _ _ x).1)
      ((memLp_posteriorFluctuation μ _ _ 2).integrable_norm_pow')
      (ae_of_all _ fun x => (occupation_observable_bounds μ _ _ x).2)
  have iG : Integrable (Function.uncurry G) (T.prod P) := ((nraw 4).const_mul 32).mono'
    mG.aestronglyMeasurable (ae_of_all _ fun p => (Real.norm_of_nonneg (gd.2.1 _ _).1).le.trans (gd.2.1 _ _).2)
  refine ⟨iF,iG,?_⟩
  intro u hu V mV hV hCap
  have hCap' : ∀ω,V ω≤exp (2*(3*q/2)) := by simpa only [show 2*(3*q/2)=3*q by ring] using hCap
  have hRow := physical_gamma_deterministic_test P μ hμ (a+u) (67108864*(D+q)) (3*q/2)
    (by have hD1 := (one_le_intrinsicDimension (Fintype.card ι) δ μ.support).trans hD; positivity)
    (Z u) (mZ.comp measurable_prodMk_left) (law u hu) V mV hV hCap'
  have hTail := occupation_gamma_tail_cap_three μ (u:=a+u) hδ (by linarith only [hu.2,hEnd]) hD hq
  simp only [show 2*(3*q/2)=3*q by ring] at hRow
  apply hRow.trans
  linarith only [hTail]

end DiffusionLower.CurrentManuscript
