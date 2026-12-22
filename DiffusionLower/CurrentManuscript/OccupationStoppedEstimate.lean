import DiffusionLower.CurrentManuscript.OccupationReverseEnergy
import SqrtDiffusion.November.StoppedEnergyExpectation
import SqrtDiffusion.November.PhysicalGammaTailBudget

/-! The cap-3q stopped estimate, retaining the unscaled covariance quadratic form. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.November
namespace DiffusionLower.CurrentManuscript
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
set_option maxHeartbeats 850000

theorem occupation_gamma_tail_cap_three (μ : Measure E) [IsProbabilityMeasure μ]
    {u δ D q : ℝ} (hδ : 0<δ) (hu : u≤-log δ/2)
    (hD : intrinsicDimension (Fintype.card ι) δ μ.support≤D) (hq : 0≤q) :
    exp (3*q)*(∫z,physicalGammaTail μ (67108864*(D+q)) u z ∂outputLaw μ u)≤1 := by
  have hD1 := (one_le_intrinsicDimension (Fintype.card ι) δ μ.support).trans hD
  have hLog : log (8/(1/32:ℝ)^2)≤13 := by
    rw [show (8/(1/32:ℝ)^2)=(2:ℝ)^13 by norm_num,Real.log_pow]
    have hh := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    norm_num at *
    linarith
  have hCut : 2*(3*q/2)+log (8/(1/32:ℝ)^2)+16*D≤(1/32:ℝ)*(67108864*(D+q))/2 := by
    nlinarith
  have hh := physical_gammaTail_of_intrinsic_exp μ u (67108864*(D+q)) (3*q/2) (1/32) (16*D)
    (by norm_num) hCut (joint_theta_exp_integrable_and_bound μ u).1
    ((joint_theta_exp_le_intrinsic μ hδ hu).trans (exp_le_exp.2 (by linarith)))
  simpa only [show 2*(3*q/2)=3*q by ring] using hh

private theorem occupation_shifted_noise_power {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (T : Measure ℝ) [IsFiniteMeasure T]
    (μ : Measure E) [IsProbabilityMeasure μ] (a : ℝ) (Z : ℝ → Ω → E)
    (mZ : Measurable (Function.uncurry Z))
    (law : ∀ᵐu∂T,P.map (Z u)=outputLaw μ (a+u)) (n : ℕ) :
    Integrable (fun p : ℝ × Ω => posteriorNoisePower μ n (a+p.1) (Z p.1 p.2)) (T.prod P) := by
  let f := posteriorNoisePower μ n
  have m : Measurable (fun p : ℝ × Ω => f (a+p.1) (Z p.1 p.2)) := by
    change Measurable ((fun p : ℝ × E => posteriorNoisePower μ n p.1 p.2) ∘
      fun p : ℝ × Ω => (a+p.1,Z p.1 p.2))
    exact (measurable_posteriorNoisePower μ n).comp ((measurable_const.add measurable_fst).prodMk mZ)
  apply (integrable_prod_iff m.aestronglyMeasurable).2
  constructor
  · filter_upwards [law] with u hu
    have hi := integrable_posterior_noise_moment μ (a+u) n
    rw [←hu] at hi
    exact hi.comp_measurable (mZ.comp measurable_prodMk_left)
  · let K := ∫g : E,‖g‖^n ∂stdGaussian E
    apply (integrable_const K).mono' m.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    filter_upwards [law] with u hu
    have mu : Measurable (Z u) := mZ.comp measurable_prodMk_left
    have mf : Measurable (f (a+u)) := by
      change Measurable ((fun p : ℝ × E => posteriorNoisePower μ n p.1 p.2) ∘ fun x => (a+u,x))
      exact (measurable_posteriorNoisePower μ n).comp measurable_prodMk_left
    have hp x : 0≤f (a+u) x := integral_nonneg (fun _ => pow_nonneg (norm_nonneg _) _)
    change ‖∫ω,‖f (a+u) (Z u ω)‖ ∂P‖≤K
    simp_rw [Real.norm_of_nonneg (hp _)]
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => hp _)),
      ←integral_map mu.aemeasurable mf.aestronglyMeasurable,hu]
    exact (integral_posterior_noise_moment μ (a+u) n).le

theorem occupation_stopped_covariance_estimate {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) {a t δ D q rate : ℝ} (ht : 0≤t) (hδ : 0<δ)
    (hEnd : a+t≤-log δ/2) (hD : intrinsicDimension (Fintype.card ι) δ μ.support≤D)
    (hq : 0≤q) (hr : 0<rate) (hSmall : rate*t≤q)
    (Z : ℝ → Ω → E) (mZ : Measurable (Function.uncurry Z))
    (cZ : ∀ω,Continuous (fun u => Z u ω))
    (law : ∀u∈Icc 0 t,P.map (Z u)=outputLaw μ (a+u))
    (Q : ℝ → Ω → ℝ) (mQ : Measurable (Function.uncurry Q))
    (cQ : ∀ω,Continuous (fun u => Q u ω)) (hQ : ∀u∈Icc 0 t,∀ω,0≤Q u ω)
    (hPrefix : ∀ω r,r∈Icc 0 t → (∫u in (0:ℝ)..r,Q u ω)≤
      4*(∫u in (0:ℝ)..r,physicalOccupationGamma μ (a+u) (Z u ω))) :
    let barD := 67108864*(D+q)
    let F := fun u ω => sqrt (covarianceEnergy μ (a+u) (Z u ω))
    let W := fun u ω => occupationWeight (fun v => F v ω) rate (3*q/2) u
    let slope := fun u ω => if rate*(∫v in (0:ℝ)..u,F v ω)<3*q then rate^2*W u ω else 0
    Integrable (Function.uncurry (fun u ω => slope u ω*Q u ω))
      ((volume.restrict (uIoc 0 t)).prod P) ∧
      (∫ω,(∫u in (0:ℝ)..t,slope u ω*Q u ω) ∂P)≤18*rate*q*barD*(∫ω,W t ω ∂P) := by
  intro barD F W slope
  let T := volume.restrict (uIoc 0 t)
  let _ : IsFiniteMeasure T := by
    dsimp only [T]
    rw [uIoc_of_le ht]
    infer_instance
  let G := fun u ω => physicalOccupationGamma μ (a+u) (Z u ω)
  let R := fun u ω => Q u ω/4
  have hD1 := (one_le_intrinsicDimension (Fintype.card ι) δ μ.support).trans hD
  have hbar : 1≤barD := by dsimp [barD]; nlinarith
  have timeLaw : ∀ᵐu∂T,P.map (Z u)=outputLaw μ (a+u) := by
    dsimp only [T]
    rw [uIoc_of_le ht]
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=0) (b:=t))] with u hu
    exact law u ⟨hu.1.le,hu.2⟩
  have nraw n := occupation_shifted_noise_power P T μ a Z mZ timeLaw n
  let geo : ℝ × Ω → ℝ × E := fun p => (a+p.1,Z p.1 p.2)
  have mGeo : Measurable geo :=
    (measurable_const.add measurable_fst).prodMk mZ
  have mF : Measurable (Function.uncurry F) := by
    change Measurable ((fun p : ℝ × E => sqrt (covarianceEnergy μ p.1 p.2)) ∘ geo)
    exact (occupation_continuous_F μ hμ).measurable.comp mGeo
  have cF ω : Continuous (fun u => F u ω) := by
    change Continuous ((fun p : ℝ × E => sqrt (covarianceEnergy μ p.1 p.2)) ∘ fun u : ℝ => (a+u,Z u ω))
    exact (occupation_continuous_F μ hμ).comp ((continuous_const.add continuous_id).prodMk (cZ ω))
  have gdata := physical_gamma_moments μ hμ
  have mG : Measurable (Function.uncurry G) := by
    change Measurable ((fun p : ℝ × E => physicalOccupationGamma μ p.1 p.2) ∘ geo)
    exact gdata.1.comp mGeo
  have iG : Integrable (Function.uncurry G) (T.prod P) := ((nraw 4).const_mul 32).mono'
    mG.aestronglyMeasurable (ae_of_all _ fun p =>
      (Real.norm_of_nonneg (gdata.2.1 _ _).1).le.trans (gdata.2.1 _ _).2)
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
  have hRprefix ω r (hr' : r∈Icc 0 t) : (∫u in (0:ℝ)..r,R u ω)≤∫u in (0:ℝ)..r,G u ω := by
    rw [show (fun u => R u ω)=(fun u => Q u ω/4) by rfl,intervalIntegral.integral_div]
    linarith only [hPrefix ω r hr']
  have hh := stopped_covariance_contraction P F R G t rate (3*q/2) barD ht hr (by positivity)
    hbar (by linarith) mF cF (fun _ _ _ => sqrt_nonneg _)
    (fun ω => (cQ ω).div_const 4) (fun u hu ω => div_nonneg (hQ u hu ω) (by norm_num))
    hRprefix iF (mQ.div_const 4) iG (fun u hu V mV hV hCap => ?_)
  · simp only [show 2*(3*q/2)=3*q by ring] at hh
    change Integrable (Function.uncurry (fun u ω => slope u ω*(Q u ω/4))) (T.prod P) ∧
      (∫ω,(∫u in (0:ℝ)..t,slope u ω*(Q u ω/4)) ∂P)≤
        3*rate*(3*q/2)*barD*(∫ω,W t ω ∂P) at hh
    refine ⟨(hh.1.const_mul 4).congr (ae_of_all _ fun p => ?_),?_⟩
    · change 4*(slope p.1 p.2*(Q p.1 p.2/4))=slope p.1 p.2*Q p.1 p.2
      ring
    have hInner ω : (∫u in (0:ℝ)..t,slope u ω*Q u ω)=
        4*(∫u in (0:ℝ)..t,slope u ω*(Q u ω/4)) := by
      calc
        _ = ∫u in (0:ℝ)..t,4*(slope u ω*(Q u ω/4)) :=
          intervalIntegral.integral_congr (fun _ _ => by ring)
        _ = _ := intervalIntegral.integral_const_mul ..
    simp_rw [hInner]
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hh.2 (by norm_num : (0:ℝ)≤4)).trans_eq (by ring)
  · have hRow := physical_gamma_deterministic_test P μ hμ (a+u) barD (3*q/2)
      (by linarith) (Z u) (mZ.comp measurable_prodMk_left) (law u hu) V mV hV hCap
    have hTail := occupation_gamma_tail_cap_three μ (u:=a+u) hδ (by linarith only [hu.2,hEnd]) hD hq
    have hTail' : exp (2*(3*q/2))*(∫z,physicalGammaTail μ barD (a+u) z ∂outputLaw μ (a+u))≤1 := by
      simpa only [show 2*(3*q/2)=3*q by ring] using hTail
    apply hRow.trans
    linarith only [hTail']

end DiffusionLower.CurrentManuscript
