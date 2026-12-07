import SqrtDiffusion.November.CorrectedDriverPathEnergy
import SqrtDiffusion.November.CorrectedDriverPrefix
import SqrtDiffusion.November.RebuiltReverseIdentities

set_option warningAsError true
set_option maxHeartbeats 1200000
open MeasureTheory ProbabilityTheory Real Set Filter Metric
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal Topology InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November.CorrectedDriver
variable {ι : Type*} [Fintype ι] {a b D η : ℝ}
local notation "E" => EuclideanSpace ℝ ι
local notation "Ω" => E × VectorPath a b ι
variable (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]

private theorem shifted_noise_power {Λ : Type*} [MeasurableSpace Λ] (P : Measure Λ) [IsProbabilityMeasure P]
    (T : Measure ℝ) [IsFiniteMeasure T] (a : ℝ) (Z : ℝ→Λ→E) (mz : Measurable Z.uncurry)
    (law : ∀ᵐ u ∂T,P.map (Z u)=outputLaw π₀ (a+u)) (n : ℕ) :
    Integrable (fun p : ℝ×Λ => posteriorNoisePower π₀ n (a+p.1) (Z p.1 p.2)) (T.prod P) := by
  let f := posteriorNoisePower π₀ n
  have time : Measurable (fun p : ℝ×Λ => a+p.1) := measurable_const.add measurable_fst
  have m : Measurable (fun p : ℝ×Λ => f (a+p.1) (Z p.1 p.2)) := by
    change Measurable ((fun p : ℝ×E => posteriorNoisePower π₀ n p.1 p.2) ∘ fun p : ℝ×Λ => (a+p.1,Z p.1 p.2))
    exact (measurable_posteriorNoisePower π₀ n).comp (time.prodMk mz)
  apply (integrable_prod_iff m.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [law] with u hu
    have h := integrable_posterior_noise_moment π₀ (a+u) n
    rw [←hu] at h
    exact h.comp_measurable (mz.comp measurable_prodMk_left)
  · let K := ∫ g : E,‖g‖^n ∂stdGaussian E
    apply (integrable_const K).mono' m.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    filter_upwards [law] with u hu
    have mzu : Measurable (Z u) := mz.comp measurable_prodMk_left
    have mn : Measurable (f (a+u)) := by
      change Measurable ((fun p : ℝ×E => posteriorNoisePower π₀ n p.1 p.2) ∘ fun x : E => (a+u,x))
      exact (measurable_posteriorNoisePower π₀ n).comp (measurable_const.prodMk measurable_id)
    have pos (x : E) : 0≤f (a+u) x := integral_nonneg fun _ => pow_nonneg (norm_nonneg _) _
    change ‖∫ ω, ‖f (a+u) (Z u ω)‖ ∂P‖≤K
    simp_rw [Real.norm_of_nonneg (pos _)]
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => pos _),←integral_map mzu.aemeasurable mn.aestronglyMeasurable,hu]
    exact (integral_posterior_noise_moment π₀ (a+u) n).le

/-- Stopped, weighted energy of the actual moving frozen covector. All
channel laws, posterior tails and pathwise ODE inputs are discharged here. -/
theorem physical_stopped_energy {δ d q t : ℝ} (hD : 0≤D)
    (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D)
    (ep : 0<η) (e1 : η≤1) (hab : a<b) (hδ : 0<δ) (endTime : b≤-log δ/2)
    (hd : intrinsicDimension (Fintype.card ι) δ π₀.support≤d) (hq : 2≤q) (ht : t∈Icc 0 (b-a)) :
    let P := (outputLaw π₀ a).prod (vectorPathLaw hab.le ι)
    let X := reverseSolutionPath π₀ hD hm ep.le hab.le
    let Z := fun u (ω : Ω) => forcingExtension hab.le (X ω) (a+u)
    let F := fun u ω => sqrt (covarianceEnergy π₀ (a+u) (Z u ω))
    let w := fun u ω => pathCovector π₀ hD hm ep e1 hab.le u (X ω)
    let Q := fun u ω => (1-η)^2*⟪w u ω,posteriorCovariance π₀ (a+u) (Z u ω) (w u ω)⟫_ℝ
    let rate := rebuiltRate (b-a) d q
    let W := fun u ω => occupationWeight (fun v => F v ω) rate q u
    let slope := fun u ω => if rate*(∫ v in 0..u,F v ω)<2*q then rate^2*W u ω else 0
    Integrable (fun p : ℝ×Ω => slope p.1 p.2*Q p.1 p.2) ((volume.restrict (uIoc 0 t)).prod P) ∧
      (∫ ω,(∫ u in 0..t,slope u ω*Q u ω) ∂P)≤3*rate*q*(4096*(d+q))*(∫ ω,W t ω ∂P) := by
  intro P X Z F w Q rate W slope
  let hπ := memLp_prior_of_nn_moment π₀ hm
  let D' := 4096*(d+q)
  let G := fun u ω => physicalOccupationGamma π₀ (a+u) (Z u ω)
  let T := volume.restrict (uIoc 0 t)
  let _ : IsFiniteMeasure T := by dsimp only [T];rw [uIoc_of_le ht.1];infer_instance
  have sc := rebuilt_frozen_side_conditions π₀ hab hδ endTime hd hq ht
  have ts : Continuous (fun p : ℝ×Ω => a+p.1) := continuous_const.add continuous_fst
  let ev : VectorPath a b ι × Icc a b → E := fun y => y.1 y.2
  have ce : Continuous ev := continuous_eval
  have cx : Continuous X := continuous_reverseSolutionPath π₀ hD hm ep.le hab.le
  have cp : Continuous (fun p : ℝ×Ω => (X p.2,projIcc a b hab.le (a+p.1))) :=
    (cx.comp continuous_snd).prodMk (continuous_projIcc.comp ts)
  have cz : Continuous Z.uncurry := ce.comp cp
  have geo : Continuous (fun p : ℝ×Ω => (a+p.1,Z p.1 p.2)) := ts.prodMk cz
  have cf : Continuous F.uncurry := by
    change Continuous ((fun p : ℝ×E => sqrt (covarianceEnergy π₀ p.1 p.2)) ∘ fun p : ℝ×Ω => (a+p.1,Z p.1 p.2))
    exact (occupation_continuous_F π₀ hπ).comp geo
  let C := fun u ω => posteriorCovariance π₀ (a+u) (Z u ω)
  have cc : Continuous C.uncurry := by
    change Continuous ((fun p : ℝ×E => posteriorCovariance π₀ p.1 p.2) ∘ fun p : ℝ×Ω => (a+p.1,Z p.1 p.2))
    exact (occupation_contDiff_covariance π₀ hπ).continuous.comp geo
  have mw : Measurable w.uncurry := by
    change Measurable ((pathCovector π₀ hD hm ep e1 hab.le).uncurry ∘ fun p : ℝ×Ω => (p.1,X p.2))
    exact (pathCovector_measurable π₀ hD hm ep e1 hab.le).comp (measurable_fst.prodMk (cx.measurable.comp measurable_snd))
  have mcw : Measurable (fun p : ℝ×Ω => C p.1 p.2 (w p.1 p.2)) := by
    have evC : Continuous (fun p : (E→L[ℝ]E) × E => p.1 p.2) := continuous_fst.clm_apply continuous_snd
    change Measurable ((fun p : (E→L[ℝ]E) × E => p.1 p.2) ∘ fun p : ℝ×Ω => (C p.1 p.2,w p.1 p.2))
    exact evC.measurable.comp (cc.measurable.prodMk mw)
  have mq : Measurable Q.uncurry := (mw.inner mcw).const_mul ((1-η)^2)
  have sub (u : ℝ) (hu : u∈Icc 0 t) : P.map (Z u)=outputLaw π₀ (a+u) := by
    have ins : a+u∈Icc a b := ⟨by linarith only [hu.1],by linarith only [hu.2,ht.2]⟩
    have eq : Z u=fun ω => X ω ⟨a+u,ins⟩ := funext fun _ => forcingExtension_of_mem _ _ ins
    rw [eq]
    exact physical_channel_marginal π₀ hD hm ep hab.le ⟨a+u,ins⟩
  have law : ∀ᵐ u ∂T,P.map (Z u)=outputLaw π₀ (a+u) := by
    dsimp only [T];rw [uIoc_of_le ht.1]
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=0) (b:=t))] with u hu
    exact sub u ⟨hu.1.le,hu.2⟩
  have nraw (n : ℕ) := shifted_noise_power π₀ P T a Z cz.measurable law n
  have gdat := physical_gamma_moments π₀ hπ
  have mG : Measurable G.uncurry := by
    change Measurable ((fun p : ℝ×E => physicalOccupationGamma π₀ p.1 p.2) ∘ fun p : ℝ×Ω => (a+p.1,Z p.1 p.2))
    exact gdat.1.comp geo.measurable
  have ig : Integrable G.uncurry (T.prod P) := ((nraw 4).const_mul 32).mono'
    mG.aestronglyMeasurable (ae_of_all _ fun p =>
    (Real.norm_of_nonneg (gdat.2.1 (a+p.1) (Z p.1 p.2)).1).le.trans (gdat.2.1 _ _).2)
  have ifs : Integrable F.uncurry (T.prod P) := by
    apply (nraw 2).mono' cf.measurable.aestronglyMeasurable
    filter_upwards with p
    let u := a+p.1
    let x := Z p.1 p.2
    change ‖sqrt (covarianceEnergy π₀ u x)‖≤posteriorNoisePower π₀ 2 u x
    rw [Real.norm_of_nonneg (sqrt_nonneg _),←occupation_observable_mean π₀ u x]
    apply le_trans _ (trace_posteriorCovariance_le_noise_sq π₀ u x)
    rw [←integral_posteriorFluctuation_norm_sq]
    exact integral_mono_of_nonneg (ae_of_all _ fun y => (occupation_observable_bounds π₀ u x y).1)
      ((memLp_posteriorFluctuation π₀ u x 2).integrable_norm_pow') (ae_of_all _ fun y => (occupation_observable_bounds π₀ u x y).2)
  have cF (ω : Ω) : Continuous (fun u => F u ω) := by
    change Continuous (F.uncurry ∘ fun u : ℝ => (u,ω))
    exact cf.comp (continuous_id.prodMk continuous_const)
  apply stopped_covariance_contraction P F Q G t rate q D' ht.1 sc.2.1 (by linarith) sc.1 sc.2.2.2.1
    cf.measurable cF (fun _ _ _ => sqrt_nonneg _)
  · intro ω
    have cw := (pathCovector_ode π₀ hD hm ep e1 hab.le (X ω)).1
    have cA : Continuous (fun u => C u ω) := by
      change Continuous (C.uncurry ∘ fun u : ℝ => (u,ω))
      exact cc.comp (continuous_id.prodMk continuous_const)
    exact continuous_const.mul (cw.inner (cA.clm_apply cw))
  · intro u _ ω
    apply mul_nonneg (sq_nonneg _)
    rw [real_inner_comm]
    exact posteriorCovariance_nonneg π₀ _ _ _
  · intro ω r hr
    exact pathCovector_energy π₀ hD hm ep e1 hab.le (X ω) r ⟨hr.1,hr.2.trans ht.2⟩
  · exact ifs
  · exact mq
  · exact ig
  · intro u hu test mtest pos cap
    have ab : a+u∈Icc a (a+t) := ⟨by linarith only [hu.1],add_le_add_right hu.2 _⟩
    have mzu : Measurable (Z u) := by
      change Measurable (Z.uncurry ∘ fun ω : Ω => (u,ω))
      exact cz.measurable.comp (measurable_const.prodMk measurable_id)
    have row := physical_gamma_deterministic_test P π₀ hπ (a+u) D' q (by linarith only [sc.1])
      (Z u) mzu (sub u hu) test mtest pos cap
    exact row.trans (add_le_add_right (sc.2.2.2.2 (a+u) ab) _)

end SqrtDiffusion.November.CorrectedDriver
