import SqrtDiffusion.November.PersistenceResidualMarginal
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

open MeasureTheory ProbabilityTheory Real Set Function
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- All finite moments under an affine Gaussian law follow from the prior
second moment, even without characteristic regularity at the start. -/
theorem persistence_affine_mean_memLp (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D : ℝ} (hD : 0≤D) (hm : (∫⁻ t,ENNReal.ofReal (‖t‖^2) ∂π₀)≤ENNReal.ofReal D)
    (u : ℝ) (b : E) (α : ℝ) (q : ℝ≥0∞) (hq : q≠∞) :
    MemLp (fun g : E => posteriorMean π₀ u (b+α • g)) q (stdGaussian E) := by
  let γ := stdGaussian E
  have mg : MemLp (fun g : E => ‖g‖) q γ := (IsGaussian.memLp_id γ q hq).norm
  have M : MemLp (fun g : E => 6*(‖α‖*‖g‖+(‖b‖+signalGrowthRadius u D+1))) q γ :=
    ((mg.const_mul ‖α‖).add (memLp_const _)).const_mul _
  apply M.mono' ((contDiff_posteriorMean_joint π₀).continuous.comp (continuous_const.prodMk
    (continuous_const.add (continuous_id.const_smul α)))).aestronglyMeasurable
  filter_upwards with g
  have bd := posteriorMean_linear_growth π₀ hD hm u le_rfl (b+α • g)
  have tri := norm_add_le b (α • g)
  rw [norm_smul] at tri
  change ‖posteriorMean π₀ u (b+α • g)‖≤6*(‖α‖*‖g‖+(‖b‖+signalGrowthRadius u D+1))
  linarith only [bd,tri]

/-- Exact fixed-time Bochner integral under the physical zero-feedback path,
and unconditional integrability of every positive real moment. -/
theorem persistence_residual_physical_integral (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D s H η r q : ℝ} (hD : 0≤D) (hm : (∫⁻ t,ENNReal.ofReal (‖t‖^2) ∂π₀)≤ENNReal.ofReal D)
    (hr : 0<r) (lag : r≤H) (he : 0<η) (he1 : η≤1) (hq : 0<q) (z : E) :
    let hH := hr.le.trans lag
    let G := persistencePR π₀ hD hm s H η 0 H hH le_rfl hH z
    let Y := persistenceResidualNorm π₀ hD hm s η hH hH z
    let v := (1-η)*r
    let b := exp (η*r)
    let a := b^2-1
    let x := startFlow π₀ hD hm s H hH z v
    let c := exp v • posteriorMean π₀ s z
    let d := posteriorMean π₀ (s+v) x-c
    let M := persistenceTiltMean π₀ (s+v) a x c
    let F := fun g : E => ((1+η)*b) • M g+((1+η)*b-(1-η)*b⁻¹) • d
    Integrable (fun w => Y r w^q) G ∧
      (∫ w,Y r w^q ∂G)=∫ g,‖F g‖^q ∂stdGaussian E := by
  intro hh G Y v b a x c d M F
  let Q := fun g : E => b⁻¹ • (x+a • c+sqrt a • g)
  let f := fun y : E => (1+η) • posteriorMean π₀ (s+r) y-persistenceForce π₀ hD hm s H η hh z r
  have mQ : Measurable Q := by dsimp [Q];fun_prop
  have cp : Continuous (fun y : E => posteriorMean π₀ (s+r) y) := (contDiff_posteriorMean_joint π₀).continuous.comp (continuous_const.prodMk continuous_id)
  have cf : Continuous f := (cp.const_smul (1+η)).sub (continuous_const (y:=persistenceForce π₀ hD hm s H η hh z r))
  let ev := fun w : VectorPath 0 H ι => forcingExtension hh w r
  have mev : Measurable ev := by
    have id : ev=(fun w : VectorPath 0 H ι => w ⟨r,hr.le,lag⟩) := funext fun _ => forcingExtension_of_mem _ _ ⟨hr.le,lag⟩
    rw [id];exact ContinuousMap.measurable_eval _
  have law : G.map ev=(stdGaussian E).map Q := persistence_zero_affine_marginal π₀ hD hm hr lag he he1 z
  have lq := persistence_affine_mean_memLp π₀ hD hm (s+r) (b⁻¹ • (x+a • c)) (b⁻¹*sqrt a)
    (ENNReal.ofReal q) ENNReal.ofReal_ne_top
  have lF : MemLp (fun g => f (Q g)) (ENNReal.ofReal q) (stdGaussian E) := by
    apply ((lq.const_smul (1+η)).sub (memLp_const (persistenceForce π₀ hD hm s H η hh z r))).ae_eq
    filter_upwards with g
    change (1+η) • posteriorMean π₀ (s+r) (_+_) - _ = _
    simp [f,Q,smul_add,smul_smul]
  let test := fun y => ‖f y‖^q
  have m : Measurable test := (cf.norm.measurable.pow_const q)
  have int : Integrable (test ∘ Q) (stdGaussian E) := by
    change Integrable (fun g => ‖f (Q g)‖^q) _
    simpa only [ENNReal.toReal_ofReal hq.le] using lF.integrable_norm_rpow'
  have pInt := (integrable_map_measure m.aestronglyMeasurable mQ.aemeasurable).mpr int
  rw [←law] at pInt
  refine ⟨(integrable_map_measure m.aestronglyMeasurable mev.aemeasurable).mp pInt,?_⟩
  change (∫ w,test (ev w) ∂G)=_
  rw [←integral_map mev.aemeasurable m.aestronglyMeasurable,law,integral_map mQ.aemeasurable m.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with g
  change ‖f (Q g)‖^q=_
  rw [show f (Q g)=F g from persistence_affine_residual π₀ hD hm hh z g]

end SqrtDiffusion.November
