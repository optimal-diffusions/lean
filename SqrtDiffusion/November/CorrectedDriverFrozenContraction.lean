import SqrtDiffusion.November.CorrectedDriverFrozenClock
import SqrtDiffusion.November.PersistenceTransportInjection

set_option warningAsError true
set_option maxHeartbeats 1200000
open MeasureTheory ProbabilityTheory Real Set Filter Metric
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal Topology unitInterval InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November.CorrectedDriver
variable {ι : Type*} [Fintype ι] {a b D η : ℝ}
local notation "E" => EuclideanSpace ℝ ι
variable (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]
variable (hD : 0≤D) (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D)
  (ep : 0≤η) (e1 : η≤1) (hab : a≤b) (ξ : C(unitInterval, EuclideanSpace ℝ ι))

def frozenCurve (ξ : C(unitInterval, EuclideanSpace ℝ ι)) (z : E) : C(ℝ,E) := forcingExtension zero_le_one (frozenSolve π₀ hD hm ep e1 hab z ξ)

attribute [local irreducible] frozenSolve persistenceSolve

private theorem additive_difference_aux {f : ℝ → E → E} (hf : PersistenceField f 1)
    (w : C(I,E)) (y z : E) (r : ℝ) (hr : r∈Icc 0 1) :
    let Y := fun p : E => forcingExtension zero_le_one (persistenceSolve zero_le_one hf (ContinuousMap.const I p+w))
    Y y r-Y z r=(y-z)+∫ v in (0:ℝ)..r,f v (Y y v)-f v (Y z v) := by
  intro Y
  have eq (p : E) : Y p r=p+w ⟨r,hr⟩+∫ v in (0:ℝ)..r,f v (Y p v) := by
    change forcingExtension _ _ r=_
    rw [forcingExtension_of_mem _ _ hr]
    exact persistenceSolve_equation zero_le_one hf (ContinuousMap.const I p+w) ⟨r,hr⟩
  have c (p : E) : Continuous (fun v => f v (Y p v)) := by
    let cX : Continuous (fun v : ℝ => (v,Y p v)) := continuous_id.prodMk (Y p).continuous
    exact hf.continuous.comp cX
  have alg (x y z i j : E) : x+z+i-(y+z+j)=x-y+(i-j) := by abel
  rw [eq y,eq z,intervalIntegral.integral_sub ((c y).intervalIntegrable (μ:=volume) 0 r) ((c z).intervalIntegrable (μ:=volume) 0 r)]
  exact alg .. 

private theorem difference_FTC (U d : ℝ → E) (c : E) (cd : Continuous d)
    (h : ∀ r∈Icc (0:ℝ) 1,U r=c+∫ v in (0:ℝ)..r,d v) (r : ℝ) (hr : r∈Icc 0 1) :
    HasDerivWithinAt U (d r) (Icc 0 1) r := by
  have deriv : HasDerivAt (fun v => ∫ u in (0:ℝ)..v,d u) (d r) r :=
    intervalIntegral.integral_hasDerivAt_right (cd.intervalIntegrable (μ:=volume) 0 r) cd.aestronglyMeasurable.stronglyMeasurableAtFilter cd.continuousAt
  exact (deriv.const_add c).hasDerivWithinAt.congr_of_mem h hr

private theorem additive_derivative_aux {f : ℝ → E → E} (hf : PersistenceField f 1)
    (w : C(I,E)) (y z : E) (r : ℝ) (hr : r∈Icc 0 1) :
    let Y := fun p : E => forcingExtension zero_le_one (persistenceSolve zero_le_one hf (ContinuousMap.const I p+w))
    HasDerivWithinAt (fun v => Y y v-Y z v) (f r (Y y r)-f r (Y z r)) (Icc 0 1) r := by
  intro Y
  have c (p : E) : Continuous (fun v => f v (Y p v)) := by
    let cX : Continuous (fun v : ℝ => (v,Y p v)) := continuous_id.prodMk (Y p).continuous
    exact hf.continuous.comp cX
  exact difference_FTC (fun v => Y y v-Y z v) (fun v => f v (Y y v)-f v (Y z v)) (y-z) ((c y).sub (c z))
    (additive_difference_aux hf w y z) r hr

theorem frozen_difference_integral (y z : E) (r : ℝ) (hr : r∈Icc 0 1) :
    let Y := frozenCurve π₀ hD hm ep e1 hab ξ
    let f := unitDrift π₀ η a b
    Y y r - Y z r=(y-z)+∫ v in (0:ℝ)..r, f v (Y y v)-f v (Y z v) := by
  unfold frozenCurve frozenSolve
  exact additive_difference_aux (unitDrift_field π₀ hD hm ep e1 hab) (sqrt (2*η) • ξ) y z r hr

theorem frozen_difference_derivative (y z : E) (r : ℝ) (hr : r∈Icc 0 1) :
    let Y := frozenCurve π₀ hD hm ep e1 hab ξ
    let f := unitDrift π₀ η a b
    HasDerivWithinAt (fun v => Y y v-Y z v) (f r (Y y r)-f r (Y z r)) (Icc 0 1) r := by
  unfold frozenCurve frozenSolve
  exact additive_derivative_aux (unitDrift_field π₀ hD hm ep e1 hab) (sqrt (2*η) • ξ) y z r hr

/-- Initial perturbations are nonexpansive for every continuous frozen forcing.
No support bound or Lipschitz estimate at spatial infinity is required. -/
theorem frozen_endpoint_contraction (y z : E) (r : ℝ) (hr : r∈Icc 0 1) :
    let Y := frozenCurve π₀ hD hm ep e1 hab ξ
    ‖Y y r-Y z r‖≤‖y-z‖ := by
  intro Y
  let U := fun v => Y y v-Y z v
  let f := unitDrift π₀ η a b
  let d := fun v => f v (Y y v)-f v (Y z v)
  have der (v : ℝ) (hv : v∈Icc 0 1) : HasDerivWithinAt U (d v) (Icc 0 1) v :=
    frozen_difference_derivative π₀ hD hm ep e1 hab ξ y z v hv
  have diss (v : ℝ) : ⟪U v,d v⟫_ℝ ≤ 0 := by
    let s := b-(b-a)*v
    let M := fun p => posteriorMean π₀ s (Y p v)
    have pos := persistence_mean_monotone π₀ (memLp_prior_of_nn_moment π₀ hm) s (Y z v) (Y y v)
    have eq : d v=(b-a) • ((-η) • U v-(1-η) • (M y-M z)) := by
      dsimp only [d,f,unitDrift,M,s,U]
      simp only [backward_drift_score,smul_sub];abel
    rw [eq,real_inner_smul_right,inner_sub_right,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
    apply mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hab)
    have pos' : 0≤⟪U v,M y-M z⟫_ℝ := pos
    nlinarith only [mul_nonneg (sub_nonneg.mpr e1) pos',mul_nonneg ep (sq_nonneg ‖U v‖)]
  have dec : AntitoneOn (fun v => ‖U v‖^2) (Icc 0 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc ..)
      (fun v hv => (der v hv).norm_sq.continuousWithinAt)
      (fun v hv => ((der v (interior_subset hv)).norm_sq).mono interior_subset)
      (fun v _ => mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0:ℝ)≤2) (diss v))
  have co := dec (left_mem_Icc.mpr zero_le_one) hr hr.1
  have init : U 0=y-z := by simpa [U] using frozen_difference_integral π₀ hD hm ep e1 hab ξ y z 0 (left_mem_Icc.mpr zero_le_one)
  change ‖U r‖^2≤‖U 0‖^2 at co
  rw [init] at co
  exact le_of_sq_le_sq co (norm_nonneg _)

end SqrtDiffusion.November.CorrectedDriver
