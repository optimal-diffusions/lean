import SqrtDiffusion.November.CorrectedDriverFrozenDirection

set_option warningAsError true
set_option maxHeartbeats 1000000
open MeasureTheory ProbabilityTheory Real Set Filter Metric
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal Topology unitInterval InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November.CorrectedDriver
variable {ι : Type*} [Fintype ι] {a b D η : ℝ}
local notation "E" => EuclideanSpace ℝ ι
variable (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]
variable (hD : 0≤D) (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D)
  (ep : 0≤η) (e1 : η≤1) (hab : a≤b)

def frozenWeightMass (p : E × C(I,E)) := unitMass π₀ a b (frozenSolve π₀ hD hm ep e1 hab p.1 p.2)

theorem frozenWeightMass_measurable : Measurable (frozenWeightMass π₀ hD hm ep e1 hab) :=
  (unitMass_continuous π₀ (memLp_prior_of_nn_moment π₀ hm) a b).measurable.comp (frozenSolve_measurable π₀ hD hm ep e1 hab)

def frozenDirectionalMass (p : E × C(I,E)) (v : E) : ℝ :=
  let Y := frozenCurve π₀ hD hm ep e1 hab p.2
  (b-a)*∫ r : I,occupationSpeedDirection π₀ (b-(b-a)*r.val) (Y p.1 r)
    (fderiv ℝ (fun y => Y y r) p.1 v) ∂unitClockMeasure

theorem frozenDirectionalMass_measurable (v : E) :
    Measurable (fun p => frozenDirectionalMass π₀ hD hm ep e1 hab p v) := by
  let S := frozenWeightMass π₀ hD hm ep e1 hab
  let W := fun p => frozenDirectionalMass π₀ hD hm ep e1 hab p v
  let h := fun n : ℕ => 1/((n:ℝ)+1)
  let F := fun n (p : E × C(I,E)) => (h n)⁻¹ • (S (p.1+(h n) • v,p.2)-S p)
  have ms : Measurable S := frozenWeightMass_measurable π₀ hD hm ep e1 hab
  have mf (n : ℕ) : Measurable (F n) := by
    let shift := fun p : E × C(I,E) => (p.1+(h n) • v,p.2)
    have mshift : Measurable shift := (measurable_fst.add (measurable_const (a:=(h n) • v))).prodMk measurable_snd
    change Measurable ((h n)⁻¹ • ((S ∘ shift)-S))
    exact ((ms.comp mshift).sub ms).const_smul ((h n)⁻¹)
  have lim : Tendsto h atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall fun n => by change 0<1/((n:ℝ)+1);positivity⟩
  apply measurable_of_tendsto_metrizable mf
  apply tendsto_pi_nhds.mpr
  intro p
  have der : HasDerivAt (fun k : ℝ => S (p.1+k • v,p.2)) (W p) 0 := (frozen_unitMass_direction π₀ hD hm ep e1 hab p.2 p.1 v).2
  simpa only [Function.comp_def,zero_add,zero_smul,add_zero,F] using der.tendsto_slope_zero_right.comp lim

/-- Canonical spatial covector for the corrected-noise occupation clock. -/
def frozenPrefixCovector (p : E × C(I,E)) : E :=
  let e := EuclideanSpace.basisFun ι ℝ
  e.repr.symm (WithLp.toLp 2 (fun i => frozenDirectionalMass π₀ hD hm ep e1 hab p (e i)))

theorem frozenPrefixCovector_measurable : Measurable (frozenPrefixCovector π₀ hD hm ep e1 hab) := by
  let e := EuclideanSpace.basisFun ι ℝ
  apply e.repr.symm.continuous.measurable.comp
  apply (MeasurableEquiv.toLp 2 _).measurable.comp
  exact Measurable.of_eval fun i => frozenDirectionalMass_measurable π₀ hD hm ep e1 hab (e i)

theorem frozenPrefixCovector_basis (ξ : C(unitInterval, EuclideanSpace ℝ ι)) (z : E) (i : ι) :
    let e := EuclideanSpace.basisFun ι ℝ
    HasLineDerivAt ℝ (fun y => frozenWeightMass π₀ hD hm ep e1 hab (y,ξ))
      ⟪frozenPrefixCovector π₀ hD hm ep e1 hab (z,ξ),e i⟫_ℝ z (e i) := by
  intro e
  rw [real_inner_comm,← e.repr_apply_apply]
  unfold frozenPrefixCovector
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact (frozen_unitMass_direction π₀ hD hm ep e1 hab ξ z (e i)).2

end SqrtDiffusion.November.CorrectedDriver
