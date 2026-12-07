import SqrtDiffusion.November.RebuiltSamplerTail
import SqrtDiffusion.November.RebuiltPathIntegrability

open MeasureTheory ProbabilityTheory Real Set
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Only the two identities for the given physical prefix. All absolute
integrability requirements are separately proved on any path with the channel marginals. -/
structure RebuiltOccupationFields.PrefixIdentities {Ω : Type*} [MeasurableSpace Ω]
    (f : RebuiltOccupationFields Ω) (P : Measure Ω) (η rate q D t : ℝ) : Prop where
  forward : (∫ y,Function.uncurry (f.drift rate q) y ∂(volume.restrict (Ioc 0 t)).prod P) =
    (∫ p,f.weight rate q t p*f.potential t p ∂P) - ∫ p,f.weight rate q 0 p*f.potential 0 p ∂P
  frozen : (1-η)^2*(∫ y,f.weight rate q y.1 y.2*(f.speed y.1 y.2)^2 ∂(volume.restrict (Ioc 0 t)).prod P)/2-
    3*rate*q*D*(∫ p,f.weight rate q t p ∂P)/8 ≤
    (1-η)^2*(∫ y,f.weight rate q y.1 y.2*f.fisher y.1 y.2 ∂(volume.restrict (Ioc 0 t)).prod P)

/-- Every side condition in the audited frozen Fisher theorem, including
its quantitative Gaussian tail condition, holds at the reconstructed rate. -/
theorem rebuilt_frozen_side_conditions (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {a b δ d q t : ℝ} (hab : a<b) (hδ : 0<δ) (endTime : b≤-log δ/2)
    (hd : intrinsicDimension (Fintype.card ι) δ π₀.support≤d) (hq : 2≤q) (ht : t∈Icc 0 (b-a)) :
    let D := 4096*(d+q)
    let rate := rebuiltRate (b-a) d q
    1≤D ∧ 0<rate ∧ rate*q≤1 ∧ rate*t≤q ∧
    ∀ r∈Icc a (a+t),exp (2*q)*(∫ z,physicalGammaTail π₀ D r z ∂outputLaw π₀ r)≤1 := by
  intro D rate
  let T := b-a
  have tp : 0<T := sub_pos.mpr hab
  have d1 := (one_le_intrinsicDimension (Fintype.card ι) δ π₀.support).trans hd
  have big : 1≤D := by dsimp only [D];linarith only [d1,hq]
  have qp : 0<q := by linarith only [hq]
  have den : 0<sqrt (T*(q+T)*D)+q^2 := by positivity
  have eq : rate=(1/10000000000:ℝ)*q/(sqrt (T*(q+T)*D)+q^2) := rfl
  have rp : 0<rate := eq ▸ div_pos (mul_pos (by norm_num) qp) den
  refine ⟨big,rp,?_,?_,?_⟩
  · rw [eq,div_mul_eq_mul_div,div_le_iff₀ den,one_mul]
    nlinarith only [sq_nonneg q,sqrt_nonneg (T*(q+T)*D)]
  · have root : T≤sqrt (T*(q+T)*D) := Real.le_sqrt_of_sq_le (by
      nlinarith only [mul_le_mul_of_nonneg_left big (mul_nonneg tp.le (add_nonneg qp.le tp.le)),mul_nonneg tp.le qp.le])
    apply (mul_le_mul_of_nonneg_left ht.2 rp.le).trans
    change rate*T≤q
    rw [eq,div_mul_eq_mul_div,div_le_iff₀ den]
    nlinarith only [mul_le_mul_of_nonneg_left root qp.le,mul_nonneg qp.le tp.le,mul_nonneg qp.le (sq_nonneg q)]
  · intro r mem
    have bound : r≤b := by linarith only [ht.2,mem.2]
    exact rebuilt_intrinsic_gamma_tail π₀ hδ (bound.trans endTime) hd qp.le

/-- The actual physical occupation theorem with precisely its remaining
channel marginal, forward product balance, and scaled frozen Fisher bound. -/
theorem rebuilt_occupation_of_identities (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D₀ η a b δ d q : ℝ} (hD₀ : 0≤D₀) (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D₀)
    (hη : 0≤η) (hη1 : η≤1) (hab : a<b) (hδ : 0<δ) (endTime : b≤-log δ/2)
    (hd : intrinsicDimension (Fintype.card ι) δ π₀.support≤d) (hq : 2≤q) :
    let P := (outputLaw π₀ a).prod (vectorPathLaw hab.le ι)
    let Z := fun r p ↦ forcingExtension hab.le (reverseSolutionPath π₀ hD₀ hm hη hab.le p) r
    let T := b-a
    let f := rebuiltPhysicalFields π₀ hD₀ hm hη hab.le (sqrt (1-1/64))
    (∀ r ∈ Icc a b,P.map (Z r)=outputLaw π₀ r) →
    (∀ t ∈ Icc 0 T,f.PrefixIdentities P η (rebuiltRate T d q) q (4096*(d+q)) t) →
    P.real {p | 2560000000000*(sqrt (T*(q+T)*d)+T*sqrt q+q^2)≤
      ∫ r in a..b,sqrt (covarianceEnergy π₀ r (Z r p))}≤exp (-q) := by
  intro P Z T f laws ids
  have d1 := (one_le_intrinsicDimension (Fintype.card ι) δ π₀.support).trans hd
  have qp : 0≤q := by linarith only [hq]
  have rp : 0≤rebuiltRate T d q := by unfold rebuiltRate;positivity
  apply rebuilt_physical_occupation_tail π₀ hD₀ hm hη hη1 hab hδ endTime hd hq
  refine ⟨laws,fun t mem ↦ ?_⟩
  have i := rebuilt_prefix_integrability π₀ hD₀ hm hη hη1 hab.le (sqrt_pos.mpr (by norm_num : (0:ℝ)<1-1/64))
    (sq_sqrt (by norm_num)) hδ endTime hd qp rp mem laws
  exact ⟨i.1,i.2,(ids t mem).forward,(ids t mem).frozen⟩

end SqrtDiffusion.November
