import SqrtDiffusion.November.RebuiltPathData

open MeasureTheory ProbabilityTheory Real Set
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

def rebuiltRate (T d q : ℝ) := (1/10000000000:ℝ)*q/(sqrt (T*(q+T)*(4096*(d+q)))+q^2)

/-- Physical deterministic-time marginal, forward weighted balance and
integrated scaled Fisher comparison. Rates and all fields are fixed by the
theorem. This predicate records the outstanding physical imports. -/
structure RebuiltReverseInputs (π₀ : Measure E) [IsProbabilityMeasure π₀] {D η a b : ℝ}
    (hD : 0≤D) (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D)
    (hη : 0≤η) (hab : a≤b) (d q : ℝ) : Prop where
  channel : ∀ r ∈ Icc a b, ((outputLaw π₀ a).prod (vectorPathLaw hab ι)).map
    (fun p ↦ forcingExtension hab (reverseSolutionPath π₀ hD hm hη hab p) r)=outputLaw π₀ r
  balances : ∀ t ∈ Icc 0 (b-a), (rebuiltPhysicalFields π₀ hD hm hη hab (sqrt (1-1/64))).PrefixDynamics
    ((outputLaw π₀ a).prod (vectorPathLaw hab ι)) η (rebuiltRate (b-a) d q) q (4096*(d+q)) t

/-- Reconstructed fixed-constant terminal moment, with the missing path
suppliers exposed independently of the moment and the terminal tail. -/
theorem rebuilt_physical_terminal_moment (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D₀ η a b δ d q : ℝ} (hD₀ : 0≤D₀) (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D₀)
    (hη : 0≤η) (hη1 : η≤1) (hab : a<b) (hδ : 0<δ) (endTime : b≤-log δ/2)
    (hd : intrinsicDimension (Fintype.card ι) δ π₀.support≤d) (hq : 2≤q)
    (physical : RebuiltReverseInputs π₀ hD₀ hm hη hab.le d q) :
    let P := (outputLaw π₀ a).prod (vectorPathLaw hab.le ι)
    let T := b-a
    let f := rebuiltPhysicalFields π₀ hD₀ hm hη hab.le (sqrt (1-1/64))
    (∫ p,f.weight (rebuiltRate T d q) q T p ∂P)≤2*exp (q/2) := by
  intro P T f
  let D := 4096*(d+q)
  let c := (1/10000000000:ℝ)
  let rate := rebuiltRate T d q
  let s := sqrt (1-(1/64:ℝ))
  have hs : 0<s := sqrt_pos.mpr (by norm_num)
  have prec : s^2=1-(1/64:ℝ) := sq_sqrt (by norm_num)
  have ht : 0<T := sub_pos.mpr hab
  have d1 := (one_le_intrinsicDimension (Fintype.card ι) δ π₀.support).trans hd
  have D1 : 1≤D := by dsimp only [D];linarith
  have qp : 0<q := by linarith
  have R : 0<sqrt (T*(q+T)*D)+q^2 := by positivity
  have eq : rate=c*q/(sqrt (T*(q+T)*D)+q^2) := rfl
  have hr : 0<rate := eq ▸ div_pos (mul_pos (by norm_num [c]) qp) R
  have small : rate*q≤1 := by
    rw [eq,div_mul_eq_mul_div,div_le_iff₀ R,one_mul]
    dsimp only [c]
    nlinarith only [sq_nonneg q,sqrt_nonneg (T*(q+T)*D)]
  have dat := rebuilt_path_data π₀ hD₀ hm hη hη1 hab.le hs prec
  have pref t (ht' : t∈Icc 0 T) := rebuilt_prefix_from_dynamics P f hr qp.le D1 ht'.1 small
    dat.1 dat.2.1 dat.2.2.1 (fun r _ p ↦ dat.2.2.2 r p)
    (fun r h ↦ by
      have mem : r∈Icc 0 T := ⟨h.1,h.2.trans ht'.2⟩
      have tim : a+r ∈ Icc a b := by change r∈Icc 0 (b-a) at mem; constructor <;> linarith only [mem.1,mem.2]
      exact rebuilt_path_budget π₀ hD₀ hm hη hη1 hab.le hs prec hδ endTime hd qp.le hr.le r mem (physical.channel _ tim))
    (physical.balances t ht')
  apply terminal_clipped_moment_of_weighted_covariance P f.speed dat.1 dat.2.1
    T q D c 200000000 ht hq (lt_of_lt_of_le zero_lt_one D1) (by norm_num [c]) (by norm_num)
    (by norm_num [c]) (fun r _ p ↦ (dat.2.2.2 r p).1)
  · exact fun t h ↦ (pref t h).1
  · exact fun t h ↦ (pref t h).2

/-- The general historical occupation threshold on exactly the original
clock and path, for 0 ≤ η ≤ 1, with physical imports recorded as hypotheses. -/
theorem rebuilt_physical_occupation_tail (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D₀ η a b δ d q : ℝ} (hD₀ : 0≤D₀) (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D₀)
    (hη : 0≤η) (hη1 : η≤1) (hab : a<b) (hδ : 0<δ) (endTime : b≤-log δ/2)
    (hd : intrinsicDimension (Fintype.card ι) δ π₀.support≤d) (hq : 2≤q)
    (physical : RebuiltReverseInputs π₀ hD₀ hm hη hab.le d q) :
    let P := (outputLaw π₀ a).prod (vectorPathLaw hab.le ι)
    let Z := fun r p ↦ forcingExtension hab.le (reverseSolutionPath π₀ hD₀ hm hη hab.le p) r
    let T := b-a
    P.real {p | 2560000000000*(sqrt (T*(q+T)*d)+T*sqrt q+q^2)≤
      ∫ r in a..b,sqrt (covarianceEnergy π₀ r (Z r p))}≤exp (-q) := by
  intro P Z T
  let s := sqrt (1-(1/64:ℝ))
  let f := rebuiltPhysicalFields π₀ hD₀ hm hη hab.le s
  let S := fun p ↦ ∫ r in 0..T,f.speed r p
  have d1 := (one_le_intrinsicDimension (Fintype.card ι) δ π₀.support).trans hd
  have dat := rebuilt_path_data π₀ hD₀ hm hη hη1 hab.le (s := s) (sqrt_pos.mpr (by norm_num)) (sq_sqrt (by norm_num))
  have mom := rebuilt_physical_terminal_moment π₀ hD₀ hm hη hη1 hab hδ endTime hd hq physical
  have out := occupation_tail_from_weighted_moment P S (measurable_covariance_occupation f.speed dat.1 T)
    T d q 4096 (1/10000000000) (sub_pos.mpr hab) (zero_le_one.trans d1) hq (by norm_num) (by norm_num) mom
  have clk p : S p=∫ r in a..b,sqrt (covarianceEnergy π₀ r (Z r p)) := by
    change (∫ x in 0..(b-a),sqrt (covarianceEnergy π₀ (a+x) (Z (a+x) p)))=_
    simpa only [add_zero,add_sub_cancel] using (intervalIntegral.integral_comp_add_left
      (a := (0:ℝ)) (b := b-a) (fun r ↦ sqrt (covarianceEnergy π₀ r (Z r p))) a)
  have C : 4*sqrt 4096/(1/10000000000:ℝ)=2560000000000 := by rw [show (4096:ℝ)=64^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤64)];norm_num
  simpa only [C,clk] using out

end SqrtDiffusion.November
