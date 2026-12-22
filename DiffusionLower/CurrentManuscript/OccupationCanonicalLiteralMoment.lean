import DiffusionLower.CurrentManuscript.OccupationCanonicalEnergy
import DiffusionLower.CurrentManuscript.OccupationLiteralRate
import DiffusionLower.CurrentManuscript.OccupationLiteralTerminalMoment

/-! The printed lambda and terminal clipped exponential moment on the actual reverse diffusion. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.November SqrtDiffusion.November.CorrectedDriver
namespace DiffusionLower.CurrentManuscript
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
set_option maxHeartbeats 900000

def occupationSourceEnergyConstant : ℝ := 10000*exp 3
def occupationSourceRateConstant : ℝ := 1/(16*(1+occupationSourceEnergyConstant))

theorem occupation_source_constant_bounds :
    1≤occupationSourceEnergyConstant ∧ 0<occupationSourceRateConstant ∧
      occupationSourceRateConstant≤1 ∧
      2*(1+occupationSourceEnergyConstant)*(occupationSourceRateConstant+occupationSourceRateConstant^2)≤1 := by
  let C := occupationSourceEnergyConstant
  let c := occupationSourceRateConstant
  have hC : 1≤C := by
    have hh : 1≤exp (3:ℝ) := one_le_exp_iff.2 (by norm_num)
    dsimp [C,occupationSourceEnergyConstant]
    nlinarith
  have hd : 0<16*(1+C) := by positivity
  have hc : 0<c := one_div_pos.2 hd
  have hc1 : c≤1 := (div_le_one hd).2 (by linarith)
  have hEq : c*(16*(1+C))=1 := div_mul_cancel₀ 1 hd.ne'
  refine ⟨hC,hc,hc1,?_⟩
  have hSq : c^2≤c := by nlinarith only [mul_nonneg hc.le (sub_nonneg.2 hc1)]
  have hh := mul_le_mul_of_nonneg_left hSq (show 0≤2*(1+C) by positivity)
  change 2*(1+C)*(c+c^2)≤1
  nlinarith only [hh,hEq]

theorem occupation_canonical_literal_moment (μ : Measure E) [IsProbabilityMeasure μ]
    {D₀ η a b δ D q : ℝ} (hD₀ : 0≤D₀)
    (hm : (∫⁻x,ENNReal.ofReal (‖x‖^2) ∂μ)≤ENNReal.ofReal D₀)
    (hη : 0<η) (hη1 : η≤1) (hab : a<b) (hδ : 0<δ) (hEnd : b≤-log δ/2)
    (hD : intrinsicDimension (Fintype.card ι) δ μ.support≤D)
    (hq : 2≤q) (hBalance : q^3≤(b-a)*D) :
    let P := (outputLaw μ a).prod (vectorPathLaw hab.le ι)
    let f := rebuiltPhysicalFields μ hD₀ hm hη.le hab.le (sqrt (1-1/64))
    let T := b-a
    let barD := 67108864*(D+q)
    let rate := occupationLiteralRate T q barD occupationSourceRateConstant
    (∫p,exp (min (rate*(∫u in (0:ℝ)..T,f.speed u p)) (3*q)) ∂P)≤2*exp (q/2) := by
  intro P f T barD rate
  let _ : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  have hs : 0<sqrt (1-(1/64:ℝ)) := sqrt_pos.2 (by norm_num)
  have hp : (sqrt (1-(1/64:ℝ)))^2=1-1/64 := sq_sqrt (by norm_num)
  have dat := rebuilt_path_data μ hD₀ hm hη.le hη1 hab.le hs hp
  have hT : 0<T := sub_pos.2 hab
  have hD1 := (one_le_intrinsicDimension (Fintype.card ι) δ μ.support).trans hD
  have hbar1 : 1≤barD := by dsimp [barD]; nlinarith
  have hbar : 0<barD := by linarith
  have hq0 : 0<q := by linarith
  have hScale : D≤barD := by dsimp [barD]; nlinarith
  obtain ⟨hC,hc,hc1,hSmall⟩ := occupation_source_constant_bounds
  have hBal : q^3≤T*barD := hBalance.trans (mul_le_mul_of_nonneg_left hScale hT.le)
  obtain ⟨hr,hRq,hRT⟩ := occupation_literal_rate_schedule hT hq0 hbar1 hc hc1 hBal
  have hMargin := occupation_literal_rate_margin hT hq0 hbar hc hC hSmall
  let W := fun u p => occupationWeight (fun v => f.speed v p) rate (3*q/2) u
  let g := fun u => ∫p,W u p ∂P
  have hEnergy u (hu : u∈Icc 0 T) :
      Integrable (fun p => ∫v in (0:ℝ)..u,W v p*(f.speed v p)^2) P ∧
      (∫p,(∫v in (0:ℝ)..u,W v p*(f.speed v p)^2) ∂P)≤
        occupationSourceEnergyConstant*barD*(g u+(1+rate^2*barD)*(∫v in (0:ℝ)..u,g v)) := by
    have hRu : rate*u≤q := (mul_le_mul_of_nonneg_left hu.2 hr.le).trans hRT
    obtain ⟨hi,hb⟩ := occupation_canonical_weighted_energy μ hD₀ hm hη hη1 hab.le hu hδ hEnd hD hq hr hRu hRq
    change Integrable (Function.uncurry (fun v p => W v p*(f.speed v p)^2))
      ((volume.restrict (Ioc 0 u)).prod P) at hi
    have hPath : Integrable (fun p => ∫v in (0:ℝ)..u,W v p*(f.speed v p)^2) P := by
      have hh := hi.integral_prod_right
      change Integrable (fun p => ∫v in Ioc 0 u,W v p*(f.speed v p)^2) P at hh
      simpa only [intervalIntegral.integral_of_le hu.1] using hh
    have hEq : (∫p,(∫v in (0:ℝ)..u,W v p*(f.speed v p)^2) ∂P)=
        ∫p,W p.1 p.2*(f.speed p.1 p.2)^2 ∂(volume.restrict (Ioc 0 u)).prod P := by
      simp only [intervalIntegral.integral_of_le hu.1]
      exact (integral_prod_symm (fun p => W p.1 p.2*(f.speed p.1 p.2)^2) hi).symm
    refine ⟨hPath,?_⟩
    rw [hEq]
    exact hb
  have hh := occupation_terminal_moment_from_energy P f.speed dat.1 dat.2.1 T q barD
    occupationSourceEnergyConstant rate hT hq hbar hr hC hMargin
    (fun u _ p => (dat.2.2.2 u p).1)
    (fun u hu => (hEnergy u hu).1) (fun u hu => (hEnergy u hu).2)
  simpa only [occupationWeight,show 2*(3*q/2)=3*q by ring] using hh

end DiffusionLower.CurrentManuscript
