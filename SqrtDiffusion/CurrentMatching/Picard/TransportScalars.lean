import SqrtDiffusion.CurrentMatching.Picard.Iterates

/-! Explicit absolute reserves for the deterministic-time transport bound.
All products use the same source exponent p and the installed h,L,D. -/
noncomputable section
open Real
namespace SqrtDiffusion.CurrentMatching.Picard

def transportReserve : ℝ := 1/1000000000000

def Parameters.Hmax (P : Parameters) : ℝ := P.h+2*P.γ*(P.h+P.τ)
def Parameters.transportJ (P : Parameters) : ℝ :=
  (4*P.p)*P.Hmax*(4*(128*P.L)+2*exp 1*(iterationConstant*P.L))
def Parameters.transportW (P : Parameters) : ℝ := (4*(4*P.p)+16*(4*P.p)^2)*P.Hmax^2
def Parameters.transportB (P : Parameters) : ℝ :=
  4*(4*P.p)*P.Hmax^2*(512*P.D)+(4*P.p)^2*(2*exp 1*((P.A/4)*P.Hmax))^2+
    6*P.transportJ^2+P.transportW*(512*P.D)/(1/32)

theorem Parameters.Hmax_bounds (P : Parameters) : 0≤P.Hmax ∧ P.Hmax≤2*P.h := by
  have hh:=P.step_pos
  have hg:=P.taper_pos
  have ht:=P.origin_pos
  have H := mul_le_mul_of_nonneg_left (add_le_add_left P.origin_small P.h) (show 0≤2*P.γ by positivity)
  have G := mul_le_mul_of_nonneg_right P.taper_small hh.le
  constructor
  · unfold Parameters.Hmax; positivity
  · unfold Parameters.Hmax; nlinarith

set_option maxHeartbeats 1000000 in
theorem transport_scalar_margins (P : Parameters) (hAmp : P.cA≤1/128)
    (hL : P.p*P.h*P.L≤transportReserve) (hD : P.p*P.h*sqrt P.D≤transportReserve) :
    (4*P.p)*(2*exp 1)*((iterationConstant*P.L)*P.Hmax)≤1/2 ∧
    4*exp 1*(P.A/4)≤(1/2)*(sqrt P.L)/15 ∧
    P.transportJ≤1/5 ∧ P.transportW≤1/32 ∧ P.transportB≤1 := by
  have hp : 4≤P.p:=P.exponent
  have hp0 : 0≤P.p:=by linarith
  have hLevel : 1≤P.L:=P.level
  have hDim : 1≤P.D:=P.dimension
  have hL0 : 0≤P.L:=by linarith
  have hD0 : 0≤P.D:=by linarith
  have hH0 := P.Hmax_bounds.1
  have hH := P.Hmax_bounds.2
  have he0 : 0≤exp 1:=exp_nonneg _
  have he3 : exp 1≤3:=exp_one_lt_three.le
  have he9 : (exp 1)^2≤9:=by nlinarith
  let x := P.p*P.Hmax
  have hx0 : 0≤x:=mul_nonneg hp0 hH0
  have hq : x*P.L≤2*transportReserve := by
    have H:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH hp0) hL0
    dsimp [x]
    nlinarith
  have hr : x*sqrt P.D≤2*transportReserve := by
    have H:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH hp0) (sqrt_nonneg P.D)
    dsimp [x]
    nlinarith
  have hx : x≤2*transportReserve := by nlinarith
  have hxD : x^2*P.D≤(2*transportReserve)^2 := by
    have H:=pow_le_pow_left₀ (mul_nonneg hx0 (sqrt_nonneg _)) hr 2
    simpa only [mul_pow,sq_sqrt hD0] using H
  have hxSq : x^2≤(2*transportReserve)^2 := pow_le_pow_left₀ hx0 hx 2
  have hJ0 : 0≤P.transportJ := by unfold Parameters.transportJ iterationConstant; positivity
  have hJ : P.transportJ≤1/1000 := by
    have H:=mul_le_mul_of_nonneg_right he3 (show 0≤8*x*iterationConstant*P.L by unfold iterationConstant; positivity)
    have hId : P.transportJ=2048*(x*P.L)+8*exp 1*iterationConstant*(x*P.L) := by
      unfold Parameters.transportJ x
      ring
    rw [hId]
    unfold iterationConstant transportReserve at *
    nlinarith
  have hw : P.transportW≤260*x^2 := by
    have H:=mul_nonneg (show 0≤P.p*(P.p-4) by positivity) (sq_nonneg P.Hmax)
    unfold Parameters.transportW x
    nlinarith
  have hwD : P.transportW*P.D≤260*(x^2*P.D) := by
    have H:=mul_le_mul_of_nonneg_right hw hD0
    nlinarith
  have hA : (P.A/4)^2≤8*P.D := by
    have H:=mul_le_mul_of_nonneg_right (show P.cA^2≤1 by nlinarith [P.amplitude_pos,P.amplitude_small]) hL0
    unfold Parameters.A
    rw [div_pow,mul_pow,sq_sqrt hL0]
    nlinarith [P.level_dimension]
  have hTerm1 : 4*(4*P.p)*P.Hmax^2*(512*P.D)≤2048*(x^2*P.D) := by
    have H:=mul_nonneg (show 0≤P.p*(P.p-4) by positivity) (mul_nonneg (sq_nonneg P.Hmax) hD0)
    dsimp [x]
    nlinarith
  have hTerm2 : (4*P.p)^2*(2*exp 1*((P.A/4)*P.Hmax))^2≤4608*(x^2*P.D) := by
    calc
      _=64*(exp 1)^2*x^2*(P.A/4)^2 := by dsimp [x]; ring
      _≤64*9*x^2*(8*P.D) := by gcongr
      _=_ := by ring
  have hTerm4 : P.transportW*(512*P.D)/(1/32)≤4259840*(x^2*P.D) := by nlinarith [hwD]
  refine ⟨?_,?_,hJ.trans (by norm_num),?_,?_⟩
  · have H:=mul_le_mul_of_nonneg_right he3 (show 0≤8*iterationConstant*(x*P.L) by unfold iterationConstant; positivity)
    have hId : (4*P.p)*(2*exp 1)*((iterationConstant*P.L)*P.Hmax)=8*exp 1*iterationConstant*(x*P.L) := by dsimp [x]; ring
    rw [hId]
    unfold iterationConstant transportReserve at *
    nlinarith
  · have H:=mul_le_mul he3 hAmp P.amplitude_pos.le (by norm_num : (0:ℝ)≤3)
    have H':=mul_le_mul_of_nonneg_right H (sqrt_nonneg P.L)
    unfold Parameters.A
    nlinarith [sqrt_nonneg P.L]
  · unfold transportReserve at hxSq
    nlinarith
  · have hJsq : P.transportJ^2≤(1/1000:ℝ)^2 := pow_le_pow_left₀ hJ0 hJ 2
    unfold Parameters.transportB transportReserve at *
    nlinarith only [hTerm1,hTerm2,hTerm4,hJsq,hxD]

end SqrtDiffusion.CurrentMatching.Picard
