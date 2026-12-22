import SqrtDiffusion.CurrentMatching.Picard.TransportScalars
import SqrtDiffusion.Predictor.NovemberSelectedPicardTail

/-! Pure finite-to-infinite Picard gates at the unchanged source exponent.
The cutoff is ceil(16*ell), with the same ell as the installed table. -/
noncomputable section
open Real
namespace SqrtDiffusion.CurrentMatching.Picard
open SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Predictor.NovemberCausal.SelectedMargins

def Parameters.momentJ (P : Parameters) : ℝ := 4*((2+2*exp 2)*(2*exp (4*P.κ/P.p)-2))
def Parameters.momentTail (P : Parameters) : ℝ := sqrt (exp (2-P.p)*((4/3:ℝ)^P.p*exp P.κ))
def Parameters.limitModulus (P : Parameters) : ℝ := (8/(1/32:ℝ)+4)*P.p*exp 1*sqrt (512*P.D)

theorem limit_moment_margins (P : Parameters) :
    (2+2*exp 2)*(2*exp (4*P.κ/P.p)-2)≤1/16 ∧
    2*P.p*(exp 1+(exp 1)^2)*P.Hmax≤(1/32:ℝ)/4 ∧
    sqrt ((exp 1)^2*((128*P.L)*P.momentJ))≤P.A/4 ∧
    (exp 1)^2*((exp 1+P.momentJ)*(128*P.L)+(2560*P.D)*P.momentTail)≤complexVelocityConstant*P.L := by
  have ha0:=P.amplitude_pos.le
  have hH0:=P.Hmax_bounds.1
  have hA0:=P.A_nonneg
  have hp0 : 0≤P.p:=by linarith [P.exponent]
  have hκ0 : 0≤P.κ:=by linarith [P.confidence]
  have hTail0 : 0≤P.momentTail:=sqrt_nonneg _
  have hL0 : 0≤P.L:=by linarith [P.level]
  have hD0 : 0≤P.D:=by linarith [P.dimension]
  have H:=small_cap (show 0≤P.κ/P.p by positivity) (by norm_num : (0:ℝ)<128) P.ratio P.ratio_amplitude
  have hJ0 : 0≤P.momentJ := by simpa only [Parameters.momentJ,mul_div_assoc] using H.2.1
  have hJ : P.momentJ≤1/4 := by simpa only [Parameters.momentJ,mul_div_assoc] using H.2.2.1
  have hJA : P.momentJ≤(P.cA/4)^2/(9*128) := by simpa only [Parameters.momentJ,mul_div_assoc] using H.2.2.2
  have he0 : 0≤exp 1:=exp_nonneg _
  have he3 : exp 1≤3:=exp_one_lt_three.le
  have he9 : (exp 1)^2≤9:=by nlinarith
  have hWT : (2560*P.D)*P.momentTail≤2560*P.L :=
    (weighted_tail (by norm_num : (0:ℝ)≤2560) P.dimension (tail_cap P.dimension hκ0 P.high_moment)).trans
      (by nlinarith [P.level])
  refine ⟨by simpa only [mul_div_assoc] using H.1,?_,?_,?_⟩
  · have H1:=mul_le_mul_of_nonneg_left P.Hmax_bounds.2 (show 0≤2*P.p*(exp 1+(exp 1)^2) by positivity)
    have H2:=(le_div_iff₀ (by positivity : 0<512*(exp 1+(exp 1)^2))).1 P.time
    nlinarith
  · apply sqrt_le_iff.mpr
    refine ⟨div_nonneg P.A_nonneg (by norm_num),?_⟩
    calc
      _≤9*((128*P.L)*P.momentJ) := mul_le_mul_of_nonneg_right he9 (by positivity)
      _≤9*((128*P.L)*((P.cA/4)^2/(9*128))) := by gcongr
      _=(P.A/4)^2 := by unfold Parameters.A; simp only [div_pow,mul_pow,sq_sqrt hL0]; ring
  · calc
      _≤9*((3+1/4)*(128*P.L)+2560*P.L) := by
        apply mul_le_mul he9 _ (by positivity) (by norm_num)
        exact add_le_add (mul_le_mul_of_nonneg_right (add_le_add he3 hJ) (by positivity)) hWT
      _≤_ := by unfold complexVelocityConstant; nlinarith

set_option maxHeartbeats 1000000 in
theorem limit_tail_margins (P : Parameters)
    (hL : P.p*P.h*P.L≤transportReserve) (hD : P.p*P.h*sqrt P.D≤transportReserve)
    {ell : ℝ} (hell : 1≤ell) (hlog : log (2+P.D)≤2*ell) :
    (complexVelocityConstant*P.L)*P.Hmax<1 ∧
    P.limitModulus*((P.A/4*P.Hmax)*
      (((complexVelocityConstant*P.L)*P.Hmax)^(Nat.ceil (16*ell))/(1-(complexVelocityConstant*P.L)*P.Hmax)))≤1 := by
  have hH0:=P.Hmax_bounds.1
  have hA0:=P.A_nonneg
  have hp : 4≤P.p:=P.exponent
  have hp0 : 0≤P.p:=by linarith
  have hL0 : 0≤P.L:=by linarith [P.level]
  have hD0 : 0≤P.D:=by linarith [P.dimension]
  have hq0 : 0≤(complexVelocityConstant*P.L)*P.Hmax := by unfold complexVelocityConstant; positivity [P.Hmax_bounds.1]
  have hStep : P.h*P.L≤1/12000000 := by
    have H:=mul_nonneg (show 0≤P.p-4 by linarith) (mul_nonneg P.step_pos.le hL0)
    unfold transportReserve at hL
    nlinarith
  have hHL:=P.time_level_cap hStep
  have hq : (complexVelocityConstant*P.L)*P.Hmax≤1/2 := by
    change (40000*P.L)*P.Hmax≤_
    change P.Hmax*P.L≤1/6000000 at hHL
    nlinarith
  have hTrace : P.p*P.Hmax*sqrt P.D≤2*transportReserve := by
    have H:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left P.Hmax_bounds.2 hp0) (sqrt_nonneg P.D)
    nlinarith
  have he : exp 1≤3:=exp_one_lt_three.le
  have hs : sqrt (512:ℝ)≤23 := (sqrt_le_iff).2 ⟨by norm_num,by norm_num⟩
  have hA : P.A/4≤3*sqrt P.D := by
    have H:=mul_le_mul_of_nonneg_right P.amplitude_small (sqrt_nonneg P.L)
    have hRoot : sqrt P.L≤3*sqrt P.D := by
      apply (sq_le_sq₀ (sqrt_nonneg _) (by positivity)).mp
      rw [sq_sqrt hL0,mul_pow,sq_sqrt hD0]
      nlinarith [P.level_dimension]
    unfold Parameters.A
    nlinarith [sqrt_nonneg P.L,sqrt_nonneg P.D]
  have hm : P.limitModulus*((P.A/4)*P.Hmax)≤(1/2)*sqrt P.D := by
    calc
      _≤(260*P.p*3*(23*sqrt P.D))*((3*sqrt P.D)*P.Hmax) := by
        unfold Parameters.limitModulus
        rw [sqrt_mul (by norm_num : (0:ℝ)≤512)]
        norm_num
        gcongr
      _=53820*(P.p*P.Hmax*sqrt P.D)*sqrt P.D := by ring
      _≤53820*(2*transportReserve)*sqrt P.D := by gcongr
      _≤_ := by unfold transportReserve; nlinarith [sqrt_nonneg P.D]
  have htail0 : 0≤((complexVelocityConstant*P.L)*P.Hmax)^(Nat.ceil (16*ell))/(1-(complexVelocityConstant*P.L)*P.Hmax) := div_nonneg (pow_nonneg hq0 _) (by linarith)
  have htail:=geometric_tail_le (Nat.ceil (16*ell)) hq0 hq
  have hCeil:=geometric_ceil_le_one hell P.dimension (by norm_num : (0:ℝ)≤1) hlog (by norm_num : (2:ℝ)+2*1≤16)
  refine ⟨hq.trans_lt (by norm_num),?_⟩
  calc
    _=(P.limitModulus*((P.A/4)*P.Hmax))*
      (((complexVelocityConstant*P.L)*P.Hmax)^(Nat.ceil (16*ell))/(1-(complexVelocityConstant*P.L)*P.Hmax)) := by ring
    _≤((1/2)*sqrt P.D)*(2*(1/2:ℝ)^(Nat.ceil (16*ell))) := by gcongr
    _=1*sqrt P.D*(1/2:ℝ)^(Nat.ceil (16*ell)) := by ring
    _≤_ := hCeil

end SqrtDiffusion.CurrentMatching.Picard
