import SqrtDiffusion.November.PersistenceSignedJensen
open MeasureTheory ProbabilityTheory Real Set SqrtDiffusion.Channel
open scoped ENNReal InnerProductSpace
set_option maxHeartbeats 900000
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

def transportDivergenceTerm (s : ℝ) (b : E) (tr : ℝ) (z x : E) : ℝ := ⟪z-exp s • x,b⟫_ℝ-tr

theorem transport_conditional_signed_pair (π₀ : Measure E) [IsProbabilityMeasure π₀]
    (s a c : ℝ) {p : ℝ} (hp : 0≤p) (z b : E) (tr : ℝ) :
    let W := startCornerSigned π₀ s a c z
    let V := transportDivergenceTerm s b tr z
    let ν := posterior π₀ s z
    (∫⁻ x,ENNReal.ofReal (exp (p*(W x+⟪posteriorFluctuation π₀ s z x,b⟫_ℝ))) ∂ν)≤
      (∫⁻ x,ENNReal.ofReal (exp ((2*p)*(W x+V x))) ∂ν)+
      ∫⁻ x,ENNReal.ofReal (exp ((2*p)*(W x-V x))) ∂ν := by
  intro W V ν
  let U := posteriorFluctuation π₀ s z
  let r := z-posteriorMean π₀ s z
  have iu : Integrable U ν := (memLp_posteriorFluctuation π₀ s z 2).integrable (by norm_num)
  have id x : V x=(⟪r,b⟫_ℝ-tr)-⟪b,U x⟫_ℝ := by
    have row : z-exp s • x=r-U x := by dsimp [r,U,posteriorFluctuation];abel
    dsimp only [V,transportDivergenceTerm];rw [row,inner_sub_left,real_inner_comm (U x) b];ring
  have veq : V=fun x => (⟪r,b⟫_ℝ-tr)-⟪b,U x⟫_ℝ := funext id
  have iV : Integrable V ν := veq ▸ (integrable_const _).sub (iu.const_inner b)
  obtain ⟨iW,mW⟩ := transport_frozen_center π₀ s a c z
  have imm : (∫ x,W x+V x ∂ν)=⟪r,b⟫_ℝ-tr := by
    rw [integral_add iW iV,mW,zero_add,veq,integral_sub (integrable_const _) (iu.const_inner b),integral_inner iu]
    rw [show (∫ x,U x ∂ν)=0 from integral_posteriorFluctuation π₀ s z];simp
  have ms : Measurable W := by
    convert (measurable_startCorner π₀ s a c).comp (show Measurable (fun x : E => (z,x)) by fun_prop) using 1
    rfl
  have mV : Measurable V := by change Measurable (fun x : E => ⟪z-exp s • x,b⟫_ℝ-tr);fun_prop
  have j := transport_shift_jensen ν hp (fun x => W x+V x) (fun x => W x-V x) (iW.add iV) (ms.add mV)
  rw [imm] at j
  have eq x : (⟪r,b⟫_ℝ-tr)+(W x-V x)=W x+⟪U x,b⟫_ℝ := by rw [id,real_inner_comm (U x) b];ring
  simpa only [eq] using j

/-- The projected complex displacement for a choice of sign in
Re B ± Im B, expressed in real coordinates. -/
def transportSignedField (t : ℂ) (σ : ℝ) (d : E×E) : E :=
  ((Complex.exp t).re+σ*(Complex.exp t).im) • d.1+(-(Complex.exp t).im+σ*(Complex.exp t).re) • d.2

theorem transport_moving_exponent (π₀ : Measure E) [IsProbabilityMeasure π₀] (s : ℝ)
    (z x : E) (t : ℂ) (σ : ℝ) (d : E×E) :
    let a := transportSign σ (Complex.exp t-1)
    let c := -transportSign σ ((Complex.exp t-1)^2)/2
    transportSign σ (startPicardExponent π₀ s z t d x)=startCornerSigned π₀ s a c z x+
      ⟪posteriorFluctuation π₀ s z x,transportSignedField t σ d⟫_ℝ := by
  intro a c
  let U := posteriorFluctuation π₀ s z x
  have e0 : transportSign σ (startPicardExponent π₀ s z t 0 x)=startCornerSigned π₀ s a c z x :=
    transport_zero_exponent π₀ s z x t σ
  rw [←e0]
  let B := Complex.exp t*((⟪d.1,U⟫_ℝ:ℂ)+Complex.I*(⟪d.2,U⟫_ℝ:ℂ))
  have e : startPicardExponent π₀ s z t d x=startPicardExponent π₀ s z t 0 x+B := by
    dsimp only [startPicardExponent,B,U];simp;ring
  rw [e]
  change _=_+⟪U,transportSignedField t σ d⟫_ℝ
  simp only [transportSign,Complex.add_re,Complex.add_im,transportSignedField,inner_add_right,real_inner_smul_right]
  simp [B,Complex.mul_re,Complex.mul_im,real_inner_comm U];ring
end SqrtDiffusion.November
