import SqrtDiffusion.November.PersistencePhysicalPairOdds
open MeasureTheory Real Set SqrtDiffusion.Channel
open scoped InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Exact change of starting posterior at every real comparison point,
including elapsed time zero. -/
theorem persistence_real_flow_tilt (π₀ : Measure E) [IsProbabilityMeasure π₀] (s τ : ℝ)
    (z d : E) :
    let b := exp τ
    let m := posteriorMean π₀ s z
    let y := z+(b-1) • m+d
    let B := fun x => startPicardExponent π₀ s z (τ:ℂ) (d,0) x
    (∀ x,B x=((B x).re:ℂ)) ∧ posterior π₀ (s+τ) y=(posterior π₀ s z).tilted (fun x => (B x).re) := by
  intro b m y B
  let C := operatorTrace (posteriorCovariance π₀ s z)
  let U := posteriorFluctuation π₀ s z
  let W := fun x => (b-1)*⟪z-m,U x⟫_ℝ+b*⟪d,U x⟫_ℝ-(b^2-1)/2*(‖U x‖^2-C)
  have eq x : B x=(W x:ℂ) := by
    dsimp only [B,W,startPicardExponent,b,m,U,C]
    rw [show (2:ℂ)*(τ:ℂ)=((2*τ:ℝ):ℂ) by push_cast;ring,←Complex.ofReal_exp,←Complex.ofReal_exp,two_mul,exp_add]
    push_cast
    simp [pow_two]
  have re x : (B x).re=W x := by rw [eq];rfl
  refine ⟨fun x => by rw [eq];rfl,?_⟩
  simp_rw [re]
  let old := fun v : E => -‖z-exp s • v‖^2/2
  let new := fun v : E => -‖y-exp (s+τ) • v‖^2/2
  let c := old 0+W 0-new 0
  have obs (X : E) : ⟪y,X⟫_ℝ=⟪z,X⟫_ℝ+(b-1)*⟪m,X⟫_ℝ+⟪d,X⟫_ℝ := by
    dsimp only [y];simp only [inner_add_left,real_inner_smul_left]
  have odds : old+W=new+(fun _ => c) := by
    funext v
    let Y := exp s • v
    have sc : exp (s+τ) • v=b • Y := by dsimp only [Y,b];rw [exp_add,smul_smul,mul_comm]
    change old v+W v=new v+(old 0+W 0-new 0)
    dsimp only [old,new,W,U,posteriorFluctuation]
    simp only [sc,smul_zero,sub_zero,zero_sub,norm_neg,inner_neg_right,
      norm_sub_sq_real,inner_sub_left,inner_sub_right,real_inner_smul_right,norm_smul,
      mul_pow]
    dsimp only [Y,m] at obs ⊢
    simp only [real_inner_smul_left,real_inner_smul_right,real_inner_comm v (posteriorMean π₀ s z),
      Real.norm_eq_abs,sq_abs,norm_smul,mul_pow] at *
    rw [obs,real_inner_comm (posteriorMean π₀ s z) v]
    ring
  have io : Integrable (fun x => exp (old x)) π₀ := integrable_quadraticWeight π₀ _ _
  have ine : Integrable (fun x => exp (new x)) π₀ := integrable_quadraticWeight π₀ _ _
  let : IsProbabilityMeasure (π₀.tilted new) := isProbabilityMeasure_tilted ine
  change π₀.tilted new=(π₀.tilted old).tilted W
  rw [tilted_tilted io,odds,←tilted_tilted ine,tilted_const]
end SqrtDiffusion.November
