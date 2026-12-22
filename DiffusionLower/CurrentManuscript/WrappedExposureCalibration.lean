import DiffusionLower.CurrentManuscript.WrappedSmoothingGeometry

/-! Exponentially many labels make the exact offline exposure fraction arbitrarily small. -/
noncomputable section
open Real Filter
open scoped Topology
namespace DiffusionLower.CurrentManuscript
open Revision20261203
set_option maxHeartbeats 600000

theorem current_wrapped_exposure_budget {γ η : ℝ} (hγ : 0<γ) (hη : 0<η) :
    ∀ᶠ d : ℕ in atTop,
      2*exp (γ/256*(d:ℝ))≤η*(wrappedGlobalLabelCount γ (d/32):ℝ) := by
  have hExp : Tendsto (fun d : ℕ => exp (γ/256*(d:ℝ))) atTop atTop :=
    tendsto_exp_atTop.comp (((tendsto_const_mul_atTop_of_pos (by positivity : 0<γ/256)).2
      tendsto_id).comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have hR : Tendsto (fun d : ℕ => d/32) atTop atTop := Nat.tendsto_div_const_atTop (by norm_num)
  filter_upwards [hExp.eventually (eventually_ge_atTop (4/η)),
    hR.eventually (wrapped_global_labelCount_budgets hγ),eventually_ge_atTop (64:ℕ)]
    with d hBig hFloor hD
  let r := d/32
  have hDN : d≤r*32+31 := by dsimp [r]; omega
  have hDR : (d:ℝ)≤r*32+31 := by exact_mod_cast hDN
  have hd64 : (64:ℝ)≤d := by exact_mod_cast hD
  have hr : (d:ℝ)/64≤r := by linarith
  have hA : γ/256*(d:ℝ)+γ/256*d≤γ*r := by
    nlinarith [mul_le_mul_of_nonneg_left hr hγ.le]
  have hE : (4/η)*exp (γ/256*(d:ℝ))≤exp (γ*r) := by
    calc
      _ ≤ exp (γ/256*(d:ℝ))*exp (γ/256*d) :=
        mul_le_mul_of_nonneg_right hBig (exp_nonneg _)
      _ ≤ _ := by rw [← exp_add]; exact exp_le_exp.2 hA
  have hF := mul_le_mul_of_nonneg_left hFloor.2.1 hη.le
  have hG := mul_le_mul_of_nonneg_left hE hη.le
  have hId : η*((4/η)*exp (γ/256*(d:ℝ)))=4*exp (γ/256*d) := by field_simp
  rw [hId] at hG
  change 2*exp (γ/256*(d:ℝ))≤η*(wrappedGlobalLabelCount γ r:ℝ)
  nlinarith

end DiffusionLower.CurrentManuscript
