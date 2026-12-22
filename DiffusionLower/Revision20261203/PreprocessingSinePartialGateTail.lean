import DiffusionLower.Revision20261203.PreprocessingSineScalarCalibration

/-! Complete the low-time scalar comparison: an intermediate spatial
gate can suppress only bridge mass that crossed its half-gap. -/

open MeasureTheory ProbabilityTheory Set Real
open scoped BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2000000

variable {r k : ℕ}

theorem actual_sine_partial_gate_loss {h t : ℝ} (hh : 0<h) (ht : 0<t) (z : Euc r) :
    (1-sineWireGate h t (trueOrthant z) z)*physicalBridgeOrthantWeight h t (trueOrthant z) z ≤
      2*(r:ℝ)*exp (-h^2/(8*t)) := by
  let j := trueOrthant z
  let q := sineWireGate h t j z
  have hq : q∈Icc (0:ℝ) 1 := ⟨orthantMask_nonneg _ _ _,orthantMask_le_one _ _ _⟩
  by_cases hOne : q=1
  · change (1-q)*_≤_
    rw [hOne,sub_self,zero_mul]
    positivity
  have hGt : q<1 := lt_of_le_of_ne hq.2 hOne
  let σ := sqrt (t/(1+t))
  let G := stdGaussian (Euc r)
  let y : Euc r → Euc r := fun g => (1/(1+t)) • z+σ • g
  let E := {g : Euc r | ∃ i : Fin r, h/(2*σ)≤|g i|}
  have hs : 0<t/(1+t) := by positivity
  have hσ : 0<σ := sqrt_pos.2 hs
  have hEta : t/(1+t)≤t := div_le_self ht.le (by linarith only [ht])
  have hE : MeasurableSet E := by
    have he : E=⋃ i : Fin r, {g : Euc r | h/(2*σ)≤|g i|} := by ext g; simp [E]
    rw [he]
    exact MeasurableSet.iUnion (fun _ => measurableSet_le measurable_const (by fun_prop))
  have hy : Measurable y := by unfold y; fun_prop
  have hf : Measurable (fun g => orthantMask h j (y g)) := (orthantMask_measurable h j).comp hy
  have hI : Integrable (fun g => orthantMask h j (y g)) G := by
    refine (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall (fun g => ?_))
    change ‖orthantMask h j (y g)‖≤1
    rw [Real.norm_eq_abs,abs_of_nonneg (orthantMask_nonneg _ _ _)]
    exact orthantMask_le_one _ _ _
  have hPoint (g : Euc r) : orthantMask h j (y g)≤E.indicator (fun _ => (1:ℝ)) g := by
    by_cases hg : g∈E
    · rw [indicator_of_mem hg]
      exact orthantMask_le_one _ _ _
    · rw [indicator_of_notMem hg]
      apply le_of_not_gt
      intro hMask
      exact hg (sineWireGate_small_mean_requires_half_gap hh ht.le hσ z g hGt hMask)
  have H := integral_mono hI ((integrable_const (1:ℝ)).indicator hE) hPoint
  rw [integral_indicator hE,integral_const,measureReal_restrict_apply_univ,smul_eq_mul,mul_one] at H
  change (1-q)*physicalBridgeOrthantWeight h t j z ≤_
  refine (mul_le_of_le_one_left (sineBridgeWeight_nonneg _ _ _ _) (by linarith only [hq.1])).trans ?_
  rw [physicalBridgeOrthantWeight_actual ht h]
  refine H.trans ((native_gaussian_any_coordinate_abs_tail (by positivity : 0≤h/(2*σ))).trans ?_)
  have hs2 : σ^2=t/(1+t) := sq_sqrt hs.le
  have hD : (h/(2*σ))^2 = h^2/(4*(t/(1+t))) := by rw [div_pow,mul_pow,hs2]; norm_num
  rw [hD]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp]
  have hS := div_le_div_of_nonneg_left (sq_nonneg h) hs hEta
  rw [show -h^2/(8*t)=-(h^2/t)/8 by ring, show -(h^2/(4*(t/(1+t))))/2=-(h^2/(t/(1+t)))/8 by ring]
  linarith only [hS]

theorem native_sine_actual_scalar_low_error {h t T lo hi M B : ℝ}
    (hh : 0<h) (ht : 0<t) (hT : 0<T) (htT : t≤T)
    (hLo : 0<lo) (hHi : 0<hi) (hM : 0≤M) (hB : 0≤B)
    (param : Orthant r → SineParam k) (z : Euc r) (x : ℝ) :
    let sg := fun j => (param j).1
    let w := fun j => M*B^((param j).2:ℕ)
    |sqrt t*(deriv (fun y => log (sineBridgeScalarRatio h t z sg w y)) x -
          sineNativePayloadApprox h T lo hi M B param t z x)| ≤
      4*(r:ℝ)*exp (-h^2/(2*t))+2*(r:ℝ)*exp (-h^2/(8*t))+(2*lo+exp (-hi^2/16)) := by
  intro sg w
  exact (native_sine_scalar_low_variance_error hh ht hT htT hLo hHi hM hB param z x).trans
    (add_le_add (add_le_add le_rfl (actual_sine_partial_gate_loss hh ht z)) le_rfl)

end
end DiffusionLower.Revision20261203
