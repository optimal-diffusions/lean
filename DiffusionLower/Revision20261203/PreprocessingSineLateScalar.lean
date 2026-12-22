import DiffusionLower.Revision20261203.PreprocessingSineScalarCalibration

/-! High-variance exponential suppression of the true derivative and
the actual clipped oracle, with no declaration that the approximate
oracle already vanished on the transition interval. -/
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1900000

variable {r k : ℕ}

theorem sineTimeGate_unit (T t : ℝ) : sineTimeGate T t∈Icc (0:ℝ) 1 := by
  unfold sineTimeGate
  exact ⟨Dense.cutoff_nonneg _,Dense.cutoff_le_one _⟩

theorem native_sine_actual_scalar_high_error {h t T lo hi M B : ℝ}
    (hh : 0<h) (hT : 0<T) (hT1 : T≤1) (hTt : T≤t) (hM : 0≤M) (hB : 1≤B)
    (param : Orthant r → SineParam k) (z : Euc r) (x : ℝ) :
    let sg := fun j => (param j).1
    let w := fun j => M*B^((param j).2:ℕ)
    |sqrt t*(deriv (fun y => log (sineBridgeScalarRatio h t z sg w y)) x -
          sineNativePayloadApprox h T lo hi M B param t z x)| ≤
      2*exp (-T*M^2/8) := by
  intro sg w
  have ht := hT.trans_le hTt
  let a := fun j : Orthant r => physicalBridgeOrthantWeight h t j z
  let v := fun j : Orthant r => sineNativeValue (w j) (orthantSign (sg j)) t x
  let derivs := fun j : Orthant r => sineNativeSlope (w j) (orthantSign (sg j)) t x
  let C := exp (-T*M^2/8)
  have hC : 0≤C := exp_nonneg _
  have hAs (j : Orthant r) : 0≤a j := sineBridgeWeight_nonneg _ _ _ _
  have hA : (∑ j, a j)≤1 := physicalBridgeOrthantWeights_sum_le hh ht z
  have hA1 (j : Orthant r) : a j≤1 := (Finset.single_le_sum (fun j _ => hAs j) (Finset.mem_univ j)).trans hA
  have hV (j : Orthant r) : |v j|≤1 := sineNativeValue_abs_le_one ht _ _ _
  have hS : T/2≤t/(1+t) := by
    have h := mul_le_mul_of_nonneg_right hT1 ht.le
    apply (le_div_iff₀ (by positivity : 0<1+t)).2
    nlinarith only [h,hTt]
  have hW (j : Orthant r) : M≤w j := by
    unfold w
    exact (mul_one M).symm.le.trans (mul_le_mul_of_nonneg_left (one_le_pow₀ hB) hM)
  have hAt (j : Orthant r) : |sqrt t*derivs j|≤C := by
    have hd : 0≤w j := hM.trans (hW j)
    refine (sineNativeSlope_normalized_envelope ht hd _ _).trans
      ((sine_normalized_exponential_envelope (by positivity)).trans ?_)
    rw [exp_le_exp,mul_pow,sq_sqrt (by positivity : 0≤t/(1+t))]
    have hP := mul_le_mul hS ((sq_le_sq₀ hM hd).2 (hW j)) (sq_nonneg M) (by positivity : 0≤t/(1+t))
    linarith only [hP]
  have hD (j : Orthant r) : 1≤2+a j*v j := by
    have h := mul_le_mul_of_nonneg_left (abs_le.1 (hV j)).1 (hAs j)
    linarith only [h,hA1 j]
  have hDL : 1≤2+∑ j,a j*v j := by
    have h := sineBridgeScalarRatio_lower hh ht z sg w x
    change 1/2≤1+(1/2:ℝ)*∑ j,a j*v j at h
    linarith only [h]
  have hN : |sqrt t*(∑ j,a j*derivs j)|≤C := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ j, |sqrt t*(a j*derivs j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, a j*C := Finset.sum_le_sum (fun j _ => by
        rw [show sqrt t*(a j*derivs j)=a j*(sqrt t*derivs j) by ring,
          abs_mul,abs_of_nonneg (hAs j)]
        exact mul_le_mul_of_nonneg_left (hAt j) (hAs j))
      _ ≤ C := by rw [← Finset.sum_mul]; simpa only [one_mul] using mul_le_mul_of_nonneg_right hA hC
  have hTrue : |sqrt t*deriv (fun y => log (sineBridgeScalarRatio h t z sg w y)) x|≤C := by
    rw [(native_sine_scalar_score_formula hh ht z sg w x).deriv]
    change |sqrt t*((∑ j,a j*derivs j)/(2+∑ j,a j*v j))|≤C
    rw [← mul_div_assoc,abs_div,abs_of_pos ((by norm_num : (0:ℝ)<1).trans_le hDL)]
    exact (div_le_self (abs_nonneg _) hDL).trans hN
  have hApprox : |sqrt t*sineNativePayloadApprox h T lo hi M B param t z x|≤C := by
    let j := trueOrthant z
    let g := sineWireGate h t j z
    let u := sineTimeGate T t
    let vq := sineFrequencyGate lo hi (sqrt (t/(1+t))*w j)
    have hg : g∈Icc (0:ℝ) 1 := ⟨orthantMask_nonneg _ _ _,orthantMask_le_one _ _ _⟩
    have hu := sineTimeGate_unit T t
    have hvq := sineFrequencyGate_unit lo hi (sqrt (t/(1+t))*w j)
    have hug : 0≤u*g := mul_nonneg hu.1 hg.1
    have huq : 0≤u*g*vq := mul_nonneg hug hvq.1
    have hB0 : 0≤u*g*vq*a j := mul_nonneg huq (hAs j)
    have hB1 : u*g*vq*a j≤1 := by
      calc
        _ ≤ u*g*vq := mul_le_of_le_one_right huq (hA1 j)
        _ ≤ u*g := mul_le_of_le_one_right hug hvq.2
        _ ≤ u := mul_le_of_le_one_right hu.1 hg.2
        _ ≤ 1 := hu.2
    rw [sineNativePayloadApprox,ite_eq_left ht]
    change |sqrt t*(u*g*vq*(a j*derivs j/(2+a j*v j)))|≤C
    rw [show sqrt t*(u*g*vq*(a j*derivs j/(2+a j*v j)))=
      (u*g*vq*a j)*(sqrt t*derivs j/(2+a j*v j)) by ring,
      abs_mul,abs_of_nonneg hB0,abs_div,abs_of_pos ((by norm_num : (0:ℝ)<1).trans_le (hD j))]
    exact (mul_le_of_le_one_left (div_nonneg (abs_nonneg _) ((by norm_num : (0:ℝ)≤1).trans (hD j))) hB1).trans
      ((div_le_self (abs_nonneg _) (hD j)).trans (hAt j))
  rw [mul_sub]
  exact (abs_sub _ _).trans ((add_le_add hTrue hApprox).trans_eq (by unfold C; ring))

end
end DiffusionLower.Revision20261203
