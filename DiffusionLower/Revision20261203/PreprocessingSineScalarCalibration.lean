import DiffusionLower.Revision20261203.PreprocessingSineActualScalarScore

/-! Pointwise normalized scalar clipping and low-variance paid comparison
for the literal one-orthant sine oracle. -/
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2400000

variable {r k : ℕ}

theorem sineFrequencyGate_unit (lo hi y : ℝ) : sineFrequencyGate lo hi y∈Icc (0:ℝ) 1 := by
  unfold sineFrequencyGate
  exact ⟨mul_nonneg (Dense.cutoff_nonneg _) (Dense.cutoff_nonneg _),
    (mul_le_of_le_one_right (Dense.cutoff_nonneg _) (Dense.cutoff_le_one _)).trans
      (Dense.cutoff_le_one _)⟩

theorem sineFrequencyGate_eq_one {lo hi y : ℝ} (hLo : 0<lo) (hHi : 0<hi)
    (hLow : 2*lo≤y) (hHigh : y≤hi/2) : sineFrequencyGate lo hi y=1 := by
  unfold sineFrequencyGate
  have hH : 2≤3-2*y/hi := by
    have h := (div_le_iff₀ hHi).2 (show 2*y≤1*hi by linarith only [hHigh])
    linarith
  rw [Dense.cutoff_of_two_le ((le_div_iff₀ hLo).2 hLow),
    Dense.cutoff_of_two_le hH,mul_one]

theorem sine_normalized_exponential_envelope {y : ℝ} (_hy : 0≤y) :
    y*exp (-y^2/2)≤exp (-y^2/4) := by
  have h : y≤exp (y^2/4) := by nlinarith only [add_one_le_exp (y^2/4),sq_nonneg (y-2)]
  refine (mul_le_mul_of_nonneg_right h (exp_nonneg _)).trans_eq ?_
  rw [← exp_add]
  congr 1
  ring

theorem sineFrequencyGate_clipping_bound {lo hi y b : ℝ}
    (hLo : 0<lo) (hHi : 0<hi) (hy : 0≤y) (hb : |b|≤y*exp (-y^2/2)) :
    |(1-sineFrequencyGate lo hi y)*b|≤2*lo+exp (-hi^2/16) := by
  have hUnit := sineFrequencyGate_unit lo hi y
  by_cases hLow : 2*lo≤y
  · by_cases hHigh : y≤hi/2
    · rw [sineFrequencyGate_eq_one hLo hHi hLow hHigh,sub_self,zero_mul,abs_zero]
      positivity
    · rw [abs_mul,abs_of_nonneg (sub_nonneg.2 hUnit.2)]
      refine (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [hUnit.1])).trans
        (hb.trans ((sine_normalized_exponential_envelope hy).trans ?_))
      have hE : -y^2/4≤ -hi^2/16 := by
        nlinarith only [(sq_le_sq₀ (by positivity : 0≤hi/2) hy).2 (le_of_not_ge hHigh)]
      exact (exp_le_exp.2 hE).trans (by linarith only [hLo])
  · rw [abs_mul,abs_of_nonneg (sub_nonneg.2 hUnit.2)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [hUnit.1])).trans (hb.trans ?_)
    have h : y*exp (-y^2/2)≤y := mul_le_of_le_one_right hy
      (exp_le_one_iff.2 (by have : 0≤y^2:=sq_nonneg y; linarith))
    linarith only [h,lt_of_not_ge hLow,exp_pos (-hi^2/16)]

theorem sineNativeSlope_normalized_envelope {t w : ℝ} (ht : 0<t) (hw : 0≤w) (sg : Bool) (x : ℝ) :
    |sqrt t*sineNativeSlope w (orthantSign sg) t x|≤
      let y := sqrt (t/(1+t))*w
      y*exp (-y^2/2) := by
  have hSig : |orthantSign sg|=1 := by cases sg <;> simp [orthantSign]
  have h := physical_normalized_sine_score_deriv_bound hw ht x
  unfold sineNativeSlope
  rw [show sqrt t*(orthantSign sg*(w/(1+t))*exp (-(t/(1+t))*w^2/2)*cos (w*x/(1+t)))=
    orthantSign sg*(sqrt t*(w/(1+t)*exp (-(t/(1+t))*w^2/2)*cos (w*x/(1+t)))) by ring,
    abs_mul,hSig,one_mul]
  exact h

theorem native_sine_scalar_low_variance_error {h t T lo hi M B : ℝ}
    (hh : 0<h) (ht : 0<t) (hT : 0<T) (htT : t≤T)
    (hLo : 0<lo) (hHi : 0<hi) (hM : 0≤M) (hB : 0≤B)
    (param : Orthant r → SineParam k) (z : Euc r) (x : ℝ) :
    let sg := fun j => (param j).1
    let w := fun j => M*B^((param j).2:ℕ)
    let j := trueOrthant z
    |sqrt t*(deriv (fun y => log (sineBridgeScalarRatio h t z sg w y)) x -
          sineNativePayloadApprox h T lo hi M B param t z x)| ≤
      4*(r:ℝ)*exp (-h^2/(2*t))+
       (1-sineWireGate h t j z)*physicalBridgeOrthantWeight h t j z+
       (2*lo+exp (-hi^2/16)) := by
  intro sg w j
  let a := fun i : Orthant r => physicalBridgeOrthantWeight h t i z
  let v := fun i : Orthant r => sineNativeValue (w i) (orthantSign (sg i)) t x
  let b := fun i : Orthant r => sqrt t*sineNativeSlope (w i) (orthantSign (sg i)) t x
  let g := sineWireGate h t j z
  let q := sineFrequencyGate lo hi (sqrt (t/(1+t))*w j)
  have hW (i : Orthant r) : 0≤w i := mul_nonneg hM (pow_nonneg hB _)
  have hb (i : Orthant r) : |b i|≤1 := by
    have h := sineNativeSlope_normalized_envelope ht (hW i) (sg i) x
    refine h.trans ((sine_normalized_exponential_envelope (by positivity)).trans ?_)
    exact exp_le_one_iff.2 (by have h := sq_nonneg (sqrt (t/(1+t))*w i); linarith)
  have hG : g∈Icc (0:ℝ) 1 := ⟨orthantMask_nonneg _ _ _,orthantMask_le_one _ _ _⟩
  have hQ : q∈Icc (0:ℝ) 1 := sineFrequencyGate_unit _ _ _
  have hClip : |(1-q)*b j|≤2*lo+exp (-hi^2/16) :=
    sineFrequencyGate_clipping_bound hLo hHi (by positivity) (sineNativeSlope_normalized_envelope ht (hW j) _ _)
  have hStable := finite_score_quotient_stability a v b j
    (fun i => sineBridgeWeight_nonneg _ _ _ _) (physicalBridgeOrthantWeights_sum_le hh ht z)
    (fun i => sineNativeValue_abs_le_one ht _ _ _) hb hG hQ hClip
  have hWrong := actual_sine_wrong_bridge_mass hh ht z
  have hC : sineTimeGate T t=1 := by
    unfold sineTimeGate
    exact Dense.cutoff_of_two_le (by have H := (div_le_one hT).2 htT; linarith only [H])
  rw [(native_sine_scalar_score_formula hh ht z sg w x).deriv]
  have hApprox : sineNativePayloadApprox h T lo hi M B param t z x =
      g*q*(a j*sineNativeSlope (w j) (orthantSign (sg j)) t x/(2+a j*v j)) := by
    rw [sineNativePayloadApprox,ite_eq_left ht]
    unfold sineNativeCorrection
    simp only [hC,one_mul]
    rfl
  rw [hApprox]
  have hEq :
      sqrt t*((∑ j, a j*sineNativeSlope (w j) (orthantSign (sg j)) t x)/(2+∑ j, a j*v j)-
        g*q*(a j*sineNativeSlope (w j) (orthantSign (sg j)) t x/(2+a j*v j))) =
      (∑ j, a j*b j)/(2+∑ j, a j*v j)-g*q*(a j*b j/(2+a j*v j)) := by
    have hs : (∑ j, a j*b j)=sqrt t*(∑ j, a j*sineNativeSlope (w j) (orthantSign (sg j)) t x) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      unfold b
      ring
    rw [hs]
    unfold b
    ring
  rw [hEq]
  refine hStable.trans ?_
  have H := mul_le_mul_of_nonneg_left hWrong (by norm_num : (0:ℝ)≤2)
  unfold a at H ⊢
  linarith only [H]

end
end DiffusionLower.Revision20261203
