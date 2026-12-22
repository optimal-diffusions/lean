import DiffusionLower.Revision20261203.PreprocessingSineApproxSpatial
import DiffusionLower.Revision20261203.PreprocessingSineAmbientMoment

/-! Dimension-free spatial C/t for the true programmed gated score.
At any two positions, at most their two selected orthants contribute. -/
open MeasureTheory ProbabilityTheory InnerProductSpace Real Set
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 900000

variable {r k : ℕ}

private theorem abs_frac_change {u u' a a' : ℝ} (ha : 1≤a) (ha' : 1≤a') :
    |u/a-u'/a'|≤|u-u'|+|u'| *|a-a'| := by
  have h0 : 0<a := zero_lt_one.trans_le ha
  have h1 : 0<a' := zero_lt_one.trans_le ha'
  rw [show u/a-u'/a'=(u-u')/a+u'*(a'-a)/(a*a') by field_simp [h0.ne',h1.ne']; ring]
  refine (abs_add_le _ _).trans ?_
  apply add_le_add
  · rw [abs_div,abs_of_pos h0]
    exact div_le_self (abs_nonneg _) ha
  · rw [abs_div,abs_mul,abs_sub_comm a' a,abs_of_pos (mul_pos h0 h1)]
    exact div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le ha ha')

private theorem abs_product_change {a a' b b' : ℝ} :
    |a*b-a'*b'|≤|a-a'| *|b|+|a'| *|b-b'| := by
  rw [show a*b-a'*b'=(a-a')*b+a'*(b-b') by ring]
  exact (abs_add_le _ _).trans_eq (by rw [abs_mul,abs_mul])

private theorem sine_local_fraction_lipschitz
    {a a' g g' v v' p p' G X Y D : ℝ}
    (ha : a∈Icc (0:ℝ) 1) (ha' : a'∈Icc (0:ℝ) 1)
    (hg' : g'∈Icc (0:ℝ) 1)
    (hv : |v|≤1) (hv' : |v'|≤1)
    (hP : |p|≤G) (hP' : |p'|≤G) (hG : 0≤G)
    (hA : |a-a'|≤X) (hGate : |g-g'|≤Y)
    (hSlope : |p-p'|≤D) :
    |g*(a*p/(2+a*v))-g'*(a'*p'/(2+a'*v'))|≤
      G*Y+2*G*X+D+G*|v-v'| := by
  let b := 2+a*v
  let c := 2+a'*v'
  have hb : 1≤b := by
    have H := mul_le_mul_of_nonneg_left (abs_le.1 hv).1 ha.1
    unfold b
    linarith only [H,ha.2]
  have hc : 1≤c := by
    have H := mul_le_mul_of_nonneg_left (abs_le.1 hv').1 ha'.1
    unfold c
    linarith only [H,ha'.2]
  have hN : |a*p/b|≤G := by
    rw [abs_div,abs_mul,abs_of_nonneg ha.1,abs_of_nonneg (zero_le_one.trans hb)]
    exact (div_le_self (mul_nonneg ha.1 (abs_nonneg p)) hb).trans
      ((mul_le_of_le_one_left (abs_nonneg _) ha.2).trans hP)
  have hN' : |a'*p'|≤G := by
    rw [abs_mul,abs_of_nonneg ha'.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha'.2).trans hP'
  have hBD : |b-c|≤X+|v-v'| := by
    rw [show b-c=a*v-a'*v' by unfold b c; ring]
    refine abs_product_change.trans (add_le_add ?_ ?_)
    · exact ((mul_le_of_le_one_right (abs_nonneg _) hv).trans hA)
    · rw [abs_of_nonneg ha'.1]
      exact mul_le_of_le_one_left (abs_nonneg _) ha'.2
  have hND : |a*p-a'*p'|≤G*X+D := by
    refine abs_product_change.trans (add_le_add ?_ ?_)
    · rw [mul_comm]
      exact mul_le_mul hP hA (abs_nonneg _) hG
    · rw [abs_of_nonneg ha'.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) ha'.2).trans hSlope
  have hFrac := (abs_frac_change (u:=a*p) (u':=a'*p') hb hc).trans
    (add_le_add hND (mul_le_mul hN' hBD (abs_nonneg _) hG))
  change |g*(a*p/b)-g'*(a'*p'/c)|≤_
  refine abs_product_change.trans ?_
  have h1 := mul_le_mul hGate hN (abs_nonneg _) (show 0≤Y from (abs_nonneg _).trans hGate)
  have h2 := (mul_le_of_le_one_left (abs_nonneg (a*p/b-a'*p'/c))
    (show |g'|≤1 by rw [abs_of_nonneg hg'.1]; exact hg'.2)).trans hFrac
  linarith only [h1,h2]

theorem sineNativeCorrection_spatial_lipschitz {h t L w : ℝ} (hh : 0<h) (ht : 0<t)
    (hL : 0≤L) (hw : 0≤w) (hχ : ∀ x y, |Dense.cutoff x-Dense.cutoff y|≤L*|x-y|)
    (T lo hi : ℝ) (j : Orthant r) (sg : Bool) (z z' : Euc r) (x x' : ℝ) :
    |sineNativeCorrection h T lo hi t z x j sg w-sineNativeCorrection h T lo hi t z' x' j sg w|≤
      (16*((r:ℝ)*L/h)/((1+t)*sqrt t))*‖z-z'‖+(6/t)*|x-x'| := by
  let a := physicalBridgeOrthantWeight h t j z
  let a' := physicalBridgeOrthantWeight h t j z'
  let g := sineWireGate h t j z
  let g' := sineWireGate h t j z'
  let v := sineNativeValue w (orthantSign sg) t x
  let v' := sineNativeValue w (orthantSign sg) t x'
  let p := sineNativeSlope w (orthantSign sg) t x
  let p' := sineNativeSlope w (orthantSign sg) t x'
  let b := sineTimeGate T t*sineFrequencyGate lo hi (sqrt (t/(1+t))*w)
  let C := ((r:ℝ)*L/h)*‖z-z'‖/(1+t)
  let R := 2/sqrt t
  have hR : 0≤R := by unfold R; positivity
  have hVal := sine_native_value_and_slope_spatial ht hw sg x x'
  have hVal' := sine_native_value_and_slope_spatial ht hw sg x' x
  have hA (y : Euc r) : physicalBridgeOrthantWeight h t j y∈Icc (0:ℝ) 1 :=
    ⟨sineBridgeWeight_nonneg _ _ _ _,(Finset.single_le_sum
      (fun i (_ : i∈(Finset.univ : Finset (Orthant r))) => sineBridgeWeight_nonneg h t i y)
      (Finset.mem_univ j)).trans (physicalBridgeOrthantWeights_sum_le hh ht y)⟩
  have hG : g'∈Icc (0:ℝ) 1 := ⟨orthantMask_nonneg _ _ _,orthantMask_le_one _ _ _⟩
  have hb : b∈Icc (0:ℝ) 1 := by
    have h1 := sineTimeGate_unit T t
    have h2 := sineFrequencyGate_unit lo hi (sqrt (t/(1+t))*w)
    exact ⟨mul_nonneg h1.1 h2.1,(mul_le_of_le_one_right h1.1 h2.2).trans h1.2⟩
  have hWid : |g-g'|≤4*C := by
    have H := orthantMask_uniform_lipschitz (h:=((1+t)*h/4)) (by positivity) hL hχ j z z'
    change |g-g'|≤_ at H
    convert H using 1
    unfold C
    field_simp [hh.ne',show (1+t:ℝ)≠0 by positivity]
  have haW : |a-a'|≤2*C := by
    convert sine_bridge_single_weight_lipschitz hh ht hL hχ j z z' using 1
    unfold C
    ring
  have H := sine_local_fraction_lipschitz (a:=a) (a':=a') (g:=g) (g':=g')
    (v:=v) (v':=v') (p:=p) (p':=p') (G:=R) (X:=2*C) (Y:=4*C) (D:=(2/t)*|x-x'|)
      (hA z) (hA z') hG hVal.1 hVal'.1 hVal.2.1 hVal'.2.1 hR haW hWid hVal.2.2.2
  have he (z : Euc r) (x : ℝ) : sineNativeCorrection h T lo hi t z x j sg w=
      b*(sineWireGate h t j z*(physicalBridgeOrthantWeight h t j z*sineNativeSlope w (orthantSign sg) t x/
        (2+physicalBridgeOrthantWeight h t j z*sineNativeValue w (orthantSign sg) t x))) := by
    unfold b sineNativeCorrection
    ring
  rw [he,he,← mul_sub,abs_mul,abs_of_nonneg hb.1]
  have hS : (sqrt t)^2=t := sq_sqrt ht.le
  have h0 : sqrt t≠0 := (sqrt_pos.2 ht).ne'
  refine (mul_le_of_le_one_left (abs_nonneg _) hb.2).trans (H.trans ?_)
  have HV : R*|v-v'|≤R*(R*|x-x'|) := mul_le_mul_of_nonneg_left hVal.2.2.1 hR
  refine (add_le_add (le_rfl : R*(4*C)+2*R*(2*C)+(2/t)*|x-x'| ≤ _) HV).trans_eq ?_
  have hR2 : R*R=4/t := by
    unfold R
    rw [div_mul_div_comm,← pow_two (sqrt t),hS]
    norm_num
  have hCoef : 8*R*C=(16*((r:ℝ)*L/h)/((1+t)*sqrt t))*‖z-z'‖ := by
    unfold R C
    field_simp [h0,hh.ne',show (1+t:ℝ)≠0 by positivity]
    ring
  calc
    _ = 8*R*C+(2/t+R*R)*|x-x'| := by ring
    _ = _ := by rw [hR2,hCoef]; ring

end
end DiffusionLower.Revision20261203
