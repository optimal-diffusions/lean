import DiffusionLower.Revision20261203.PreprocessingSineSplitDerivative
import DiffusionLower.Revision20261203.PreprocessingSinePartialGateTail
import DiffusionLower.Revision20261203.PreprocessingSineMaskedOracle

/-! The actual small-smoothing pointwise score estimate for the
unbounded Euclidean family. The proof uses both original score
coordinates and does not replace the native trajectory by a scalar
surrogate. The low/high inequalities are the only scalar calibration
requirements in its stated scope. -/
open MeasureTheory ProbabilityTheory InnerProductSpace Real Set
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2900000
variable {r k : ℕ}

def sinePhysicalField (h T lo hi M B : ℝ) (books : SineBooks r k) : Field (r+1) :=
  fun t y =>
    let z := (physicalSineCoordinates y).1
    let x := (physicalSineCoordinates y).2
    (-1/(1+t)) • y+sineScalarEmbed r (sineNativePayloadApprox h T lo hi M B books t z x)

theorem sinePhysicalField_joint_measurable (h T lo hi M B : ℝ) :
    Measurable (fun p : SineBooks r k × Query (r+1) => sinePhysicalField h T lo hi M B p.1 p.2.1 p.2.2) := by
  let R := SineBooks r k × Query (r+1)
  let t : R → ℝ := fun p => p.2.1
  let y : R → Euc (r+1) := fun p => p.2.2
  let s : R → Euc r × ℝ := physicalSineCoordinates ∘ y
  have ht : Measurable t := measurable_fst.comp measurable_snd
  have hy : Measurable y := measurable_snd.comp measurable_snd
  have hs : Measurable s := physicalSineCoordinates_measurable.comp hy
  let A : R → SineBooks r k × Query r × ℝ := fun p => (p.1,(t p,(s p).1),(s p).2)
  have hA : Measurable A := measurable_fst.prodMk
    ((ht.prodMk (measurable_fst.comp hs)).prodMk (measurable_snd.comp hs))
  let f : SineBooks r k × Query r × ℝ → ℝ := fun p =>
    sineNativePayloadApprox h T lo hi M B p.1 p.2.1.1 p.2.1.2 p.2.2
  have hf : Measurable f := sineNativePayloadApprox_joint_measurable h T lo hi M B
  have h1 : Measurable (fun p : R => (-1/(1+t p)) • y p) :=
    ((measurable_const (a:=(-1:ℝ))).div (measurable_const.add ht)).smul hy
  have h2 : Measurable (fun p : R => sineScalarEmbed r (f (A p))) :=
    (sineScalarEmbed r).continuous.measurable.comp (hf.comp hA)
  exact h1.add h2

theorem sinePhysicalField_actual_error_from_blocks {h t T lo hi M B : ℝ} (hh : 0<h) (ht : 0<t)
    (books : SineBooks r k) (y : Euc (r+1)) :
    let z := (physicalSineCoordinates y).1
    let x := (physicalSineCoordinates y).2
    let sg := fun j => (books j).1
    let w := fun j => M*B^((books j).2:ℕ)
    sqrt t*‖sinePhysicalField h T lo hi M B books t y-exactScore (physicalSinePrior h sg w) t y‖≤
      sqrt t*‖fderiv ℝ (fun p => log (sineBridgeScalarRatio h t p sg w x)) z‖+
      |sqrt t*(deriv (fun q => log (sineBridgeScalarRatio h t z sg w q)) x-
        sineNativePayloadApprox h T lo hi M B books t z x)| := by
  intro z x sg w
  let R := (-1/(1+t)) • y
  let J := exactScore (physicalSinePrior h sg w) t y-R
  let d := sineNativePayloadApprox h T lo hi M B books t z x
  let a := (physicalSineCoordinates J).1
  let b := (physicalSineCoordinates J).2
  let e := physicalBlockSplit r 1
  have hDec : J=physical_score_join a (sineOneVector b) := by
    refine e.injective ?_
    rw [physical_split_score_join]
    change e J=((e J).1,sineOneVector ((e J).2 0))
    rw [sineOneVector_eta,Prod.eta]
  have hd : sinePhysicalField h T lo hi M B books t y-exactScore (physicalSinePrior h sg w) t y =
      sineScalarEmbed r d-J := by
    change R+sineScalarEmbed r d-exactScore (physicalSinePrior h sg w) t y=_
    unfold J
    abel
  have hBlock := physical_sine_split_derivatives hh ht sg w y
  change HasFDerivAt (fun p => log (sineBridgeScalarRatio h t p sg w x)) (innerSL ℝ a) z ∧
    HasDerivAt (fun q => log (sineBridgeScalarRatio h t z sg w q)) b x at hBlock
  rw [hd,hBlock.1.fderiv,hBlock.2.deriv,innerSL_apply_norm,sineScalarEmbed_apply,hDec,
    physical_score_join_sub]
  change sqrt t*‖physical_score_join (0-a) (sineOneVector d-sineOneVector b)‖≤
    sqrt t*‖a‖+|sqrt t*(b-d)|
  have hN : sineOneVector d-sineOneVector b=sineOneVector (d-b) := by
    ext i
    have hi : i=0 := Subsingleton.elim _ _
    subst i
    simp [PiLp.sub_apply,sineOneVector_coord]
  rw [hN]
  have H := physical_score_join_norm_le (0-a) (sineOneVector (d-b))
  rw [zero_sub,norm_neg,sineOneVector_norm] at H
  rw [zero_sub]
  refine (mul_le_mul_of_nonneg_left H (sqrt_nonneg _)).trans_eq ?_
  rw [mul_add,abs_mul,abs_of_nonneg (sqrt_nonneg _),abs_sub_comm b d]

theorem sinePhysicalField_pointwise_scaled_from_numeric_calibration
    {h T lo hi M B η L : ℝ} (hh : 0<h) (hT : 0<T) (hT1 : T≤1)
    (hLo : 0<lo) (hHi : 0<hi) (hM : 0≤M) (hB : 1≤B) (hL : 0≤L)
    (hχ : ∀ x y, |Dense.cutoff x-Dense.cutoff y|≤L*|x-y|)
    (hEarly : 2*((r:ℝ)*L/h)*sqrt T+4*(r:ℝ)*exp (-h^2/(2*T))+
      2*(r:ℝ)*exp (-h^2/(8*T))+(2*lo+exp (-hi^2/16))≤η)
    (hLate : 2*((r:ℝ)*L/h)*exp (-T*M^2/4)+2*exp (-T*M^2/8)≤η)
    (books : SineBooks r k) {t : ℝ} (ht : 0<t) (y : Euc (r+1)) :
    sqrt t*‖sinePhysicalField h T lo hi M B books t y -
      exactScore (physicalSinePrior h (fun j => (books j).1) (fun j => M*B^((books j).2:ℕ))) t y‖≤η := by
  let z := (physicalSineCoordinates y).1
  let x := (physicalSineCoordinates y).2
  let sg := fun j => (books j).1
  let w := fun j => M*B^((books j).2:ℕ)
  refine (sinePhysicalField_actual_error_from_blocks hh ht books y).trans ?_
  by_cases hET : t≤T
  · have hL0 := native_sine_actual_label_normalized_early hh ht hL hET hχ sg w x z
    have hS0 := native_sine_actual_scalar_low_error hh ht hT hET hLo hHi hM
      (zero_le_one.trans hB) books z x
    dsimp only at hS0
    have hBound (a : ℝ) (ha : 0<a) : exp (-h^2/(a*t))≤exp (-h^2/(a*T)) := by
      rw [exp_le_exp,neg_div,neg_div]
      have H := div_le_div_of_nonneg_left (sq_nonneg h) (mul_pos ha ht)
        (mul_le_mul_of_nonneg_left hET ha.le)
      exact neg_le_neg H
    have h2 := mul_le_mul_of_nonneg_left (hBound 2 (by norm_num)) (by positivity : 0≤4*(r:ℝ))
    have h8 := mul_le_mul_of_nonneg_left (hBound 8 (by norm_num)) (by positivity : 0≤2*(r:ℝ))
    exact (add_le_add hL0 hS0).trans (by linarith only [h2,h8,hEarly])
  · have hLT : T≤t := le_of_lt (lt_of_not_ge hET)
    have hW (j : Orthant r) : M≤w j := by
      unfold w
      exact (mul_one M).symm.le.trans (mul_le_mul_of_nonneg_left (one_le_pow₀ hB) hM)
    have hL0 := native_sine_actual_label_normalized_late hh hT hT1 hLT hL hM hχ sg w hW x z
    have hS0 := native_sine_actual_scalar_high_error (lo:=lo) (hi:=hi) hh hT hT1 hLT hM hB books z x
    exact (add_le_add hL0 hS0).trans hLate

end
end DiffusionLower.Revision20261203
