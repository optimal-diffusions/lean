import DiffusionLower.Revision20261203.PreprocessingWrappedPosteriorProduct

/-! Dimension honest posterior moment comparison. A broadening penalty
can affect the label moment, while the payload moment remains a convex
average of genuine conditional payload second moments. -/
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal BigOperators
namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 4000000
variable {r m : ℕ} {I : Type*} [Fintype I] [Nonempty I]

theorem wrapped_ambient_product_posterior_formula
    (c : I → Euc r) (A : I → Euc r → ℝ) (hA : ∀ i,Measurable (A i))
    (hB : ∀ i y,A i y∈Icc 0 1)
    (cloud : I → Measure (Euc m)) (hCloud : ∀ i,IsProbabilityMeasure (cloud i))
    (base : Measure (Euc m)) [IsProbabilityMeasure base]
    (z : Euc r) (x : Euc m) {t : ℝ} (ht : 0<t)
    (F : Euc r → ℝ≥0∞) (G : Euc m → ℝ≥0∞) (hF : Measurable F) (hG : Measurable G) :
    let e := physicalBlockSplit r m
    let w := e.symm (z,x)
    let P := wrappedGatedAmbientPrior c A cloud base
    let W := fun i => ENNReal.ofReal (gaussianKernel r (1+t) (z-c i))
    let B := fun i => wrappedLabelBridgeLaw (c i) z t
    let d₀ := ENNReal.ofReal (smoothedDensity base t x)
    let d₁ := fun i => ENNReal.ofReal (smoothedDensity (cloud i) t x)
    let F₀ := fun i => ∫⁻ y, ENNReal.ofReal (1-A i y/2)*F y ∂B i
    let F₁ := fun i => ∫⁻ y, ENNReal.ofReal (A i y/2)*F y ∂B i
    let G₀ := ∫⁻ u, G u ∂Dense.PhysicalChannel.posterior base t x
    let G₁ := fun i => ∫⁻ u, G u ∂Dense.PhysicalChannel.posterior (cloud i) t x
    ENNReal.ofReal (smoothedDensity P t w)*
      (∫⁻ y, F (e y).1*G (e y).2 ∂Dense.PhysicalChannel.posterior P t w)=
      ((Fintype.card I:ℝ≥0∞)⁻¹)*(∑ i, W i*(F₀ i*(d₀*G₀)+F₁ i*(d₁ i*G₁ i))) := by
  intro e w P W B d₀ d₁ F₀ F₁ G₀ G₁
  have hFG : Measurable (fun y : Euc (r+m) => F (e y).1*G (e y).2) :=
    (hF.comp (measurable_fst.comp e.continuous.measurable)).mul
      (hG.comp (measurable_snd.comp e.continuous.measurable))
  let _ : IsProbabilityMeasure P := wrappedGatedAmbientPrior_probability c A hA hB cloud hCloud base
  rw [wrapped_lintegral_true_posterior P ht w _ hFG]
  change ∫⁻ y, ENNReal.ofReal (gaussianKernel (r+m) t (w-y))*(F (e y).1*G (e y).2) ∂P = _
  unfold P wrappedGatedAmbientPrior
  rw [lintegral_finsetSum_measure]
  simp_rw [lintegral_smul_measure,smul_eq_mul]
  rw [← Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  let _ : IsProbabilityMeasure (cloud i) := hCloud i
  rw [wrapped_true_gated_product_observable (c i) z x ht (A i) (hA i) (cloud i) base F G hF hG]
  simp only
  have h1 := wrapped_lintegral_true_posterior (cloud i) ht x G hG
  have h0 := wrapped_lintegral_true_posterior base ht x G hG
  dsimp only at h1 h0
  rw [←h1,←h0]
  change W i*(F₁ i*(d₁ i*G₁ i)+F₀ i*(d₀*G₀))=_
  rw [add_comm]

theorem wrapped_ambient_payload_posterior_bound
    (c : I → Euc r) (A : I → Euc r → ℝ) (hA : ∀ i,Measurable (A i))
    (hB : ∀ i y,A i y∈Icc 0 1)
    (cloud : I → Measure (Euc m)) (hCloud : ∀ i,IsProbabilityMeasure (cloud i))
    (base : Measure (Euc m)) [IsProbabilityMeasure base]
    (z : Euc r) (x : Euc m) {t : ℝ} (ht : 0<t)
    (G : Euc m → ℝ≥0∞) (hG : Measurable G) (C : ℝ≥0∞)
    (hb : (∫⁻ y, G y ∂Dense.PhysicalChannel.posterior base t x)≤C)
    (hc : ∀ i, (∫⁻ y, G y ∂Dense.PhysicalChannel.posterior (cloud i) t x)≤C) :
    let e := physicalBlockSplit r m
    let P := wrappedGatedAmbientPrior c A cloud base
    (∫⁻ y, G (e y).2 ∂Dense.PhysicalChannel.posterior P t (e.symm (z,x)))≤C := by
  intro e P
  let w := e.symm (z,x)
  let d := ENNReal.ofReal (smoothedDensity P t w)
  let _ : IsProbabilityMeasure P := wrappedGatedAmbientPrior_probability c A hA hB cloud hCloud base
  have hd : d≠0 := (ENNReal.ofReal_pos.2 (Dense.PhysicalChannel.smoothedDensity_pos P ht w)).ne'
  have hdt : d≠∞ := ENNReal.ofReal_ne_top
  have hW := wrapped_ambient_product_posterior_formula c A hA hB cloud hCloud base z x ht
    (fun _ => 1) G measurable_const hG
  have hOne := wrapped_ambient_product_posterior_formula c A hA hB cloud hCloud base z x ht
    (fun _ => 1) (fun _ => 1) measurable_const measurable_const
  let _ : IsProbabilityMeasure (Dense.PhysicalChannel.posterior P t w) :=
    Dense.PhysicalChannel.isProbabilityMeasure_posterior P t w
  let _ : IsProbabilityMeasure (Dense.PhysicalChannel.posterior base t x) :=
    Dense.PhysicalChannel.isProbabilityMeasure_posterior base t x
  have hProb (i : I) : IsProbabilityMeasure (Dense.PhysicalChannel.posterior (cloud i) t x) := by
    let _ : IsProbabilityMeasure (cloud i) := hCloud i
    exact Dense.PhysicalChannel.isProbabilityMeasure_posterior (cloud i) t x
  dsimp only at hW hOne
  simp only [mul_one,lintegral_const,measure_univ,fun i => (hProb i).measure_univ] at hOne
  simp only [one_mul,mul_one] at hW
  have hBound : d*(∫⁻ y, G (e y).2 ∂Dense.PhysicalChannel.posterior P t w)≤d*C := by
    rw [show d*(∫⁻ y,G (e y).2 ∂Dense.PhysicalChannel.posterior P t w)=_ from hW,
      show d=_ from hOne]
    rw [mul_assoc,Finset.sum_mul]
    apply mul_le_mul' le_rfl (Finset.sum_le_sum ?_)
    intro i _
    rw [mul_assoc,add_mul]
    apply mul_le_mul' le_rfl (add_le_add _ _)
    · rw [mul_assoc]
      exact mul_le_mul' le_rfl (mul_le_mul' le_rfl hb)
    · rw [mul_assoc]
      exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (hc i))
  have H := mul_le_mul' (le_refl (d⁻¹)) hBound
  rw [← mul_assoc,ENNReal.inv_mul_cancel hd hdt,one_mul,← mul_assoc,
    ENNReal.inv_mul_cancel hd hdt,one_mul] at H
  exact H

theorem wrapped_ambient_label_posterior_bound
    (c : I → Euc r) (A : I → Euc r → ℝ) (hA : ∀ i,Measurable (A i))
    (hB : ∀ i y,A i y∈Icc 0 1)
    (cloud : I → Measure (Euc m)) (hCloud : ∀ i,IsProbabilityMeasure (cloud i))
    (base : Measure (Euc m)) [IsProbabilityMeasure base]
    (z : Euc r) (x : Euc m) {t : ℝ} (ht : 0<t)
    (F : Euc r → ℝ≥0∞) (hF : Measurable F) (C K : ℝ≥0∞)
    (hC : ∀ i, (∫⁻ y,F y ∂wrappedLabelBridgeLaw (c i) z t)≤C)
    (hK : ∀ i, ENNReal.ofReal (smoothedDensity (cloud i) t x)≤
      K*ENNReal.ofReal (smoothedDensity base t x)) :
    let e := physicalBlockSplit r m
    let P := wrappedGatedAmbientPrior c A cloud base
    (∫⁻ y,F (e y).1 ∂Dense.PhysicalChannel.posterior P t (e.symm (z,x)))≤2*(1+K)*C := by
  intro e P
  let w := e.symm (z,x)
  let d := ENNReal.ofReal (smoothedDensity P t w)
  let d₀ := ENNReal.ofReal (smoothedDensity base t x)
  let d₁ := fun i => ENNReal.ofReal (smoothedDensity (cloud i) t x)
  let B := fun i => wrappedLabelBridgeLaw (c i) z t
  let k := (Fintype.card I:ℝ≥0∞)⁻¹
  let J := fun i => ENNReal.ofReal (gaussianKernel r (1+t) (z-c i))
  let p := fun i (y : Euc r) => ENNReal.ofReal (A i y/2)
  let q := fun i (y : Euc r) => ENNReal.ofReal (1-A i y/2)
  let _ : IsProbabilityMeasure P := wrappedGatedAmbientPrior_probability c A hA hB cloud hCloud base
  have hd : d≠0 := (ENNReal.ofReal_pos.2 (Dense.PhysicalChannel.smoothedDensity_pos P ht w)).ne'
  have hdt : d≠∞ := ENNReal.ofReal_ne_top
  let _ : IsProbabilityMeasure (Dense.PhysicalChannel.posterior P t w) :=
    Dense.PhysicalChannel.isProbabilityMeasure_posterior P t w
  let _ : IsProbabilityMeasure (Dense.PhysicalChannel.posterior base t x) :=
    Dense.PhysicalChannel.isProbabilityMeasure_posterior base t x
  have hProb (i : I) : IsProbabilityMeasure (Dense.PhysicalChannel.posterior (cloud i) t x) := by
    let _ : IsProbabilityMeasure (cloud i) := hCloud i
    exact Dense.PhysicalChannel.isProbabilityMeasure_posterior (cloud i) t x
  have hW := wrapped_ambient_product_posterior_formula c A hA hB cloud hCloud base z x ht
    F (fun _ => 1) hF measurable_const
  have hOne := wrapped_ambient_product_posterior_formula c A hA hB cloud hCloud base z x ht
    (fun _ => 1) (fun _ => 1) measurable_const measurable_const
  dsimp only at hW hOne
  simp only [mul_one,lintegral_const,measure_univ,fun i => (hProb i).measure_univ] at hOne hW
  change d = k*(∑ i, J i*((∫⁻ y,q i y ∂B i)*d₀+(∫⁻ y,p i y ∂B i)*d₁ i)) at hOne
  change d*(∫⁻ y,F (e y).1 ∂Dense.PhysicalChannel.posterior P t w)=
    k*(∑ i, J i*((∫⁻ y,q i y*F y ∂B i)*d₀+(∫⁻ y,p i y*F y ∂B i)*d₁ i)) at hW
  have hHalf (i : I) : (1/2:ℝ≥0∞)≤∫⁻ y,q i y ∂B i := by
    let _ : IsProbabilityMeasure (B i) := physicalShiftGaussian_probability (by positivity : 0<t/(1+t)) _
    calc
      _ = ∫⁻ _ : Euc r,(1/2:ℝ≥0∞) ∂B i := by rw [lintegral_const,measure_univ,mul_one]
      _ ≤ _ := by
        apply lintegral_mono
        intro y
        unfold q
        rw [← ENNReal.ofReal_one,← ENNReal.ofReal_ofNat (n:=2),← ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2)]
        exact ENNReal.ofReal_le_ofReal (by linarith [(hB i y).2])
  have hP (i : I) (y : Euc r) : p i y≤1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith [(hB i y).2])
  have hQ (i : I) (y : Euc r) : q i y≤1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith [(hB i y).1])
  have hGated (i : I) (a : Euc r → ℝ≥0∞) (ha : ∀ y,a y≤1) :
      (∫⁻ y, a y*F y ∂B i)≤C :=
    (lintegral_mono (fun y => (mul_le_mul' (ha y) (le_refl (F y))).trans_eq (one_mul _))).trans (hC i)
  have hLower : k*(∑ i, J i*((1/2)*d₀))≤d := by
    rw [hOne]
    apply mul_le_mul' le_rfl
    apply Finset.sum_le_sum
    intro i _
    refine mul_le_mul' le_rfl ?_
    exact (mul_le_mul' (hHalf i) le_rfl).trans le_self_add
  have H : d*(∫⁻ y,F (e y).1 ∂Dense.PhysicalChannel.posterior P t w)≤d*(2*(1+K)*C) := by
    rw [hW]
    calc
      _ ≤ k*(∑ i, J i*(C*d₀+C*(K*d₀))) := by
        apply mul_le_mul' le_rfl
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul' le_rfl (add_le_add (mul_le_mul' (hGated i _ (hQ i)) le_rfl)
          (mul_le_mul' (hGated i _ (hP i)) (hK i)))
      _ = (k*(∑ i, J i*((1/2)*d₀)))*(2*(1+K)*C) := by
        rw [mul_assoc,Finset.sum_mul]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        have h2 : (1/2:ℝ≥0∞)*2=1 := by
          rw [one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
        calc
          _ = J i*(1*(C*d₀)+K*(C*d₀)) := by rw [one_mul]; ac_rfl
          _ = J i*((1+K)*(C*d₀)) := by rw [add_mul]
          _ = J i*(((1/2:ℝ≥0∞)*2)*((1+K)*(C*d₀))) := by rw [h2,one_mul]
          _ = _ := by ac_rfl
      _ ≤ _ := mul_le_mul' hLower le_rfl
  have h := mul_le_mul' (le_refl d⁻¹) H
  rw [← mul_assoc,ENNReal.inv_mul_cancel hd hdt,one_mul,← mul_assoc,
    ENNReal.inv_mul_cancel hd hdt,one_mul] at h
  exact h

end
end DiffusionLower.Revision20261203
