import DiffusionLower.Revision20261203.PreprocessingWrappedA19
import DiffusionLower.Revision20261203.PreprocessingWrappedHoeffding
import DiffusionLower.SquareRoot.ImportanceCutoff

/-! Independent coordinate likelihoods under the actual normalized
tilted torus law in (A.20). The individual shifted factors need not
share the same presentation, so the product statement is non-iid. -/

open MeasureTheory ProbabilityTheory Real Set
open DiffusionLower.SquareRoot.ImportanceCutoff
open scoped ENNReal NNReal

namespace DiffusionLower.Revision20261203
noncomputable section

private theorem wrapped_map_withDensity_equiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (e : X ≃ᵐ Y) (mu : Measure X) (w : X → ℝ≥0∞) (hw : Measurable w) :
    (mu.withDensity w).map e=(mu.map e).withDensity (w ∘ e.symm) := by
  ext E hE
  rw [Measure.map_apply e.measurable hE,withDensity_apply _ (hE.preimage e.measurable),
    withDensity_apply _ hE,setLIntegral_map hE (hw.comp e.symm.measurable) e.measurable]
  simp only [Function.comp_apply,e.symm_apply_apply]

theorem wrapped_pi_product_tilt {X : Type*} [MeasurableSpace X] (mu : Measure X)
    [IsProbabilityMeasure mu] (m : ℕ) (w : Fin m → X → ℝ≥0∞)
    (hw : ∀ i, Measurable (w i)) (hNorm : ∀ i, (∫⁻ x, w i x ∂mu)=1) :
    Measure.pi (fun i : Fin m => mu.withDensity (w i)) =
      (Measure.pi (fun _ : Fin m => mu)).withDensity (fun x => ∏ i, w i (x i)) := by
  induction m with
  | zero =>
    let _ (i : Fin 0) : IsProbabilityMeasure (mu.withDensity (w i)) := Fin.elim0 i
    have he : (fun x : Fin 0 → X => ∏ i, w i (x i))=1 := by funext x; simp
    rw [he,withDensity_one]
    apply Measure.pi_eq
    intro r hr
    simp
  | succ m ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => X) 0
    let P := Measure.pi (fun _ : Fin (m+1) => mu)
    let W := fun i : Fin (m+1) => mu.withDensity (w i)
    let _ (i : Fin (m+1)) : IsProbabilityMeasure (W i) := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,hNorm i]⟩
    let F := fun (u : Fin m → X) => ∏ i, w i.succ (u i)
    have hF : Measurable F := Finset.measurable_prod _ (fun i _ => (hw i.succ).comp (measurable_pi_apply i))
    have hP : P.map e=mu.prod (Measure.pi (fun _ : Fin m => mu)) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => mu) 0).map_eq
    have hW := (measurePreserving_piFinSuccAbove W 0).map_eq
    apply e.measurableEmbedding.map_injective
    change (Measure.pi W).map e=(P.withDensity (fun x => ∏ i, w i (x i))).map e
    change (Measure.pi W).map e = _ at hW
    have hAll : Measurable (fun x : Fin (m+1) → X => ∏ i, w i (x i)) :=
      Finset.measurable_prod _ (fun i _ => (hw i).comp (measurable_pi_apply i))
    rw [hW]
    simp only [W,Fin.succAbove_zero]
    rw [ih (fun i => w i.succ) (fun i => hw i.succ) (fun i => hNorm i.succ),
      wrapped_map_withDensity_equiv e P _ hAll,hP]
    change (mu.withDensity (w 0)).prod ((Measure.pi (fun _ : Fin m => mu)).withDensity F)=_
    rw [prod_withDensity (hw 0) hF]
    congr 1
    funext x
    simp only [Function.comp_apply, Fin.prod_univ_succ, F]
    rfl

def wrappedScalarLower (ell : ℝ) (s : ℝ≥0) : ℝ :=
  ell*((sqrt (2*π*(s:ℝ)))⁻¹*exp (-ell^2/(2*(s:ℝ))))

theorem wrappedScalarLower_pos {ell : ℝ} (hL : 0 < ell) {s : ℝ≥0} (hs : 0 < s) :
    0 < wrappedScalarLower ell s := by
  unfold wrappedScalarLower
  positivity

theorem wrappedScalarLower_le {ell : ℝ} (hL : 0 < ell) {s : ℝ≥0} (hs : 0 < s) (u : ℝ) :
    wrappedScalarLower ell s ≤ realWrappedGaussian ell s u := by
  let j : ℤ := ⌊u/ell⌋
  let v := u-ell*j
  have h0 : 0 ≤ v := by
    have H := (le_div_iff₀ hL).1 (Int.floor_le (u/ell))
    unfold v j
    linarith
  have h1 : v < ell := by
    have H := (div_lt_iff₀ hL).1 (Int.lt_floor_add_one (u/ell))
    unfold v j
    linarith
  have hPer : realWrappedGaussian ell s v=realWrappedGaussian ell s u := by
    rw [realWrappedGaussian_eq_actual hL hs,realWrappedGaussian_eq_actual hL hs]
    rw [← periodicOneDimWeight_integer_shift ell (gaussianPDF 0 s) v j]
    congr 2
    unfold v
    ring
  rw [← hPer]
  have hSummable := (summable_gaussianPDF_real_wrapped hL hs v).mul_left ell
  have hOne := hSummable.le_tsum (i:= (0:ℤ))
    (fun n _ => mul_nonneg hL.le (gaussianPDFReal_nonneg _ _ _))
  simp only [Int.cast_zero,mul_zero,add_zero] at hOne
  change _ ≤ ∑' n : ℤ, ell*gaussianPDFReal 0 s (v+ell*n)
  refine le_trans ?_ hOne
  unfold wrappedScalarLower gaussianPDFReal
  simp only [sub_zero]
  apply mul_le_mul_of_nonneg_left _ hL.le
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.2
  exact div_le_div_of_nonneg_right
    (neg_le_neg ((sq_le_sq₀ h0 hL.le).2 h1.le)) (by positivity)

theorem wrappedWordReal_as_product {m : ℕ} {ell : ℝ} (hL : 0 < ell) {s : ℝ≥0} (hs : 0 < s)
    (p : Euc m) (u : Fin m → ℝ) :
    wrappedWordReal ell s p u = ∏ i, realWrappedGaussian ell s (u i-p i) := by
  unfold wrappedWordReal wrappedWordENN
  rw [ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ => (realWrappedGaussian_eq_actual hL hs _).symm

theorem wrappedWordReal_pos {m : ℕ} {ell : ℝ} (hL : 0 < ell) {s : ℝ≥0} (hs : 0 < s)
    (p : Euc m) (u : Fin m → ℝ) : 0 < wrappedWordReal ell s p u := by
  rw [wrappedWordReal_as_product hL hs]
  exact Finset.prod_pos (fun i _ => (wrappedScalarLower_pos hL hs).trans_le (wrappedScalarLower_le hL hs _))

theorem wrapped_word_actual_tilt {m : ℕ} {ell : ℝ} (hL : 0 < ell) {s : ℝ≥0} (hs : 0 < s)
    (p : Euc m) :
    weightedLaw (Measure.pi (fun _ : Fin m => wrappedPhaseLaw ell)) (wrappedWordReal ell s p) =
      Measure.pi (fun i : Fin m => (wrappedPhaseLaw ell).withDensity
        (fun u => periodicOneDimWeight ell (gaussianPDF 0 s) (u-p i))) := by
  let _ : IsProbabilityMeasure (wrappedPhaseLaw ell) := wrappedPhaseLaw_probability hL
  have H := wrapped_pi_product_tilt (wrappedPhaseLaw ell) m
    (fun i u => periodicOneDimWeight ell (gaussianPDF 0 s) (u-p i))
    (fun i => (measurable_periodicOneDimWeight ell (measurable_gaussianPDF _ _)).comp (by fun_prop))
    (fun i => by
      simp_rw [sub_eq_add_neg]
      exact wrapped_gaussian_phase_mean hL hs.ne' (-p i))
  rw [H]
  unfold weightedLaw wrappedWordReal
  congr 1
  funext u
  exact ENNReal.ofReal_toReal (wrappedWordENN_ne_top hL hs p u)

theorem wrapped_pi_bounded_centered_hoeffding_right {X : Type*} [MeasurableSpace X]
    {m : ℕ} (mu : Fin m → Measure X) [∀ i, IsProbabilityMeasure (mu i)]
    (f : Fin m → X → ℝ) (hf : ∀ i, Measurable (f i))
    {lo hi : ℝ} (hb : ∀ i x, f i x ∈ Icc lo hi) {r : ℝ} (hr : 0 ≤ r) :
    (Measure.pi mu).real {p | r ≤ ∑ i, (f i (p i) - ∫ x, f i x ∂mu i)} ≤
      exp (-r^2/(2*(m:ℝ)*((‖hi-lo‖₊/2)^2:ℝ≥0))) := by
  let F := fun i : Fin m => fun p : Fin m → X => f i (p i)-∫ x, f i x ∂mu i
  let c : ℝ≥0 := (‖hi-lo‖₊/2)^2
  have hIndep : iIndepFun F (Measure.pi mu) :=
    iIndepFun_pi (fun i => ((hf i).sub_const _).aemeasurable)
  have hSub (i : Fin m) : HasSubgaussianMGF (F i) c (Measure.pi mu) := by
    have hComp : Measurable (fun p : Fin m → X => f i (p i)) :=
      (hf i).comp (measurable_pi_apply i)
    have H := hasSubgaussianMGF_of_mem_Icc (μ:=Measure.pi mu) hComp.aemeasurable
      (Filter.Eventually.of_forall (fun p => hb i (p i)))
    have hInt : (∫ p : Fin m → X, f i (p i) ∂Measure.pi mu) = ∫ x, f i x ∂mu i :=
      integral_comp_eval (hf i).aestronglyMeasurable
    rw [hInt] at H
    exact H
  have H := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hIndep
    (s:=Finset.univ) (c:=fun _ => c) (fun i _ => hSub i) hr
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,NNReal.coe_mul,
    NNReal.coe_natCast] at H
  simpa only [F,c,mul_assoc] using H

theorem wrapped_pi_bounded_centered_hoeffding {X : Type*} [MeasurableSpace X]
    {m : ℕ} (mu : Fin m → Measure X) [∀ i, IsProbabilityMeasure (mu i)]
    (f : Fin m → X → ℝ) (hf : ∀ i, Measurable (f i))
    {lo hi : ℝ} (hb : ∀ i x, f i x ∈ Icc lo hi) {r : ℝ} (hr : 0 ≤ r) :
    (Measure.pi mu).real {p | r ≤ |∑ i, (f i (p i) - ∫ x, f i x ∂mu i)|} ≤
      2*exp (-r^2/(2*(m:ℝ)*((‖hi-lo‖₊/2)^2:ℝ≥0))) := by
  let nu := Measure.pi mu
  let F := fun p : Fin m → X => ∑ i, (f i (p i)-∫ x, f i x ∂mu i)
  let E := fun a : Bool => if a then {p : Fin m → X | r ≤ F p} else {p | r ≤ -F p}
  have hF : {p : Fin m → X | r ≤ |F p|}=E true ∪ E false := by
    ext p
    simp [E,le_abs]
  have hPos : nu.real (E true) ≤ exp (-r^2/(2*(m:ℝ)*((‖hi-lo‖₊/2)^2:ℝ≥0))) :=
    wrapped_pi_bounded_centered_hoeffding_right mu f hf hb hr
  have hNeg : nu.real (E false) ≤ exp (-r^2/(2*(m:ℝ)*((‖hi-lo‖₊/2)^2:ℝ≥0))) := by
    have H := wrapped_pi_bounded_centered_hoeffding_right mu (fun i x => -f i x)
      (fun i => (hf i).neg) (lo:=-hi) (hi:=-lo) (fun i x => ⟨neg_le_neg (hb i x).2,neg_le_neg (hb i x).1⟩) hr
    have hW : -lo - -hi=hi-lo := by ring
    have hS (p : Fin m → X) :
        (∑ i, (-f i (p i) - ∫ x, -f i x ∂mu i)) = -F p := by
      unfold F
      simp_rw [integral_neg]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl ?_
      intro i _
      ring
    simpa only [E,Bool.false_eq_true,ite_false,hS,hW] using H
  change nu.real {p | r ≤ |F p|} ≤ _
  rw [hF]
  exact (measureReal_union_le _ _).trans ((add_le_add hPos hNeg).trans_eq (by ring))

theorem wrapped_word_information_two_sided {m : ℕ} {ell : ℝ} (hL : 0 < ell) {s : ℝ≥0} (hs : 0 < s)
    (p : Euc m) {r : ℝ} (hr : 0 ≤ r) :
    let mu := Measure.pi (fun _ : Fin m => wrappedPhaseLaw ell)
    let W := wrappedWordReal ell s p
    let lo := log (wrappedScalarLower ell s)
    let hi := log (wrappedScalarUpper ell s)
    (weightedLaw mu W).real {u | r ≤ |log (W u)-informationMean mu W|} ≤
      2*exp (-r^2/(2*(m:ℝ)*((‖hi-lo‖₊/2)^2:ℝ≥0))) := by
  intro mu W lo hi
  let m1 := wrappedPhaseLaw ell
  let k := fun i : Fin m => fun u => periodicOneDimWeight ell (gaussianPDF 0 s) (u-p i)
  let nu := fun i : Fin m => m1.withDensity (k i)
  let f := fun i : Fin m => fun u => log (realWrappedGaussian ell s (u-p i))
  let _ (i : Fin m) : IsProbabilityMeasure (nu i) := ⟨by
    unfold nu
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    simpa only [m1,k,sub_eq_add_neg] using wrapped_gaussian_phase_mean hL hs.ne' (-p i)⟩
  have hM : weightedLaw mu W=Measure.pi nu := wrapped_word_actual_tilt hL hs p
  have hMeas (i : Fin m) : Measurable (f i) := by
    have hc : Continuous (realWrappedGaussian ell s) := continuous_iff_continuousAt.2
      (fun u => (hasDerivAt_realWrappedGaussian hL hs u).continuousAt)
    exact (hc.measurable.comp (measurable_id.sub_const (p i))).log
  have hPos (i : Fin m) (u : ℝ) : 0 < realWrappedGaussian ell s (u-p i) :=
    (wrappedScalarLower_pos hL hs).trans_le (wrappedScalarLower_le hL hs _)
  have hBound (i : Fin m) (u : ℝ) : f i u ∈ Icc lo hi :=
    ⟨log_le_log (wrappedScalarLower_pos hL hs) (wrappedScalarLower_le hL hs _),
     log_le_log (hPos i u) (realWrappedGaussian_envelope hL hs _)⟩
  have hLog (u : Fin m → ℝ) : log (W u)=∑ i, f i (u i) := by
    unfold W f
    rw [wrappedWordReal_as_product hL hs,Real.log_prod]
    exact fun i _ => (hPos i (u i)).ne'
  have hInt (i : Fin m) : Integrable (f i) (nu i) := by
    apply (integrable_const (μ:=nu i) (|lo|+|hi|)).mono' (hMeas i).aestronglyMeasurable
    filter_upwards [] with u
    rw [Real.norm_eq_abs]
    have H := hBound i u
    exact abs_le.2 ⟨by linarith [H.1,neg_abs_le lo,abs_nonneg hi],
      by linarith [H.2,le_abs_self hi,abs_nonneg lo]⟩
  have hI : informationMean mu W = ∑ i, ∫ x, f i x ∂nu i := by
    unfold informationMean
    rw [hM]
    simp_rw [hLog]
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl (fun i _ => integral_comp_eval (hMeas i).aestronglyMeasurable)
    · intro i _
      exact (measurePreserving_eval nu i).integrable_comp_of_integrable (hInt i)
  rw [hM]
  simp_rw [hLog,hI,← Finset.sum_sub_distrib]
  exact wrapped_pi_bounded_centered_hoeffding nu f hMeas hBound hr

end
end DiffusionLower.Revision20261203
