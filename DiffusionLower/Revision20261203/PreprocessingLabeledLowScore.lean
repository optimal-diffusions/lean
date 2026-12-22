import DiffusionLower.Revision20261203.PreprocessingLabeledLowPointwise
import DiffusionLower.Revision20261203.PreprocessingLabeledSourceLoss
import DiffusionLower.Revision20261203.PreprocessingLabeledGateTail
import DiffusionLower.Revision20261203.PreprocessingLabeledActualRecognition

/-! The low-variance score bound of Remark 3.8 before choosing the
dimension constants. A fresh physical source pays its real book error
and a Gaussian label error, not a loss on exponentially many books. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Set
open scoped ENNReal BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2200000

variable {I : Type*} [Fintype I] {r m M : ℕ}

omit [Fintype I] in
theorem actual_smoothed_labeled_source_split (c : I → Euc r)
    (ν : I → Measure (Euc m)) (i : I) (hν : IsProbabilityMeasure (ν i))
    {t : ℝ} (ht : 0<t) :
    (smoothed (ambientLabeledSource c ν i) t).map (physicalBlockSplit r m)=
      (smoothed (Measure.dirac (c i)) t).prod (smoothed (ν i) t) := by
  have h := actual_smoothed_ambientLabeled_split (I:=PUnit.{1}) (fun _ => c i) (fun _ => ν i)
    (fun _ => hν) ht
  simpa only [ambientLabeledPrior,Fintype.card_punit,ENat.toENNReal_one,Nat.cast_one,
    inv_one,Fintype.sum_unique,one_smul,ambientLabeledSource] using h

theorem measurable_denseLabelWeight_at (c : I → Euc r) (t : ℝ) (j : I) :
    Measurable (fun z => denseLabelWeight c t z j) := by
  unfold denseLabelWeight
  exact (show Measurable (fun z : Euc r => Real.exp (-‖z-c j‖^2/(2*t))) by fun_prop).div
    (Finset.measurable_sum _ (fun i _ => by fun_prop))

theorem actual_dense_book_normalized_error (hm : 0<m) (hM : 1≤M)
    (C : Dense.Revised.Book m M) {β K t E : ℝ} (hb : 0≤β) (hb' : β≤1/2)
    (hK : 0<K) (ht : 1≤t) (hE : 0<E) :
    ENNReal.ofReal t*(∫⁻ x, ENNReal.ofReal (‖Dense.Revised.oracle C β K E t x-
      exactScore (Dense.Revised.prior C β) t x‖^2) ∂smoothed (Dense.Revised.prior C β) t) ≤
        ENNReal.ofReal (2*E) := by
  have ht0 : 0<t := by linarith
  rw [← ofReal_integral_eq_lintegral_ofReal
    (Dense.Revised.integrable_oracle_error hm hM C hb hb' hK ht0 E)
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _)),← ENNReal.ofReal_mul ht0.le]
  exact ENNReal.ofReal_le_ofReal (Dense.Revised.oracle_energy_le hm hM C hb hb' hK ht hE)

variable [Nonempty I]

theorem actual_labeled_low_source_score_bound (hm : 0<m) (hM : 1≤M)
    (books : I → Dense.Revised.Book m M) (c : I → Euc r) {T β K E t a R : ℝ}
    (hb : 0≤β) (hb' : β≤1/2) (hK : 0<K) (hE : 0<E)
    (ht : 1≤t) (hT : 0<T) (ha : 0<a) (hR : 0≤R)
    (ψ ζ : ℝ → ℝ) (hψ0 : ∀ w≤1/2, ψ w=0) (hψ1 : ∀ w≥3/4, ψ w=1)
    (hψ : ∀ w, ψ w∈Icc (0:ℝ) 1) (hζ : ζ t=1)
    (hsmall : (Fintype.card I:ℝ)*Real.exp (-a/(4*T))≤1/4)
    (j : I) (hC : ∀ i, ‖c i-c j‖≤R) (hSep : ∀ i ≠ j, a≤‖c i-c j‖^2) :
    let ν := fun i => Dense.Revised.prior (books i) β
    ENNReal.ofReal t *
      (∫⁻ y, ENNReal.ofReal (‖actualLabeledDenseField books c T β K E ψ ζ t y-
        physical_score_join (exactScore (Measure.dirac (c j)) t (physicalBlockSplit r m y).1)
          (exactScore (ν j) t (physicalBlockSplit r m y).2)‖^2) ∂smoothed (ambientLabeledSource c ν j) t) ≤
      ENNReal.ofReal (R^2/t)*
        (ENNReal.ofReal (((Fintype.card I:ℝ)*Real.exp (-a/(4*t)))^2)+
          ENNReal.ofReal ((Fintype.card I:ℝ)*Real.exp (-a/(32*t))))+
        ENNReal.ofReal (2*E)+ENNReal.ofReal (4*m/t)*
          ENNReal.ofReal ((Fintype.card I:ℝ)*Real.exp (-a/(32*t))) := by
  dsimp only
  have ht0 : 0<t := by linarith
  let e := physicalBlockSplit r m
  let ν := fun i => Dense.Revised.prior (books i) β
  let Z := smoothed (Measure.dirac (c j)) t
  let X := smoothed (ν j) t
  let P := smoothed (ambientLabeledSource c ν j) t
  let _ : IsProbabilityMeasure (ν j) := Dense.Revised.isProbabilityMeasure_prior hm hM (books j) hb (by linarith)
  let _ : IsProbabilityMeasure Z := isProbabilityMeasure_smoothed _ _
  let _ : IsProbabilityMeasure X := isProbabilityMeasure_smoothed _ _
  let bad := {z | ¬3/4≤denseLabelWeight c T z j}
  let g := fun z => ENNReal.ofReal ((1-denseLabelWeight c t z j)^2)
  let f := fun x => ENNReal.ofReal (‖Dense.Revised.oracle (books j) β K E t x-
    exactScore (ν j) t x‖^2)
  let M₀ := ENNReal.ofReal ((R/t)^2)
  let M₁ := ENNReal.ofReal ((2*Real.sqrt m/t)^2)
  let B := bad.indicator (fun _ => M₁)
  let T₀ := ENNReal.ofReal t
  let A₀ := ENNReal.ofReal (((Fintype.card I:ℝ)*Real.exp (-a/(4*t)))^2)
  let Q₀ := ENNReal.ofReal ((Fintype.card I:ℝ)*Real.exp (-a/(32*t)))
  have hM₀ : T₀*M₀=ENNReal.ofReal (R^2/t) := by
    unfold T₀ M₀
    rw [← ENNReal.ofReal_mul ht0.le]
    congr 1
    field_simp [ht0.ne']
  have hM₁ : T₀*M₁=ENNReal.ofReal (4*m/t) := by
    unfold T₀ M₁
    rw [← ENNReal.ofReal_mul ht0.le]
    congr 1
    rw [div_pow,mul_pow,Real.sq_sqrt (by positivity)]
    field_simp [ht0.ne']
    ring
  have hBad : MeasurableSet bad :=
    (measurableSet_le measurable_const (measurable_denseLabelWeight_at c T j)).compl
  have hg : Measurable g := ((measurable_const.sub (measurable_denseLabelWeight_at c t j)).pow_const 2).ennreal_ofReal
  have hB : Measurable B := measurable_const.indicator hBad
  have hνM : MemLp id 2 (ν j) :=
    MemLp.of_bound (by fun_prop) _ (Dense.Revised.ae_norm_prior_le (books j) β)
  have hQuery : Measurable (fun x : Euc m => (books j,(t,x))) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  have hf : Measurable f :=
    (((Dense.Revised.measurable_oracle hm hM hb hb' K E).comp hQuery).sub
      (nativeScore_measurable _ hνM ht0)).norm.pow_const 2 |>.ennreal_ofReal
  have hJ : Measurable (fun p : Euc r × Euc m => M₀*g p.1+f p.2+B p.1) :=
    ((measurable_const.mul (hg.comp measurable_fst)).add (hf.comp measurable_snd)).add
      (hB.comp measurable_fst)
  have hInt : (∫⁻ p : Euc r × Euc m, M₀*g p.1+f p.2+B p.1 ∂Z.prod X) =
      M₀*(∫⁻ z, g z ∂Z)+(∫⁻ x, f x ∂X)+M₁*Z bad := by
    have hG : Measurable (fun p : Euc r × Euc m => M₀*g p.1) :=
      measurable_const.mul (hg.comp measurable_fst)
    have hQ : Measurable (fun p : Euc r × Euc m => M₀*g p.1+f p.2) :=
      hG.add (hf.comp measurable_snd)
    have hFst : Measurable (fun p : Euc r × Euc m => g p.1) := hg.comp measurable_fst
    rw [lintegral_add_left hQ,lintegral_add_left hG,
      lintegral_const_mul M₀ hFst]
    have hL : (∫⁻ p : Euc r × Euc m, g p.1 ∂Z.prod X)=∫⁻ z, g z ∂Z := by
      rw [lintegral_prod _ hFst.aemeasurable]
      simp
    have hR' : (∫⁻ p : Euc r × Euc m, f p.2 ∂Z.prod X)=∫⁻ x, f x ∂X := by
      have hFp : Measurable (fun p : Euc r × Euc m => f p.2) := hf.comp measurable_snd
      rw [lintegral_prod _ hFp.aemeasurable]
      simp
    have hB' : (∫⁻ p : Euc r × Euc m, B p.1 ∂Z.prod X)=M₁*Z bad := by
      have hBp : Measurable (fun p : Euc r × Euc m => B p.1) := hB.comp measurable_fst
      rw [lintegral_prod _ hBp.aemeasurable]
      simp only [lintegral_const,measure_univ,mul_one]
      exact lintegral_indicator_const hBad M₁
    rw [hL,hR',hB']
  have hLocal (y : Euc (r+m)) :
      ENNReal.ofReal (‖actualLabeledDenseField books c T β K E ψ ζ t y-
        physical_score_join (exactScore (Measure.dirac (c j)) t (e y).1)
          (exactScore (ν j) t (e y).2)‖^2) ≤ M₀*g (e y).1+f (e y).2+B (e y).1 := by
    have h := actual_labeled_low_pointwise_source_loss hm hM books c T hb hb' K E ψ ζ
      hψ0 hψ1 hψ ht0 hζ hR y j hC
    refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
    simp only [mul_pow]
    rw [ENNReal.ofReal_add (add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
      (by split_ifs <;> positivity),
      ENNReal.ofReal_add (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _),
      ENNReal.ofReal_mul (sq_nonneg _)]
    unfold B
    by_cases H : 3/4≤denseLabelWeight c T (e y).1 j
    · rw [ite_eq_left H,ENNReal.ofReal_zero,indicator_of_notMem (show (e y).1∉bad from not_not.2 H)]
    · rw [ite_eq_right H,indicator_of_mem (show (e y).1∈bad from H)]
  have hScore : _ ≤ M₀*(∫⁻ z, g z ∂Z)+(∫⁻ x, f x ∂X)+M₁*Z bad := calc
    _ ≤ ∫⁻ y, M₀*g (e y).1+f (e y).2+B (e y).1 ∂P := lintegral_mono hLocal
    _ = _ := by rw [← lintegral_map hJ e.continuous.measurable,
      actual_smoothed_labeled_source_split c ν j inferInstance ht0,hInt]
  calc
    _ ≤ T₀*(M₀*(∫⁻ z, g z ∂Z)+(∫⁻ x, f x ∂X)+M₁*Z bad) := mul_le_mul' le_rfl hScore
    _ = (T₀*M₀)*(∫⁻ z, g z ∂Z)+T₀*(∫⁻ x, f x ∂X)+(T₀*M₁)*Z bad := by
      simp only [mul_add,mul_assoc]
    _ ≤ (T₀*M₀)*(A₀+Q₀)+ENNReal.ofReal (2*E)+(T₀*M₁)*Q₀ := by
      refine add_le_add (add_le_add (mul_le_mul' le_rfl ?_) ?_) (mul_le_mul' le_rfl ?_)
      · exact true_smoothed_label_center_error_weight c j ha ht0 hSep
      · exact actual_dense_book_normalized_error hm hM (books j) hb hb' hK ht hE
      · exact true_smoothed_label_bad_gate c j ha ht0 hT hSep hsmall
    _ = _ := by rw [hM₀,hM₁]

end
end DiffusionLower.Revision20261203
