import DiffusionLower.Revision20261203.PreprocessingLabeledJointLowScore
import DiffusionLower.CurrentManuscript.DenseInputs

/-! Conditional Jensen at every positive variance, with the genuine local score-error integral. -/

noncomputable section
open MeasureTheory ProbabilityTheory InnerProductSpace Set
open scoped ENNReal BigOperators
namespace DiffusionLower.CurrentManuscript
open Revision20261203
set_option maxHeartbeats 2200000
variable {I : Type*} [Fintype I] [Nonempty I] {r m M : ℕ}

def currentLabeledLowVarianceError (m L : ℕ) (a R t E₀ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (R^2/t)*
    (ENNReal.ofReal (((L:ℝ)*Real.exp (-a/(4*t)))^2)+
      ENNReal.ofReal ((L:ℝ)*Real.exp (-a/(32*t))))+
    ENNReal.ofReal E₀+ENNReal.ofReal (4*m/t)*
      ENNReal.ofReal ((L:ℝ)*Real.exp (-a/(32*t)))

theorem current_labeled_low_source_score_bound (hm : 0<m) (hM : 1≤M)
    (books : I → Dense.Revised.Book m M) (c : I → Euc r) {T β K E E₀ t a R : ℝ}
    (hb : 0≤β) (hb' : β≤1/2)
    (ht : 0<t) (hT : 0<T) (ha : 0<a) (hR : 0≤R)
    (hLocalBudget : ∀ j, ENNReal.ofReal t*(∫⁻ x, ENNReal.ofReal
      (‖Dense.Revised.oracle (books j) β K E t x-exactScore (Dense.Revised.prior (books j) β) t x‖^2)
      ∂smoothed (Dense.Revised.prior (books j) β) t) ≤ ENNReal.ofReal E₀)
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
        ENNReal.ofReal E₀+ENNReal.ofReal (4*m/t)*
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
    _ ≤ (T₀*M₀)*(A₀+Q₀)+ENNReal.ofReal E₀+(T₀*M₁)*Q₀ := by
      refine add_le_add (add_le_add (mul_le_mul' le_rfl ?_) ?_) (mul_le_mul' le_rfl ?_)
      · exact true_smoothed_label_center_error_weight c j ha ht0 hSep
      · exact hLocalBudget j
      · exact true_smoothed_label_bad_gate c j ha ht0 hT hSep hsmall
    _ = _ := by rw [hM₀,hM₁]


theorem current_labeled_low_joint_score_bound (hm : 0<m) (hM : 1≤M)
    (books : I → Dense.Revised.Book m M) (c : I → Euc r) {T β K E E₀ t a R : ℝ}
    (hb : 0≤β) (hb' : β≤1/2)
    (ht : 0<t) (hT : 0<T) (ha : 0<a) (hR : 0≤R)
    (hLocalBudget : ∀ j, ENNReal.ofReal t*(∫⁻ x, ENNReal.ofReal
      (‖Dense.Revised.oracle (books j) β K E t x-exactScore (Dense.Revised.prior (books j) β) t x‖^2)
      ∂smoothed (Dense.Revised.prior (books j) β) t) ≤ ENNReal.ofReal E₀)
    (ψ ζ : ℝ → ℝ) (hψ0 : ∀ w≤1/2, ψ w=0) (hψ1 : ∀ w≥3/4, ψ w=1)
    (hψ : ∀ w, ψ w∈Icc (0:ℝ) 1) (hζ : ζ t=1)
    (hψm : Measurable ψ) (hζm : Measurable ζ)
    (hsmall : (Fintype.card I:ℝ)*Real.exp (-a/(4*T))≤1/4)
    (hC : ∀ i j, ‖c i-c j‖≤R) (hSep : ∀ j i, i≠j → a≤‖c i-c j‖^2) :
    ENNReal.ofReal t *
      (∫⁻ y, ENNReal.ofReal (‖actualLabeledDenseField books c T β K E ψ ζ t y-
          exactScore (ambientLabeledDensePrior c books β) t y‖^2)
        ∂smoothed (ambientLabeledDensePrior c books β) t) ≤
      currentLabeledLowVarianceError m (Fintype.card I) a R t E₀ := by
  let ν := fun i => Dense.Revised.prior (books i) β
  let A := ambientLabeledPrior c ν
  let s := actualLabeledDenseField books c T β K E ψ ζ t
  let W := (Fintype.card I:ℝ≥0∞)⁻¹
  let t₀ := ENNReal.ofReal t
  let G := currentLabeledLowVarianceError m (Fintype.card I) a R t E₀
  have hν (i : I) : IsProbabilityMeasure (ν i) :=
    Dense.Revised.isProbabilityMeasure_prior hm hM (books i) hb (by linarith)
  let _ : ∀ i, IsProbabilityMeasure (ν i) := hν
  have hN (i : I) : MemLp id 2 (ν i) :=
    MemLp.of_bound (by fun_prop) _ (Dense.Revised.ae_norm_prior_le (books i) β)
  have ht0 : 0<t := by linarith
  have hs : Measurable s := by
    have H : s=fun y => actualLabeledDenseBorel books c T β K E ψ ζ (t,y) :=
      funext (fun y => (actualLabeledDenseBorel_eq_at hm books c T β K E ψ ζ ht0 y).symm)
    rw [H]
    exact (actualLabeledDenseBorel_measurable hm hM books c T hb hb' K E ψ ζ hψm hζm).comp
      (measurable_const.prodMk measurable_id)
  let F := fun i => ∫⁻ y, ENNReal.ofReal (‖s y-
      physical_score_join (exactScore (Measure.dirac (c i)) t (physicalBlockSplit r m y).1)
        (exactScore (ν i) t (physicalBlockSplit r m y).2)‖^2)
    ∂smoothed (ambientLabeledSource c ν i) t
  have hF (i : I) : t₀*F i ≤ G :=
    current_labeled_low_source_score_bound hm hM books c hb hb' ht hT ha hR hLocalBudget ψ ζ
      hψ0 hψ1 hψ hζ hsmall i (fun j => hC j i) (hSep i)
  have hL : (Fintype.card I:ℝ≥0∞)≠0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ‹Nonempty I›).ne'
  calc
    _ ≤ t₀*(W*∑ i, F i) := mul_le_mul' le_rfl
      (actual_labeled_integrated_conditional_score_loss c ν hν hN ht0 s hs)
    _ = W*∑ i, t₀*F i := by rw [mul_left_comm,Finset.mul_sum]
    _ ≤ W*∑ _ : I, G := mul_le_mul' le_rfl (Finset.sum_le_sum (fun i _ => hF i))
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      unfold W
      rw [← mul_assoc,ENNReal.inv_mul_cancel hL (ENNReal.natCast_ne_top _),one_mul]

end DiffusionLower.CurrentManuscript
