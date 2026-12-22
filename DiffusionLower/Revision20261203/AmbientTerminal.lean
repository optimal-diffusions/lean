import DiffusionLower.Revision20261203.AmbientTrueLaws
import DiffusionLower.Revision20261203.AmbientLogisticTails
import DiffusionLower.Revision20261203.AmbientMixtureEvents

/-! Actual two-sided bounds for the independent logistic-plus-Gaussian
noise, and original ambient half-space event separation. -/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal

namespace DiffusionLower.Revision20261203

noncomputable def ambientTerminalNoise (s t u : ℝ) : Measure ℝ :=
  ((ambientLogisticLaw s).prod (gaussianReal 0 1)).map
    (fun p : ℝ × ℝ => u+p.1+sqrt t*p.2)

theorem ambient_terminal_noise_density {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (u : ℝ) :
    ambientTerminalNoise s t u =
      volume.withDensity (fun x => ENNReal.ofReal (ambientLogisticGaussian s t (x-u))) := by
  let μ := ambientLogisticLaw s
  let _ : IsProbabilityMeasure μ := ambient_logistic_probability hs
  let σ := sqrt t
  let f := fun p : ℝ × ℝ => u+p.1+σ*p.2
  have hF : Measurable f := by fun_prop
  have hv : t.toNNReal ≠ 0 := (toNNReal_pos.mpr ht).ne'
  have hV : NNReal.mk (σ^2) (sq_nonneg σ)*(1:NNReal)=t.toNNReal := by
    apply NNReal.eq
    rw [mul_one]
    change σ^2=(t.toNNReal : ℝ)
    rw [coe_toNNReal _ ht.le,sq_sqrt ht.le]
  let F := fun p : ℝ × ℝ => gaussianPDFReal (p.1+u) (t.toNNReal) p.2
  have hM : Measurable F := by unfold F; fun_prop
  have hI (x : ℝ) : Integrable (fun y => F (y,x)) μ := by
    let C := (sqrt (2*Real.pi*t))⁻¹
    have hC : 0 ≤ C := by unfold C; positivity
    apply (integrable_const C).mono (by unfold F gaussianPDFReal; fun_prop)
    apply Eventually.of_forall
    intro y
    rw [Real.norm_of_nonneg hC, Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
    rw [gaussianPDFReal,coe_toNNReal _ ht.le]
    exact mul_le_of_le_one_right hC (exp_le_one_iff.2
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
  ext S hS
  unfold ambientTerminalNoise
  rw [Measure.map_apply hF hS, Measure.prod_apply (hF hS), withDensity_apply _ hS]
  have he (y : ℝ) : (gaussianReal 0 1) (Prod.mk y ⁻¹' f ⁻¹' S) =
      ∫⁻ z in S, ENNReal.ofReal (F (y,z)) := by
    change (gaussianReal 0 1) ((fun x => u+y+σ*x) ⁻¹' S) = _
    rw [← Measure.map_apply (show Measurable (fun x : ℝ => u+y+σ*x) by fun_prop) hS,
      show (fun x : ℝ => u+y+σ*x) = (fun x => (u+y)+x) ∘ (fun x => σ*x) by rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      mul_zero,hV,gaussianReal_map_const_add,zero_add,
      gaussianReal_of_var_ne_zero _ hv,withDensity_apply _ hS]
    simp only [gaussianPDF,F,add_comm]
  simp_rw [he]
  rw [lintegral_lintegral_swap hM.ennreal_ofReal.aemeasurable]
  apply lintegral_congr
  intro x
  rw [← ofReal_integral_eq_lintegral_ofReal (hI x)
    (Eventually.of_forall (fun y => gaussianPDFReal_nonneg _ _ _)),
    ambient_logistic_gaussian_eq_integral ht]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall (fun y => by
    change gaussianPDFReal (y+u) t.toNNReal x=gaussianPDFReal y t.toNNReal (x-u)
    rw [gaussianPDFReal_sub])

theorem ambient_calibrated_terminal_bounds {δ β : ℝ}
    (hδ : 0 < δ) (hβ : 0 < β) (hβMax : β ≤ exp (-64)) :
    let s := sqrt δ/32
    let l := log (1/β)
    let r := 4*sqrt δ*l
    (ambientTerminalNoise s δ 0).real (Ici (r/2)) ≤ β^2 ∧
      ∀ u ≥ r, 1-β^2 ≤ (ambientTerminalNoise s δ u).real (Ici (r/2)) := by
  let σ := sqrt δ
  let s := σ/32
  let l := log (1/β)
  let r := 4*σ*l
  let μ := ambientLogisticLaw s
  have hσ : 0 < σ := sqrt_pos.mpr hδ
  have hs : 0 < s := by unfold s; positivity
  let _ : IsProbabilityMeasure μ := ambient_logistic_probability hs
  let ν := μ.prod (gaussianReal 0 1)
  have hl : 64 ≤ l := by
    have H := log_le_log hβ hβMax
    rw [log_exp] at H
    unfold l; rw [one_div,log_inv]; linarith
  have hl0 : 0 ≤ l := by linarith
  have hA : exp (-(σ*l)/s) ≤ β^2/2 := by
    have he : -(σ*l)/s = -32*l := by unfold s; field_simp [hσ.ne']
    have H : exp (-32*l) ≤ exp (-3*l) := exp_le_exp.2 (by linarith)
    have hE : exp (-l) = β := by
      unfold l; rw [one_div,log_inv,neg_neg,exp_log hβ]
    have hE3 : exp (-3*l) = β^3 := by
      rw [show -3*l=(-l)+(-l)+(-l) by ring,exp_add,exp_add,hE]
      ring
    have hβ1 : β ≤ 1/2 := by
      have h := add_one_le_exp (64:ℝ)
      rw [show exp (-(64:ℝ)) = 1/exp (64:ℝ) by rw [exp_neg,one_div]] at hβMax
      exact hβMax.trans ((div_le_iff₀ (exp_pos _)).2 (by linarith))
    rw [he]
    exact H.trans (by nlinarith [mul_le_mul_of_nonneg_right hβ1 (sq_nonneg β)])
  have hB : exp (-(l^2)/2) ≤ β^2/2 := by
    have H : exp (-(l^2)/2) ≤ exp (-3*l) := exp_le_exp.2 (by nlinarith)
    have hE : exp (-l) = β := by unfold l; rw [one_div,log_inv,neg_neg,exp_log hβ]
    have hE3 : exp (-3*l) = β^3 := by
      rw [show -3*l=(-l)+(-l)+(-l) by ring,exp_add,exp_add,hE]
      ring
    rw [hE3] at H
    have hβ1 : β ≤ 1/2 := by
      have h := add_one_le_exp (64:ℝ)
      rw [show exp (-(64:ℝ)) = 1/exp (64:ℝ) by rw [exp_neg,one_div]] at hβMax
      exact hβMax.trans ((div_le_iff₀ (exp_pos _)).2 (by linarith))
    exact H.trans (by nlinarith [mul_le_mul_of_nonneg_right hβ1 (sq_nonneg β)])
  have hReal (C D : Set ℝ) (hC : MeasurableSet C) (hD : MeasurableSet D) :
      ν.real (Prod.fst ⁻¹' C) = μ.real C ∧
      ν.real (Prod.snd ⁻¹' D) = (gaussianReal 0 1).real D := by
    unfold ν
    simp only [measureReal_def, ← Measure.map_apply measurable_fst hC,
      ← Measure.map_apply measurable_snd hD]
    simp
  refine ⟨?_,?_⟩
  · let f := fun p : ℝ × ℝ => 0+p.1+σ*p.2
    let C := Ici (σ*l)
    let D := Ici l
    have hCD := hReal C D measurableSet_Ici measurableSet_Ici
    have hSub : f ⁻¹' Ici (r/2) ⊆ (Prod.fst ⁻¹' C) ∪ (Prod.snd ⁻¹' D) := by
      intro p hp
      by_contra H
      have hH : ¬σ*l ≤ p.1 ∧ ¬l ≤ p.2 := by simpa [C,D] using H
      have hP : r/2 ≤ 0+p.1+σ*p.2 := hp
      unfold r at hP
      nlinarith [mul_lt_mul_of_pos_left (lt_of_not_ge hH.2) hσ, lt_of_not_ge hH.1]
    change (ν.map f).real (Ici (r/2)) ≤ β^2
    rw [measureReal_def, Measure.map_apply (by fun_prop) measurableSet_Ici, ← measureReal_def]
    have H := (measureReal_mono (μ := ν) hSub (measure_ne_top ν _)).trans
      (measureReal_union_le (μ := ν) _ _)
    rw [hCD.1,hCD.2] at H
    have h1 := (ambient_logistic_tails hs (σ*l)).1.trans hA
    have h2 := (compact_gaussian_unit_right_tail (mean := 0) hl0).trans hB
    simp only [zero_add] at h2
    linarith
  · intro u hu
    let f := fun p : ℝ × ℝ => u+p.1+σ*p.2
    let C := Iic (-(σ*l))
    let D := Iic (-l)
    have hCD := hReal C D measurableSet_Iic measurableSet_Iic
    have hSub : f ⁻¹' (Ici (r/2))ᶜ ⊆ (Prod.fst ⁻¹' C) ∪ (Prod.snd ⁻¹' D) := by
      intro p hp
      by_contra H
      have hH : ¬p.1 ≤ -(σ*l) ∧ ¬p.2 ≤ -l := by simpa [C,D] using H
      have hP : ¬r/2 ≤ u+p.1+σ*p.2 := hp
      apply hP
      change r ≤ u at hu
      unfold r at hu ⊢
      nlinarith [mul_lt_mul_of_pos_left (lt_of_not_ge hH.2) hσ, lt_of_not_ge hH.1]
    let _ : IsProbabilityMeasure (ν.map f) :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
    have hMass : (ν.map f).real (Ici (r/2))ᶜ ≤ β^2 := by
      rw [measureReal_def, Measure.map_apply (by fun_prop) measurableSet_Ici.compl, ← measureReal_def]
      have H := (measureReal_mono (μ := ν) hSub (measure_ne_top ν _)).trans
        (measureReal_union_le (μ := ν) _ _)
      rw [hCD.1,hCD.2] at H
      have h1 := (ambient_logistic_tails hs (σ*l)).2.trans hA
      have h2 := (compact_gaussian_unit_left_tail (mean := 0) hl0).trans hB
      simp only [zero_sub] at h2
      linarith
    rw [measureReal_compl measurableSet_Ici,probReal_univ] at hMass
    change 1-β^2 ≤ (ν.map f).real (Ici (r/2))
    linarith

end DiffusionLower.Revision20261203
