import DiffusionLower.Revision20261203.PreprocessingSineCleanTest

/-! The small-smoothing signed test on the actual noisy endpoint law.
The only cost for replacing the clean orthant by the noisy one is the
literal Gaussian sign-change probability. -/

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2400000

variable {r : ℕ}

theorem standardGaussian_scaled_real_noise (δ : ℝ≥0) :
    (gaussianReal 0 1).map (fun g => sqrt (δ:ℝ)*g)=gaussianReal 0 δ := by
  rw [gaussianReal_map_const_mul]
  congr 1
  · ring
  · apply NNReal.eq
    simp [Real.sq_sqrt δ.coe_nonneg]

theorem sineSignedTest_actual_endpoint_lower {h : ℝ} (hh : 0<h)
    (sg : Orthant r → Bool) (freq : Orthant r → ℝ) (U : Finset (Orthant r))
    (δ : ℝ≥0) (hδ : (δ:ℝ)≤1)
    (hFreq : ∀ j, 3≤freq j ∧ (δ:ℝ)*(freq j)^2≤1/100) :
    (1/5:ℝ)*((U.card:ℝ)*(1/2:ℝ)^r-4*(r:ℝ)*h)-4*(r:ℝ)*sqrt (δ:ℝ)≤
      ∫ y, sineSignedTest sg freq δ U (physicalSineCoordinates y)
        ∂smoothed (physicalSinePrior h sg freq) (δ:ℝ) := by
  classical
  let G := stdGaussian (Euc r)
  let Q := gaussianReal 0 1
  let P := orthantSinePrior h sg freq
  let _ : IsProbabilityMeasure P := orthantSinePrior_probability hh sg freq
  let ν := P.prod (G.prod Q)
  let S := (Euc r × ℝ) × (Euc r × ℝ)
  let f := sineSignedTest sg freq δ U
  have hf : Measurable f := sineSignedTest_measurable _ _ _ _
  let C : S → ℝ := fun p => f (p.1.1,p.1.2+sqrt (δ:ℝ)*p.2.2)
  let R : S → ℝ := fun p => f (splitSineNoising δ p)
  have hC : Measurable C := hf.comp (by fun_prop)
  have hR : Measurable R := hf.comp (by unfold splitSineNoising; fun_prop)
  have hC1 (p : S) : |C p|≤1 := sineSignedTest_abs_le_one _ _ _ _ _
  have hR1 (p : S) : |R p|≤1 := sineSignedTest_abs_le_one _ _ _ _ _
  have hCI : Integrable C ν := (integrable_const (1:ℝ)).mono' hC.aestronglyMeasurable
    (Filter.Eventually.of_forall hC1)
  have hRI : Integrable R ν := (integrable_const (1:ℝ)).mono' hR.aestronglyMeasurable
    (Filter.Eventually.of_forall hR1)
  have hLeft : (1/5:ℝ)*((U.card:ℝ)*(1/2:ℝ)^r-4*(r:ℝ)*h)≤∫ p, C p ∂ν := by
    unfold ν
    rw [integral_prod _ hCI]
    have hF (p : Euc r × ℝ) : (∫ g, C (p,g) ∂G.prod Q)=
      ∫ g, f (p.1,p.2+g) ∂gaussianReal 0 δ := by
      let T : Euc r × ℝ → ℝ := fun p => p.2
      let a := fun g => f (p.1,p.2+sqrt (δ:ℝ)*g)
      have ha : Measurable a := hf.comp (by fun_prop)
      have hMap : (G.prod Q).map T=Q := by
        unfold G Q T
        rw [Measure.map_snd_prod,measure_univ,one_smul]
      change (∫ q, a (T q) ∂G.prod Q)=_
      rw [← integral_map measurable_snd.aemeasurable ha.aestronglyMeasurable,hMap]
      let b := fun g : ℝ => sqrt (δ:ℝ)*g
      have hb : Measurable b := by unfold b; fun_prop
      let k := fun g : ℝ => f (p.1,p.2+g)
      have hk : Measurable k := hf.comp (by fun_prop)
      change (∫ g, k (b g) ∂Q)=_
      rw [← integral_map hb.aemeasurable hk.aestronglyMeasurable,standardGaussian_scaled_real_noise δ]
    simp_rw [hF]
    exact sineSignedTest_clean_literal_expectation_lower hh sg freq U δ hδ hFreq
  let B : Set (Euc r × Euc r) := {p | trueOrthant p.1≠trueOrthant (p.1+sqrt (δ:ℝ) • p.2)}
  let J : S → Euc r × Euc r := fun p => (p.1.1,p.2.1)
  let E := J ⁻¹' B
  have hB : MeasurableSet B := by
    have hEq : B=⋃ j : Orthant r, {p : Euc r × Euc r | trueOrthant p.1=j} ∩
        {p : Euc r × Euc r | trueOrthant (p.1+sqrt (δ:ℝ) • p.2)=j}ᶜ := by
      ext p
      simp only [B,mem_ofPred_eq,mem_iUnion,mem_inter_iff,mem_compl_iff]
      exact ⟨fun h => ⟨_,rfl,Ne.symm h⟩, fun ⟨_,hp,hq⟩ he => hq (he.symm.trans hp)⟩
    rw [hEq]
    apply MeasurableSet.iUnion
    intro j
    exact ((measurableSet_trueOrthant_fiber j).preimage measurable_fst).inter
      (((measurableSet_trueOrthant_fiber j).preimage (by fun_prop)).compl)
  have hJ : Measurable J := by unfold J; fun_prop
  have hE : MeasurableSet E := hB.preimage hJ
  have hMap : ν.map J=G.prod G := by
    change (P.prod (G.prod Q)).map (Prod.map Prod.fst Prod.fst)=_
    rw [← Measure.map_prod_map _ _ measurable_fst measurable_fst,orthantSinePrior_label_marginal hh,
      Measure.map_fst_prod,measure_univ,one_smul]
  have hCross : ν E ≤ ENNReal.ofReal (2*(r:ℝ)*sqrt (δ:ℝ)) := by
    rw [← Measure.map_apply hJ hB,hMap]
    exact actualGaussian_orthant_noisy_crossing_probability (sqrt_nonneg _)
  let D := E.indicator (fun _ : S => (2:ℝ))
  have hD : Integrable D ν := (integrable_const (2:ℝ)).indicator hE
  have hCompare (p : S) : C p≤R p+D p := by
    by_cases H : p∈E
    · change C p≤R p+E.indicator (fun _ => (2:ℝ)) p
      rw [indicator_of_mem H]
      linarith only [(abs_le.1 (hC1 p)).2,(abs_le.1 (hR1 p)).1]
    · change C p≤R p+E.indicator (fun _ => (2:ℝ)) p
      rw [indicator_of_notMem H,add_zero]
      have hEq : trueOrthant p.1.1=trueOrthant (p.1.1+sqrt (δ:ℝ) • p.2.1) := by
        apply not_ne_iff.mp
        exact H
      simp only [C,R,f,splitSineNoising,sineSignedTest,hEq,le_refl]
  have hD' : (∫ p, D p ∂ν)≤4*(r:ℝ)*sqrt (δ:ℝ) := by
    change (∫ p, E.indicator (fun _ => (2:ℝ)) p ∂ν)≤_
    rw [integral_indicator hE,integral_const]
    have H := ENNReal.toReal_mono ENNReal.ofReal_ne_top hCross
    rw [ENNReal.toReal_ofReal (by positivity : 0≤2*(r:ℝ)*sqrt (δ:ℝ))] at H
    have H' := mul_le_mul_of_nonneg_right H (by norm_num : (0:ℝ)≤2)
    simp only [measureReal_restrict_apply MeasurableSet.univ,univ_inter,smul_eq_mul] at H' ⊢
    change (ν E).toReal * 2 ≤ _
    nlinarith only [H']
  have H := integral_mono hCI (hRI.add hD) hCompare
  change (∫ x, C x ∂ν)≤∫ x, R x+D x ∂ν at H
  rw [integral_add hRI hD] at H
  have hOut :
      (∫ y, f (physicalSineCoordinates y) ∂smoothed (physicalSinePrior h sg freq) (δ:ℝ))=∫ p, R p ∂ν := by
    have hSplit : Measurable (splitSineNoising (r:=r) δ) := by unfold splitSineNoising; fun_prop
    rw [← integral_map (physicalSineCoordinates_measurable.aemeasurable) hf.aestronglyMeasurable,
      true_smoothed_sine_coordinates h hh sg freq,integral_map hSplit.aemeasurable hf.aestronglyMeasurable]
  change _≤∫ y, f (physicalSineCoordinates y) ∂_
  rw [hOut]
  linarith only [hLeft,H,hD']

end
end DiffusionLower.Revision20261203
