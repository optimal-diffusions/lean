import SqrtDiffusion.Probability.FiniteHistoryRenyi
import SqrtDiffusion.Probability.TotalVariationDensity
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace SqrtDiffusion.Simulation.OneCoin

/-- Probability-event TV has the manuscript's half-square-root chi-square bound. -/
theorem totalVariation_le_half_sqrt_rnSquare_sub_one {α : Type*} [MeasurableSpace α]
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPQ : P ≪ Q) (hi : Integrable (fun a => ((P.rnDeriv Q a).toReal)^2) Q) :
    totalVariationDistance P Q ≤
      Real.sqrt ((∫ a, ((P.rnDeriv Q a).toReal)^2 ∂Q)-1)/2 := by
  let r := fun a => (P.rnDeriv Q a).toReal
  change Integrable (fun a => (r a)^2) Q at hi
  have hrm : Measurable r := (Measure.measurable_rnDeriv P Q).ennreal_toReal
  have hri : Integrable r Q := Probability.integrable_toReal_rnDeriv Q P
  have hr2 : MemLp r 2 Q := (memLp_two_iff_integrable_sq hrm.aestronglyMeasurable).mpr hi
  have hd2 : MemLp (fun a => r a-1) 2 Q := hr2.sub (memLp_const 1)
  have hda : MemLp (fun a => |r a-1|) 2 Q := by
    simpa only [Real.norm_eq_abs] using hd2.norm
  have hcs := Probability.integral_mul_sq_le_integral_sq_mul_integral_sq Q
    (fun a => |r a-1|) (fun _ => (1:ℝ)) hda (memLp_const 1)
  simp only [mul_one,one_pow,integral_const,smul_eq_mul,sq_abs] at hcs
  simp only [measureReal_def,measure_univ,ENNReal.toReal_one,mul_one] at hcs
  have hmass : (∫ a, r a ∂Q) = 1 := by
    simpa using Measure.integral_toReal_rnDeriv hPQ
  have hvar : (∫ a, (r a-1)^2 ∂Q) = (∫ a, (r a)^2 ∂Q)-1 := by
    have he : (fun a => (r a-1)^2) = fun a => (r a)^2-2*r a+1 := by funext a;ring
    have hsub : Integrable (fun a => (r a)^2-2*r a) Q := hi.sub (hri.const_mul 2)
    have hadd : (∫ a, (r a)^2-2*r a+1 ∂Q) = (∫ a, (r a)^2-2*r a ∂Q)+(∫ _ : α, (1:ℝ) ∂Q) := integral_add hsub (integrable_const 1)
    rw [he,hadd,integral_sub hi (hri.const_mul 2),integral_const_mul,hmass]
    simp only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,smul_eq_mul,one_mul]; ring
  rw [hvar] at hcs
  have hTV : totalVariationDistance P Q = (∫ a, |r a-1| ∂Q)/2 := by
    rw [totalVariationDistance_eq_integral_abs P Q Q hPQ Measure.AbsolutelyContinuous.rfl]
    congr 1
    apply integral_congr_ae
    filter_upwards [Q.rnDeriv_self] with a ha
    simp only [ha,ENNReal.toReal_one,r]
  rw [hTV]
  exact div_le_div_of_nonneg_right (Real.le_sqrt_of_sq_le hcs) (by norm_num)

/-- Genuine local/full-history Renyi control implies the manuscript's TV bound. -/
theorem totalVariation_le_half_sqrt_exp_renyi {α : Type*} [MeasurableSpace α]
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPQ : P ≪ Q) (B : ℝ)
    (hi : Integrable (fun a => ((P.rnDeriv Q a).toReal)^2) Q)
    (hlog : Real.log (∫ a, ((P.rnDeriv Q a).toReal)^2 ∂Q) ≤ B) :
    totalVariationDistance P Q ≤ Real.sqrt (Real.exp B-1)/2 := by
  have he := likelihoodSquare_le_exp_of_renyi P Q hPQ B hi hlog
  have hm := (Measure.measurable_rnDeriv P Q).pow_const 2
  have ht : ∀ᵐ a ∂Q, (P.rnDeriv Q a)^2 < ∞ := by
    filter_upwards [P.rnDeriv_lt_top Q] with a ha
    exact ENNReal.pow_lt_top ha
  have hie := integral_toReal hm.aemeasurable ht
  simp only [ENNReal.toReal_pow] at hie
  have hreal : (∫ a, ((P.rnDeriv Q a).toReal)^2 ∂Q) ≤ Real.exp B := by
    rw [hie]
    simpa only [ENNReal.toReal_ofReal (Real.exp_pos B).le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  exact (totalVariation_le_half_sqrt_rnSquare_sub_one P Q hPQ hi).trans
    (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (sub_le_sub_right hreal 1)) (by norm_num))

/-- The source accuracy range converts a squared-accuracy Renyi budget to TV accuracy. -/
theorem totalVariation_le_of_renyi_sq {α : Type*} [MeasurableSpace α]
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPQ : P ≪ Q) (ε : ℝ) (hε : 0 < ε) (hεhi : ε < 1/4)
    (hi : Integrable (fun a => ((P.rnDeriv Q a).toReal)^2) Q)
    (hlog : Real.log (∫ a, ((P.rnDeriv Q a).toReal)^2 ∂Q) ≤ ε^2) :
    totalVariationDistance P Q ≤ ε := by
  have heps2 : ε^2 ≤ 1 := by nlinarith
  have he := Real.abs_exp_sub_one_sub_id_le (x := ε^2) (by simpa only [abs_of_nonneg (sq_nonneg ε)] using heps2)
  have hexp : Real.exp (ε^2)-1 ≤ (2*ε)^2 := by
    have hx := (abs_le.mp he).2
    nlinarith [sq_nonneg ε,mul_le_mul_of_nonneg_left heps2 (sq_nonneg ε)]
  have hs := Real.sqrt_le_sqrt hexp
  rw [Real.sqrt_sq (by positivity : 0 ≤ 2*ε)] at hs
  have h := totalVariation_le_half_sqrt_exp_renyi P Q hPQ (ε^2) hi hlog
  linarith
end SqrtDiffusion.Simulation.OneCoin
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace SqrtDiffusion.Simulation.OneCoin

/-- Measurable endpoint/record maps contract the genuine finite RN-square moment. -/
theorem rnSquare_integral_map_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPQ : P ≪ Q) (f : α → β) (hf : Measurable f)
    (hi : Integrable (fun a => ((P.rnDeriv Q a).toReal)^2) Q) :
    Integrable (fun b => (((P.map f).rnDeriv (Q.map f) b).toReal)^2) (Q.map f) ∧
    (∫ b, (((P.map f).rnDeriv (Q.map f) b).toReal)^2 ∂Q.map f) ≤
      ∫ a, ((P.rnDeriv Q a).toReal)^2 ∂Q := by
  have hc : ConvexOn ℝ (Ici 0) (fun x : ℝ => x^2) := convexOn_pow 2
  have hm : StronglyMeasurable (fun x : ℝ => x^2) := by fun_prop
  have ht : ContinuousWithinAt (fun x : ℝ => x^2) (Ici 0) 0 := by fun_prop
  have himap := hc.integrable_comp_rnDeriv_map hPQ hf hm ht hi
  refine ⟨himap,?_⟩
  rw [integral_map hf.aemeasurable himap.aestronglyMeasurable]
  calc
    _ ≤ ∫ a, Q[fun x => ((P.rnDeriv Q x).toReal)^2 | MeasurableSpace.comap f inferInstance] a ∂Q :=
      integral_mono_ae (himap.comp_measurable hf) integrable_condExp
        (hc.comp_rnDeriv_map_le hPQ hf hm ht hi)
    _ = _ := integral_condExp hf.comap_le

private theorem one_le_rnSquare_integral {α : Type*} [MeasurableSpace α]
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPQ : P ≪ Q) (hi : Integrable (fun a => ((P.rnDeriv Q a).toReal)^2) Q) :
    1 ≤ ∫ a, ((P.rnDeriv Q a).toReal)^2 ∂Q := by
  have hr : MemLp (fun a => (P.rnDeriv Q a).toReal) 2 Q :=
    (memLp_two_iff_integrable_sq (Measure.measurable_rnDeriv P Q).ennreal_toReal.aestronglyMeasurable).mpr hi
  have hc := Probability.integral_mul_sq_le_integral_sq_mul_integral_sq Q
    (fun a => (P.rnDeriv Q a).toReal) (fun _ => (1:ℝ)) hr (memLp_const 1)
  have hm := Measure.integral_toReal_rnDeriv hPQ
  simp only [mul_one,one_pow,integral_const,smul_eq_mul] at hc
  simpa [hm] using hc

/-- Actual order-two Renyi data processing, including the integrability conclusion. -/
theorem renyi_map_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPQ : P ≪ Q) (f : α → β) (hf : Measurable f)
    (hi : Integrable (fun a => ((P.rnDeriv Q a).toReal)^2) Q) :
    (P.map f) ≪ (Q.map f) ∧
    Integrable (fun b => (((P.map f).rnDeriv (Q.map f) b).toReal)^2) (Q.map f) ∧
    Real.log (∫ b, (((P.map f).rnDeriv (Q.map f) b).toReal)^2 ∂Q.map f) ≤
      Real.log (∫ a, ((P.rnDeriv Q a).toReal)^2 ∂Q) := by
  let : IsProbabilityMeasure (P.map f) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (Q.map f) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have h := rnSquare_integral_map_le P Q hPQ f hf hi
  have hp := one_le_rnSquare_integral (P.map f) (Q.map f) (hPQ.map hf) h.1
  exact ⟨hPQ.map hf,h.1,Real.log_le_log (lt_of_lt_of_le zero_lt_one hp) h.2⟩
end SqrtDiffusion.Simulation.OneCoin
