import SqrtDiffusion.Algorithm.NovemberFORSScoreTransferCore
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous

/-! Integrating conditional FORS bounds without converting a potentially
infinite conditional KL to a real-valued integrand. The integrated cost
can itself be extended-valued in the direct same-hot-marginal version. -/
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal
namespace SqrtDiffusion.Simulation.CCDR
variable {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]

set_option maxHeartbeats 1500000 in
/-- If an explicit measurable nonnegative cost dominates the forward KL of
each row, its expectation dominates the joint forward KL. This test-based
bound avoids needing a measurability version of KL on arbitrary kernels. -/
theorem fors_kl_compProd_le_lintegral_of_conditional_bound
    (μ : Measure A) [IsProbabilityMeasure μ]
    (K L : Kernel A E) [IsMarkovKernel K] [IsMarkovKernel L]
    (c : A → ℝ≥0∞) (_hc : Measurable c) (hKL : ∀ᵐ y ∂μ, klDiv (K y) (L y) ≤ c y) :
    klDiv (μ ⊗ₘ K) (μ ⊗ₘ L) ≤ ∫⁻ y, c y ∂μ := by
  apply Probability.klDiv_le_of_bounded_exp_tests
  intro f hf B hb
  let g : A × E → ℝ := fun p => Real.exp (f p) - 1
  let k : A → ℝ := fun x => ∫ y, f (x,y) ∂K x
  let l : A → ℝ := fun x => ∫ y, g (x,y) ∂L x
  have hfI := fors_integrable_of_bound (μ ⊗ₘ K) hf hb
  have hg : Measurable g := hf.exp.sub measurable_const
  have hgI : Integrable g (μ ⊗ₘ L) := (fors_integrable_exp_of_bound _ hf
    (fun p => (le_abs_self _).trans (hb p))).sub (integrable_const 1)
  let fK : A → E → ℝ := fun x y => f (x,y)
  let gL : A → E → ℝ := fun x y => g (x,y)
  have hk : Integrable k μ := by
    change Integrable (fun x => ∫ y, fK x y ∂K x) μ
    exact hfI.integral_compProd
  have hl : Integrable l μ := by
    change Integrable (fun x => ∫ y, gL x y ∂L x) μ
    exact hgI.integral_compProd
  rw [Measure.integral_compProd hfI,Measure.integral_compProd hgI]
  change ENNReal.ofReal ((∫ x,k x ∂μ)-(∫ x,l x ∂μ)) ≤ _
  rw [←integral_sub hk hl]
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (k x-l x) ∂μ := by
      let p := fun x => max (0:ℝ) (k x-l x)
      have hi := hk.sub hl
      have hpi : Integrable p μ := by
        have hm : Continuous (fun a : ℝ => max 0 a) := continuous_const.max continuous_id
        refine hi.norm.mono' (hm.comp_aestronglyMeasurable hi.aestronglyMeasurable) ?_
        exact Filter.Eventually.of_forall fun x => by
          change ‖p x‖≤‖k x-l x‖
          rw [Real.norm_of_nonneg (show 0≤p x from le_max_left _ _), Real.norm_eq_abs]
          exact max_le (abs_nonneg _) (le_abs_self _)
      rw [show (fun x => ENNReal.ofReal (k x-l x)) = fun x => ENNReal.ofReal (p x) by
        funext x
        rw [show p x = max 0 (k x-l x) from rfl, ENNReal.ofReal_max, ENNReal.ofReal_zero,zero_max],
        ←ofReal_integral_eq_lintegral_ofReal hpi (Filter.Eventually.of_forall fun _ => le_max_left _ _)]
      exact ENNReal.ofReal_le_ofReal (integral_mono hi hpi (fun _ => le_max_right _ _))
    _ ≤ _ := by
      apply lintegral_mono_ae
      filter_upwards [hKL] with x hx
      have h' := Probability.bounded_exp_test_le_klDiv (K x) (L x)
        (fun y => f (x,y)) (hf.comp (measurable_const.prodMk measurable_id)) B
        (fun y => hb (x,y))
      exact h'.trans hx

/-- One exact cold-marginal step, including different entrance laws. -/
theorem fors_kl_next_marginal_le
    (μ ν : Measure A) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (K L : Kernel A E) [IsMarkovKernel K] [IsMarkovKernel L]
    (c : A → ℝ≥0∞) (hc : Measurable c) (hKL : ∀ᵐ y ∂μ, klDiv (K y) (L y) ≤ c y) :
    klDiv (K ∘ₘ μ) (L ∘ₘ ν) ≤ klDiv μ ν + ∫⁻ y, c y ∂μ := by
  have h := klDiv_map_le (μ ⊗ₘ K) (ν ⊗ₘ L) measurable_snd
  change klDiv (μ ⊗ₘ K).snd (ν ⊗ₘ L).snd ≤ _ at h
  rw [Measure.snd_compProd,Measure.snd_compProd,klDiv_compProd_eq_add] at h
  exact h.trans (add_le_add_right (fors_kl_compProd_le_lintegral_of_conditional_bound μ K L c hc hKL) _)

section ConditionalIdentity
variable [MeasurableSpace.CountableOrCountablyGenerated A E]

/-- Relative entropy of two Markov kernels is jointly measurable in their
common state parameter (Euclidean outputs are countably generated). -/
theorem fors_measurable_kl_conditional
    (K L : Kernel A E) [IsMarkovKernel K] [IsMarkovKernel L] :
    Measurable (fun x => klDiv (K x) (L x)) := by
  classical
  let f : A × E → ℝ≥0∞ := fun p => ENNReal.ofReal (klFun (K.rnDeriv L p.1 p.2).toReal)
  have hf : Measurable f := (measurable_klFun.comp (K.measurable_rnDeriv L).ennreal_toReal).ennreal_ofReal
  have hh :
      (fun x => klDiv (K x) (L x)) =
        Set.piecewise {a | K a ≪ L a} (fun x => ∫⁻ y, f (x,y) ∂L x) (fun _ => ∞) := by
    funext x
    by_cases hx : K x ≪ L x
    · rw [klDiv_eq_lintegral_klFun_of_ac hx]
      simp only [Set.piecewise,Set.mem_ofPred_eq,hx,ite_eq_left]
      apply lintegral_congr_ae
      filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ:=K) (η:=L) (a:=x)] with y hy
      simp only [f,hy]
    · rw [klDiv_of_not_ac hx]
      simp [Set.piecewise,hx]
  rw [hh]
  exact (hf.lintegral_kernel_prod_right' (κ:=L)).piecewise
    (K.measurableSet_absolutelyContinuous L) measurable_const

/-- True entropy chain-rule term under the same hot marginal, including
infinite conditional entropy and lack of absolute continuity. -/
theorem fors_kl_compProd_eq_lintegral_kl
    (μ : Measure A) [IsProbabilityMeasure μ]
    (K L : Kernel A E) [IsMarkovKernel K] [IsMarkovKernel L] :
    klDiv (μ ⊗ₘ K) (μ ⊗ₘ L) = ∫⁻ x, klDiv (K x) (L x) ∂μ := by
  by_cases ha : ∀ᵐ x ∂μ, K x ≪ L x
  · have hab := Measure.absolutelyContinuous_compProd_right_iff.mpr ha
    rw [klDiv_eq_lintegral_klFun_of_ac hab]
    let f : A × E → ℝ≥0∞ := fun p => ENNReal.ofReal (klFun (K.rnDeriv L p.1 p.2).toReal)
    have hf : Measurable f := (measurable_klFun.comp (K.measurable_rnDeriv L).ennreal_toReal).ennreal_ofReal
    calc
      _ = ∫⁻ p, f p ∂(μ ⊗ₘ L) := by
        apply lintegral_congr_ae
        filter_upwards [rnDeriv_measure_compProd_right μ K L] with p hp
        simp only [f,hp]
      _ = _ := by
        rw [Measure.lintegral_compProd hf]
        apply lintegral_congr_ae
        filter_upwards [ha] with x hx
        rw [klDiv_eq_lintegral_klFun_of_ac hx]
        apply lintegral_congr_ae
        filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ:=K) (η:=L) (a:=x)] with y hy
        simp only [f,hy]
  · rw [klDiv_of_not_ac (mt Measure.absolutelyContinuous_compProd_right_iff.mp ha)]
    symm
    apply lintegral_eq_top_of_measure_eq_top_ne_zero (fors_measurable_kl_conditional K L).aemeasurable
    have hz : μ {x | ¬ (K x ≪ L x)} ≠ 0 := by simpa only [ae_iff] using ha
    refine fun hzero => hz (measure_mono_null ?_ hzero)
    intro x hx
    exact klDiv_of_not_ac hx

end ConditionalIdentity

end SqrtDiffusion.Simulation.CCDR
