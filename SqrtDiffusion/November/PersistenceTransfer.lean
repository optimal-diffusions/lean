import SqrtDiffusion.Probability.EventTransfer
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Probability

namespace SqrtDiffusion.November

/-- Markov at the Gaussian covariance threshold in the proof of two-time
persistence. The exponent is real, so it includes k = 4 p for any real p. -/
theorem covariance_tail_of_moment {Y : Type*} [MeasurableSpace Y]
    (G : Measure Y) [IsProbabilityMeasure G] (f : Y → ℝ) (k A B : ℝ)
    (hk : 0 < k) (hA : 0 ≤ A) (hB : 0 < B) (hf : ∀ y, 0 ≤ f y)
    (hi : Integrable (fun y ↦ (f y) ^ k) G) (hm : ∫ y, (f y) ^ k ∂G ≤ A ^ k) :
    G.real {y | B < f y} ≤ (A/B)^k := by
  have mark := mul_meas_ge_le_integral_of_nonneg (μ := G) (f := fun y ↦ (f y)^k)
    (ae_of_all _ fun y ↦ Real.rpow_nonneg (hf y) k) hi (B^k)
  have incl : {y | B < f y} ⊆ {y | B^k ≤ (f y)^k} :=
    fun _ hy ↦ Real.rpow_le_rpow hB.le (le_of_lt hy) hk.le
  rw [Real.div_rpow hA hB.le]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hB k)).mpr
  simpa only [mul_comm] using
    (mul_le_mul_of_nonneg_left (measureReal_mono (μ := G) incl) (Real.rpow_nonneg hB.le k)).trans (mark.trans hm)

/-- Disintegrate the exact two-time law. The starting regularity exclusion,
Gaussian tail, bounded-likelihood transfer and exact-to-clipped Hellinger loss
are the four separate inputs of local_step_accuracy.tex, lines 117–131. -/
theorem two_time_persistence_transfer {Ω X Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure Ω) [IsProbabilityMeasure P] (Zr : Ω → X) (Zs : Ω → Y)
    (hr : Measurable Zr) (hs : Measurable Zs)
    (q : Measure X) [IsProbabilityMeasure q] (exactStep : Kernel X Y) [IsMarkovKernel exactStep]
    (joint : P.map (fun ω ↦ (Zr ω, Zs ω)) = q ⊗ₘ exactStep)
    (gauss clip : X → Measure Y) [∀ z, IsProbabilityMeasure (clip z)]
    (start : Set X) (high : Set Y) (reg : Set X)
    (hstart : MeasurableSet start) (hhigh : MeasurableSet high) (hreg : MeasurableSet reg)
    (δstart δgauss ρ δhell : ℝ) (hg : 0 ≤ δgauss) (hρ : 0 ≤ ρ) (hh : 0 ≤ δhell)
    (excluded : q.real (start \ reg) ≤ δstart)
    (gaussian : ∀ z ∈ start ∩ reg, (gauss z).real high ≤ δgauss)
    (bounded : ∀ z ∈ start ∩ reg, (clip z).real high ≤ Real.exp 1 * (gauss z).real high + ρ)
    (hell : ∀ z ∈ start ∩ reg, squaredHellinger (exactStep z) (clip z) ≤ δhell) :
    P.real {ω | Zr ω ∈ start ∧ Zs ω ∈ high} ≤
      δstart + 2 * (Real.exp 1 * δgauss + ρ) + 2 * δhell := by
  let C := 2 * (Real.exp 1 * δgauss + ρ) + 2 * δhell
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have row z (hz : z ∈ start ∩ reg) : (exactStep z).real high ≤ C := by
    have H := measureReal_le_two_mul_add_two_mul_squaredHellinger (clip z) (exactStep z) high
    rw [squaredHellinger_comm (clip z) (exactStep z)] at H
    dsimp [C]
    linarith [bounded z hz, hell z hz,
      mul_le_mul_of_nonneg_left (gaussian z hz) (Real.exp_pos 1).le]
  let law := q ⊗ₘ exactStep
  have good : law.real ((start ∩ reg) ×ˢ high) ≤ C := by
    have H : law ((start ∩ reg) ×ˢ high) ≤ ENNReal.ofReal C := by
      rw [show law = q ⊗ₘ exactStep from rfl, Measure.compProd_apply_prod (hstart.inter hreg) hhigh]
      calc
        _ ≤ ∫⁻ _ in start ∩ reg, ENNReal.ofReal C ∂q := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem (μ := q) (hstart.inter hreg)] with z hz
          exact (ofReal_measureReal (μ := exactStep z)).symm.le.trans (ENNReal.ofReal_le_ofReal (row z hz))
        _ = ENNReal.ofReal C * q (start ∩ reg) := setLIntegral_const _ _
        _ ≤ ENNReal.ofReal C * 1 := by gcongr; exact prob_le_one
        _ = _ := mul_one _
    simpa only [measureReal_def, ENNReal.toReal_ofReal hC] using ENNReal.toReal_mono ENNReal.ofReal_ne_top H
  have bad : law.real ((start \ reg) ×ˢ univ) = q.real (start \ reg) := by
    simp only [law,measureReal_def,Measure.compProd_apply_prod (hstart.diff hreg) MeasurableSet.univ,
      measure_univ,setLIntegral_one]
  have split : start ×ˢ high ⊆ ((start \ reg) ×ˢ univ) ∪ ((start ∩ reg) ×ˢ high) := by
    intro x hx
    by_cases hin : x.1 ∈ reg
    · exact Or.inr ⟨⟨hx.1,hin⟩,hx.2⟩
    · exact Or.inl ⟨⟨hx.1,hin⟩,mem_univ _⟩
  have H := (measureReal_mono (μ := law) split).trans (measureReal_union_le _ _)
  rw [bad] at H
  have heq : P.real {ω | Zr ω ∈ start ∧ Zs ω ∈ high} = law.real (start ×ˢ high) := by
    rw [show law = P.map (fun ω ↦ (Zr ω,Zs ω)) from joint.symm,
      map_measureReal_apply (hr.prodMk hs) (hstart.prod hhigh)]
    rfl
  rw [heq]
  dsimp [C] at good
  linarith

end SqrtDiffusion.November
