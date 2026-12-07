import SqrtDiffusion.Probability.TotalVariationDensity
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Lower semicontinuity of KL under total variation convergence

If `Pn n → P` in total variation, then `klDiv P Q ≤ liminf (klDiv (Pn n) Q)`. The proof
passes to a subsequence with bounded divergence, identifies total variation with the `L¹(Q)`
distance of the densities, extracts an a.e. convergent subsequence, and applies Fatou's lemma
to `klFun` of the densities.
-/

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology
open scoped ENNReal

namespace SqrtDiffusion.Algorithm.V3KL.Aux

variable {α : Type*} [MeasurableSpace α]

/-- Absolute continuity passes to total variation limits. -/
theorem absolutelyContinuous_of_tendsto_tv {P Q : Measure α} {Pn : ℕ → Measure α}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [∀ n, IsProbabilityMeasure (Pn n)]
    (htv : Tendsto (fun n => totalVariationDistance (Pn n) P) atTop (𝓝 0))
    (hac : ∀ n, Pn n ≪ Q) : P ≪ Q := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hQs => ?_
  have h0 : ∀ n, (Pn n).real s = 0 := fun n => by simp [measureReal_def, hac n hQs]
  have hle : ∀ n, P.real s ≤ totalVariationDistance (Pn n) P := fun n => by
    have := abs_measureReal_sub_le_totalVariationDistance (Pn n) P s hs
    rwa [h0 n, zero_sub, abs_neg, abs_of_nonneg measureReal_nonneg] at this
  have h1 : P.real s ≤ 0 := ge_of_tendsto' htv hle
  exact (measureReal_eq_zero_iff (measure_ne_top P s)).mp (le_antisymm h1 measureReal_nonneg)

/-- A uniform finite bound on `klDiv (Pn n) Q` passes to the total variation limit. -/
theorem klDiv_le_of_tendsto_tv_of_forall_le {P Q : Measure α} {Pn : ℕ → Measure α}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [∀ n, IsProbabilityMeasure (Pn n)]
    (htv : Tendsto (fun n => totalVariationDistance (Pn n) P) atTop (𝓝 0))
    {a : ℝ≥0∞} (ha : a ≠ ∞) (hle : ∀ n, klDiv (Pn n) Q ≤ a) : klDiv P Q ≤ a := by
  have hacn : ∀ n, Pn n ≪ Q := fun n =>
    (klDiv_ne_top_iff.mp (ne_top_of_le_ne_top ha (hle n))).1
  have hac := absolutelyContinuous_of_tendsto_tv htv hacn
  set f : ℕ → α → ℝ := fun n x => ((Pn n).rnDeriv Q x).toReal with hf
  set g : α → ℝ := fun x => (P.rnDeriv Q x).toReal with hg
  have hL1 : Tendsto (fun n => eLpNorm (f n - g) 1 Q) atTop (𝓝 0) := by
    have heq : ∀ n, eLpNorm (f n - g) 1 Q =
        ENNReal.ofReal (2 * totalVariationDistance (Pn n) P) := by
      intro n
      rw [totalVariationDistance_eq_integral_abs (Pn n) P Q (hacn n) hac,
        eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm]
      · congr 1
        simp only [hf, hg, Pi.sub_apply, Real.norm_eq_abs]
        ring
      · exact (Measure.integrable_toReal_rnDeriv (μ := Pn n) (ν := Q)).sub
          (Measure.integrable_toReal_rnDeriv (μ := P) (ν := Q))
      · exact ((Measure.integrable_toReal_rnDeriv (μ := Pn n) (ν := Q)).sub
          (Measure.integrable_toReal_rnDeriv (μ := P) (ν := Q))).aestronglyMeasurable
    simp_rw [heq]
    have h2 := htv.const_mul 2
    rw [mul_zero] at h2
    simpa using ENNReal.tendsto_ofReal h2
  obtain ⟨ns, -, hns⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hL1).exists_seq_tendsto_ae
  have hmeas : ∀ n, Measurable fun x => ENNReal.ofReal (klFun (f n x)) := fun n =>
    (measurable_klFun.comp (Measure.measurable_rnDeriv _ _).ennreal_toReal).ennreal_ofReal
  have hcont : Continuous fun r : ℝ => ENNReal.ofReal (klFun r) :=
    ENNReal.continuous_ofReal.comp continuous_klFun
  rw [klDiv_eq_lintegral_klFun_of_ac hac]
  calc ∫⁻ x, ENNReal.ofReal (klFun (g x)) ∂Q
      = ∫⁻ x, liminf (fun i => ENNReal.ofReal (klFun (f (ns i) x))) atTop ∂Q := by
        refine lintegral_congr_ae ?_
        filter_upwards [hns] with x hx
        exact ((hcont.tendsto (g x)).comp hx).liminf_eq.symm
    _ ≤ liminf (fun i => ∫⁻ x, ENNReal.ofReal (klFun (f (ns i) x)) ∂Q) atTop :=
        lintegral_liminf_le fun i => hmeas (ns i)
    _ ≤ a := by
        refine liminf_le_of_frequently_le' (Frequently.of_forall fun i => ?_)
        rw [← klDiv_eq_lintegral_klFun_of_ac (hacn (ns i))]
        exact hle (ns i)

/-- **Lower semicontinuity** of `klDiv · Q` under total variation convergence. -/
theorem klDiv_le_liminf_of_tendsto_tv {P Q : Measure α} {Pn : ℕ → Measure α}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [∀ n, IsProbabilityMeasure (Pn n)]
    (htv : Tendsto (fun n => totalVariationDistance (Pn n) P) atTop (𝓝 0)) :
    klDiv P Q ≤ liminf (fun n => klDiv (Pn n) Q) atTop := by
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
  by_cases ha' : a = ∞
  · simp [ha']
  have hfreq : ∃ᶠ n in atTop, klDiv (Pn n) Q < a := frequently_lt_of_liminf_lt (by isBoundedDefault) ha
  obtain ⟨φ, hφ, hφa⟩ := extraction_of_frequently_atTop hfreq
  exact klDiv_le_of_tendsto_tv_of_forall_le (Pn := fun k => Pn (φ k))
    (htv.comp hφ.tendsto_atTop) ha' fun k => (hφa k).le

/-- A KL bound `klDiv (Pn n) Q ≤ b n` with `b n → bLim` passes to the total variation limit. -/
theorem klDiv_le_of_tendsto_tv_of_le {P Q : Measure α} {Pn : ℕ → Measure α}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [∀ n, IsProbabilityMeasure (Pn n)]
    (htv : Tendsto (fun n => totalVariationDistance (Pn n) P) atTop (𝓝 0))
    {b : ℕ → ℝ} {bLim : ℝ} (hle : ∀ n, klDiv (Pn n) Q ≤ ENNReal.ofReal (b n))
    (hb : Tendsto b atTop (𝓝 bLim)) : klDiv P Q ≤ ENNReal.ofReal bLim := by
  calc klDiv P Q ≤ liminf (fun n => klDiv (Pn n) Q) atTop := klDiv_le_liminf_of_tendsto_tv htv
    _ ≤ liminf (fun n => ENNReal.ofReal (b n)) atTop :=
        liminf_le_liminf (Eventually.of_forall hle)
    _ = ENNReal.ofReal bLim := (ENNReal.tendsto_ofReal hb).liminf_eq

end SqrtDiffusion.Algorithm.V3KL.Aux
