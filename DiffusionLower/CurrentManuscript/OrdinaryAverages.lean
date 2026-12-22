import DiffusionLower.CurrentManuscript.TailMoment
import DiffusionLower.Reduction.ReferenceMass
import DiffusionLower.Reduction.ConditionalHellinger
import DiffusionLower.Revision20261203.PreprocessingConditionalMetricKernels

/-! Ordinary averaged distances for the actual output kernel. The square
root is taken before averaging in the Hellinger statement. -/

noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion
open scoped ENNReal

namespace DiffusionLower.CurrentManuscript

variable {C O : Type*} [MeasurableSpace C] [MeasurableSpace O]

theorem measurable_kernel_eventMass (Q : Kernel C O) [IsMarkovKernel Q]
    {Γ : C → Set O} (hΓ : MeasurableSet {p : C × O | p.2 ∈ Γ p.1}) :
    Measurable (fun c => (Q c).real (Γ c)) := by
  have hh := (Kernel.measurable_kernel_prodMk_left (κ := Q) hΓ).ennreal_toReal
  exact hh

theorem integrable_kernel_eventMass (ν : Measure C) [IsFiniteMeasure ν]
    (Q : Kernel C O) [IsMarkovKernel Q] {Γ : C → Set O}
    (hΓ : MeasurableSet {p : C × O | p.2 ∈ Γ p.1}) :
    Integrable (fun c => (Q c).real (Γ c)) ν := by
  apply Integrable.of_bound (measurable_kernel_eventMass Q hΓ).aestronglyMeasurable 1
  filter_upwards [] with c
  rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  exact measureReal_le_one

theorem ordinary_average_tv_event
    [MeasurableSpace.CountableOrCountablyGenerated C O]
    (ν : Measure C) [IsProbabilityMeasure ν] (P Q : Kernel C O)
    [IsMarkovKernel P] [IsMarkovKernel Q] {Γ : C → Set O}
    (hΓ : MeasurableSet {p : C × O | p.2 ∈ Γ p.1}) {a b : ℝ}
    (ha : ∀ c, a ≤ (P c).real (Γ c))
    (hb : (∫ c, (Q c).real (Γ c) ∂ν) ≤ b) :
    a-b ≤ ∫ c, totalVariationDistance (P c) (Q c) ∂ν := by
  have hiq := integrable_kernel_eventMass ν Q hΓ
  have hitv := Revision20261203.integrable_conditional_TV_kernel ν P Q
  have hh := integral_mono ((integrable_const a).sub hiq) hitv (fun c => by
    have hΓc : MeasurableSet (Γ c) := measurable_prodMk_left hΓ
    have hdist := abs_measureReal_sub_le_totalVariationDistance (P c) (Q c) (Γ c) hΓc
    have habs := le_abs_self ((P c).real (Γ c)-(Q c).real (Γ c))
    dsimp only [Pi.sub_apply]
    linarith [ha c])
  dsimp only [Pi.sub_apply] at hh
  rw [integral_sub (integrable_const a) hiq, integral_const, probReal_univ, one_smul] at hh
  linarith

theorem ordinary_average_hellinger_event
    [MeasurableSpace.CountableOrCountablyGenerated C O]
    (ν : Measure C) [IsProbabilityMeasure ν] (P Q : Kernel C O)
    [IsMarkovKernel P] [IsMarkovKernel Q] {Γ : C → Set O}
    (hΓ : MeasurableSet {p : C × O | p.2 ∈ Γ p.1}) {a b : ℝ}
    (ha : ∀ c, a ≤ (P c).real (Γ c))
    (hb : (∫ c, (Q c).real (Γ c) ∂ν) ≤ b) :
    Real.sqrt a-Real.sqrt b ≤ ∫ c, Real.sqrt (squaredHellinger (P c) (Q c)) ∂ν := by
  have hq : MemLp (fun c => Real.sqrt ((Q c).real (Γ c))) 2 ν := by
    apply MemLp.of_bound (measurable_kernel_eventMass Q hΓ).sqrt.aestronglyMeasurable 1
    filter_upwards [] with c
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (Real.sqrt_le_sqrt (show (Q c).real (Γ c) ≤ 1 from measureReal_le_one)).trans_eq Real.sqrt_one
  have hcs := integral_mul_sq_le hq (memLp_const (1:ℝ))
  simp only [mul_one, one_pow, integral_const, probReal_univ, one_smul] at hcs
  simp_rw [Real.sq_sqrt (measureReal_nonneg (μ := Q _) (s := Γ _))] at hcs
  have hroot : (∫ c, Real.sqrt ((Q c).real (Γ c)) ∂ν) ≤ Real.sqrt b :=
    Real.le_sqrt_of_sq_le (hcs.trans hb)
  have hiH := Revision20261203.integrable_conditional_ordinary_Hellinger_kernel ν P Q
  have hiq := hq.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have hh := integral_mono ((integrable_const (Real.sqrt a)).sub hiq) hiH (fun c => by
    have hΓc : MeasurableSet (Γ c) := measurable_prodMk_left hΓ
    have hg := ConditionalHellinger.event_root_gap_le (P c) (Q c) hΓc
    have hr := Real.le_sqrt_of_sq_le hg
    dsimp only [Pi.sub_apply]
    exact (sub_le_sub_right (Real.sqrt_le_sqrt (ha c)) _).trans hr)
  dsimp only [Pi.sub_apply] at hh
  rw [integral_sub (integrable_const (Real.sqrt a)) hiq,
    integral_const, probReal_univ, one_smul] at hh
  linarith

end DiffusionLower.CurrentManuscript

namespace DiffusionLower.Algorithm

variable {Ω Qy R O C : Type*} [MeasurableSpace Ω] [MeasurableSpace Qy]
  [MeasurableSpace R] [MeasurableSpace O] [MeasurableSpace C]

def hiddenOutputKernel (A : Algorithm Ω Qy R O) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hid : C → Qy → R) (hhid : Measurable fun p : C × Qy => hid p.1 p.2) : Kernel C O where
  toFun c := μ.map (A.result (hid c))
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro E hE
    have hS : MeasurableSet {p : C × Ω | A.result (hid p.1) p.2 ∈ E} :=
      (A.measurable_result hhid) hE
    convert measurable_measure_prodMk_left (ν := μ) hS using 1
    funext c
    have hc : Measurable (hid c) := hhid.comp
      (show Measurable (fun q : Qy => (c,q)) from measurable_const.prodMk measurable_id)
    rw [Measure.map_apply (A.measurable_result' hc) hE]
    rfl

instance isMarkovKernel_hiddenOutputKernel (A : Algorithm Ω Qy R O)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hid : C → Qy → R)
    (hhid : Measurable fun p : C × Qy => hid p.1 p.2) :
    IsMarkovKernel (A.hiddenOutputKernel μ hid hhid) where
  isProbabilityMeasure c := by
    have hc : Measurable (hid c) := hhid.comp
      (show Measurable (fun q : Qy => (c,q)) from measurable_const.prodMk measurable_id)
    exact (Measure.isProbabilityMeasure_map_iff (A.measurable_result' hc).aemeasurable).mpr inferInstance

theorem average_output_event_le (A : Algorithm Ω Qy R O)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure C} [IsProbabilityMeasure ν]
    {ref : Qy → R} (href : Measurable ref)
    {hid : C → Qy → R} (hhid : Measurable fun p : C × Qy => hid p.1 p.2)
    {W : C → Set Qy} (hW : MeasurableSet {p : C × Qy | p.2 ∈ W p.1})
    {Γ : C → Set O} (hΓ : MeasurableSet {p : C × O | p.2 ∈ Γ p.1})
    (hagree : ∀ c, ∀ q ∉ W c, hid c q = ref q)
    {ρ u : ℝ≥0∞} (hρ : ∀ q, ν {c | q ∈ W c} ≤ ρ)
    (hu : ∀ x, ν {c | x ∈ Γ c} ≤ u)
    (hhalt : μ {ω | A.Halts ref ω}ᶜ = 0) {b : ℝ} (hb : 0 ≤ b)
    (hcap : ρ*A.expectedCount ref μ+u ≤ ENNReal.ofReal b) :
    (∫ c, (A.hiddenOutputKernel μ hid hhid c).real (Γ c) ∂ν) ≤ b := by
  let Q := A.hiddenOutputKernel μ hid hhid
  have hm := A.reference_output_mass href hhid hW hΓ hagree hρ hu hhalt
  have hS : MeasurableSet {p : C × Ω | A.result (hid p.1) p.2 ∈ Γ p.1} :=
    (measurable_fst.prodMk (A.measurable_result hhid)) hΓ
  rw [Measure.prod_apply hS] at hm
  have hi := CurrentManuscript.integrable_kernel_eventMass ν Q hΓ
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ => measureReal_nonneg) hi.aestronglyMeasurable]
  apply ENNReal.toReal_le_of_le_ofReal hb
  simp_rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  apply le_trans ?_ hcap
  convert hm using 1
  apply lintegral_congr
  intro c
  have hΓc : MeasurableSet (Γ c) := measurable_prodMk_left hΓ
  have hc : Measurable (hid c) := hhid.comp
    (show Measurable (fun q : Qy => (c,q)) from measurable_const.prodMk measurable_id)
  exact Measure.map_apply (A.measurable_result' hc) hΓc

theorem reference_ordinary_event_errors (A : Algorithm Ω Qy R O)
    [MeasurableSpace.CountableOrCountablyGenerated C O]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure C} [IsProbabilityMeasure ν]
    {ref : Qy → R} (href : Measurable ref)
    {hid : C → Qy → R} (hhid : Measurable fun p : C × Qy => hid p.1 p.2)
    {W : C → Set Qy} (hW : MeasurableSet {p : C × Qy | p.2 ∈ W p.1})
    {Γ : C → Set O} (hΓ : MeasurableSet {p : C × O | p.2 ∈ Γ p.1})
    (hagree : ∀ c, ∀ q ∉ W c, hid c q = ref q)
    {ρ u : ℝ≥0∞} (hρ : ∀ q, ν {c | q ∈ W c} ≤ ρ)
    (hu : ∀ x, ν {c | x ∈ Γ c} ≤ u)
    (hhalt : μ {ω | A.Halts ref ω}ᶜ = 0)
    (P : Kernel C O) [IsMarkovKernel P] {a : ℝ} (ha : ∀ c, a ≤ (P c).real (Γ c)) :
    ENNReal.ofReal (a-∫ c, totalVariationDistance (P c) (A.hiddenOutputKernel μ hid hhid c) ∂ν) ≤
        ρ*A.expectedCount ref μ+u ∧
      ENNReal.ofReal ((max 0 (Real.sqrt a-∫ c,
        Real.sqrt (squaredHellinger (P c) (A.hiddenOutputKernel μ hid hhid c)) ∂ν))^2) ≤
        ρ*A.expectedCount ref μ+u := by
  let q := ρ*A.expectedCount ref μ+u
  by_cases hq : q = ∞
  · change _ ≤ q ∧ _ ≤ q
    rw [hq]
    exact ⟨le_top, le_top⟩
  let b := q.toReal
  have hb : 0 ≤ b := ENNReal.toReal_nonneg
  have hcap : ρ*A.expectedCount ref μ+u ≤ ENNReal.ofReal b := by
    rw [ENNReal.ofReal_toReal hq]
  have hmass := A.average_output_event_le href hhid hW hΓ hagree hρ hu hhalt hb hcap
  have htv := CurrentManuscript.ordinary_average_tv_event ν P
    (A.hiddenOutputKernel μ hid hhid) hΓ ha hmass
  have hH := CurrentManuscript.ordinary_average_hellinger_event ν P
    (A.hiddenOutputKernel μ hid hhid) hΓ ha hmass
  constructor
  · change _ ≤ q
    apply (ENNReal.ofReal_le_ofReal (show a-∫ c,
      totalVariationDistance (P c) (A.hiddenOutputKernel μ hid hhid c) ∂ν ≤ b by linarith)).trans_eq
    exact ENNReal.ofReal_toReal hq
  · have hd : (max 0 (Real.sqrt a-∫ c,
        Real.sqrt (squaredHellinger (P c) (A.hiddenOutputKernel μ hid hhid c)) ∂ν))^2 ≤ b := by
      by_cases hpos : 0 ≤ Real.sqrt a-∫ c,
          Real.sqrt (squaredHellinger (P c) (A.hiddenOutputKernel μ hid hhid c)) ∂ν
      · rw [max_eq_right hpos]
        have hh := (sq_le_sq₀ hpos (Real.sqrt_nonneg b)).mpr (show
          Real.sqrt a-∫ c, Real.sqrt (squaredHellinger (P c)
            (A.hiddenOutputKernel μ hid hhid c)) ∂ν ≤ Real.sqrt b by linarith)
        rwa [Real.sq_sqrt hb] at hh
      · rw [max_eq_left (le_of_not_ge hpos), zero_pow (by norm_num : 2 ≠ 0)]
        exact hb
    exact (ENNReal.ofReal_le_ofReal hd).trans_eq (ENNReal.ofReal_toReal hq)

end DiffusionLower.Algorithm
