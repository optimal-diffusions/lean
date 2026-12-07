import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

open MeasureTheory Set

namespace SqrtDiffusion.November

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Bad event for one deterministic pair in eq:counting-exception-set.
The comparison to h/2 avoids dividing by the window length. -/
noncomputable def badWindow (F : ℝ → Ω → ℝ) (s h high low : ℝ) : Set Ω :=
  {ω | high < F s ω ∧ h / 2 <
    ∫ r in Icc (s - h) s, {t | F t ω ≤ low}.indicator (fun _ ↦ (1 : ℝ)) r}

theorem measurableSet_badWindow (F : ℝ → Ω → ℝ) (hF : Measurable (Function.uncurry F))
    (s h high low : ℝ) : MeasurableSet (badWindow F s h high low) := by
  classical
  let E := {p : ℝ × Ω | F p.1 p.2 ≤ low}
  have hm : MeasurableSet E := measurableSet_le hF measurable_const
  have hf : Measurable (E.indicator (fun _ ↦ (1 : ℝ))) := measurable_const.indicator hm
  have hi := hf.stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Icc (s - h) s))
  exact (measurableSet_lt measurable_const (hF.comp measurable_prodMk_left)).inter
    (measurableSet_lt measurable_const hi.measurable)

/-- Fubini and Markov applied at deterministic times. No independence or
conditioning on the visited starts is required. -/
theorem badWindow_mass (P : Measure Ω) [IsProbabilityMeasure P]
    (F : ℝ → Ω → ℝ) (hF : Measurable (Function.uncurry F))
    (s h high low ε : ℝ) (hh : 0 < h)
    (hpersist : ∀ r ∈ Icc (s - h) s, P.real {ω | high < F s ω ∧ F r ω ≤ low} ≤ ε) :
    P.real (badWindow F s h high low) ≤ 2 * ε := by
  classical
  let ν : Measure ℝ := volume.restrict (Icc (s - h) s)
  let : IsFiniteMeasure ν := inferInstanceAs (IsFiniteMeasure (volume.restrict (Icc (s - h) s)))
  let E : Set (ℝ × Ω) := {p | high < F s p.2 ∧ F p.1 p.2 ≤ low}
  have hFs : Measurable (F s) := hF.comp measurable_prodMk_left
  have hE : MeasurableSet E :=
    (measurableSet_lt measurable_const (hFs.comp measurable_snd)).inter
      (measurableSet_le hF measurable_const)
  let f := E.indicator (fun _ ↦ (1 : ℝ))
  have hf : Integrable f (ν.prod P) := (integrable_const _).indicator hE
  let mass := fun ω ↦ ∫ r, f (r, ω) ∂ν
  have hs : badWindow F s h high low ⊆ {ω | h / 2 ≤ mass ω} := by
    intro ω hω
    obtain ⟨hhit, havg⟩ := hω
    have heq : mass ω = ∫ r in Icc (s - h) s,
        {t | F t ω ≤ low}.indicator (fun _ ↦ (1 : ℝ)) r := by
      apply integral_congr_ae
      exact ae_of_all _ fun r ↦ by simp [f, E, Set.indicator, hhit]
    exact havg.le.trans_eq heq.symm
  have hmark := mul_meas_ge_le_integral_of_nonneg (μ := P) (f := mass)
    (ae_of_all _ fun ω ↦ integral_nonneg fun r ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    hf.integral_prod_right (h / 2)
  have hswap : (∫ ω, mass ω ∂P) = ∫ r, ∫ ω, f (r, ω) ∂P ∂ν :=
    (integral_integral_swap (f := fun r ω ↦ f (r, ω)) hf).symm
  have hbound : (∫ r, ∫ ω, f (r, ω) ∂P ∂ν) ≤ (∫ _r, ε ∂ν) := by
    apply integral_mono_ae hf.integral_prod_left (integrable_const _)
    filter_upwards [ae_restrict_mem (μ := volume) (s := Icc (s - h) s) measurableSet_Icc] with r hr
    have heq : (fun ω ↦ f (r, ω)) =
        {ω | high < F s ω ∧ F r ω ≤ low}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω
      simp [f, E, Set.indicator]
    have hrE : MeasurableSet {ω | high < F s ω ∧ F r ω ≤ low} := hE.preimage (measurable_prodMk_left (x := r))
    rw [heq, integral_indicator_const _ hrE, smul_eq_mul, mul_one]
    exact hpersist r hr
  have hvolume : (∫ _r, ε ∂ν) = h * ε := by
    change (∫ _r in Icc (s - h) s, ε) = _
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
    ring
  have hprod := (mul_le_mul_of_nonneg_left (measureReal_mono (μ := P) hs) (by positivity : 0 ≤ h / 2)).trans
    (hmark.trans (hswap.le.trans (hbound.trans hvolume.le)))
  apply le_of_mul_le_mul_left (a := h) _ hh
  linarith

/-- The finite union over deterministic interior grid pairs. Cardinality is
compared with the grid size before any path is drawn. -/
theorem grid_exception_budget {ι : Type*} (P : Measure Ω) [IsProbabilityMeasure P]
    (F : ℝ → Ω → ℝ) (hF : Measurable (Function.uncurry F)) (pairs : Finset ι)
    (s h high low : ι → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (N J : ℕ)
    (hcard : pairs.card ≤ N * (J + 1))
    (hh : ∀ i ∈ pairs, 0 < h i)
    (hp : ∀ i ∈ pairs, ∀ r ∈ Icc (s i - h i) (s i),
      P.real {ω | high i < F (s i) ω ∧ F r ω ≤ low i} ≤ ε) :
    P.real (⋃ i ∈ pairs, badWindow F (s i) (h i) (high i) (low i)) ≤
      (N * (J + 1) : ℕ) * (2 * ε) := by
  calc
    _ ≤ _ := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ pairs, 2 * ε := Finset.sum_le_sum fun i hi ↦
      badWindow_mass P F hF _ _ _ _ _ (hh i hi) (hp i hi)
    _ = (pairs.card : ℝ) * (2 * ε) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

end SqrtDiffusion.November
