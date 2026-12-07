import DiffusionLower.Smoothness.SmoothClass
import DiffusionLower.Reduction.FirstQuery

/-!
# Auxiliary first-query bounds over the smooth-only class

The sign inputs from the earlier `Reduction/FirstQuery.lean` argument carry
the exact score of a point mass,
`ŝ_t(x) = (x₀ - x)/t`, which is jointly smooth at positive noise variances.
So they lie in `SmoothInput` and the reference-coupling argument runs inside
the smooth supremum unchanged. These helpers use weaker absolute constants
and dimension at least two, sufficient for the smooth headline assemblies.
They do not reproduce the literal constants of `lem:first-query`; those are
proved for the original measurable class in `Reduction/FirstQuerySharp.lean`.
-/

open MeasureTheory
open scoped ENNReal ContDiff

namespace DiffusionLower

variable {d : ℕ}

theorem isSmoothField_pointField (x₀ : Euc d) : IsSmoothField d (pointField x₀) := by
  intro q hq
  have hq' : (0 : ℝ) < q.1 := hq
  exact ((contDiffAt_fst.inv hq'.ne').smul
    (contDiffAt_const.sub contDiffAt_snd)).contDiffWithinAt

/-- A sign input, as a member of the smooth-only class. -/
noncomputable def signSmoothInput {e : Euc d} (he : ‖e‖ = 1) {dstar δ esc : ℝ}
    (hd : 2 ≤ d) (hdstar : 1 ≤ dstar) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (s : Bool) :
    SmoothInput d dstar δ esc where
  toInput := signInput he hd hdstar hδ hδ1 s
  smooth := isSmoothField_pointField _

/-- Auxiliary first-query obstruction over the smooth class, in numerical-gap form. -/
theorem smooth_first_query_of_gap {Ω : Type*} [MeasurableSpace Ω]
    (A : Algorithm Ω (Query d) (Euc d) (Euc d)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {dstar δ esc εTV : ℝ} (hd : 2 ≤ d) (hdstar : 1 ≤ dstar)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hterm : SmoothTerminatesAS A μ dstar δ esc)
    (hTV : smoothUniformTV A μ dstar δ esc ≤ εTV) {q0 : ℝ} (hq0 : 0 ≤ q0)
    (hgap : q0 / 2 + εTV < 1 / 2 - Real.exp (-1)) :
    ENNReal.ofReal q0 ≤ smoothUniformCount A μ dstar δ esc := by
  classical
  obtain ⟨e, he⟩ : ∃ e : Euc d, ‖e‖ = 1 := by
    refine ⟨EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (1 : ℝ), ?_⟩
    simp [PiLp.norm_single]
  set Is : Bool → SmoothInput d dstar δ esc := signSmoothInput he hd hdstar hδ hδ1 with hIs
  set I : Bool → Input d dstar δ esc := fun s => (Is s).toInput with hI
  set ref : Query d → Euc d := (I true).oracle with hrefdef
  set hid : Bool → Query d → Euc d := fun s => (I s).oracle with hiddef
  set W : Bool → Set (Query d) := fun s => {q | hid s q ≠ ref q} with hWdef
  by_contra hcon
  rw [not_le] at hcon
  have hne : smoothUniformCount A μ dstar δ esc ≠ ⊤ := hcon.ne_top
  set qq : ℝ := (smoothUniformCount A μ dstar δ esc).toReal with hqqdef
  have hqq0 : 0 ≤ qq := ENNReal.toReal_nonneg
  have hqq : qq < q0 := by
    have h := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hcon
    rwa [ENNReal.toReal_ofReal hq0] at h
  have hucount : smoothUniformCount A μ dstar δ esc = ENNReal.ofReal qq :=
    (ENNReal.ofReal_toReal hne).symm
  have hmeasW : ∀ s, MeasurableSet (W s) := by
    intro s
    exact (measurableSet_eq_fun (I s).measurable_oracle (I true).measurable_oracle).compl
  have hagree : ∀ s, ∀ q ∉ W s, hid s q = ref q := by
    intro s q hq
    simpa [hWdef] using hq
  have hρ : ∀ q : Query d, uniformBool {s | q ∈ W s} ≤ ENNReal.ofReal (1 / 2) := by
    intro q
    refine uniformBool_le_half (b := false) ?_
    intro s hs
    cases s with
    | false => rfl
    | true => exact ((hs : hid true q ≠ ref q) rfl).elim
  have hu : ∀ y : Euc d, uniformBool {s | y ∈ signEvent e s} ≤ ENNReal.ofReal (1 / 2) := by
    intro y
    by_cases hy : y ∈ signEvent e true
    · refine uniformBool_le_half (b := true) ?_
      intro s hs
      cases s with
      | true => rfl
      | false => exact absurd ⟨hy, hs⟩ (signEvent_disjoint e y)
    · refine uniformBool_le_half (b := false) ?_
      intro s hs
      cases s with
      | false => rfl
      | true => exact absurd hs hy
  have hbound : ENNReal.ofReal (1 / 2) * A.expectedCount ref μ + ENNReal.ofReal (1 / 2)
      ≤ ENNReal.ofReal (qq / 2 + 1 / 2) := by
    have hcnt : A.expectedCount ref μ ≤ ENNReal.ofReal qq := by
      rw [← hucount]
      exact expectedCount_le_smoothUniformCount A μ dstar δ esc (Is true)
    calc ENNReal.ofReal (1 / 2) * A.expectedCount ref μ + ENNReal.ofReal (1 / 2)
        ≤ ENNReal.ofReal (1 / 2) * ENNReal.ofReal qq + ENNReal.ofReal (1 / 2) := by gcongr
      _ = ENNReal.ofReal (qq / 2 + 1 / 2) := by
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by linarith)
            (by norm_num)]
          ring_nf
  obtain ⟨c, hc⟩ := A.reference_tv (ν := uniformBool)
    (I true).measurable_oracle
    (measurable_boolFamily _ fun s => (I s).measurable_oracle)
    (measurableSet_boolGraph W hmeasW)
    (measurableSet_boolGraph (signEvent e) (measurableSet_signEvent e))
    hagree hρ hu (hterm (Is true))
    (fun s => (I s).target) (b := qq / 2 + 1 / 2) (by linarith)
    (fun s => target_signEvent_ge he hδ s) hbound
  have htvle : SqrtDiffusion.totalVariationDistance ((I c).target) (outputLaw A μ (I c))
      ≤ εTV := le_trans (tv_le_smoothUniformTV A μ dstar δ esc (Is c)) hTV
  have : (1 - Real.exp (-1)) - (qq / 2 + 1 / 2) ≤ εTV := le_trans hc htvle
  linarith

private theorem exp_neg_one_lt' : Real.exp (-1) < 3 / 8 := by
  have h : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hpos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  rw [Real.exp_neg, inv_lt_comm₀ hpos (by norm_num)]
  linarith

/-- Auxiliary smooth first-query bound: TV at most 1/16 forces count at least
1/8 in dimension at least two. -/
theorem smooth_first_query {Ω : Type*} [MeasurableSpace Ω]
    (A : Algorithm Ω (Query d) (Euc d) (Euc d)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {dstar δ esc εTV : ℝ} (hd : 2 ≤ d) (hdstar : 1 ≤ dstar)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hterm : SmoothTerminatesAS A μ dstar δ esc)
    (hTV : smoothUniformTV A μ dstar δ esc ≤ εTV) (hεTV : εTV ≤ 1 / 16) :
    ENNReal.ofReal (1 / 8) ≤ smoothUniformCount A μ dstar δ esc := by
  apply smooth_first_query_of_gap A μ hd hdstar hδ hδ1 hterm hTV (by norm_num)
  linarith [exp_neg_one_lt']

theorem smooth_first_query_forwardKL {Ω : Type*} [MeasurableSpace Ω]
    (A : Algorithm Ω (Query d) (Euc d) (Euc d)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {dstar δ esc eps : ℝ} (hd : 2 ≤ d) (hdstar : 1 ≤ dstar)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hterm : SmoothTerminatesAS A μ dstar δ esc)
    (hrisk : smoothUniformForwardKL A μ dstar δ esc ≤ ENNReal.ofReal (eps ^ 2))
    (heps : 0 ≤ eps) (heps' : eps ≤ 1 / 16) :
    ENNReal.ofReal (1 / 8) ≤ smoothUniformCount A μ dstar δ esc :=
  smooth_first_query A μ hd hdstar hδ hδ1 hterm
    (smoothUniformTV_le_of_forwardKL A μ dstar δ esc heps hrisk) heps'

theorem smooth_first_query_reverseKL {Ω : Type*} [MeasurableSpace Ω]
    (A : Algorithm Ω (Query d) (Euc d) (Euc d)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {dstar δ esc eps : ℝ} (hd : 2 ≤ d) (hdstar : 1 ≤ dstar)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hterm : SmoothTerminatesAS A μ dstar δ esc)
    (hrisk : smoothUniformReverseKL A μ dstar δ esc ≤ ENNReal.ofReal (eps ^ 2))
    (heps : 0 ≤ eps) (heps' : eps ≤ 1 / 16) :
    ENNReal.ofReal (1 / 8) ≤ smoothUniformCount A μ dstar δ esc :=
  smooth_first_query A μ hd hdstar hδ hδ1 hterm
    (smoothUniformTV_le_of_reverseKL A μ dstar δ esc heps hrisk) heps'

end DiffusionLower
