import SqrtDiffusion.Diffusion.RelativeBorelWeakDrift
import Mathlib.Topology.Order.IntermediateValue

/-! The accumulated-energy cutoff is an actual stopping time in the original
filtration. This stage does not yet assert equality of a reverted and full
drift law on the no-hit event. -/

open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Diffusion
open SqrtDiffusion.Diffusion.ProgressiveAverage
open SqrtDiffusion.Algorithm.V3General
open scoped Topology
noncomputable section
namespace SqrtDiffusion.Corrector.November

variable {Ω : Type*} [MeasurableSpace Ω] {h : ℝ}
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable {F : Filtration (Icc 0 h) (inferInstance : MeasurableSpace Ω)}

/-- Prefix of the actual time-integrated squared coefficient. -/
def prefixEnergy (Θ : Icc 0 h → Ω → E) (t : Icc 0 h) (w : Ω) : ℝ :=
  ∫ u in Icc 0 t.val, ‖intervalZero Θ u w‖^2

theorem measurable_prefixEnergy (Θ : Icc 0 h → Ω → E)
    (hΘ : IsProgressive F Θ) (t : Icc 0 h) :
    Measurable[F t] (prefixEnergy Θ t) := by
  have hp := measurable_prefix F Θ hΘ t
  let : MeasurableSpace Ω := F t
  have hm : Measurable (fun w : Ω => ∫ u in Icc 0 t.val,
      ‖intervalZero (pastCoefficient Θ t) u w‖^2) :=
    ((measurable_intervalZero (pastCoefficient Θ t) hp).norm.pow_const 2).stronglyMeasurable.integral_prod_left.measurable
  convert hm using 1
  funext w
  apply setIntegral_congr_fun measurableSet_Icc
  intro u hu
  change ‖intervalZero Θ u w‖^2 = ‖intervalZero (pastCoefficient Θ t) u w‖^2
  rw [intervalZero_prefix Θ t hu.2]

omit [MeasurableSpace Ω] in
theorem continuous_prefixEnergy (Θ : Icc 0 h → Ω → E)
    (w : Ω) (hi : IntegrableOn (fun u => ‖intervalZero Θ u w‖^2) (Icc 0 h)) :
    Continuous (fun t => prefixEnergy Θ t w) :=
  continuousOn_iff_continuous_domRestrict.mp (intervalIntegral.continuousOn_primitive_Icc hi)

omit [MeasurableSpace Ω] in
theorem monotone_prefixEnergy (Θ : Icc 0 h → Ω → E)
    (w : Ω) (hi : IntegrableOn (fun u => ‖intervalZero Θ u w‖^2) (Icc 0 h)) :
    Monotone (fun t => prefixEnergy Θ t w) := by
  intro s t hst
  unfold prefixEnergy
  exact setIntegral_mono_set (hi.mono_set (Icc_subset_Icc_right t.2.2))
    (.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall (Icc_subset_Icc_right hst))

/-- First time the continuous energy reaches a closed threshold. Infinity
means it has not hit even at the terminal time. -/
def firstEnergyHit (A : Icc 0 h → Ω → ℝ)
    (hA : ∀ w, Continuous (fun t => A t w)) (u : ℝ) (w : Ω) : WithTop (Icc 0 h) := by
  classical
  exact if hs : ({t : Icc 0 h | u ≤ A t w} : Set (Icc 0 h)).Nonempty then
    (Classical.choose ((isClosed_le continuous_const (hA w)).isCompact.exists_isLeast hs) : Icc 0 h)
  else ⊤

omit [MeasurableSpace Ω] in
theorem firstEnergyHit_le_iff (A : Icc 0 h → Ω → ℝ)
    (hA : ∀ w, Continuous (fun t => A t w)) (hm : ∀ w, Monotone (fun t => A t w))
    (u : ℝ) (w : Ω) (t : Icc 0 h) :
    firstEnergyHit A hA u w ≤ (t : WithTop (Icc 0 h)) ↔ u ≤ A t w := by
  unfold firstEnergyHit
  split_ifs with hs
  · rw [WithTop.coe_le_coe]
    have hl := Classical.choose_spec ((isClosed_le continuous_const (hA w)).isCompact.exists_isLeast hs)
    exact ⟨fun ht => hl.1.trans (hm w ht), fun ht => hl.2 ht⟩
  · constructor
    · intro ht
      exact False.elim ((not_le_of_gt (WithTop.coe_lt_top t)) ht)
    · intro ht
      exact False.elim (hs ⟨t,ht⟩)

theorem isStoppingTime_energyHit (A : Icc 0 h → Ω → ℝ)
    (hA : ∀ w, Continuous (fun t => A t w)) (hm : ∀ w, Monotone (fun t => A t w))
    (hMeas : ∀ t, Measurable[F t] (A t)) (u : ℝ) :
    IsStoppingTime F (firstEnergyHit A hA u) := by
  intro t
  let : MeasurableSpace Ω := F t
  have hs : MeasurableSet[F t] {w | u ≤ A t w} := measurableSet_le measurable_const (hMeas t)
  convert hs using 1
  ext w
  exact firstEnergyHit_le_iff A hA hm u w t

theorem energyStop_isStoppingTime (Θ : Icc 0 h → Ω → E)
    (hΘ : IsProgressive F Θ)
    (hi : ∀ w, IntegrableOn (fun u => ‖intervalZero Θ u w‖^2) (Icc 0 h)) (u : ℝ) :
    IsStoppingTime F (firstEnergyHit (prefixEnergy Θ) (fun w => continuous_prefixEnergy Θ w (hi w)) u) :=
  isStoppingTime_energyHit _ _ (fun w => monotone_prefixEnergy Θ w (hi w))
    (measurable_prefixEnergy Θ hΘ) u

set_option maxHeartbeats 1600000 in
/-- A stop at the actual energy hit leaves no more than the capped
pathwise energy. The coefficient stops at the hit, not just the observable. -/
theorem energyStop_energy_le_of_earlier (hh : 0 ≤ h)
    (Θ : Icc 0 h → Ω → E) (hΘ : IsProgressive F Θ)
    (hi : ∀ w, IntegrableOn (fun t => ‖intervalZero Θ t w‖^2) (Icc 0 h))
    (u : ℝ) (hu : 0 ≤ u)
    (σ : Ω → WithTop (Icc 0 h)) (hσ : IsStoppingTime F σ)
    (hσle : ∀ w, σ w ≤ firstEnergyHit (prefixEnergy Θ)
      (fun w => continuous_prefixEnergy Θ w (hi w)) u w)
    (w : Ω) :
    filteredFieldEnergy (a := 0) (b := h) (intervalZero (stopCoeff σ Θ)) w ≤
      min u (filteredFieldEnergy (a := 0) (b := h) (intervalZero Θ) w) := by
  classical
  let A := prefixEnergy Θ
  let e := fun t => ‖intervalZero Θ t w‖^2
  let τ := firstEnergyHit A (fun w => continuous_prefixEnergy Θ w (hi w)) u
  let before := stopCoeff σ Θ
  let ec := fun t => ‖intervalZero before t w‖^2
  let fin : Icc 0 h := ⟨h,hh,le_rfl⟩
  have hbefore := isProgressive_stopCoeff F σ hσ Θ hΘ
  have hecM : Measurable ec :=
    (((measurable_intervalZero before (measurable_process F hh before hbefore)).comp
      (measurable_id.prodMk measurable_const)).norm.pow_const 2)
  have hpoint (t : ℝ) : ec t ≤ e t := by
    by_cases ht : t ∈ Icc 0 h
    · unfold ec e before
      simp only [intervalZero, ht, dite_true, stopCoeff]
      split
      · simp
      · exact le_rfl
    · simp only [ec,e,intervalZero,ht,dite_false,le_rfl]
  have hiec : IntegrableOn ec (Icc 0 h) :=
    (hi w).mono' hecM.aestronglyMeasurable (.of_forall fun t =>
      by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpoint t)
  change (∫ t in Icc 0 h, ec t) ≤ min u (A fin w)
  have hle : (∫ t in Icc 0 h, ec t) ≤ A fin w :=
    integral_mono hiec (hi w) hpoint
  refine le_min ?_ hle
  by_cases hv : A fin w ≤ u
  · exact hle.trans hv
  · have hA0 : (∫ v in Icc 0 (0 : ℝ), e v) = 0 := by
      rw [integral_Icc_eq_integral_Ioc]; simp
    have hAc : ContinuousOn (fun t : ℝ => ∫ v in Icc 0 t, e v) (Icc 0 h) :=
      intervalIntegral.continuousOn_primitive_Icc (hi w)
    have hu' : u ∈ Icc (∫ v in Icc 0 (0 : ℝ), e v) (∫ v in Icc 0 h, e v) :=
      ⟨by rw [hA0]; exact hu, le_of_lt (lt_of_not_ge hv)⟩
    obtain ⟨t₀,ht₀,heq⟩ := intermediate_value_Icc hh hAc hu'
    have hcut : τ w ≤ (⟨t₀,ht₀⟩ : Icc 0 h) :=
      (firstEnergyHit_le_iff A (fun w => continuous_prefixEnergy Θ w (hi w))
        (fun w => monotone_prefixEnergy Θ w (hi w)) u w ⟨t₀,ht₀⟩).mpr heq.ge
    have hdom : ∀ᵐ t ∂(volume.restrict (Icc 0 h)), ec t ≤ (Icc 0 t₀).indicator e t := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      by_cases hle' : t ≤ t₀
      · rw [indicator_of_mem (show t ∈ Icc 0 t₀ from ⟨ht.1,hle'⟩)]
        exact hpoint t
      · have hcut' : σ w ≤ (⟨t,ht⟩ : Icc 0 h) :=
          (hσle w).trans (hcut.trans (WithTop.coe_le_coe.mpr (le_of_lt (lt_of_not_ge hle'))))
        simp only [ec,before,intervalZero,ht,dite_true,stopCoeff,hcut',ite_true,
          norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),
          indicator_of_notMem (show t ∉ Icc 0 t₀ from fun hm => hle' hm.2),le_rfl]
    have hminor : IntegrableOn ((Icc 0 t₀).indicator e) (Icc 0 h) :=
      (hi w).indicator measurableSet_Icc
    calc
      _ ≤ ∫ t in Icc 0 h, (Icc 0 t₀).indicator e t := integral_mono_ae hiec hminor hdom
      _ = ∫ t in Icc 0 t₀, e t := by
        rw [setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr (Icc_subset_Icc_right ht₀.2)]
      _ = u := heq

end SqrtDiffusion.Corrector.November
