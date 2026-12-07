import SqrtDiffusion.Corrector.NovemberStoppedAgreement
import SqrtDiffusion.Corrector.NovemberFilteredReverseKL
import SqrtDiffusion.Corrector.NovemberSpatialExhaustion
import SqrtDiffusion.Diffusion.FilteredBoundedGirsanov

/-! Construction of finite-spatially-localized stopped/reverted laws on the
actual canonical Brownian filtration, and their capped Hellinger comparison. -/

open MeasureTheory ProbabilityTheory Set Filter SqrtDiffusion.Diffusion
open SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Diffusion.ProgressiveAverage
open SqrtDiffusion.Algorithm.V3General
open scoped Topology
noncomputable section
namespace SqrtDiffusion.Corrector.November

variable {ι : Type*} [Fintype ι] {h K : ℝ} (hh : 0 ≤ h)
local notation "W" => Unit × VectorPath 0 h ι
local notation "E" => EuclideanSpace ℝ ι

private theorem intervalZero_add_coeff (Θ Ξ : Icc 0 h → W → E) (u : ℝ) (w : W) :
    intervalZero (fun t w => Θ t w + Ξ t w) u w =
      intervalZero Θ u w + intervalZero Ξ u w := by
  by_cases hu : u ∈ Icc 0 h <;> simp only [intervalZero,hu,dite_true,dite_false,zero_add]

theorem integrable_add_intervalZero
    (Θ Ξ : Icc 0 h → W → E) (w : W)
    (hΘ : Integrable (fun u => intervalZero Θ u w) volume)
    (hΞ : Integrable (fun u => intervalZero Ξ u w) volume) :
    Integrable (fun u => intervalZero (fun t w => Θ t w+Ξ t w) u w) volume := by
  simp_rw [intervalZero_add_coeff]
  exact hΘ.add hΞ

/-- Add the bounded progressive perturbation to the original canonical
law by the actual terminal change of driver. It permits a path-dependent
perturbation (in particular a stopped one). -/
theorem canonicalTilt_recovers_added_drift
    (P : Measure W) (Θ Ξ : Icc 0 h → W → E)
    (hΞ : IsProgressive (brownianHistoryFiltration hh) Ξ)
    (hiΘ : ∀ w, Integrable (fun u => intervalZero Θ u w) volume)
    (hi : ∀ w, Integrable (fun u => intervalZero (fun t w => Θ t w+Ξ t w) u w) volume)
    (hP : IsFilteredBrownianPath hh (brownianHistoryFiltration hh) P
      (fun w => w.2-progressiveDriftPath Θ hiΘ w))
    (hK : 0 ≤ K) (hbound : ∀ t w, ‖Ξ t w‖ ≤ K) :
    IsFilteredBrownianPath hh (brownianHistoryFiltration hh)
      (filteredEndpointTiltedMeasure hP Ξ hΞ hK hbound 1)
      (fun w => w.2-progressiveDriftPath (fun t w => Θ t w+Ξ t w) hi w) := by
  have hdriver := hP.compensated_under_endpointTilt Ξ hΞ hK hbound 1
  convert hdriver using 1
  funext w
  apply ContinuousMap.ext
  intro t
  rw [filteredCompensatedPath_apply]
  have hiΞ := integrable_intervalZero Ξ (measurable_process _ hh Ξ hΞ) hK hbound w
  have he : progressiveDriftPath (fun t w => Θ t w+Ξ t w) hi w t =
      progressiveDriftPath Θ hiΘ w t + (∫ u in Icc 0 t.val, intervalZero Ξ u w) := by
    change (∫ u in 0..t.val, intervalZero (fun t w => Θ t w+Ξ t w) u w) =
      (∫ u in 0..t.val, intervalZero Θ u w) + (∫ u in Icc 0 t.val, intervalZero Ξ u w)
    simp_rw [intervalZero_add_coeff]
    rw [intervalIntegral.integral_add (hiΘ w).intervalIntegrable hiΞ.intervalIntegrable]
    simp only [intervalIntegral.integral_of_le t.2.1, integral_Icc_eq_integral_Ioc]
  change w.2 t - progressiveDriftPath (fun t w => Θ t w+Ξ t w) hi w t =
    w.2 t - progressiveDriftPath Θ hiΘ w t - (1:ℝ) • (∫ u in Icc 0 t.val, intervalZero Ξ u w)
  rw [he,one_smul]
  abel

omit [Fintype ι] in
private theorem withTop_le_finLast {w : WithTop (Icc 0 h)} (hw : w ≠ ⊤) :
    w ≤ (⟨h,hh,le_rfl⟩ : Icc 0 h) := by
  lift w to Icc 0 h using hw
  exact WithTop.coe_le_coe.mpr w.2.2

private theorem firstEnergyHit_top_iff (A : Icc 0 h → W → ℝ)
    (hA : ∀ w, Continuous (fun t => A t w)) (hm : ∀ w, Monotone (fun t => A t w))
    (u : ℝ) (w : W) :
    firstEnergyHit A hA u w = ⊤ ↔ A ⟨h,hh,le_rfl⟩ w < u := by
  rw [← not_le]
  constructor
  · intro ht hn
    have hl := (firstEnergyHit_le_iff A hA hm u w ⟨h,hh,le_rfl⟩).mpr hn
    rw [ht] at hl
    exact not_le_of_gt (WithTop.coe_lt_top _) hl
  · intro hn
    by_contra ht
    exact hn ((firstEnergyHit_le_iff A hA hm u w ⟨h,hh,le_rfl⟩).mp
      (withTop_le_finLast hh ht))

set_option maxHeartbeats 2600000 in
/-- Construct every stopped-reverted law and prove the capped Hellinger
bound by spatial exhaustion, without a global boundedness assumption.
The input laws have actual recovered Brownian drivers on the canonical
filtration. The capped energy, localization and agreement are conclusions. -/
theorem canonical_capped_hellinger
    (Θ Ξ : Icc 0 h → W → E)
    (hΘ : IsProgressive (brownianHistoryFiltration hh) Θ)
    (hΞ : IsProgressive (brownianHistoryFiltration hh) Ξ)
    (hiΘ : ∀ w, Integrable (fun u => intervalZero Θ u w) volume)
    (hiΞ : ∀ w, Integrable (fun u => intervalZero Ξ u w) volume)
    (hbΘ : LocalBound (fun n : ℕ => canonicalSpatialExit hh ((n : ℝ)+1)) Θ)
    (hbΞ : LocalBound (fun n : ℕ => canonicalSpatialExit hh ((n : ℝ)+1)) Ξ)
    (hSquare : ∀ w, IntegrableOn
      (fun u => ‖intervalZero (fun t w => Ξ t w-Θ t w) u w‖^2) (Icc 0 h))
    (P Q : Measure W) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : IsFilteredBrownianPath hh (brownianHistoryFiltration hh) P
      (fun w => w.2-progressiveDriftPath Θ hiΘ w))
    (hQ : IsFilteredBrownianPath hh (brownianHistoryFiltration hh) Q
      (fun w => w.2-progressiveDriftPath Ξ hiΞ w)) :
    squaredHellinger P Q ≤ (9/2) * ∫ w, min 1
      (filteredFieldEnergy (a := 0) (b := h) (intervalZero (fun t w => Ξ t w-Θ t w)) w) ∂P := by
  classical
  let F := brownianHistoryFiltration (H := Unit) (ι := ι) hh
  let Δ := fun t w => Ξ t w-Θ t w
  have hΔ : IsProgressive F Δ := hΞ.sub hΘ
  let A := prefixEnergy Δ
  let energy := filteredFieldEnergy (a := 0) (b := h) (intervalZero Δ)
  let hA := fun w => continuous_prefixEnergy Δ w (hSquare w)
  let σ := firstEnergyHit A hA 1
  have hs : IsStoppingTime F σ := energyStop_isStoppingTime Δ hΔ hSquare 1
  let exit := fun n : ℕ => canonicalSpatialExit (H := Unit) (ι := ι) hh ((n : ℝ)+1)
  have hExit (n : ℕ) : IsStoppingTime F (exit n) :=
    isStoppingTime_canonicalSpatialExit hh (by positivity)
  let τ := fun n w => min (σ w) (exit n w)
  have hτ (n : ℕ) : IsStoppingTime F (τ n) := hs.min (hExit n)
  let J := fun n => stopCoeff (τ n) Δ
  have hJ (n : ℕ) : IsProgressive F (J n) := isProgressive_stopCoeff F (τ n) (hτ n) Δ hΔ
  let K := fun n => hbΘ.K n+hbΞ.K n
  have hK (n : ℕ) : 0 ≤ K n := add_nonneg (hbΘ.K_nonneg n) (hbΞ.K_nonneg n)
  have hbefore (n : ℕ) (t : Icc 0 h) (w : W)
      (ht : ¬τ n w ≤ (t : WithTop (Icc 0 h))) : (t : WithTop (Icc 0 h)) < exit n w :=
    (lt_of_not_ge ht).trans_le (min_le_right _ _)
  have hb (n : ℕ) (t : Icc 0 h) (w : W) : ‖J n t w‖ ≤ K n := by
    unfold J stopCoeff
    split_ifs with ht
    · simpa using hK n
    · have h := hbefore n t w ht
      exact (norm_sub_le _ _).trans (by
        have hb1 := hbΞ.bound n t w h
        have hb0 := hbΘ.bound n t w h
        dsimp [K]
        linarith)
  let T := fun n => filteredEndpointTiltedMeasure hP (J n) (hJ n) (hK n) (hb n) 1
  let _ : ∀ n, IsProbabilityMeasure (T n) := fun n =>
    isProbabilityMeasure_filteredEndpointTiltedMeasure hP (J n) (hJ n) (hK n) (hb n) 1
  let exitSet := fun n : ℕ => {w | exit n w ≠ ⊤}
  have hExitM (n : ℕ) : MeasurableSet (exitSet n) := (hExit n).measurableSet_eq_top.compl
  have hExit0 : Tendsto (fun n => P.real (exitSet n)) atTop (𝓝 0) := by
    have h := tendsto_measure_canonicalSpatialExit_ne_top hh P
    change Tendsto (ENNReal.toReal ∘ (fun n : ℕ =>
      P {w | canonicalSpatialExit hh ((n : ℝ)+1) w ≠ ⊤})) atTop (𝓝 0)
    simpa only [ENNReal.toReal_zero] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  have hEnergyM : Measurable energy :=
    ((measurable_intervalZero Δ (measurable_process F hh Δ hΔ)).norm.pow_const 2).stronglyMeasurable.integral_prod_left.measurable
  have hEnergy0 (w : W) : 0 ≤ energy w := integral_nonneg (fun _ => sq_nonneg _)
  have hgood (n : ℕ) :
      {w | τ n w = ⊤} = {w | energy w < 1} ∩ (exitSet n)ᶜ := by
    ext w
    have hσ : σ w = ⊤ ↔ energy w < 1 :=
      firstEnergyHit_top_iff hh A hA (fun w => monotone_prefixEnergy Δ w (hSquare w)) 1 w
    change min (σ w) (exit n w) = ⊤ ↔ energy w < 1 ∧ ¬exit n w ≠ ⊤
    simp [hσ]
  apply stopped_hellinger_of_spatial_exhaustion P Q T energy hEnergyM hEnergy0 exitSet hExitM hExit0
  · intro n
    rw [← hgood]
    let θn := fun t w => Θ t w+J n t w
    have hθn : IsProgressive F θn := hΘ.add (hJ n)
    have hiθn (w : W) : Integrable (fun u => intervalZero θn u w) volume :=
      integrable_add_intervalZero Θ (J n) w (hiΘ w)
        (integrable_intervalZero (J n) (measurable_process F hh (J n) (hJ n)) (hK n) (hb n) w)
    have hT : IsFilteredBrownianPath hh F (T n) (fun w => w.2-progressiveDriftPath θn hiθn w) :=
      canonicalTilt_recovers_added_drift hh P Θ (J n) (hJ n) hiΘ hiθn hP (hK n) (hb n)
    have heq : stopCoeff (τ n) Ξ = stopCoeff (τ n) θn := by
      funext t w
      by_cases ht : τ n w ≤ (t : WithTop (Icc 0 h))
      · simp [stopCoeff,ht]
      · simp [stopCoeff,ht,θn,J,Δ]
    have hg (t : Icc 0 h) (w : W) : ‖stopCoeff (τ n) Ξ t w‖ ≤ hbΞ.K n := by
      unfold stopCoeff
      split_ifs with ht
      · simpa using hbΞ.K_nonneg n
      · exact hbΞ.bound n t w (hbefore n t w ht)
    exact canonical_noHit_laws_agree hh Ξ θn hΞ hθn hiΞ hiθn (τ n) (hτ n)
      (hbΞ.K_nonneg n) hg (by rw [← heq]; exact hg) heq Q (T n) hQ hT
  · intro n
    have hp := filteredTilt_reverse_hellinger hP (J n) (hJ n) (hK n) (hb n) 1
    have henergy (w : W) :
        filteredFieldEnergy (a := 0) (b := h) (intervalZero (J n)) w ≤ min 1 (energy w) :=
      energyStop_energy_le_of_earlier hh Δ hΔ hSquare 1 zero_le_one
        (τ n) (hτ n) (fun _ => min_le_left _ _) w
    have hiE : Integrable (filteredFieldEnergy (a := 0) (b := h) (intervalZero (J n))) P :=
      integrable_filteredFieldEnergy hh P (intervalZero (J n))
        (measurable_intervalZero (J n) (measurable_process F hh _ (hJ n))) (K n) (hK n)
        (fun t ht w => by simpa [intervalZero,ht] using hb n ⟨t,ht⟩ w)
    have hiCap : Integrable (fun w => min 1 (energy w)) P := by
      refine (integrable_const (1:ℝ)).mono' (measurable_const.min hEnergyM).aestronglyMeasurable ?_
      filter_upwards [] with w
      rw [Real.norm_of_nonneg (le_min zero_le_one (hEnergy0 w))]
      exact min_le_left _ _
    have hl := integral_mono hiE hiCap henergy
    norm_num at hp
    exact hp.trans (by linarith)

end SqrtDiffusion.Corrector.November
