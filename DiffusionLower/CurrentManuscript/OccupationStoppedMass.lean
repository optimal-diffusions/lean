import SqrtDiffusion.November.StoppedCovariance

/-! The stopped occupation equals the actual clipped mass, including a flat segment at the cap. -/
noncomputable section
open MeasureTheory Real Set
open SqrtDiffusion.November
namespace DiffusionLower.CurrentManuscript

theorem occupation_stopped_prefix_mass (f : ℝ → ℝ) (hf : Continuous f)
    {t rate q : ℝ} (ht : 0≤t) (hr : 0<rate) (hq : 0≤q)
    (hp : ∀u∈Icc 0 t,0≤f u) :
    ∃r∈Icc 0 t,(∫u in (0:ℝ)..r,f u)=min (∫u in (0:ℝ)..t,f u) (3*q/rate) ∧
      ∀Y : ℝ → ℝ,(∫u in (0:ℝ)..t,if rate*(∫v in (0:ℝ)..u,f v)≤3*q then Y u else 0)=
        ∫u in (0:ℝ)..r,Y u := by
  let A := fun u : ℝ => rate*(∫v in (0:ℝ)..u,f v)
  have cA : Continuous A := continuous_const.mul
    (intervalIntegral.differentiable_integral_of_continuous (a:=(0:ℝ)) hf).continuous
  have A0 : A 0=0 := by simp [A]
  have mono {u v : ℝ} (hu : 0≤u) (huv : u≤v) (hv : v≤t) : A u≤A v :=
    mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval le_rfl hu huv
      ((ae_restrict_mem measurableSet_Ioc).mono (fun z hz => hp z ⟨hz.1.le,hz.2.trans hv⟩))
      (hf.intervalIntegrable 0 v)) hr.le
  let B := {u | A u≤3*q}
  have cB : IsClosed B := isClosed_le cA continuous_const
  have hNonempty : (Icc 0 t ∩ B).Nonempty := ⟨0,⟨le_rfl,ht⟩,by simp [B,A,hq]⟩
  obtain ⟨r,hm,hmax⟩ := (isCompact_Icc.inter_right cB).exists_isMaxOn hNonempty continuous_id.continuousOn
  have hAr : A r=min (A t) (3*q) := by
    by_cases hAt : A t≤3*q
    · have htr : t≤r := hmax ⟨⟨ht,le_rfl⟩,hAt⟩
      rw [le_antisymm hm.1.2 htr,min_eq_left hAt]
    · have hLevel : 3*q∈Icc (A 0) (A t) := ⟨by rw [A0]; positivity,(le_of_not_ge hAt)⟩
      obtain ⟨v,hv,hAv⟩ := intermediate_value_Icc ht cA.continuousOn hLevel
      have hvr : v≤r := hmax ⟨hv,hAv.le⟩
      have hLower := mono hv.1 hvr hm.1.2
      rw [hAv] at hLower
      rw [min_eq_right (le_of_not_ge hAt)]
      exact le_antisymm hm.2 hLower
  have hMass : (∫u in (0:ℝ)..r,f u)=min (∫u in (0:ℝ)..t,f u) (3*q/rate) := by
    by_cases h : (∫u in (0:ℝ)..t,f u)≤3*q/rate
    · have hAt : A t≤3*q := by
        have hh := (le_div_iff₀ hr).1 h
        dsimp [A]
        nlinarith only [hh]
      rw [min_eq_left hAt] at hAr
      rw [min_eq_left h]
      exact (mul_left_cancel₀ hr.ne' hAr)
    · have hCap : 3*q≤A t := by
        have hh := (div_le_iff₀ hr).1 (le_of_not_ge h)
        dsimp [A]
        linarith
      rw [min_eq_right hCap] at hAr
      rw [min_eq_right (le_of_not_ge h)]
      apply (eq_div_iff hr.ne').2
      dsimp [A] at hAr
      linarith
  refine ⟨r,hm.1,hMass,?_⟩
  have hSet : Ioc 0 t ∩ B=Ioc 0 r := by
    ext u
    constructor
    · intro hu
      exact ⟨hu.1.1,hmax ⟨⟨hu.1.1.le,hu.1.2⟩,hu.2⟩⟩
    · intro hu
      exact ⟨⟨hu.1,hu.2.trans hm.1.2⟩,(mono hu.1.le hu.2 hm.1.2).trans hm.2⟩
  intro Y
  rw [intervalIntegral.integral_of_le ht,intervalIntegral.integral_of_le hm.1.1]
  change (∫u in Ioc 0 t,B.indicator Y u)=_
  rw [setIntegral_indicator cB.measurableSet,hSet]

end DiffusionLower.CurrentManuscript
