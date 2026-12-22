import DiffusionLower.CurrentManuscript.OccupationStoppedMass

/-! A literal first crossing, whose occupation value is the measurable clipped mass. -/
noncomputable section
open MeasureTheory Real Set
namespace DiffusionLower.CurrentManuscript

theorem occupation_exists_first_crossing (f : ℝ → ℝ) (hf : Continuous f)
    {t cap : ℝ} (ht : 0≤t) (hCap : 0≤cap) (hp : ∀u∈Icc 0 t,0≤f u) :
    let S := fun u : ℝ => ∫v in (0:ℝ)..u,f v
    ∃θ∈Icc 0 t,S θ=min (S t) cap ∧
      (S t<cap → θ=t) ∧
      (cap≤S t → S θ=cap ∧ ∀u∈Icc 0 t,u<θ → S u<cap) := by
  intro S
  have cS : Continuous S := (intervalIntegral.differentiable_integral_of_continuous (a:=(0:ℝ)) hf).continuous
  have S0 : S 0=0 := by simp [S]
  have mono {u v : ℝ} (hu : 0≤u) (huv : u≤v) (hv : v≤t) : S u≤S v :=
    intervalIntegral.integral_mono_interval le_rfl hu huv
      ((ae_restrict_mem measurableSet_Ioc).mono (fun z hz => hp z ⟨hz.1.le,hz.2.trans hv⟩))
      (hf.intervalIntegrable 0 v)
  by_cases h : S t<cap
  · refine ⟨t,⟨ht,le_rfl⟩,?_,fun _ => rfl,fun hh => ?_⟩
    · rw [min_eq_left h.le]
    · exact False.elim (not_le_of_gt h hh)
  · have hLevel : cap∈Icc (S 0) (S t) := ⟨by rw [S0]; exact hCap,le_of_not_gt h⟩
    obtain ⟨r,hr,hSr⟩ := intermediate_value_Icc ht cS.continuousOn hLevel
    let C := Icc 0 t ∩ {u | S u=cap}
    have hC : IsCompact C := isCompact_Icc.inter_right (isClosed_eq cS continuous_const)
    have hn : C.Nonempty := ⟨r,hr,hSr⟩
    obtain ⟨θ,hθ,hMin⟩ := hC.exists_isMinOn hn continuous_id.continuousOn
    refine ⟨θ,hθ.1,?_,fun hh => False.elim (h hh),fun _ => ⟨hθ.2,?_⟩⟩
    · rw [min_eq_right (le_of_not_gt h)]
      exact hθ.2
    · intro u hu huθ
      by_contra! huCap
      have hLevelU : cap∈Icc (S 0) (S u) := ⟨by rw [S0]; exact hCap,huCap⟩
      obtain ⟨v,hv,hSv⟩ := intermediate_value_Icc hu.1 cS.continuousOn hLevelU
      have hvC : v∈C := ⟨⟨hv.1,hv.2.trans hu.2⟩,hSv⟩
      have hh : θ≤v := hMin hvC
      linarith only [hh,hv.2,huθ]

end DiffusionLower.CurrentManuscript
