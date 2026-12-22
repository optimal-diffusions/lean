import DiffusionLower.Revision20261203.PreprocessingWrappedAmbientScore
import SqrtDiffusion.November.PersistenceInnovationHistory

/-! Exact variance addition for the physical Gaussian smoothing law. -/

noncomputable section
open MeasureTheory ProbabilityTheory Real
open scoped MeasureTheory
namespace DiffusionLower.CurrentManuscript

def smoothingNoise (d : ℕ) (t : ℝ) : Measure (Euc d) :=
  (stdGaussian (Euc d)).map (fun g => sqrt t • g)

instance smoothingNoise_probability (d : ℕ) (t : ℝ) : IsProbabilityMeasure (smoothingNoise d t) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop : Measurable (fun g : Euc d => sqrt t • g)).aemeasurable).mpr inferInstance

theorem smoothed_eq_conv_noise {d : ℕ} (P : Measure (Euc d)) [IsProbabilityMeasure P] (t : ℝ) :
    smoothed P t=P∗smoothingNoise d t := by
  rw [smoothingNoise,Measure.conv]
  have hh := Measure.map_prod_map P (stdGaussian (Euc d)) measurable_id
    (by fun_prop : Measurable (fun g : Euc d => sqrt t • g))
  simp only [Measure.map_id] at hh
  rw [hh,Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

theorem smoothingNoise_conv {d : ℕ} {s t : ℝ} (hs : 0≤s) (ht : 0≤t) :
    smoothingNoise d s∗smoothingNoise d t=smoothingNoise d (s+t) := by
  rw [smoothingNoise,smoothingNoise,Measure.conv,Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  exact SqrtDiffusion.November.window_gaussian_add (ι:=Fin d) (stdGaussian (Euc d))
    (fun g => sqrt s • g) (by fun_prop) hs ht rfl

theorem smoothed_smoothed {d : ℕ} (P : Measure (Euc d)) [IsProbabilityMeasure P] {s t : ℝ} (hs : 0≤s) (ht : 0≤t) :
    smoothed (smoothed P s) t=smoothed P (s+t) := by
  let _ : IsProbabilityMeasure (smoothed P s) := isProbabilityMeasure_smoothed _ _
  simp_rw [smoothed_eq_conv_noise]
  rw [Measure.conv_assoc,smoothingNoise_conv hs ht]

end DiffusionLower.CurrentManuscript
