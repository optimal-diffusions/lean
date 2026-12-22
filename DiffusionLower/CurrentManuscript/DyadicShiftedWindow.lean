import DiffusionLower.CurrentManuscript.DyadicKernelIntegral

/-! Center the informative window at the shifted cutoff itself, with no bound on the shift. -/

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace DiffusionLower.CurrentManuscript

theorem integrated_dyadic_shifted_window {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {N : ℕ} (s : Finset ℕ)
    (hs : s⊆Finset.range N) (Z : α → ℝ) (hZ : Measurable Z)
    (b I w : ℝ) (hw : 0≤w) (hout : ∀j∈s,2*w < |b+j*Real.log 2-I|) :
    (∑j∈s,∫y,Real.exp (-|Z y-(b+j*Real.log 2)|) ∂μ)≤
      4*μ.real {y | w < |Z y-I|}+4*Real.exp (-w/2) := by
  have hOut (j : ℕ) (hj : j∈s) : 2*w < |j*Real.log 2-(I-b)| := by
    rw [show j*Real.log 2-(I-b)=b+j*Real.log 2-I by ring]
    exact hout j hj
  have h := integrated_dyadic_kernel_probability μ s hs (fun y => Z y-b) (hZ.sub_const b)
    0 (I-b) (2*w) (by positivity) (by rw [abs_zero]; positivity) hOut
  have harg (j : ℕ) (y : α) : (Z y-b)-(0+j*Real.log 2)=Z y-(b+j*Real.log 2) := by ring
  have htail (y : α) : (Z y-b)-(I-b)=Z y-I := by ring
  simpa only [harg,htail,show 2*w/2=w by ring,show -(2*w)/4=-w/2 by ring] using h

end DiffusionLower.CurrentManuscript
