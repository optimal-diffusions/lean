import SqrtDiffusion.Diffusion.WeakAdditiveSolution
import SqrtDiffusion.Diffusion.LocallyBoundedDrift
import SqrtDiffusion.Diffusion.ProgressiveDriftPrimitive
import SqrtDiffusion.Diffusion.FilteredBrownianTransport

/-! Canonical recovered noise for a jointly Borel locally bounded drift. Its
values are continuous time paths; dependence on the input path is measurable,
not asserted continuous. All pathwise integrability is derived. -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian ProgressiveAverage
variable {ι : Type*} [Fintype ι] {h : ℝ}
local notation "E" => EuclideanSpace ℝ ι

/-- The physical state corresponding to a normalized continuous coordinate. -/
def canonicalStatePath (eta : ℝ) (x : E) (w : VectorPath 0 h ι) : VectorPath 0 h ι :=
  ContinuousMap.const (Icc 0 h) x + Real.sqrt (2*eta) • w

/-- The normalized Markov drift on the canonical coordinate path. -/
def canonicalDriftCoefficient (eta : ℝ) (x : E) (f : ℝ → E → E)
    (t : Icc 0 h) (omega : Unit × VectorPath 0 h ι) : E :=
  (Real.sqrt (2*eta))⁻¹ • f t (canonicalStatePath eta x omega.2 t)

theorem isProgressive_canonicalDriftCoefficient (hh : 0 ≤ h) (eta : ℝ) (x : E)
    (f : ℝ → E → E) (hfm : Measurable (Function.uncurry f)) :
    IsProgressive (brownianHistoryFiltration hh) (canonicalDriftCoefficient eta x f) := by
  intro s
  let : MeasurableSpace (Unit × VectorPath 0 h ι) := brownianHistoryFiltration hh s
  have ht : Measurable (fun p : Iic s × (Unit × VectorPath 0 h ι) => (p.1.1.val : ℝ)) :=
    measurable_subtype_coe.comp (measurable_subtype_coe.comp measurable_fst)
  have hw := isProgressive_brownianValue hh (H := Unit) (ι := ι) s
  have hx : Measurable (fun p : Iic s × (Unit × VectorPath 0 h ι) =>
      x + Real.sqrt (2*eta) • brownianValue p.1 p.2) :=
    measurable_const.add (hw.const_smul (Real.sqrt (2*eta)))
  exact (hfm.comp (ht.prodMk hx)).const_smul ((Real.sqrt (2*eta))⁻¹)

/-- A genuine local bound yields actual integrability on every canonical input
path, without a global bound across all paths. -/
theorem integrable_canonicalDriftCoefficient (hh : 0 ≤ h) (eta : ℝ) (x : E)
    (f : ℝ → E → E) (hfm : Measurable (Function.uncurry f))
    (hf : IsLocallyBoundedDrift h f) (omega : Unit × VectorPath 0 h ι) :
    Integrable (fun u => intervalZero (canonicalDriftCoefficient eta x f) u omega) volume := by
  have hi := (hf.intervalIntegrable_along_path hh hfm (canonicalStatePath eta x omega.2)).smul
    ((Real.sqrt (2*eta))⁻¹)
  have he : (fun u => intervalZero (canonicalDriftCoefficient eta x f) u omega) =
      (Icc 0 h).indicator (fun u => (Real.sqrt (2*eta))⁻¹ •
        f u (forcingExtension hh (canonicalStatePath eta x omega.2) u)) := by
    funext u
    by_cases hu : u ∈ Icc 0 h
    · simp only [intervalZero, hu, dite_true, indicator_of_mem hu,
        canonicalDriftCoefficient, forcingExtension_of_mem hh _ hu]
    · simp only [intervalZero, hu, dite_false, indicator_of_notMem hu]
  rw [he]
  exact (integrable_indicator_iff measurableSet_Icc).mpr
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hh).mp hi)

/-- The driver recovered from the canonical coordinate by its literal drift
integral. Only time-path continuity is asserted by this definition. -/
def canonicalRecoveredNoise (hh : 0 ≤ h) (eta : ℝ) (x : E)
    (f : ℝ → E → E) (hfm : Measurable (Function.uncurry f))
    (hf : IsLocallyBoundedDrift h f) (omega : Unit × VectorPath 0 h ι) : VectorPath 0 h ι :=
  omega.2 - progressiveDriftPath (canonicalDriftCoefficient eta x f)
    (integrable_canonicalDriftCoefficient hh eta x f hfm hf) omega

/-- The recovered driver is measurable as a path-space map. -/
theorem measurable_canonicalRecoveredNoise (hh : 0 ≤ h) (eta : ℝ) (x : E)
    (f : ℝ → E → E) (hfm : Measurable (Function.uncurry f)) (hf : IsLocallyBoundedDrift h f) :
    Measurable (canonicalRecoveredNoise hh eta x f hfm hf) := by
  exact measurable_snd.sub (measurable_progressiveDriftPath hh (canonicalDriftCoefficient eta x f)
    (isProgressive_canonicalDriftCoefficient hh eta x f hfm)
    (integrable_canonicalDriftCoefficient hh eta x f hfm hf))

/-- Its evaluations are adapted to the unchanged canonical coordinate history. -/
theorem stronglyAdapted_canonicalRecoveredNoise (hh : 0 ≤ h) (eta : ℝ) (x : E)
    (f : ℝ → E → E) (hfm : Measurable (Function.uncurry f)) (hf : IsLocallyBoundedDrift h f) :
    StronglyAdapted (brownianHistoryFiltration hh)
      (fun t omega => canonicalRecoveredNoise hh eta x f hfm hf omega t) := by
  exact (stronglyAdapted_brownianValue hh).sub
    (stronglyAdapted_progressiveDriftPath hh (canonicalDriftCoefficient eta x f)
      (isProgressive_canonicalDriftCoefficient hh eta x f hfm)
      (integrable_canonicalDriftCoefficient hh eta x f hfm hf))

variable {Ω : Type*} [MeasurableSpace Ω]

omit [MeasurableSpace Ω] in
/-- Physical reconstruction of the normalized coordinate is a literal path
identity when the noise strength is positive. -/
theorem canonicalStatePath_normalized (eta : ℝ) (heta : 0 < eta) (x : E)
    (X : Ω → VectorPath 0 h ι) (omega : Ω) :
    canonicalStatePath eta x (normalizedWeakSolutionPath eta x X omega) = X omega := by
  have ha : Real.sqrt (2*eta) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  apply ContinuousMap.ext
  intro t
  change x + Real.sqrt (2*eta) • ((Real.sqrt (2*eta))⁻¹ • (X omega t-x)) = X omega t
  rw [smul_smul, mul_inv_cancel₀ ha, one_smul, add_sub_cancel]

/-- The arbitrary weak solution's original driver is recovered from its
normalized coordinate by the literal canonical drift integral. -/
theorem IsWeakAdditiveSolution.recoveredNoise_eq (hh : 0 ≤ h) (eta : ℝ) (heta : 0 < eta)
    (x : E) (f : ℝ → E → E) (hfm : Measurable (Function.uncurry f))
    (hf : IsLocallyBoundedDrift h f)
    {F : Filtration (Icc 0 h) (inferInstance : MeasurableSpace Ω)}
    {Q : Measure Ω} {B X : Ω → VectorPath 0 h ι}
    (hsol : IsWeakAdditiveSolution hh eta x f F Q B X) :
    (fun omega => canonicalRecoveredNoise hh eta x f hfm hf
      ((),normalizedWeakSolutionPath eta x X omega)) =ᵐ[Q] B := by
  have ha : Real.sqrt (2*eta) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  filter_upwards [hsol.equation] with omega hequation
  apply ContinuousMap.ext
  intro t
  have hstate := canonicalStatePath_normalized eta heta x X omega
  have hI : (∫ u in (0:ℝ)..t.val, intervalZero (canonicalDriftCoefficient eta x f) u
      ((),normalizedWeakSolutionPath eta x X omega)) =
      (Real.sqrt (2*eta))⁻¹ •
        ∫ u in (0:ℝ)..t.val, f u (forcingExtension hh (X omega) u) := by
    rw [← intervalIntegral.integral_smul]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le t.property.1] at hu
    have huI : u ∈ Icc 0 h := ⟨hu.1,hu.2.trans t.property.2⟩
    simp only [intervalZero, huI, dite_true, canonicalDriftCoefficient, hstate,
      forcingExtension_of_mem hh (X omega) huI]
  change normalizedWeakSolutionPath eta x X omega t -
    (∫ u in (0:ℝ)..t.val, intervalZero (canonicalDriftCoefficient eta x f) u
      ((),normalizedWeakSolutionPath eta x X omega)) = B omega t
  rw [hI]
  change (Real.sqrt (2*eta))⁻¹ • (X omega t-x) -
    (Real.sqrt (2*eta))⁻¹ • (∫ u in (0:ℝ)..t.val, f u (forcingExtension hh (X omega) u)) = B omega t
  rw [hequation t]
  rw [show x + Real.sqrt (2*eta) • B omega t +
      (∫ u in (0:ℝ)..t.val, f u (forcingExtension hh (X omega) u)) - x =
      Real.sqrt (2*eta) • B omega t +
        (∫ u in (0:ℝ)..t.val, f u (forcingExtension hh (X omega) u)) by abel]
  rw [smul_add, smul_smul, inv_mul_cancel₀ ha, one_smul, add_sub_cancel_right]

/-- Genuine arbitrary weak-law canonicalization: the recovered driver under the
normalized solution law is Brownian relative to the original canonical
coordinate filtration. No stopped tilt or strong representation is assumed. -/
theorem IsWeakAdditiveSolution.canonical_filteredBrownian (hh : 0 ≤ h) (eta : ℝ)
    (heta : 0 < eta) (x : E) (f : ℝ → E → E)
    (hfm : Measurable (Function.uncurry f)) (hf : IsLocallyBoundedDrift h f)
    {F : Filtration (Icc 0 h) (inferInstance : MeasurableSpace Ω)}
    {Q : Measure Ω} {B X : Ω → VectorPath 0 h ι}
    (hsol : IsWeakAdditiveSolution hh eta x f F Q B X) :
    IsFilteredBrownianPath hh (brownianHistoryFiltration hh)
      (Q.map (fun omega => ((),normalizedWeakSolutionPath eta x X omega)))
      (canonicalRecoveredNoise hh eta x f hfm hf) := by
  apply IsFilteredBrownianPath.map_recovered hh hsol.brownian
    (fun omega => ((),normalizedWeakSolutionPath eta x X omega))
    (measurable_const.prodMk hsol.measurable_normalizedPath)
    (canonicalRecoveredNoise hh eta x f hfm hf)
    (measurable_canonicalRecoveredNoise hh eta x f hfm hf)
    (stronglyAdapted_canonicalRecoveredNoise hh eta x f hfm hf)
  · intro s A hA
    exact measurableSet_preimage_canonicalPast hh
      (normalizedWeakSolutionPath eta x X) hsol.adapted_normalizedPath s A hA
  · exact hsol.recoveredNoise_eq hh eta heta x f hfm hf

end SqrtDiffusion.Diffusion
