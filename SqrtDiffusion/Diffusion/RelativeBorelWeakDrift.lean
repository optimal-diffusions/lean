import SqrtDiffusion.Diffusion.ActualWeakDriftComparison

/-! Finite-interval source fields need only relative Borel measurability.
Actual zero extension preserves the original weak solution and physical energy;
no condition on outside-time values remains in the source comparison. -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory InformationTheory Set Brownian ProgressiveAverage
open scoped ENNReal
variable {ι : Type*} [Fintype ι] {h : ℝ}

/-- Literal zero extension of the original drift from its source time interval. -/
def intervalDriftExtension (f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (u : ℝ) (y : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  intervalZero (fun (t : Icc (0 : ℝ) h) y => f t y) u y

/-- Every source-time drift value is preserved exactly, including both endpoints. -/
theorem intervalDriftExtension_of_mem
    (f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (t : Icc (0 : ℝ) h)
    (y : EuclideanSpace ℝ ι) : intervalDriftExtension (h := h) f t y=f t y := by
  simp only [intervalDriftExtension,intervalZero,t.property,dite_true]

/-- Global joint measurability of the actual extension follows from the
original relative Borel hypothesis alone. -/
theorem measurable_intervalDriftExtension
    (f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hfm : Measurable (fun p : Icc (0 : ℝ) h × EuclideanSpace ℝ ι => f p.1 p.2)) :
    Measurable (Function.uncurry (intervalDriftExtension (h := h) f)) := by
  exact measurable_intervalZero (fun (t : Icc (0 : ℝ) h) y => f t y) hfm

/-- The extension has the same genuine local bounds on the relative source domain. -/
theorem IsLocallyBoundedDrift.with_intervalDriftExtension
    {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hf : IsLocallyBoundedDrift h f) :
    IsLocallyBoundedDrift h (intervalDriftExtension (h := h) f) := by
  intro p
  obtain ⟨U,hU,hp,C,hC,hbound⟩ := hf p
  refine ⟨U,hU,hp,C,hC,fun q hq => ?_⟩
  rw [intervalDriftExtension_of_mem]
  exact hbound q hq

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
variable {eta : ℝ} {hh : 0≤h} {x : EuclideanSpace ℝ ι}
variable {f g : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
variable {F : Filtration (Icc (0 : ℝ) h) (inferInstance : MeasurableSpace Ω)}
variable {G : Filtration (Icc (0 : ℝ) h) (inferInstance : MeasurableSpace Ξ)}
variable {Q : Measure Ω} {R : Measure Ξ}
variable {B X : Ω → VectorPath 0 h ι} {C Y : Ξ → VectorPath 0 h ι}

/-- The SAME original weak solution solves the actually extended drift equation.
All drivers, filtrations, measures and physical paths are unchanged; equality
of ordinary integrals is derived on the original source interval. -/
theorem IsWeakAdditiveSolution.with_intervalDriftExtension
    (hsol : IsWeakAdditiveSolution hh eta x f F Q B X) :
    IsWeakAdditiveSolution hh eta x (intervalDriftExtension (h := h) f) F Q B X := by
  refine ⟨hsol.brownian,hsol.measurable,hsol.adapted,?_,?_⟩
  · filter_upwards [hsol.drift_integrable] with omega homega
    apply homega.congr
    intro u hu
    rw [uIoc_of_le hh] at hu
    exact (intervalDriftExtension_of_mem f ⟨u,hu.1.le,hu.2⟩ _).symm
  · filter_upwards [hsol.equation] with omega homega
    intro t
    have hI : (∫ u in (0 : ℝ)..t.val,f u (forcingExtension hh (X omega) u)) =
        ∫ u in (0 : ℝ)..t.val,intervalDriftExtension (h := h) f u (forcingExtension hh (X omega) u) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le t.property.1] at hu
      exact (intervalDriftExtension_of_mem f ⟨u,hu.1,hu.2.trans t.property.2⟩ _).symm
    rw [homega t,hI]

private theorem intervalDriftDifference_zero_eq
    (f g : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (u : ℝ) (w : VectorPath 0 h ι) :
    intervalZero (fun (t : Icc (0 : ℝ) h) (z : VectorPath 0 h ι) =>
      intervalDriftExtension (h := h) f t (z t)-intervalDriftExtension (h := h) g t (z t)) u w =
      intervalZero (fun (t : Icc (0 : ℝ) h) (z : VectorPath 0 h ι) => f t (z t)-g t (z t)) u w := by
  by_cases hu : u∈Icc (0 : ℝ) h
  · simp only [intervalZero,hu,dite_true,intervalDriftExtension]
  · simp only [intervalZero,hu,dite_false]

/-- The literal extended physical energy ignores outside-time drift values. -/
theorem pathDriftEnergy_intervalDriftExtension
    (f g : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (w : VectorPath 0 h ι) :
    pathDriftEnergy (intervalDriftExtension (h := h) f) (intervalDriftExtension (h := h) g) w =
      pathDriftEnergy f g w := by
  apply lintegral_congr
  intro u
  rw [intervalDriftDifference_zero_eq]

/-- The literal ordinary physical energy likewise ignores all outside-time values. -/
theorem pathDriftEnergyReal_intervalDriftExtension
    (f g : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (w : VectorPath 0 h ι) :
    pathDriftEnergyReal (intervalDriftExtension (h := h) f) (intervalDriftExtension (h := h) g) w =
      pathDriftEnergyReal f g w := by
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u =>
    congrArg (fun v : EuclideanSpace ℝ ι => ‖v‖^2) (intervalDriftDifference_zero_eq f g u w)

/-- Literal finite-interval Borel source comparison. No measurability or
regularity of the original fields outside [0,h] is assumed. -/
theorem drift_comparison_weak_solutions_relativeBorel
    (heta : 0<eta)
    (hfm : Measurable (fun p : Icc (0 : ℝ) h × EuclideanSpace ℝ ι => f p.1 p.2))
    (hgm : Measurable (fun p : Icc (0 : ℝ) h × EuclideanSpace ℝ ι => g p.1 p.2))
    (hf : IsLocallyBoundedDrift h f) (hg : IsLocallyBoundedDrift h g)
    (hsolF : IsWeakAdditiveSolution hh eta x f F Q B X)
    (hsolG : IsWeakAdditiveSolution hh eta x g G R C Y) :
    klDiv (Q.map X) (R.map Y) ≤
      ENNReal.ofReal (1/(4*eta))*∫⁻ w,pathDriftEnergy f g w ∂(Q.map X) := by
  have hc := drift_comparison_weak_solutions heta (measurable_intervalDriftExtension f hfm)
    (measurable_intervalDriftExtension g hgm) hf.with_intervalDriftExtension hg.with_intervalDriftExtension
    hsolF.with_intervalDriftExtension hsolG.with_intervalDriftExtension
  simpa only [pathDriftEnergy_intervalDriftExtension] using hc

/-- The finite ordinary-energy source statement assumes energy under P_f only
and merely relative Borel measurability on the original time interval. -/
theorem drift_comparison_weak_solutions_relativeBorel_finite_energy
    (heta : 0<eta)
    (hfm : Measurable (fun p : Icc (0 : ℝ) h × EuclideanSpace ℝ ι => f p.1 p.2))
    (hgm : Measurable (fun p : Icc (0 : ℝ) h × EuclideanSpace ℝ ι => g p.1 p.2))
    (hf : IsLocallyBoundedDrift h f) (hg : IsLocallyBoundedDrift h g)
    (hsolF : IsWeakAdditiveSolution hh eta x f F Q B X)
    (hsolG : IsWeakAdditiveSolution hh eta x g G R C Y)
    (henergy : Integrable (pathDriftEnergyReal (h := h) f g) (Q.map X)) :
    klDiv (Q.map X) (R.map Y) ≤
      ENNReal.ofReal ((1/(4*eta))*∫ w,pathDriftEnergyReal f g w ∂(Q.map X)) := by
  have henergy' : Integrable
      (pathDriftEnergyReal (intervalDriftExtension (h := h) f) (intervalDriftExtension (h := h) g))
      (Q.map X) := by
    have he : pathDriftEnergyReal (intervalDriftExtension (h := h) f) (intervalDriftExtension (h := h) g) =
        pathDriftEnergyReal (h := h) f g := funext (pathDriftEnergyReal_intervalDriftExtension f g)
    rw [he]
    exact henergy
  have hc := drift_comparison_weak_solutions_finite_energy heta (measurable_intervalDriftExtension f hfm)
    (measurable_intervalDriftExtension g hgm) hf.with_intervalDriftExtension hg.with_intervalDriftExtension
    hsolF.with_intervalDriftExtension hsolG.with_intervalDriftExtension henergy'
  simpa only [pathDriftEnergyReal_intervalDriftExtension] using hc

/-- Arbitrary-space original source uniqueness also needs only relative Borel
measurability; no condition on outside-time values remains. -/
theorem IsWeakAdditiveSolution.uniqueness_in_law_relativeBorel
    (heta : 0<eta)
    (hfm : Measurable (fun p : Icc (0 : ℝ) h × EuclideanSpace ℝ ι => f p.1 p.2))
    (hf : IsLocallyBoundedDrift h f)
    (hsol : IsWeakAdditiveSolution hh eta x f F Q B X)
    (hother : IsWeakAdditiveSolution hh eta x f G R C Y) : Q.map X=R.map Y :=
  hsol.with_intervalDriftExtension.uniqueness_in_law_locallyBounded heta
    (measurable_intervalDriftExtension f hfm) hf.with_intervalDriftExtension hother.with_intervalDriftExtension

end SqrtDiffusion.Diffusion
