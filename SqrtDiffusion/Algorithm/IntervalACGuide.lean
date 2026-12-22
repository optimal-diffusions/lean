import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A genuine interval-absolutely-continuous Euclidean guide has a canonical
zero-extended integrable derivative and a global primitive agreeing on the interval.
No derivative or integral representation is a hypothesis. -/
noncomputable section
namespace SqrtDiffusion.Algorithm
open MeasureTheory Set
variable {ι : Type*} [Fintype ι]

/-- Coordinate derivatives on the prescribed interval, zero elsewhere. -/
def intervalACDerivative (h : ℝ) (gamma : ℝ → EuclideanSpace ℝ ι) : ℝ → EuclideanSpace ℝ ι :=
  (Icc 0 h).indicator (fun t => WithLp.toLp 2 (fun i => deriv (fun u => gamma u i) t))

/-- The canonical globally defined primitive with the original initial point. -/
def intervalACExtension (h : ℝ) (gamma : ℝ → EuclideanSpace ℝ ι) (t : ℝ) : EuclideanSpace ℝ ι :=
  gamma 0 + ∫ u in (0:ℝ)..t, intervalACDerivative h gamma u

variable (h : ℝ) (hh : 0 ≤ h) (gamma : ℝ → EuclideanSpace ℝ ι)
variable (hAC : AbsolutelyContinuousOnInterval gamma 0 h)
include hh hAC

omit hh in
/-- Scalar coordinate AC is obtained by composing the genuine vector AC guide
with a Lipschitz coordinate projection. -/
theorem intervalACGuide_coordinate (i : ι) :
    AbsolutelyContinuousOnInterval (fun t => gamma t i) 0 h := by
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).lipschitzWith.comp_absolutelyContinuousOnInterval hAC

/-- Finite-dimensional coordinate integrability yields global integrability of
the actual zero extension, also when the interval is a singleton. -/
theorem integrable_intervalACDerivative : Integrable (intervalACDerivative h gamma) volume := by
  have hi : IntegrableOn
      (fun t => WithLp.toLp 2 (fun i => deriv (fun u => gamma u i) t)) (Icc 0 h) volume := by
    apply integrable_piLp_iff.mpr
    intro i
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hh).mp
      (intervalACGuide_coordinate h gamma hAC i).intervalIntegrable_deriv
  exact (integrable_indicator_iff measurableSet_Icc).mpr hi

/-- The derivative is globally locally integrable without any assumptions on
the original guide away from its prescribed interval. -/
theorem locallyIntegrable_intervalACDerivative : LocallyIntegrable (intervalACDerivative h gamma) volume :=
  (integrable_intervalACDerivative h hh gamma hAC).locallyIntegrable

/-- The constructed guide is continuous on the entire real line. -/
theorem continuous_intervalACExtension : Continuous (intervalACExtension h gamma) := by
  have hi := integrable_intervalACDerivative h hh gamma hAC
  exact continuous_const.add (intervalIntegral.continuous_primitive
    (fun a b => hi.intervalIntegrable) 0)

omit hh hAC in
@[simp] theorem intervalACExtension_zero : intervalACExtension h gamma 0 = gamma 0 := by
  simp [intervalACExtension]

/-- Scalar AC FTC, projected coordinatewise, proves agreement with the original
vector guide at every point of the closed interval. -/
theorem intervalACExtension_eqOn : EqOn (intervalACExtension h gamma) gamma (Icc 0 h) := by
  intro t ht
  apply PiLp.ext
  intro i
  have htAC : AbsolutelyContinuousOnInterval (fun u => gamma u i) 0 t :=
    (intervalACGuide_coordinate h gamma hAC i).mono (by
      rw [uIcc_of_le ht.1, uIcc_of_le hh]
      exact Icc_subset_Icc le_rfl ht.2)
  have hi := (integrable_intervalACDerivative h hh gamma hAC).intervalIntegrable (a := 0) (b := t)
  have hp := (EuclideanSpace.proj (𝕜 := ℝ) i).intervalIntegral_comp_comm hi
  change (∫ u in (0:ℝ)..t, intervalACDerivative h gamma u i) =
    (∫ u in (0:ℝ)..t, intervalACDerivative h gamma u) i at hp
  have he : (∫ u in (0:ℝ)..t, intervalACDerivative h gamma u i) =
      ∫ u in (0:ℝ)..t, deriv (fun v => gamma v i) u := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le ht.1] at hu
    have humem : u ∈ Icc 0 h := ⟨hu.1, hu.2.trans ht.2⟩
    simp only [intervalACDerivative, indicator_of_mem humem]
  change gamma 0 i + (∫ u in (0:ℝ)..t, intervalACDerivative h gamma u) i = gamma t i
  rw [← hp, he, htAC.integral_deriv_eq_sub]
  ring

/-- The exact representation package used by deterministic-guide weak-solution
transports; the interval AC predicate, rather than this conclusion, is assumed. -/
theorem intervalACGuide_representation :
    Integrable (intervalACDerivative h gamma) volume ∧
    LocallyIntegrable (intervalACDerivative h gamma) volume ∧
    Continuous (intervalACExtension h gamma) ∧
    intervalACExtension h gamma 0 = gamma 0 ∧
    (∀ t, intervalACExtension h gamma t = gamma 0 +
      ∫ u in (0:ℝ)..t, intervalACDerivative h gamma u) ∧
    EqOn (intervalACExtension h gamma) gamma (Icc 0 h) :=
  ⟨integrable_intervalACDerivative h hh gamma hAC,
    locallyIntegrable_intervalACDerivative h hh gamma hAC,
    continuous_intervalACExtension h hh gamma hAC,
    intervalACExtension_zero h gamma, fun _ => rfl,
    intervalACExtension_eqOn h hh gamma hAC⟩

end SqrtDiffusion.Algorithm
