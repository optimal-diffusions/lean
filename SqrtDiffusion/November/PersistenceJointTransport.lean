import SqrtDiffusion.November.PersistenceStartSquareBudget

open MeasureTheory ProbabilityTheory Real Set SqrtDiffusion.Channel
open scoped ENNReal InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

def transportObservation (s : ℝ) (p : E×E) : E := exp s • p.1+p.2

/-- Restricted Bayes integration for the original start law. -/
theorem transport_joint_restrict (π₀ : Measure E) [IsProbabilityMeasure π₀] (s : ℝ)
    (S : Set E) (hS : MeasurableSet S) (f : E×E→ℝ≥0∞) (mf : Measurable f) :
    (∫⁻ z in S,(∫⁻ x,f (z,x) ∂posterior π₀ s z) ∂outputLaw π₀ s)=
      ∫⁻ p in transportObservation s ⁻¹' S, f (transportObservation s p,p.1) ∂π₀.prod (stdGaussian E) := by
  classical
  let A : Set (E×E) := Prod.fst ⁻¹' S
  have mA : MeasurableSet (A : Set (E×E)) := measurable_fst hS
  have eq := lintegral_posterior π₀ s (f:=A.indicator f) (mf.indicator mA)
  rw [←lintegral_indicator hS,←lintegral_indicator (hS.preimage (show Measurable (transportObservation (ι:=ι) s) by unfold transportObservation;fun_prop))]
  convert eq using 1
  · apply lintegral_congr
    intro z
    by_cases hz : z∈S <;> simp [A,Set.indicator,hz]
  · apply lintegral_congr
    intro p
    by_cases hz : transportObservation s p∈S
    · rw [Set.indicator_of_mem (show p∈transportObservation s ⁻¹' S from hz),Set.indicator_of_mem (show (exp s • p.1+p.2,p.1)∈A from hz)]
      rfl
    · rw [Set.indicator_of_notMem (show p∉transportObservation s ⁻¹' S from hz),Set.indicator_of_notMem (show (exp s • p.1+p.2,p.1)∉A from hz)]

/-- Integrating the signed determinant ratio on retained observations costs
at most one under the joint signal-noise law. -/
theorem transport_joint_area (π₀ : Measure E) [IsProbabilityMeasure π₀] (s k : ℝ)
    (S : Set E) (hS : MeasurableSet S) (v : E×E→E) (J : E×E→E→L[ℝ]E)
    (mv : Measurable v) (mJ : Measurable J)
    (der : ∀ x g,exp s • x+g∈S → HasFDerivWithinAt (fun w => w-k • v (exp s • x+w,x))
      (J (exp s • x+g,x)) {w | exp s • x+w∈S} g)
    (inj : ∀ x,InjOn (fun g => g-k • v (exp s • x+g,x)) {g | exp s • x+g∈S}) :
    let Z := transportObservation (ι:=ι) s
    let V := fun p => v (Z p,p.1)
    let A := fun p => ENNReal.ofReal (exp (k*⟪p.2,V p⟫_ℝ-k^2*‖V p‖^2/2)*|(J (Z p,p.1)).toLinearMap.det|)
    (∫⁻ p in Z ⁻¹' S,A p ∂π₀.prod (stdGaussian E))≤1 := by
  classical
  intro Z V A
  have mZ : Measurable Z := by change Measurable (fun p : E×E => exp s • p.1+p.2);fun_prop
  have det : Measurable (fun p => (J (Z p,p.1)).toLinearMap.det) :=
    ContinuousLinearMap.continuous_det.measurable.comp (mJ.comp (mZ.prodMk measurable_fst))
  have mV : Measurable V := mv.comp (mZ.prodMk measurable_fst)
  have mA : Measurable A := by
    apply Measurable.ennreal_ofReal
    apply Measurable.mul _ (continuous_abs.measurable.comp det)
    exact ((measurable_const.mul (measurable_snd.inner mV)).sub ((measurable_const.mul (mV.norm.pow_const 2)).div_const 2)).exp
  rw [←lintegral_indicator (hS.preimage mZ),lintegral_prod _ (mA.indicator (hS.preimage mZ)).aemeasurable]
  apply le_trans (lintegral_mono (g:=fun _ => 1) _) (by simp)
  intro x
  let B := {g : E | exp s • x+g∈S}
  have mB : MeasurableSet B := hS.preimage (by fun_prop : Measurable (fun g : E => exp s • x+g))
  have eq : (fun g => ((Z ⁻¹' S).indicator A) (x,g))=B.indicator (fun g => A (x,g)) := by
    ext1 g
    change ((if Z (x,g)∈S then A (x,g) else 0) = (if Z (x,g)∈S then A (x,g) else 0))
    rfl
  change (∫⁻ g,((Z ⁻¹' S).indicator A) (x,g) ∂stdGaussian E)≤1
  rw [eq,lintegral_indicator mB]
  exact persistence_signed_gaussian_area B mB (fun g => v (exp s • x+g,x)) (fun g => J (exp s • x+g,x)) k
    (mv.comp (by fun_prop)) (det.comp (by fun_prop : Measurable (fun g : E => (x,g)))) (der x) (inj x)
end SqrtDiffusion.November
