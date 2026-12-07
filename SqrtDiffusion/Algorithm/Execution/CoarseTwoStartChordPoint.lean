import SqrtDiffusion.Algorithm.Execution.CoarseTwoStartHullIdentification
import SqrtDiffusion.Posterior.HullNaturalParameterActual

/-! # Literal actual complex Picard points and their common-reference spatial chord -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace SqrtDiffusion.Algorithm.Execution
open Posterior Predictor
variable {ι : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h : ℝ)

/-- Original integrated panel continuation with the actual prior-row coefficient array. -/
def coarsePicardComplexPoint (x : EuclideanSpace ℝ ι) (n : ℕ) (q : Fin J) (u : ℂ) :
    EuclideanSpace ℂ ι :=
  hullComplexPoint prior J s h x (coarsePriorCoefficient prior hJ s h x n) q u

def coarseTwoStartChordPoint (x : Bool → EuclideanSpace ℝ ι)
    (n : ℕ) (q : Fin J) (lam : ℝ) (u : ℂ) : EuclideanSpace ℂ ι :=
  (1-(lam:ℂ)) • coarsePicardComplexPoint prior hJ s h (x false) n q u +
    (lam:ℂ) • coarsePicardComplexPoint prior hJ s h (x true) n q u

/-- The displacement is measured from the first start's Euler point, not the interpolated center. -/
def coarseTwoStartChordParameter (x : Bool → EuclideanSpace ℝ ι)
    (n : ℕ) (q : Fin J) (lam : ℝ) (u : ℂ) : EulerTiltParameter ι :=
  (u-(s:ℂ),coarseTwoStartChordPoint prior hJ s h x n q lam u-
    realEuclideanComplexification (x false)-(Complex.exp (u-(s:ℂ))-1) •
      realEuclideanComplexification (Channel.posteriorMean prior s (x false)))

/-- The two starting-point and starting-mean shifts are both present literally. -/
theorem coarseTwoStartChordParameter_displacement (x : Bool → EuclideanSpace ℝ ι)
    (n : ℕ) (q : Fin J) (lam : ℝ) (u : ℂ) :
    (coarseTwoStartChordParameter prior hJ s h x n q lam u).2 =
      (1-(lam:ℂ)) • hullDisplacement J s h q (coarsePriorCoefficient prior hJ s h (x false) n) u +
      (lam:ℂ) • hullDisplacement J s h q (coarsePriorCoefficient prior hJ s h (x true) n) u +
      (lam:ℂ) • (realEuclideanComplexification (x true-x false) +
        (Complex.exp (u-(s:ℂ))-1) • realEuclideanComplexification
          (Channel.posteriorMean prior s (x true)-Channel.posteriorMean prior s (x false))) := by
  simp only [coarseTwoStartChordParameter,coarseTwoStartChordPoint,coarsePicardComplexPoint,
    hullComplexPoint,map_sub]
  module

theorem coarsePicardComplexPoint_real (hh : 0<h) (x : EuclideanSpace ℝ ι)
    (n : ℕ) (q : Fin J) {t : ℝ} (ht : t∈directCoarsePanel J s h q) :
    coarsePicardComplexPoint prior hJ s h x n q (t:ℂ)=
      realEuclideanComplexification (canonicalCoarsePicard prior hJ s h n t x) := by
  rw [coarsePicardComplexPoint,hullComplexPoint_real,
    ←canonicalCoarsePicard_eq_prior_hull prior hJ s h x hh n q ht]

theorem coarseTwoStartChordPoint_real (hh : 0<h) (x : Bool → EuclideanSpace ℝ ι)
    (n : ℕ) (q : Fin J) (lam : ℝ) {t : ℝ} (ht : t∈directCoarsePanel J s h q) :
    coarseTwoStartChordPoint prior hJ s h x n q lam (t:ℂ)=
      realEuclideanComplexification ((1-lam) • canonicalCoarsePicard prior hJ s h n t (x false)+
        lam • canonicalCoarsePicard prior hJ s h n t (x true)) := by
  rw [coarseTwoStartChordPoint,coarsePicardComplexPoint_real prior hJ s h hh _ _ _ ht,
    coarsePicardComplexPoint_real prior hJ s h hh _ _ _ ht,map_add,map_smul,map_smul]
  simp only [←Complex.ofReal_one,←Complex.ofReal_sub,Complex.coe_smul]

theorem coarseTwoStartChordParameter_real (hh : 0<h) (x : Bool → EuclideanSpace ℝ ι)
    (n : ℕ) (q : Fin J) (lam : ℝ) {t : ℝ} (ht : t∈directCoarsePanel J s h q) :
    coarseTwoStartChordParameter prior hJ s h x n q lam (t:ℂ)=
      channelComplexRealParameter (t-s) (channelPosteriorPairDisplacement prior s t (x false)
        ((1-lam) • canonicalCoarsePicard prior hJ s h n t (x false)+
          lam • canonicalCoarsePicard prior hJ s h n t (x true))) := by
  rw [coarseTwoStartChordParameter,coarseTwoStartChordPoint_real prior hJ s h hh _ _ _ _ ht]
  simp only [channelComplexRealParameter,channelPosteriorPairDisplacement,map_sub,map_smul,
    ←Complex.ofReal_sub,←Complex.ofReal_exp,←Complex.ofReal_one,Complex.coe_smul]

end SqrtDiffusion.Algorithm.Execution
