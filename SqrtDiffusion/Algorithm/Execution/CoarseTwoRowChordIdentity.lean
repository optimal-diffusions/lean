import SqrtDiffusion.Algorithm.Execution.CoarseTwoRowFamily
import SqrtDiffusion.Algorithm.Execution.CoarseTwoStartChordAffine
import SqrtDiffusion.Posterior.TwoRowHullWeights

/-! # Literal same-start spatial chords between two actual Picard rows

The polynomial exponent identity is pointwise. Density normalization below is
an algebraic identity; genuine raw integrability and denominator nonvanishing
are separately derived from the original finite prefix in the control module.
-/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory Set
open Posterior Predictor
open scoped BigOperators RealInnerProductSpace
variable {ι : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h : ℝ) (x : EuclideanSpace ℝ ι)

/-- The original two rows share the same Euler starting curve. -/
def coarseTwoRowChordPoint (rows : Bool → ℕ) (q : Fin J) (lam : ℝ) (u : ℂ) :
    EuclideanSpace ℂ ι :=
  (1-(lam:ℂ)) • coarsePicardComplexPoint prior hJ s h x (rows false) q u+
    (lam:ℂ) • coarsePicardComplexPoint prior hJ s h x (rows true) q u

/-- The displacement is measured from the single original Euler curve. -/
def coarseTwoRowChordParameter (rows : Bool → ℕ) (q : Fin J) (lam : ℝ) (u : ℂ) :
    EulerTiltParameter ι :=
  (u-(s:ℂ),coarseTwoRowChordPoint prior hJ s h x rows q lam u-
    realEuclideanComplexification x-(Complex.exp (u-(s:ℂ))-1) •
      realEuclideanComplexification (Channel.posteriorMean prior s x))

theorem coarseTwoRowChordParameter_displacement (rows : Bool → ℕ) (q : Fin J) (lam : ℝ) (u : ℂ) :
    (coarseTwoRowChordParameter prior hJ s h x rows q lam u).2 =
      (1-(lam:ℂ)) • hullDisplacement J s h q (coarsePriorCoefficient prior hJ s h x (rows false)) u+
        (lam:ℂ) • hullDisplacement J s h q (coarsePriorCoefficient prior hJ s h x (rows true)) u := by
  simp only [coarseTwoRowChordParameter,coarseTwoRowChordPoint,coarsePicardComplexPoint,hullComplexPoint]
  module

theorem coarseTwoRowChordParameter_zero (rows : Bool → ℕ) (q : Fin J) (u : ℂ) :
    coarseTwoRowChordParameter prior hJ s h x rows q 0 u =
      (u-(s:ℂ),hullDisplacement J s h q (coarsePriorCoefficient prior hJ s h x (rows false)) u) := by
  apply Prod.ext
  · rfl
  · rw [coarseTwoRowChordParameter_displacement]
    simp

theorem coarseTwoRowChordParameter_one (rows : Bool → ℕ) (q : Fin J) (u : ℂ) :
    coarseTwoRowChordParameter prior hJ s h x rows q 1 u =
      (u-(s:ℂ),hullDisplacement J s h q (coarsePriorCoefficient prior hJ s h x (rows true)) u) := by
  apply Prod.ext
  · rfl
  · rw [coarseTwoRowChordParameter_displacement]
    simp

theorem coarseTwoRowChordParameter_affine (rows : Bool → ℕ) (q : Fin J) (lam t : ℝ) (u : ℂ) :
    coarseTwoRowChordParameter prior hJ s h x rows q t u =
      spatialAffineParameter (coarseTwoRowChordParameter prior hJ s h x rows q lam u)
        (coarsePicardComplexPoint prior hJ s h x (rows true) q u-
          coarsePicardComplexPoint prior hJ s h x (rows false) q u) ((t-lam:ℝ):ℂ) := by
  apply Prod.ext
  · rfl
  · simp only [coarseTwoRowChordParameter,coarseTwoRowChordPoint,spatialAffineParameter,Complex.ofReal_sub]
    module

/-- A single common Euler term remains after splitting the two auxiliary families. -/
theorem coarseTwoRow_chord_exponent (Cstar : ℝ) (hh : 0<h) (hC : 0<Cstar)
    (rows : Bool → ℕ) (q : Fin J) (lam : ℝ) (u : ℂ)
    (hweight : hullTotalWeight s h u≠0) (y : EuclideanSpace ℝ ι) :
    channelComplexTiltExponent prior s x (coarseTwoRowChordParameter prior hJ s h x rows q lam u) y =
      ∑ i : Bool × HullIndex J,
        twoRowHullWeight (hullWeightsAt J s h Cstar (26/25) q u) lam i *
          ((trajTestedExponent prior s x (fun _ => s+3*h)
            (coarseTwoRowPoint prior hJ s h Cstar x rows) i y : ℝ):ℂ)+
      hullEulerOffset s h u *
        ((⟪x-Channel.posteriorMean prior s x,Channel.posteriorFluctuation prior s x y⟫:ℝ):ℂ) := by
  have he (side : Bool) := hull_exponent_representation prior (by omega : J≠0) s hh hC
    (by norm_num : (0:ℝ)<26/25) q u hweight x (coarsePriorCoefficient prior hJ s h x (rows side)) y
  change eulerTiltExponent (u-(s:ℂ)) (coarseTwoRowChordParameter prior hJ s h x rows q lam u).2
    (x-Channel.posteriorMean prior s x) (Channel.posteriorFluctuation prior s x y)=_
  rw [coarseTwoRowChordParameter_displacement,add_comm ((1-(lam:ℂ)) • _) ((lam:ℂ) • _),
    eulerTiltExponent_affine]
  change (lam:ℂ)*channelComplexTiltExponent prior s x
      (u-(s:ℂ),hullDisplacement J s h q (coarsePriorCoefficient prior hJ s h x (rows true)) u) y+
    (1-(lam:ℂ))*channelComplexTiltExponent prior s x
      (u-(s:ℂ),hullDisplacement J s h q (coarsePriorCoefficient prior hJ s h x (rows false)) u) y=_
  rw [he false,he true]
  conv_rhs =>
    arg 1
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool,twoRowHullWeight,coarseTwoRowPoint,trajTestedExponent,hullTestedTime]
  simp only [trajTestedExponent,hullTestedTime]
  simp_rw [Complex.ofReal_sub,Complex.ofReal_one,mul_assoc]
  rw [←Finset.mul_sum,←Finset.mul_sum]
  ring

/-- The actual channel density equals the normalized centered hull density algebraically.
No convergence or nonzero-denominator assertion is inferred from this equality. -/
theorem coarseTwoRow_chord_density_eq (Cstar : ℝ) (hh : 0<h) (hC : 0<Cstar)
    (rows : Bool → ℕ) (q : Fin J) (lam : ℝ) (u : ℂ) (hweight : hullTotalWeight s h u≠0) :
    hullLikelihood prior s x (fun _ : Bool × HullIndex J => s+3*h)
      (coarseTwoRowPoint prior hJ s h Cstar x rows)
      (twoRowHullWeight (hullWeightsAt J s h Cstar (26/25) q u) lam) (hullEulerOffset s h u) =
      channelComplexTiltDensity prior s x (coarseTwoRowChordParameter prior hJ s h x rows q lam u) :=
  hullLikelihood_eq_channelComplexTiltDensity prior s x _ _ _ _ _
    (coarseTwoRow_chord_exponent prior hJ s h x Cstar hh hC rows q lam u hweight)

/-- The exact data-independent constant removed from the polynomial exponent. -/
def coarseTwoRowCenteringConstant (Cstar : ℝ) (rows : Bool → ℕ) (q : Fin J) (lam : ℝ) (u : ℂ) : ℂ :=
  ∑ i : Bool × HullIndex J,
    twoRowHullWeight (hullWeightsAt J s h Cstar (26/25) q u) lam i *
      ((∫ y,trajTestedExponent prior s x (fun _ => s+3*h)
        (coarseTwoRowPoint prior hJ s h Cstar x rows) i y ∂Channel.posterior prior s x : ℝ):ℂ)

theorem coarseTwoRow_chord_raw_weight (Cstar : ℝ) (hh : 0<h) (hC : 0<Cstar)
    (rows : Bool → ℕ) (q : Fin J) (lam : ℝ) (u : ℂ) (hweight : hullTotalWeight s h u≠0)
    (y : EuclideanSpace ℝ ι) :
    Complex.exp (channelComplexTiltExponent prior s x (coarseTwoRowChordParameter prior hJ s h x rows q lam u) y) =
      Complex.exp (coarseTwoRowCenteringConstant prior hJ s h x Cstar rows q lam u)*
        Complex.exp (hullExponent (trajCoeff
          (twoRowHullWeight (hullWeightsAt J s h Cstar (26/25) q u) lam) (hullEulerOffset s h u))
          (trajStat prior s x (fun _ => s+3*h) (coarseTwoRowPoint prior hJ s h Cstar x rows)) y) := by
  rw [←Complex.exp_add,coarseTwoRow_chord_exponent prior hJ s h x Cstar hh hC rows q lam u hweight,
    hullExponent_traj]
  congr 1
  simp only [coarseTwoRowCenteringConstant,Complex.ofReal_sub,mul_sub,Finset.sum_sub_distrib]
  ring

end SqrtDiffusion.Algorithm.Execution
