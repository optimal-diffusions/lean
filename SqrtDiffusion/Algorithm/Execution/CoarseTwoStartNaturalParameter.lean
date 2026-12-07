import SqrtDiffusion.Algorithm.Execution.CoarseTwoStartChordPoint
import SqrtDiffusion.Algorithm.Execution.CoarseTwoStartOffsetData
import SqrtDiffusion.Posterior.CommonReferenceExponent

/-! # Exact natural parameters and Euler terms of the actual two-start chord -/
noncomputable section
open MeasureTheory
open scoped BigOperators RealInnerProductSpace
namespace SqrtDiffusion.Posterior

/-- The literal two-start weights are the affine combination of the two full one-start families. -/
theorem twoStartHullWeight_sum_smul {κ V : Type*} [Fintype κ]
    [AddCommGroup V] [Module ℂ V] (σ : κ → ℂ) (lam : ℝ) (F : Bool × Option κ → V) :
    (∑ i, twoStartHullWeight σ lam i • F i) =
      (1-(lam:ℂ)) • ((1-∑ k, σ k) • F (false,none)+∑ k, σ k • F (false,some k)) +
      (lam:ℂ) • ((1-∑ k, σ k) • F (true,none)+∑ k, σ k • F (true,some k)) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,Fintype.sum_option,twoStartHullWeight,
    Complex.ofReal_sub,Complex.ofReal_one,smul_add,Finset.smul_sum,smul_smul]
  exact add_comm _ _

end SqrtDiffusion.Posterior
namespace SqrtDiffusion.Algorithm.Execution
open Posterior Predictor
variable {ι : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar : ℝ) (x : Bool → EuclideanSpace ℝ ι)
variable (n : ℕ) (q : Fin J) (lam : ℝ) (u : ℂ)

/-- The actual finite family in literal first-start natural coordinates. -/
def coarseTwoStartNaturalParameter (i : Bool × Option (HullIndex J)) : EuclideanSpace ℂ ι × ℂ :=
  (Complex.exp (((coarseHullVertex prior hJ s h Cstar (x i.1) n i.2).1-s:ℝ):ℂ) •
    realEuclideanComplexification (coarseHullVertex prior hJ s h Cstar (x i.1) n i.2).2,
    Complex.exp (((coarseHullVertex prior hJ s h Cstar (x i.1) n i.2).1-s:ℝ):ℂ)^2)

/-- No moment estimate is used: both natural-parameter coordinates agree pointwise. -/
theorem coarseTwoStart_natural_parameter (hh : 0<h) (hC : 0<Cstar)
    (hς : Predictor.hullTotalWeight s h u≠0) :
    (∑ i, twoStartHullWeight (hullWeightsAt J s h Cstar (26/25) q u) lam i •
      coarseTwoStartNaturalParameter prior hJ s h Cstar x n i) +
      ((Predictor.hullEulerOffset s h u • realEuclideanComplexification
        (coarseTwoStartResidual prior s x lam),0) : EuclideanSpace ℂ ι × ℂ) =
      (Complex.exp (u-(s:ℂ)) • coarseTwoStartChordPoint prior hJ s h x n q lam u,
        Complex.exp (u-(s:ℂ))^2) := by
  have hside (j : Bool) :
      (1-∑ a, hullWeightsAt J s h Cstar (26/25) q u a) •
        coarseTwoStartNaturalParameter prior hJ s h Cstar x n (j,none) +
      (∑ a, hullWeightsAt J s h Cstar (26/25) q u a •
        coarseTwoStartNaturalParameter prior hJ s h Cstar x n (j,some a)) +
      ((Predictor.hullEulerOffset s h u • realEuclideanComplexification
        (x j-Channel.posteriorMean prior s (x j)),0) : EuclideanSpace ℂ ι × ℂ) =
      (Complex.exp (u-(s:ℂ)) • coarsePicardComplexPoint prior hJ s h (x j) n q u,
        Complex.exp (u-(s:ℂ))^2) := by
    simpa only [coarseTwoStartNaturalParameter,coarseHullVertex,sub_self,
      Complex.ofReal_zero,Complex.exp_zero,one_smul,one_pow,
      show s+3*h-s=3*h by ring,coarsePicardComplexPoint] using
      hullComplexPoint_natural_parameter prior (by omega : J≠0) s hh hC
        (by norm_num : (0:ℝ)<26/25) (x j) (coarsePriorCoefficient prior hJ s h (x j) n) q u hς
  rw [twoStartHullWeight_sum_smul]
  have hres : ((Predictor.hullEulerOffset s h u • realEuclideanComplexification
      (coarseTwoStartResidual prior s x lam),0) : EuclideanSpace ℂ ι × ℂ) =
      (1-(lam:ℂ)) • (Predictor.hullEulerOffset s h u • realEuclideanComplexification
        (x false-Channel.posteriorMean prior s (x false)),0) +
      (lam:ℂ) • (Predictor.hullEulerOffset s h u • realEuclideanComplexification
        (x true-Channel.posteriorMean prior s (x true)),0) := by
    apply Prod.ext
    · simp only [Prod.fst_add,Prod.smul_fst,coarseTwoStartResidual,map_add,map_smul]
      simp only [←Complex.ofReal_one,←Complex.ofReal_sub,Complex.coe_smul]
      module
    · simp
  rw [hres]
  rw [show ∀ A B C D : EuclideanSpace ℂ ι × ℂ,
    (1-(lam:ℂ)) • A+(lam:ℂ) • B+((1-(lam:ℂ)) • C+(lam:ℂ) • D)=
      (1-(lam:ℂ)) • (A+C)+(lam:ℂ) • (B+D) by intros;module]
  rw [hside false,hside true]
  apply Prod.ext
  · simp only [Prod.fst_add,Prod.smul_fst,coarseTwoStartChordPoint]
    module
  · simp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul]
    ring

/-- The full common-reference exponent, including every Euler term, is exactly the actual chord exponent. -/
theorem coarseTwoStart_exponent_identity (hh : 0<h) (hC : 0<Cstar)
    (hς : Predictor.hullTotalWeight s h u≠0) (y : EuclideanSpace ℝ ι) :
    channelComplexTiltExponent prior s (x false)
      (coarseTwoStartChordParameter prior hJ s h x n q lam u) y =
      (∑ i : Bool × Option (HullIndex J),
        twoStartHullWeight (hullWeightsAt J s h Cstar (26/25) q u) lam i *
          (channelTestedExponent prior s (x false)
            (coarseHullVertex prior hJ s h Cstar (x i.1) n i.2).1
            (coarseHullVertex prior hJ s h Cstar (x i.1) n i.2).2 y : ℂ)) +
      coarseTwoStartOffsetExponent prior s h x lam u y := by
  have hp := coarseTwoStart_natural_parameter prior hJ s h Cstar x n q lam u hh hC hς
  have hv := congrArg Prod.fst hp
  have hQ := congrArg Prod.snd hp
  simp only [Prod.fst_add,Prod.fst_sum,Prod.smul_fst] at hv
  simp only [Prod.snd_add,Prod.snd_sum,Prod.smul_snd,smul_eq_mul,add_zero] at hQ
  rw [coarseTwoStartChordParameter,channelComplexTiltExponent_eq_commonReference]
  rw [←hv,←hQ,commonReferenceNaturalExponent_sum _ _ _ (sum_twoStartHullWeight _ _)]
  rw [complexBilinearRealDot_smul,complexBilinearRealDot_complexification]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [channelTestedExponent_eq_commonReference]
  rfl

end SqrtDiffusion.Algorithm.Execution
