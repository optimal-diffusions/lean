import SqrtDiffusion.Posterior.TrajectoryNeighborhood.CoarseHullReal

/-! # Literal panel points and their exact natural-parameter hull
No specialization of the panel continuation to the separate startup time is made.
-/
noncomputable section
open MeasureTheory
open scoped BigOperators RealInnerProductSpace
namespace SqrtDiffusion.Posterior
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The panel-local complex continuation of the original integrated real curve. -/
def hullComplexPoint (J : ℕ) (s h : ℝ) (z : EuclideanSpace ℝ ι)
    (d : Fin J → Fin J → EuclideanSpace ℝ ι) (q : Fin J) (u : ℂ) : EuclideanSpace ℂ ι :=
  realEuclideanComplexification z +
    (Complex.exp (u-(s:ℂ))-1) • realEuclideanComplexification (Channel.posteriorMean prior s z) +
    hullDisplacement J s h q d u

theorem hullComplexPoint_real (J : ℕ) (s h : ℝ) (z : EuclideanSpace ℝ ι)
    (d : Fin J → Fin J → EuclideanSpace ℝ ι) (q : Fin J) (t : ℝ) :
    hullComplexPoint prior J s h z d q (t:ℂ)=
      realEuclideanComplexification (coarseHullCurve prior J s h z d q t) := by
  rw [hullComplexPoint,hullDisplacement_real]
  simp only [coarseHullCurve,Predictor.directEulerCurve,map_add,map_smul,
    ←Complex.ofReal_sub,←Complex.ofReal_exp,←Complex.ofReal_one,Complex.coe_smul]

omit prior in
theorem sum_hullWeightsAt_eq_total {J : ℕ} (hJ : J≠0) (s h Cstar ρ : ℝ)
    (q : Fin J) (u : ℂ) :
    ∑ a, hullWeightsAt J s h Cstar ρ q u a=Predictor.hullTotalWeight s h u := by
  simpa only [hullWeightsAt,Fintype.sum_prod_type] using
    Predictor.sum_directHullWeight hJ s h Cstar ρ q u

/-- The vector and quadratic natural parameters agree exactly, including the Euler term. -/
theorem hullComplexPoint_natural_parameter {J : ℕ} (hJ : J≠0) (s : ℝ) {h : ℝ} (hh : 0<h)
    {Cstar ρ : ℝ} (hC : 0<Cstar) (hρ : 0<ρ) (z : EuclideanSpace ℝ ι)
    (d : Fin J → Fin J → EuclideanSpace ℝ ι) (q : Fin J) (u : ℂ)
    (hς : Predictor.hullTotalWeight s h u≠0) :
    (1-∑ a, hullWeightsAt J s h Cstar ρ q u a) •
        ((realEuclideanComplexification z,1) : EuclideanSpace ℂ ι × ℂ) +
      (∑ a, hullWeightsAt J s h Cstar ρ q u a •
        ((Complex.exp ((3*h:ℝ):ℂ) • realEuclideanComplexification
          (hullAuxPoint prior J s h Cstar ρ z d a),Complex.exp ((3*h:ℝ):ℂ)^2) :
          EuclideanSpace ℂ ι × ℂ)) +
      ((Predictor.hullEulerOffset s h u • realEuclideanComplexification
        (z-Channel.posteriorMean prior s z),0) : EuclideanSpace ℂ ι × ℂ) =
      (Complex.exp (u-(s:ℂ)) • hullComplexPoint prior J s h z d q u,
        Complex.exp (u-(s:ℂ))^2) := by
  have : NeZero J := ⟨hJ⟩
  have hA : ∀ k : Fin J × Fin J, (((h*Cstar*ρ^(k.2:ℕ):ℝ):ℂ))≠0 := fun k => by
    exact_mod_cast (by positivity : h*Cstar*ρ^(k.2:ℕ)≠0)
  have key := hull_natural_parameter (κ := Fin J × Fin J) (u-(s:ℂ)) ((3*h:ℝ):ℂ)
    (Predictor.hullTotalWeight s h u) (Predictor.hullEulerOffset s h u)
    (fun k => Predictor.integratedChebyshevBasis J s h q k.1 k.2 u)
    (fun k => ((h*Cstar*ρ^(k.2:ℕ):ℝ):ℂ))
    (fun k => realEuclideanComplexification (d k.1 k.2))
    (realEuclideanComplexification z) (realEuclideanComplexification (z-Channel.posteriorMean prior s z))
    hς hA (Predictor.hullTotalWeight_mul_sub_one hh u)
    (Predictor.hullTotalWeight_add_offset hh u)
  have hw : ∀ (k : Fin J × Fin J) (b : Bool),
      hullWeight (Fintype.card (Fin J × Fin J)) (Predictor.hullTotalWeight s h u)
        (Complex.exp (u-(s:ℂ))) (Complex.exp ((3*h:ℝ):ℂ))
        (Predictor.integratedChebyshevBasis J s h q k.1 k.2 u)
        ((h*Cstar*ρ^(k.2:ℕ):ℝ):ℂ) b = hullWeightsAt J s h Cstar ρ q u (k,b) := by
    intro k b
    simp only [hullWeight,hullWeightsAt,Predictor.directHullWeight,Fintype.card_prod,
      Fintype.card_fin,Predictor.hullScale,Predictor.hullLookAhead]
    rfl
  have haux : ∀ (k : Fin J × Fin J) (b : Bool),
      (Complex.exp ((3*h:ℝ):ℂ) • realEuclideanComplexification z-
        (Complex.exp ((3*h:ℝ):ℂ)-1) • realEuclideanComplexification
          (z-Channel.posteriorMean prior s z)) +
        hullSign b • ((Fintype.card (Fin J × Fin J):ℂ)*((h*Cstar*ρ^(k.2:ℕ):ℝ):ℂ)) •
          realEuclideanComplexification (d k.1 k.2) =
      realEuclideanComplexification (hullAuxPoint prior J s h Cstar ρ z d (k,b)) := by
    intro k b
    ext i
    cases b <;> simp [hullAuxPoint,hullAuxSign,hullSign,realEuclideanComplexification,
      Fintype.card_prod,Complex.ofReal_exp,Complex.ofReal_mul] <;> ring
  have heuler : Complex.exp (u-(s:ℂ)) • realEuclideanComplexification z-
      (Complex.exp (u-(s:ℂ))-1) • realEuclideanComplexification (z-Channel.posteriorMean prior s z)=
      realEuclideanComplexification z+
        (Complex.exp (u-(s:ℂ))-1) • realEuclideanComplexification (Channel.posteriorMean prior s z) := by
    rw [map_sub]
    module
  have hdisp : (∑ k : Fin J × Fin J,
      Predictor.integratedChebyshevBasis J s h q k.1 k.2 u •
        realEuclideanComplexification (d k.1 k.2))=hullDisplacement J s h q d u := by
    simp only [hullDisplacement,Fintype.sum_prod_type]
  rw [sum_hullWeightsAt_eq_total hJ]
  simpa only [hw,haux,heuler,hdisp,hullComplexPoint,Fintype.sum_prod_type] using key

end SqrtDiffusion.Posterior
