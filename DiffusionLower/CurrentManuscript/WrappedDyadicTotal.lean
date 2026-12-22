import DiffusionLower.CurrentManuscript.WrappedDyadicProbability
import DiffusionLower.CurrentManuscript.DyadicWindowCount

/-! Count the near sizes and sum the complementary actual wrapped probabilities. -/

noncomputable section
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal
namespace DiffusionLower.CurrentManuscript
open Revision20261203 SquareRoot.ImportanceCutoff

theorem wrapped_gradient_dyadic_sum {m N : ℕ} {ell : ℝ} (hL : 0<ell)
    {s : ℝ≥0} (hs : 0<s) (p : Euc m) {D ξ w : ℝ} (hD : 0<D) (hξ : 0<ξ) (hw : 0≤w)
    (indices : Finset ℕ) (hindices : indices⊆Finset.range N) :
    let μ := Measure.pi (fun _ : Fin m => wrappedPhaseLaw ell)
    let W := wrappedWordReal ell s p
    let g := wrappedLogGradient ell s p
    let C := wrappedLogGradientUpper m ell s
    let a := ((‖log (wrappedScalarUpper ell s)-log (wrappedScalarLower ell s)‖₊/2)^2:ℝ≥0)
    (∑j∈indices,(iidLaw μ (2^j)).real {X | 2<likelihoodAverage W (2^j) X ∨ ξ<‖weightedAverage W g (2^j) X‖})≤
      1+4*w/log 2+(2*D/ξ+ξ/D+4*C^2/(D*ξ))*(8*exp (-w^2/(2*(m:ℝ)*a))+4*exp (-w/2)) := by
  intro μ W g C a
  classical
  let I := informationMean μ W
  let b := log (ξ/D)
  let near : Finset ℕ := indices.filter (fun j : ℕ => |b+(j:ℝ)*log 2-I|≤2*w)
  let far : Finset ℕ := indices.filter (fun j : ℕ => ¬|b+(j:ℝ)*log 2-I|≤2*w)
  let P := fun j : ℕ => (iidLaw μ (2^j)).real {X | 2<likelihoodAverage W (2^j) X ∨ ξ<‖weightedAverage W g (2^j) X‖}
  let _ : IsProbabilityMeasure (wrappedPhaseLaw ell) := wrappedPhaseLaw_probability hL
  let _ : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have hNear : (near.card:ℝ)≤1+4*w/log 2 := by
    have hh := dyadic_window_card near (I-b) (2*w) (by positivity) (fun j hj => by
      rw [show (j:ℝ)*log 2-(I-b)=b+j*log 2-I by ring]
      exact (Finset.mem_filter.mp hj).2)
    simpa only [show 2*(2*w)=4*w by ring] using hh
  have hPNear : (∑j∈near,P j)≤1+4*w/log 2 := by
    calc
      _ ≤ ∑_j∈near,(1:ℝ) := Finset.sum_le_sum (fun _ _ => measureReal_le_one)
      _ = (near.card:ℝ) := by simp
      _ ≤ _ := hNear
  have hFar := wrapped_gradient_off_window_sum hL hs p hD hξ hw far
    ((Finset.filter_subset _ _).trans hindices) (fun j hj => lt_of_not_ge (Finset.mem_filter.mp hj).2)
  have hSplit : (∑j∈indices,P j)=(∑j∈near,P j)+∑j∈far,P j := by
    dsimp [near,far]
    rw [Finset.sum_filter_add_sum_filter_not]
  change (∑j∈indices,P j)≤_
  rw [hSplit]
  exact add_le_add hPNear hFar

end DiffusionLower.CurrentManuscript
