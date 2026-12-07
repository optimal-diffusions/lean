import SqrtDiffusion.Algorithm.Execution.CoarsePredictorSemantics
import SqrtDiffusion.Algorithm.Execution.ExactVarianceScore
import SqrtDiffusion.Predictor.DirectOperatorBounds
import SqrtDiffusion.Posterior.TrajectoryNeighborhood.Representation
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Stored DCT-I coefficients and the literal ordered auxiliary points -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open Predictor MeasureTheory
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Row-major panel/mode order, negative before positive. -/
def coarseAuxOrdinal (J : ℕ) : Posterior.HullIndex J ≃ Fin (2 * J ^ 2) :=
  ((Equiv.prodCongr finProdFinEquiv finTwoEquiv.symm).trans finProdFinEquiv).trans
    (finCongr (by ring))

theorem coarseAuxOrdinal_val (J : ℕ) (k : Posterior.HullIndex J) :
    (coarseAuxOrdinal J k).val = 2 * (k.1.1.val * J + k.1.2.val) + if k.2 then 1 else 0 := by
  cases k with
  | mk ir b =>
    cases b <;> simp [coarseAuxOrdinal, finProdFinEquiv, finTwoEquiv, Nat.mul_comm, Nat.add_comm]

variable {J : ℕ} (hJ : 2 ≤ J)

def coarseCoefficient (values : CoarseArray J ι) (i r : Fin J) : E :=
  lobattoChebyshevCoefficient (J - 1)
    (fun j => values i (Fin.cast (by omega) j)) (Fin.cast (by omega) r)

/-- Scaling is applied exactly once to the actual DCT-I coefficient. -/
def coarseAuxPoint (s h Cstar : ℝ) (z m : E) (values : CoarseArray J ι)
    (k : Posterior.HullIndex J) : E :=
  directEulerCurve s z m (s + 3 * h) +
    (Posterior.hullAuxSign k.2 * (Cstar * h * (J : ℝ) ^ 2 * (26 / 25 : ℝ) ^ k.1.2.val)) •
      coarseCoefficient hJ values k.1.1 k.1.2

/-- T4's complex coefficient receives the embedded real nodal data, with no second scaling. -/
theorem coarseCoefficient_eq_integrated (Cstar rho : ℝ) (values : CoarseArray J ι)
    (i r : Fin J) :
    directIntegratedCoefficient Cstar rho
      (fun (a b : Fin ((J - 1) + 1)) => Posterior.realEuclideanComplexification
        (values (Fin.cast (by omega) a) (Fin.cast (by omega) b)))
      (Fin.cast (by omega) i) (Fin.cast (by omega) r) =
      Posterior.realEuclideanComplexification
        ((Cstar * (J : ℝ) ^ 2 * rho ^ r.val) • coarseCoefficient hJ values i r) := by
  simp only [directIntegratedCoefficient, coarseCoefficient, Fin.val_cast, Fin.cast_cast,
    Fin.cast_eq_self, map_smul, lobattoChebyshevCoefficient, map_sum]
  congr 2
  rw [show J - 1 + 1 = J by omega]

theorem coarseAuxPoint_eq_hull (prior : Measure E) [IsProbabilityMeasure prior]
    (s h Cstar : ℝ) (z : E) (values : CoarseArray J ι) (k : Posterior.HullIndex J) :
    coarseAuxPoint hJ s h Cstar z (Channel.posteriorMean prior s z) values k =
      Posterior.hullAuxPoint prior J s h Cstar (26 / 25) z (coarseCoefficient hJ values) k := by
  unfold coarseAuxPoint Posterior.hullAuxPoint directEulerCurve
  simp only [add_sub_cancel_left]
  congr 2
  push_cast
  ring

end SqrtDiffusion.Algorithm.Execution
