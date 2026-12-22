import SqrtDiffusion.CurrentUpper.PredictorGaussianTrace
import SqrtDiffusion.Algorithm.DigestionRightProgram

/-! Exact fixed-tape correspondence of the native raw predictor with the
literal source predictor. Only paid indices read chronological noise i−m. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open SqrtDiffusion.Predictor SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Algorithm.Execution ScoreProgram SqrtDiffusion.Algorithm.Digestion
open SqrtDiffusion.Corrector.November
variable {d r : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

def sourcePhysicalNodeNoise (mesh : NodalMesh r) (tape : ℕ → E) (i : ℕ) : E:=tape (i-mesh.startup)

theorem sourceNativeNode_run (mesh : NodalMesh r) (s a : ℝ) (cache : E)
    (tape : ℕ → E) (score : ℝ → E → E) :
    (fun i x => (run score (zeroStartupOracle mesh cache
      (paidGaussianNode mesh s a cache (sourcePhysicalNodeNoise mesh tape)) i x)).1)=
      sourceOracle mesh cache (sourceGaussianValue mesh s a cache tape (SqrtDiffusion.Oracle.normalizedField score)) := by
  funext i x
  by_cases hi : i<mesh.startup
  · simp only [zeroStartupOracle,sourceOracle,hi,ite_true,ScoreProgram.run]
  · simp only [zeroStartupOracle,sourceOracle,hi,ite_false]
    rfl

theorem sourceNativePredictor_represents (mesh : NodalMesh r) (s a : ℝ)
    (z cache : E) (tape : ℕ → E) (score : ℝ → E → E) (N : ℕ) :
    let oracle:=sourceGaussianValue mesh s a cache tape (SqrtDiffusion.Oracle.normalizedField score)
    let res:=(run score (digestionPredictorTree mesh z cache
      (paidGaussianNode mesh s a cache (sourcePhysicalNodeNoise mesh tape)) N)).1
    res.1=position mesh z cache (sourceOracle mesh cache oracle) N ∧
      ∀ k<N,res.2 k=datum mesh cache (sourceOracle mesh cache oracle)
        (history mesh z cache (sourceOracle mesh cache oracle) N) k := by
  intro oracle res
  have H:=paidPredictorTree_represents_history mesh z cache
    (zeroStartupOracle mesh cache (paidGaussianNode mesh s a cache (sourcePhysicalNodeNoise mesh tape))) score N
  rw [sourceNativeNode_run] at H
  exact H

/-- The two source implementations use the same right-cell recursion,
including every knot and the final cell. -/
theorem sourceRightGlue_eq_native (clock : ℕ → ℝ) (cell : ℕ → ℝ → E) (initial : E) (N : ℕ) :
    sourceRightGlue clock cell initial N=rightGlue clock cell initial N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    funext t
    simp only [sourceRightGlue,rightGlue,ih]

end SqrtDiffusion.CurrentUpper
