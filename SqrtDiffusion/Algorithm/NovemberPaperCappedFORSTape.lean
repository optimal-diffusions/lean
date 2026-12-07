import SqrtDiffusion.Algorithm.NovemberPaperCappedFORSProgram
import SqrtDiffusion.Algorithm.NovemberPaperLiteralOutput
import SqrtDiffusion.Simulation.ClippedAcceptance
import Mathlib.Probability.Distributions.Poisson.Basic

/-! The capped CCDR interpreter reads a finite product of the actual
Gaussian, uniform, and Poisson draws; the deterministic clocks are not
randomized. There is no unbounded rejection or Poisson loop. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion.Algorithm.Execution ScoreProgram
open scoped NNReal
set_option synthInstance.maxSize 1024
set_option maxRecDepth 4000
namespace SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

abbrev FactorTape (d : ℕ) := ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
abbrev AttemptTape (d n : ℕ) :=
  EuclideanSpace ℝ (Fin d) × ℕ × (Fin n → FactorTape d) × ℝ
abbrev FullTape (d k R n : ℕ) :=
  EuclideanSpace ℝ (Fin d) × (Fin k → Fin R → AttemptTape d n)

def factorLaw (d : ℕ) : Measure (FactorTape d) :=
  (SqrtDiffusion.Simulation.uniformCoin).prod ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod (stdGaussian (EuclideanSpace ℝ (Fin d))))

instance factorLaw_probability (d : ℕ) : IsProbabilityMeasure (factorLaw d) := by
  unfold factorLaw
  infer_instance

def attemptLaw (d n : ℕ) (B : ℝ≥0) : Measure (AttemptTape d n) :=
  (stdGaussian (EuclideanSpace ℝ (Fin d))).prod ((poissonMeasure (2*B)).prod
    ((Measure.pi (fun _ : Fin n => factorLaw d)).prod SqrtDiffusion.Simulation.uniformCoin))

instance attemptLaw_probability (d n : ℕ) (B : ℝ≥0) : IsProbabilityMeasure (attemptLaw d n B) := by
  unfold attemptLaw
  infer_instance

def fullTapeLaw (d k R n : ℕ) (B : ℝ≥0) : Measure (FullTape d k R n) :=
  (stdGaussian (EuclideanSpace ℝ (Fin d))).prod (Measure.pi (fun _ : Fin k => Measure.pi
    (fun _ : Fin R => attemptLaw d n B)))

instance fullTapeLaw_probability (d k R n : ℕ) (B : ℝ≥0) :
    IsProbabilityMeasure (fullTapeLaw d k R n B) := by
  unfold fullTapeLaw
  infer_instance

def packFactor (w : FactorTape d) : FactorSeed d := ⟨w.1,w.2.1,w.2.2⟩
def packAttempt {n : ℕ} (w : AttemptTape d n) : AttemptSeed d :=
  ⟨w.1,w.2.1,List.ofFn (fun i => packFactor (w.2.2.1 i)),w.2.2.2⟩

def packRows {k R n : ℕ} (clock : Fin k → ℝ × ℝ) (ws : Fin k → Fin R → AttemptTape d n) :
    List (RowSeed d) :=
  List.ofFn (fun i => ⟨(clock i).1,(clock i).2,List.ofFn (fun j => packAttempt (ws i j))⟩)

def paidFiniteFORS {k R n : ℕ} (B uInit : ℝ) (clock : Fin k → ℝ × ℝ)
    (w : FullTape d k R n) : ScoreProgram (Fin d) V :=
  fullProgram B n (Oracle.noiseScale uInit • w.1) (packRows clock w.2)

theorem packRows_attempt_count {k R n : ℕ} (clock : Fin k → ℝ × ℝ)
    (ws : Fin k → Fin R → AttemptTape d n) (w : RowSeed d) (hw : w ∈ packRows clock ws) :
    w.attempts.length = R := by
  unfold packRows at hw
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
  exact List.length_ofFn

theorem paidFiniteFORS_calls {k R n : ℕ} (B uInit : ℝ) (clock : Fin k → ℝ × ℝ)
    (w : FullTape d k R n) : CallsAtMost ((n*R+1)*k) (paidFiniteFORS B uInit clock w) := by
  have h := fullProgram_bounded B n R (Oracle.noiseScale uInit • w.1) (packRows clock w.2)
    (fun x hx => (packRows_attempt_count clock w.2 x hx).le)
  simpa only [paidFiniteFORS,packRows,List.length_ofFn] using h

end SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
