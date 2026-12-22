import SqrtDiffusion.Algorithm.IntervalACWeakUniqueness
import SqrtDiffusion.Algorithm.Execution.ScoreProgram

/-! One actual raw evaluation encodes an arbitrary finite-interval Borel field.
The ask is constructed without the field. No prior, posterior or statistical
score assumption is involved in this coordinate encoding. -/
noncomputable section
namespace SqrtDiffusion.Algorithm.V3General
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Algorithm.Execution ScoreProgram
variable {ι : Type*} [Fintype ι] {h : ℝ}

/-- Exact equality of source-time coefficients transports the SAME original
weak solution, with all original stochastic objects retained. -/
theorem _root_.SqrtDiffusion.Diffusion.IsWeakAdditiveSolution.congr_on_interval
    {Ω : Type*} [MeasurableSpace Ω] {hh : 0≤h} {eta : ℝ} {x : EuclideanSpace ℝ ι}
    {f g : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (he : ∀ (t : Icc (0 : ℝ) h) y,f t y=g t y)
    {F : Filtration (Icc (0 : ℝ) h) (inferInstance : MeasurableSpace Ω)}
    {Q : Measure Ω} {B X : Ω → VectorPath 0 h ι}
    (hsol : SqrtDiffusion.Diffusion.IsWeakAdditiveSolution hh eta x f F Q B X) :
    SqrtDiffusion.Diffusion.IsWeakAdditiveSolution hh eta x g F Q B X := by
  refine ⟨hsol.brownian,hsol.measurable,hsol.adapted,?_,?_⟩
  · filter_upwards [hsol.drift_integrable] with omega hi
    apply hi.congr
    intro u hu
    rw [uIoc_of_le hh] at hu
    exact he ⟨u,hu.1.le,hu.2⟩ _
  · filter_upwards [hsol.equation] with omega hX
    intro t
    rw [hX t]
    congr 1
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le t.property.1] at hu
    exact he ⟨u,hu.1,hu.2.trans t.property.2⟩ _

/-- A raw ask at the actual source time and normalized point, built without f. -/
def intervalDriftAsk (t : Icc (0 : ℝ) h) (y : EuclideanSpace ℝ ι) :
    ScoreProgram ι (EuclideanSpace ℝ ι) := ask ⟨t,y⟩

/-- Inverting the physical query coordinates requires exactly one original f
value; endpoint projection specifies arbitrary off-interval oracle inputs. -/
def intervalDriftOracle (hh : 0≤h) (f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (sigma : ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  f (projIcc 0 h hh (-Real.log sigma/2)) ((Real.sqrt sigma)⁻¹ • x)

omit [Fintype ι] in
/-- The actual interpreter returns exactly the original source field value. -/
theorem run_intervalDriftAsk (hh : 0≤h)
    (f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (t : Icc (0 : ℝ) h)
    (y : EuclideanSpace ℝ ι) :
    (run (intervalDriftOracle hh f) (intervalDriftAsk t y)).1=f t y := by
  change f (projIcc 0 h hh (-Real.log (Oracle.noiseVariance t)/2))
    ((Real.sqrt (Oracle.noiseVariance t))⁻¹ • (Oracle.noiseScale t • y))=f t y
  rw [← Oracle.noiseScale_eq_sqrt,smul_smul,inv_mul_cancel₀ (Oracle.noiseScale_pos t).ne',one_smul]
  have ht : -Real.log (Oracle.noiseVariance t)/2=(t : ℝ) := by
    rw [Oracle.noiseVariance,Real.log_exp]
    ring
  rw [ht,projIcc_of_mem hh t.property]

omit [Fintype ι] in
/-- Exact one-call depth holds for every possible raw reply, not just the
encoded field's replies. -/
theorem intervalDriftAsk_exactCalls (t : Icc (0 : ℝ) h) (y : EuclideanSpace ℝ ι) :
    ExactCalls 1 (intervalDriftAsk t y) :=
  ExactCalls.call _ _ (fun raw => ExactCalls.done raw)

end SqrtDiffusion.Algorithm.V3General
