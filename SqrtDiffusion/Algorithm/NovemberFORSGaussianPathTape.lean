import SqrtDiffusion.Algorithm.NovemberFORSGaussianPathScore
import SqrtDiffusion.Algorithm.NovemberPaperCappedFORSMeasurable

/-! # The path law of a literal paid attempt

The fixed-parameter Gaussian identity is stable after drawing the factor time
from the tape. It applies to each factor in an attempt, with the *shared*
candidate. No independence across multiple factors is asserted. -/

noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion.Simulation
open SqrtDiffusion.Algorithm.Execution
open scoped RealInnerProductSpace
namespace SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

/-- The path point and velocity read from the candidate and one raw factor tape. -/
def tapePathPair (g : V) (τ : ℝ) (w : V × FactorTape d) : V × V :=
  factorPathPair w.2.1 (drawPathInput g τ (w.1, w.2.2))

theorem tapePathPair_factorProgram (g D : V) (B u τ : ℝ)
    (score : ℝ → V → V) (w : V × FactorTape d) :
    (ScoreProgram.run score (factorProgram B u τ g (g+Real.sqrt τ • w.1) D (packFactor w.2))).1 =
      let p := (tapePathPair g τ w).1
      let v := (tapePathPair g τ w).2
      let t := Oracle.noiseVariance u
      (B+max (-B) (min B (t⁻¹*⟪v,p+t • score t p-D⟫)))/(2*B) := by
  simp only [factorProgram,packFactor,ScoreProgram.run,physicalQuery_point]
  rfl

/-- The independent random time, realized point and velocity have their full
product law, under the very same tape that the interpreter reads. -/
theorem tapePathPair_joint_hasLaw (g : V) {τ : ℝ} (hτ : 0 ≤ τ) :
    HasLaw (fun w : V × FactorTape d => (w.2.1, tapePathPair g τ w))
      (uniformCoin.prod ((CCDR.forsGaussian g τ).prod (CCDR.forsGaussian 0 (8*Real.pi^2/27*τ))))
      ((stdGaussian V).prod (factorLaw d)) := by
  let G := stdGaussian V
  let T := uniformCoin
  let A := G.prod G
  have h1 := (measurePreserving_prodAssoc G T A).symm
  have h2 := (Measure.measurePreserving_swap (μ := G) (ν := T)).prod (MeasurePreserving.id A)
  have h3 := measurePreserving_prodAssoc T G A
  have hr : MeasurePreserving (fun w : V × FactorTape d => (w.2.1,w.1,w.2.2))
      (G.prod (factorLaw d)) (T.prod (G.prod A)) := h3.comp (h2.comp h1)
  let F := fun (r : ℝ) (w : V × V × V) => factorPathPair r (drawPathInput g τ w)
  have hF : Measurable (Function.uncurry F) := by
    dsimp only [F, Function.uncurry, factorPathPair, drawPathInput, a, b, adot, bdot]
    fun_prop
  have hs := (MeasurePreserving.id T).skew_product hF
    (.of_forall fun r => (factorPathPair_raw_hasLaw g r hτ).map_eq)
  exact (hs.comp hr).hasLaw

/-- The path read from the i-th factor of an actual capped attempt. Time is
independent of the full point/velocity pair and the two components are independent.
This statement is marginal in i, and does not resample the shared candidate. -/
theorem attemptTapePathPair_joint_hasLaw {n : ℕ} (i : Fin n) (B : NNReal) (g : V)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    HasLaw (fun w : AttemptTape d n =>
      ((w.2.2.1 i).1, tapePathPair g τ (w.1,w.2.2.1 i)))
      (uniformCoin.prod ((CCDR.forsGaussian g τ).prod (CCDR.forsGaussian 0 (8*Real.pi^2/27*τ))))
      (attemptLaw d n B) := by
  let G := stdGaussian V
  let K := poissonMeasure (2*B)
  let A := Measure.pi (fun _ : Fin n => factorLaw d)
  have he := measurePreserving_eval (fun _ : Fin n => factorLaw d) i
  have hp : MeasurePreserving (fun w : ℕ × (Fin n → FactorTape d) × ℝ => w.2.1 i)
      (K.prod (A.prod uniformCoin)) (factorLaw d) :=
    he.comp (measurePreserving_fst.comp measurePreserving_snd)
  let h := ((MeasurePreserving.id G).prod hp).hasLaw
  exact (tapePathPair_joint_hasLaw g hτ).fun_comp h

/-- Uniform time can be integrated out without altering the sharp clipped
directional error bound. The common `g` and auxiliary half-variances are
exactly the program's, and `F` can be any measurable error field. -/
theorem tapePathPair_clipped_score_sq_le (g : V) {τ B : ℝ} (hτ : 0 ≤ τ)
    (hB : 0 ≤ B) (F : V → V) (hF : Measurable F) :
    (∫ w, (max (-B) (min B ⟪(tapePathPair g τ w).2,F (tapePathPair g τ w).1⟫))^2
      ∂(stdGaussian V).prod (factorLaw d)) ≤
      ∫ p, min (8*Real.pi^2/27*τ*‖F p‖^2) (B^2) ∂CCDR.forsGaussian g τ := by
  let f := fun w : V × V => (max (-B) (min B ⟪w.2,F w.1⟫))^2
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hraw := (measurePreserving_snd.fun_comp_hasLaw (tapePathPair_joint_hasLaw g hτ)).integral_comp
    hf.aestronglyMeasurable
  have hfixed := (factorPathPair_hasLaw g 0 hτ).integral_comp hf.aestronglyMeasurable
  calc
    _ = ∫ w, f w ∂(CCDR.forsGaussian g τ).prod (CCDR.forsGaussian 0 (8*Real.pi^2/27*τ)) := hraw
    _ = _ := hfixed.symm
    _ ≤ _ := factorPathPair_clipped_score_sq_le g 0 hτ hB F hF

/-- The candidate is already sampled from the physical Gaussian, while the
time, Gaussian noise and anchor are the raw arguments of the factor program. -/
def candidateTapePathPair (g : V) (τ : ℝ) (w : V × FactorTape d) : V × V :=
  factorPathPair w.2.1 (w.1, Real.sqrt (τ/2) • w.2.2.1, g+Real.sqrt (τ/2) • w.2.2.2)

theorem candidateTapePathPair_joint_hasLaw (g : V) {τ : ℝ} (hτ : 0 ≤ τ) :
    HasLaw (fun w : V × FactorTape d => (w.2.1, candidateTapePathPair g τ w))
      (uniformCoin.prod ((CCDR.forsGaussian g τ).prod (CCDR.forsGaussian 0 (8*Real.pi^2/27*τ))))
      ((CCDR.forsGaussian g τ).prod (factorLaw d)) := by
  have ha : MeasurePreserving (fun z : V => g+Real.sqrt τ • z)
      (stdGaussian V) (CCDR.forsGaussian g τ) := ⟨by fun_prop, rfl⟩
  have hi := ha.prod (MeasurePreserving.id (factorLaw d))
  have hf : Measurable (fun w : V × FactorTape d => (w.2.1, candidateTapePathPair g τ w)) := by
    dsimp only [candidateTapePathPair, factorPathPair, a,b,adot,bdot]
    fun_prop
  refine ⟨hf.aemeasurable, ?_⟩
  rw [← hi.map_eq, Measure.map_map hf hi.measurable]
  exact (tapePathPair_joint_hasLaw g hτ).map_eq

/-- The sharp F.2 estimate in the proposal-outside / raw-factors-inside order
used to define the clipped score potential. -/
theorem candidateTapePathPair_clipped_score_sq_le (g : V) {τ B : ℝ} (hτ : 0 ≤ τ)
    (hB : 0 ≤ B) (F : V → V) (hF : Measurable F) :
    (∫ w, (max (-B) (min B ⟪(candidateTapePathPair g τ w).2,F (candidateTapePathPair g τ w).1⟫))^2
      ∂(CCDR.forsGaussian g τ).prod (factorLaw d)) ≤
      ∫ p, min (8*Real.pi^2/27*τ*‖F p‖^2) (B^2) ∂CCDR.forsGaussian g τ := by
  let f := fun w : V × V => (max (-B) (min B ⟪w.2,F w.1⟫))^2
  have hf : Measurable f := by dsimp [f]; fun_prop
  have h := (measurePreserving_snd.fun_comp_hasLaw (candidateTapePathPair_joint_hasLaw g hτ)).integral_comp
    hf.aestronglyMeasurable
  have hr := (measurePreserving_snd.fun_comp_hasLaw (tapePathPair_joint_hasLaw g hτ)).integral_comp
    hf.aestronglyMeasurable
  calc
    _ = ∫ w, f w ∂(CCDR.forsGaussian g τ).prod (CCDR.forsGaussian 0 (8*Real.pi^2/27*τ)) := h
    _ = _ := hr.symm
    _ ≤ _ := tapePathPair_clipped_score_sq_le g hτ hB F hF

end SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
