import SqrtDiffusion.CurrentUpper.CorrectorPhysicalTrace
import SqrtDiffusion.CurrentUpper.ParametrixProgramLaw

/-! The physical score program has exactly the law of the already proved
parametrix program, with the same tape and actual clipped score field. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Simulation SqrtDiffusion.Simulation.PhysicalTime SqrtDiffusion.Simulation.OneCoin
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Corrector.November

def correctorClippedField {d : ℕ} (s eta R : ℝ) (force : ℝ → E d)
    (score : ℝ → E d → E d) : ℝ → E d → E d :=
  clipField R (scoreResidual eta force (fun u y => SqrtDiffusion.Oracle.normalizedField score (s+u) y))

theorem measurable_correctorClippedField {d : ℕ} (s eta R : ℝ) (force : ℝ → E d)
    (hf : Measurable force) (score : ℝ → E d → E d) (hs : Measurable (Function.uncurry score)) :
    Measurable (Function.uncurry (correctorClippedField s eta R force score)) :=
  physicalLearnedResidualProgram_measurable s eta R force hf score hs

theorem correctorScoreProgram_value_eq_drift (d n : ℕ) (s eta R H : ℝ) (gamma force : ℝ → E d)
    (score : ℝ → E d → E d) (seed : Seed d n) :
    (ScoreProgram.run score (correctorScoreProgram d n s eta R H gamma force seed)).1=
      (DriftProgram.run (correctorClippedField s eta R force score)
        (parametrixProgram d n eta eta H gamma seed)).1 := by
  exact congrArg Prod.fst (correctorScoreProgram_run d n s eta R H gamma force score seed)

theorem measurable_correctorScoreProgram_output (d n : ℕ) (s eta R H : ℝ) (hH : 0≤H)
    (gamma : ℝ → E d) (hgamma : Measurable gamma) (force : ℝ → E d) (hf : Measurable force)
    (score : ℝ → E d → E d) (hs : Measurable (Function.uncurry score)) :
    Measurable (fun seed => (ScoreProgram.run score (correctorScoreProgram d n s eta R H gamma force seed)).1) := by
  have heq : (fun seed => (ScoreProgram.run score (correctorScoreProgram d n s eta R H gamma force seed)).1)=
      (fun seed => (DriftProgram.run (correctorClippedField s eta R force score)
        (parametrixProgram d n eta eta H gamma seed)).1):=
    funext (correctorScoreProgram_value_eq_drift d n s eta R H gamma force score)
  rw [heq]
  have hpair : Measurable (fun p : Icc (0:ℝ) H × E d => ((p.1:ℝ),p.2)):=
    (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
  have hraw:=(measurable_correctorClippedField s eta R force hf score hs).comp hpair
  have hfield : Measurable (fun p : Icc (0:ℝ) H × E d => correctorClippedField s eta R force score p.1 p.2):=by
    simpa only [Function.comp_def,Function.uncurry_apply_pair] using hraw
  exact measurable_parametrixProgram_output d n eta eta H hH gamma hgamma _ hfield

def correctorScoreProbability (d n : ℕ) (s eta R H : ℝ) (hH : 0≤H)
    (gamma : ℝ → E d) (hgamma : Measurable gamma) (force : ℝ → E d) (hf : Measurable force)
    (score : ℝ → E d → E d) (hs : Measurable (Function.uncurry score)) : ProbabilityMeasure (E d) :=
  ⟨(seedLaw d n).map (fun seed => (ScoreProgram.run score
    (correctorScoreProgram d n s eta R H gamma force seed)).1),
    (Measure.isProbabilityMeasure_map_iff (measurable_correctorScoreProgram_output d n s eta R H hH
      gamma hgamma force hf score hs).aemeasurable).mpr inferInstance⟩

theorem correctorScoreProbability_eq (d n : ℕ) (s eta R H : ℝ) (hH : 0≤H)
    (gamma : ℝ → E d) (hgamma : Measurable gamma) (force : ℝ → E d) (hf : Measurable force)
    (score : ℝ → E d → E d) (hs : Measurable (Function.uncurry score))
    (hfield : Measurable (fun p : Icc (0:ℝ) H × E d => correctorClippedField s eta R force score p.1 p.2)) :
    (correctorScoreProbability d n s eta R H hH gamma hgamma force hf score hs : Measure (E d))=
      (parametrixProgramProbability d n eta eta H hH gamma hgamma
        (correctorClippedField s eta R force score) hfield : Measure (E d)) := by
  apply Measure.map_congr
  exact .of_forall (correctorScoreProgram_value_eq_drift d n s eta R H gamma force score)

end SqrtDiffusion.CurrentUpper
