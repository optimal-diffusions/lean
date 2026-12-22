import SqrtDiffusion.CurrentUpper.ParametrixProgram
import SqrtDiffusion.CurrentUpper.ParametrixWeakLaw

/-! The exact-count source program uses only legal original perturbation values
and has exactly the already-proved physical output law. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Simulation SqrtDiffusion.Simulation.PhysicalTime SqrtDiffusion.Simulation.OneCoin

/-- Every raw execution of a legal finite program ignores the field off its panel. -/
theorem DriftProgram.run_congr_of_legal {d : ℕ} {A : Type*} {H : ℝ}
    (g f : ℝ → E d → E d) (he : ∀ u∈Icc (0:ℝ) H,∀ z,g u z=f u z)
    (p : DriftProgram d A) (hp : p.Legal H) : p.run g=p.run f := by
  induction p with
  | done a => rfl
  | call t z next ih =>
    simp only [DriftProgram.run,he t hp.1 z,ih _ (hp.2 _)]

/-- Measurability needs only original relative Borel perturbation data. -/
theorem measurable_parametrixProgram_output (d n : ℕ) (eta alpha H : ℝ) (hH : 0≤H)
    (gamma : ℝ → E d) (hg : Measurable gamma) (g : ℝ → E d → E d)
    (hgm : Measurable (fun p : Icc (0:ℝ) H × E d => g p.1 p.2)) :
    Measurable (fun q => (DriftProgram.run g (parametrixProgram d n eta alpha H gamma q)).1) := by
  have hm := measurable_execute_output d n (intervalDriftExtension (h := H) g)
    (measurable_intervalDriftExtension g hgm) eta alpha H gamma hg
  convert hm using 1
  funext q
  rw [DriftProgram.run_congr_of_legal g (intervalDriftExtension (h := H) g)
    (fun u hu z => (intervalDriftExtension_of_mem g ⟨u,hu⟩ z).symm)
    _ (parametrixProgram_legal d n eta alpha H hH gamma q),parametrixProgram_value]

/-- Exact identity with the actual physical law, including every invalid tape. -/
theorem parametrixProgram_output_law (d n : ℕ) (eta alpha H : ℝ) (hH : 0≤H)
    (gamma : ℝ → E d) (g : ℝ → E d → E d) :
    (seedLaw d n).map (fun q => (DriftProgram.run g (parametrixProgram d n eta alpha H gamma q)).1)=
      outputLaw d n (intervalDriftExtension (h := H) g) eta alpha H gamma := by
  apply Measure.map_congr
  exact Eventually.of_forall fun q => by
    dsimp only
    rw [DriftProgram.run_congr_of_legal g (intervalDriftExtension (h := H) g)
      (fun u hu z => (intervalDriftExtension_of_mem g ⟨u,hu⟩ z).symm)
      _ (parametrixProgram_legal d n eta alpha H hH gamma q),parametrixProgram_value]

/-- The count is the length of the actual interpreted chronological transcript. -/
theorem parametrixProgram_query_count (d n : ℕ) (eta alpha H : ℝ) (gamma : ℝ → E d)
    (q : Seed d n) (g : ℝ → E d → E d) :
    (DriftProgram.run g (parametrixProgram d n eta alpha H gamma q)).2.length=n :=
  (parametrixProgram_exactCalls d n eta alpha H gamma q).run_length g

/-- The actual source-program law, with genuine measurability and total mass one. -/
def parametrixProgramProbability (d n : ℕ) (eta alpha H : ℝ) (hH : 0≤H)
    (gamma : ℝ → E d) (hg : Measurable gamma) (g : ℝ → E d → E d)
    (hgm : Measurable (fun p : Icc (0:ℝ) H × E d => g p.1 p.2)) : ProbabilityMeasure (E d) :=
  ⟨(seedLaw d n).map (fun q => (DriftProgram.run g (parametrixProgram d n eta alpha H gamma q)).1),
    (Measure.isProbabilityMeasure_map_iff (measurable_parametrixProgram_output d n eta alpha H hH gamma hg g hgm).aemeasurable).mpr inferInstance⟩

end SqrtDiffusion.CurrentUpper
