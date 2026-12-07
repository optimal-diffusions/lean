import SqrtDiffusion.November.PersistenceCapCoupling

set_option warningAsError true
open MeasureTheory ProbabilityTheory Real Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The actual projection and pushforward for a path and independent full
tape. A peer equality for the grid-history law transfers to this same base
space, without identifying a grid marginal with a continuous-path marginal. -/
theorem persistence_tape_history {X G T H : Type*} [MeasurableSpace X] [MeasurableSpace G]
    [MeasurableSpace T] [MeasurableSpace H] (P : Measure X) (tape : Measure T)
    [IsProbabilityMeasure P] [IsProbabilityMeasure tape] (grid : X→G) (hg : Measurable grid)
    (draw : G×T→H) (hd : Measurable draw) (Pₕ : Measure H)
    (named : ((P.map grid).prod tape).map draw=Pₕ) :
    MeasurePreserving (@Prod.fst X T) (P.prod tape) P ∧
    MeasurePreserving (fun w : X×T => draw (grid w.1,w.2)) (P.prod tape) Pₕ := by
  have g : MeasurePreserving grid P (P.map grid) := ⟨hg,rfl⟩
  have joint := g.prod (MeasurePreserving.id tape)
  have out : MeasurePreserving draw ((P.map grid).prod tape) Pₕ := ⟨hd,named⟩
  exact ⟨measurePreserving_fst,out.comp joint⟩

end SqrtDiffusion.November
