import SqrtDiffusion.Algorithm.NovemberGridPaidRowPlan

/-! Pointwise endpoint identity for the prepaid corrector before either
tape is averaged. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Algorithm.Execution
open SqrtDiffusion.Algorithm.V3Sampler
open SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Corrector.November
open SqrtDiffusion.Simulation SqrtDiffusion.Simulation.PhysicalTime
namespace SqrtDiffusion.NovemberGridPadding.SinglePath
variable {N J d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

theorem paperPaidRowPlan_endpoint_prepaid {a b : ℝ} (hab : a < b) (hN : 0 < N)
    {η : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1) (ca C ε : ℝ)
    (m Jp r : ℕ) (hm : 0 < m) (hr : 2*r^2 ≤ m)
    (radius : Addr N J → ℝ) (score : ℝ → V → V)
    (k : Addr N J) (z : V) (g : Fin (fullHorizonPaidCount m Jp) → V)
    (q : (paperPaidRowPlan hab hN η ca m Jp r hm hr radius score).Seeds a b η C ε k) :
    let F := paperPaidRowPlan hab hN η ca m Jp r hm hr radius score
    let h := gridPhysicalStep (N:=N) a b k.2
    let s := uniformClock a b k.1
    let cache := Oracle.normalizedField score s z
    (ScoreProgram.run score (paidVisitAfterCache (F.mesh k) (F.weights k) (F.cells k)
      s (ca*η*h) z cache (finitePaidNoise g) η (F.radius k) h C
      (F.order a b η C ε k) (gridPhysicalStep_pos hN hab k.2).le q.2)).1.1 =
      F.readEndpoint a b η C ε score k ((z,g),q) := by
  let F := paperPaidRowPlan hab hN η ca m Jp r hm hr radius score
  let h := gridPhysicalStep (N:=N) a b k.2
  let s := uniformClock a b k.1
  let cache := Oracle.normalizedField score s z
  have hh : 0 ≤ h := (gridPhysicalStep_pos hN hab k.2).le
  have hend : h ≤ (F.mesh k).time (F.cells k) :=
    (paperPaidRowPlan_mesh_terminal hab hN η ca m Jp r hm hr radius score k).ge
  have hp := paidVisitAfterCache_value (F.mesh k) (F.weights k) (F.cells k) (F.cellsPos k)
    s (ca*η*h) z cache (finitePaidNoise g) score η (F.radius k) h C
    (F.order a b η C ε k) hh (F.zero k) (F.step k) (F.weightContinuous k) hη hη1 hend q.2
  have hg := finitePaid_guides (F.mesh k) (F.weights k) z cache s (ca*η*h) η (F.cells k) g score
  dsimp only [F, h, s, cache, paperPaidRowPlan, fullHorizonPaidCount] at hg hp ⊢
  rw [hg.1,hg.2] at hp
  exact congrArg Prod.fst hp

end SqrtDiffusion.NovemberGridPadding.SinglePath
