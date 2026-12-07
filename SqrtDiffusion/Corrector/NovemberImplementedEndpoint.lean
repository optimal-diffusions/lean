import SqrtDiffusion.Probability.HellingerContraction
import SqrtDiffusion.Probability.HellingerDistance
import SqrtDiffusion.Probability.TotalVariationDensity
import Mathlib.Tactic.Linarith

/-! The conditional endpoint comparison in the proof of
`cor:local-guidance-error`, with the paper's constants. The map need not
be injective; the endpoint implementation only needs a TV guarantee. -/

open MeasureTheory
noncomputable section
namespace SqrtDiffusion.Corrector.November

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]

/-- Comparison to an implemented endpoint law, not only the endpoint of the
idealized learned clipped SDE. The distance is the unhalved squared Hellinger. -/
theorem implementedEndpoint_hellinger_le (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (endpt : Ω → Y) (hm : Measurable endpt)
    (K : Measure Y) [IsProbabilityMeasure K] {ε : ℝ}
    (hTV : totalVariationDistance (Q.map endpt) K ≤ ε) :
    squaredHellinger (P.map endpt) K ≤ 4*squaredHellinger P Q + (8/3)*ε := by
  let P₀ := P.map endpt
  let Q₀ := Q.map endpt
  have ht := sqrt_squaredHellinger_triangle P₀ Q₀ K
  have ha := Real.sqrt_nonneg (squaredHellinger P₀ Q₀)
  have hb := Real.sqrt_nonneg (squaredHellinger Q₀ K)
  have hc := Real.sqrt_nonneg (squaredHellinger P₀ K)
  have hs := (sq_le_sq₀ hc (add_nonneg ha hb)).2 ht
  have h0 := Real.sq_sqrt (squaredHellinger_nonneg P₀ Q₀)
  have h1 := Real.sq_sqrt (squaredHellinger_nonneg Q₀ K)
  have h2 := Real.sq_sqrt (squaredHellinger_nonneg P₀ K)
  have hp : squaredHellinger P₀ Q₀ ≤ squaredHellinger P Q := squaredHellinger_map_le P Q endpt hm
  have htv0 : totalVariationDistance Q₀ K ≤ ε := hTV
  have hq : squaredHellinger Q₀ K ≤ 2*ε :=
    (squaredHellinger_le_two_mul_totalVariationDistance Q₀ K).trans (by linarith)
  change squaredHellinger P₀ K ≤ _
  nlinarith [sq_nonneg (3*Real.sqrt (squaredHellinger P₀ Q₀) - Real.sqrt (squaredHellinger Q₀ K))]

/-- Explicitly keep the coefficient 45 on the rare-record term when the
one-step variance threshold is at most one. This is the arithmetic needed
to take `ρ = ε/1000`; replacing the whole error by an unspecified constant
would lose the `4ε` implementation budget. -/
theorem learnedEndpoint_precision_budget {Hpath Himpl Hexact Cclip A S ρ ε : ℝ}
    (hH : 0 ≤ Hexact) (hfac : Cclip ≤ 10)
    (hpath : Hpath ≤ Cclip*Hexact+S)
    (hexact : Hexact ≤ (9/4)*Real.exp 1*A+(9/2)*ρ)
    (himpl : Himpl ≤ 4*Hpath+(8/3)*ε)
    (hrho : ρ = ε/1000) (hε : 0 ≤ ε) :
    Himpl ≤ 90*Real.exp 1*A + 4*S + 4*ε := by
  have h := mul_le_mul_of_nonneg_right hfac hH
  rw [hrho] at hexact
  linarith

end SqrtDiffusion.Corrector.November
