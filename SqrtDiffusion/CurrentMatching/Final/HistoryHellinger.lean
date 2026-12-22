import SqrtDiffusion.CurrentMatching.Initialization.NativeReceipt
import SqrtDiffusion.Probability.EventTransfer
import SqrtDiffusion.Probability.HellingerDistance
import SqrtDiffusion.Probability.TotalVariationDensity

/-! Transfer the auxiliary bad-history mass by Hellinger, retaining the
square-root score scale in the source global comparison. -/
noncomputable section
namespace SqrtDiffusion.CurrentMatching.Final
open MeasureTheory ProbabilityTheory InformationTheory
open SqrtDiffusion.Algorithm.Execution
variable {H : Type*} [MeasurableSpace H]

theorem history_hellinger (P B Q : Measure H) [IsProbabilityMeasure P]
    [IsProbabilityMeasure B] [IsProbabilityMeasure Q] (bad : Set H)
    {energy localTV : ℝ} (hEnergy : 0≤energy) (hLocal : 0≤localTV)
    (hKL : klDiv P B≤ENNReal.ofReal energy)
    (hTV : totalVariationDistance B Q≤localTV+B.real bad) :
    Real.sqrt (squaredHellinger P Q)≤
      Real.sqrt (2*localTV+4*P.real bad)+3*Real.sqrt energy := by
  have hPB := (initialization_distance_bounds P B energy hEnergy hKL).2.1
  have hEvent := measureReal_le_two_mul_add_two_mul_squaredHellinger P B bad
  have hBQ : squaredHellinger B Q≤2*localTV+4*P.real bad+4*energy := by
    have H := (squaredHellinger_le_two_mul_totalVariationDistance B Q).trans
      (mul_le_mul_of_nonneg_left hTV (by norm_num : (0:ℝ)≤2))
    linarith only [H,hEvent,hPB]
  have hA : 0≤2*localTV+4*P.real bad := by positivity
  have hRoot : Real.sqrt (squaredHellinger B Q)≤
      Real.sqrt (2*localTV+4*P.real bad)+2*Real.sqrt energy := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    nlinarith only [hBQ,Real.sq_sqrt (squaredHellinger_nonneg B Q),
      Real.sq_sqrt hA,Real.sq_sqrt hEnergy,
      mul_nonneg (Real.sqrt_nonneg (2*localTV+4*P.real bad)) (Real.sqrt_nonneg energy)]
  have hTriangle := sqrt_squaredHellinger_triangle P B Q
  have hScore := Real.sqrt_le_sqrt hPB
  linarith only [hTriangle,hScore,hRoot]

theorem history_readout_hellinger {X : Type*} [MeasurableSpace X]
    (P B Q : Measure H) [IsProbabilityMeasure P] [IsProbabilityMeasure B] [IsProbabilityMeasure Q]
    (bad : Set H) {energy localTV : ℝ} (hEnergy : 0≤energy) (hLocal : 0≤localTV)
    (hKL : klDiv P B≤ENNReal.ofReal energy)
    (hTV : totalVariationDistance B Q≤localTV+B.real bad)
    (read : H → X) (hread : Measurable read) :
    Real.sqrt (squaredHellinger (P.map read) (Q.map read))≤
      Real.sqrt (2*localTV+4*P.real bad)+3*Real.sqrt energy :=
  (Real.sqrt_le_sqrt (squaredHellinger_map_le P Q read hread)).trans
    (history_hellinger P B Q bad hEnergy hLocal hKL hTV)

end SqrtDiffusion.CurrentMatching.Final
