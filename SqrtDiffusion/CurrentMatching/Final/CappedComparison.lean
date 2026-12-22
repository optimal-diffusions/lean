import SqrtDiffusion.CurrentMatching.Final.HistoryHellinger

/-! The full capped-readout triangle: initialization, common-history
comparison, and timeout. Both numerical roots are retained separately. -/
noncomputable section
namespace SqrtDiffusion.CurrentMatching.Final
open MeasureTheory ProbabilityTheory InformationTheory

theorem sqrt_le_three {r a b c : ℝ} (hr : 0≤r) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (h : r≤a^2+b^2+c^2) : Real.sqrt r≤a+b+c := by
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  nlinarith only [h,Real.sq_sqrt hr,mul_nonneg ha hb,mul_nonneg ha hc,mul_nonneg hb hc]

variable {H X : Type*} [MeasurableSpace H] [MeasurableSpace X]

theorem capped_comparison (P B Q : Measure H) [IsProbabilityMeasure P]
    [IsProbabilityMeasure B] [IsProbabilityMeasure Q]
    (native target : Measure X) [IsProbabilityMeasure native] [IsProbabilityMeasure target]
    (read : H → X) (hread : Measurable read) (bad : Set H)
    {energy localTV grid count score ε : ℝ}
    (hEnergy : 0≤energy) (hLocal : 0≤localTV) (hGrid : 0≤grid)
    (hCount : 0≤count) (hScore : 0≤score)
    (hKL : klDiv P B≤ENNReal.ofReal energy)
    (hTV : totalVariationDistance B Q≤localTV+B.real bad)
    (hBad : P.real bad≤grid+score)
    (hCap : totalVariationDistance (P.map read) target≤grid+score+count+ε^4/16)
    (hInit : Real.sqrt (squaredHellinger native (Q.map read))≤ε/Real.sqrt 8) :
    Real.sqrt (squaredHellinger native target)≤
      ε/Real.sqrt 8+ε^2/Real.sqrt 8+
        Real.sqrt (4*grid+2*localTV)+Real.sqrt (2*grid+2*count)+
        3*Real.sqrt energy+4*Real.sqrt score := by
  have hHistory := history_readout_hellinger P B Q bad hEnergy hLocal hKL hTV read hread
  have hA : 0≤4*grid+2*localTV := by positivity
  have hHistoryRoot : Real.sqrt (2*localTV+4*P.real bad)≤
      Real.sqrt (4*grid+2*localTV)+2*Real.sqrt score := by
    have H := sqrt_le_three (by positivity : 0≤2*localTV+4*P.real bad)
      (Real.sqrt_nonneg (4*grid+2*localTV)) (show 0≤2*Real.sqrt score by positivity)
      (le_refl (0:ℝ)) (c:=0) (by
        nlinarith only [hBad,Real.sq_sqrt hA,Real.sq_sqrt hScore])
    simpa only [add_zero] using H
  have hRootCount : 0≤2*grid+2*count := by positivity
  have hEight : (Real.sqrt 8)^2=(8:ℝ) := Real.sq_sqrt (by norm_num)
  have hεRoot : (ε^2/Real.sqrt 8)^2=ε^4/8 := by rw [div_pow,hEight]; ring
  have hCapSq := (squaredHellinger_le_two_mul_totalVariationDistance (P.map read) target).trans
    (mul_le_mul_of_nonneg_left hCap (by norm_num : (0:ℝ)≤2))
  have hCapRoot : Real.sqrt (squaredHellinger (P.map read) target)≤
      Real.sqrt (2*grid+2*count)+2*Real.sqrt score+ε^2/Real.sqrt 8 := by
    apply sqrt_le_three (squaredHellinger_nonneg _ _) (Real.sqrt_nonneg _)
      (by positivity) (by positivity)
    nlinarith only [hCapSq,Real.sq_sqrt hRootCount,Real.sq_sqrt hScore,hεRoot,hScore]
  have hFirst := sqrt_squaredHellinger_triangle native (Q.map read) target
  have hSecond := sqrt_squaredHellinger_triangle (Q.map read) (P.map read) target
  rw [squaredHellinger_comm (P.map read) (Q.map read)] at hHistory
  linarith only [hFirst,hSecond,hInit,hHistory,hHistoryRoot,hCapRoot]

end SqrtDiffusion.CurrentMatching.Final
