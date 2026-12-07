import SqrtDiffusion.Algorithm.Execution.ExactVarianceScore
import SqrtDiffusion.Channel.IntrinsicDimension
import SqrtDiffusion.Digestion.PaddingGeometry

/-! Heat-variance score convention and exact d=1 score-risk transfer. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open SqrtDiffusion.Algorithm.Execution
open scoped ENNReal

namespace SqrtDiffusion.Digestion

local notation "E[" d "]" => EuclideanSpace ℝ (Fin d)

/-- Heat-variance convention for the true score in the PDF. -/
def heatClock (r : ℝ) : ℝ := -Real.log r/2

abbrev heatScore {d : ℕ} (π : Measure (E[d])) [IsFiniteMeasure π]
    (r : ℝ) (x : E[d]) : E[d] := exactVarianceScore π r x

theorem heatScore_eq_physicalScore {d : ℕ} (π : Measure (E[d])) [IsFiniteMeasure π]
    (r : ℝ) (x : E[d]) : heatScore π r x = Oracle.physicalScore π (heatClock r) x := by
  unfold heatScore exactVarianceScore heatClock
  congr 1
  ring

theorem noiseVariance_heatClock {r : ℝ} (hr : 0 < r) :
    Oracle.noiseVariance (heatClock r) = r := by
  change Real.exp (-2*(-Real.log r/2)) = r
  rw [show (-2:ℝ)*(-Real.log r/2) = Real.log r by ring, Real.exp_log hr]

theorem heatClock_noiseVariance (t : ℝ) :
    heatClock (Oracle.noiseVariance t) = t := by
  unfold heatClock Oracle.noiseVariance
  rw [Real.log_exp]
  ring

/-- The ordinary weighted score risk, for every heat variance at or above
the caller's early stopping variance. -/
def HeatScoreRisk {d : ℕ} (π : Measure (E[d])) [IsProbabilityMeasure π]
    (δ : ℝ) (score : ℝ → E[d] → E[d]) (εsc : ℝ) : Prop :=
  ∀ r, δ ≤ r →
    ENNReal.ofReal r *
      (∫⁻ x, ENNReal.ofReal (‖score r x - heatScore π r x‖^2)
        ∂Oracle.physicalOutputLaw π (heatClock r)) ≤ ENNReal.ofReal (εsc^2)

theorem HeatScoreRisk.at_time {d : ℕ} {π : Measure (E[d])} [IsProbabilityMeasure π]
    {δ εsc t : ℝ} {score : ℝ → E[d] → E[d]}
    (h : HeatScoreRisk π δ score εsc) (hδ : δ ≤ Oracle.noiseVariance t) :
    ENNReal.ofReal (Oracle.noiseVariance t) *
      (∫⁻ x, ENNReal.ofReal (‖score (Oracle.noiseVariance t) x - Oracle.physicalScore π t x‖^2)
        ∂Oracle.physicalOutputLaw π t) ≤ ENNReal.ofReal (εsc^2) := by
  simpa only [heatClock_noiseVariance, heatScore, exactVarianceScore_at_time] using
    h (Oracle.noiseVariance t) hδ

/-- PDF intrinsic dimension (2.6), without extra caller data. -/
def intrinsic {d : ℕ} (π : Measure (E[d])) (δ : ℝ) : ℝ :=
  Channel.intrinsicDimension (Fintype.card (Fin d)) δ π.support

theorem one_le_intrinsic {d : ℕ} (π : Measure (E[d])) (δ : ℝ) :
    1 ≤ intrinsic π δ := Channel.one_le_intrinsicDimension _ _ _

theorem intrinsic_le_ambient {d : ℕ} (hd : 1 ≤ d) (π : Measure (E[d])) (δ : ℝ) :
    intrinsic π δ ≤ d := by
  unfold intrinsic
  rw [Fintype.card_fin]
  exact Channel.intrinsicDimension_le_dimension hd _ _

theorem padding_heatScoreRisk (π : Measure (E[1])) [IsProbabilityMeasure π]
    {δ εsc : ℝ} (hδ : 0 < δ) {s : ℝ → E[1] → E[1]}
    (hs : Measurable (Function.uncurry s)) (h : HeatScoreRisk π δ s εsc) :
    HeatScoreRisk (Padding.prior π) δ (Padding.score s) εsc := by
  intro r hr
  have hp := hδ.trans_le hr
  have hn (z : E[2]) :
      ‖Padding.score s r z - heatScore (Padding.prior π) r z‖ =
      ‖s r (Padding.first z) - heatScore π r (Padding.first z)‖ := by
    simpa only [heatScore_eq_physicalScore, noiseVariance_heatClock hp] using
      Padding.score_error_embed π s (heatClock r) z
  let F : E[1] → ℝ≥0∞ := fun x => ENNReal.ofReal (‖s r x - heatScore π r x‖^2)
  have hF : Measurable F := by
    unfold F
    exact ((hs.of_uncurry_left.sub ((measurable_exactVarianceScore π).of_uncurry_left)).norm.pow_const 2).ennreal_ofReal
  have hm : (∫⁻ z, F (Padding.first z) ∂Oracle.physicalOutputLaw (Padding.prior π) (heatClock r)) =
      ∫⁻ x, F x ∂(Oracle.physicalOutputLaw (Padding.prior π) (heatClock r)).map Padding.first :=
    (lintegral_map hF Padding.measurable_first).symm
  simp_rw [hn]
  change ENNReal.ofReal r*(∫⁻ z, F (Padding.first z) ∂Oracle.physicalOutputLaw (Padding.prior π) (heatClock r))
    ≤ ENNReal.ofReal (εsc^2)
  rw [hm, Padding.physicalOutput_first]
  exact h r hr

end SqrtDiffusion.Digestion
