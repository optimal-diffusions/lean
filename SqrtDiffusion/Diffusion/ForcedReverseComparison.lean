import SqrtDiffusion.Diffusion.ForcedReversePath

/-! # Full-path comparison on an actual common spatial ball -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory Set
open scoped NNReal
variable {ι : Type*} [Fintype ι]

 theorem gronwallBound_mul_add (δ K e T : ℝ) :
    gronwallBound δ K (K*e) T + e = (δ+e)*Real.exp (K*T) := by
  by_cases hK : K = 0
  · simp [hK, gronwallBound_K0]
  · rw [gronwallBound_of_K_ne_0 hK, mul_div_cancel_left₀ e hK]
    ring

variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- This deterministic comparison lemma is fed the actual F01-derived constant below. -/
 theorem IsForcedReversePath.norm_sub_le (hprior : MemLp id 2 prior)
    {eta a b H : ℝ} {hab : a ≤ b} {x₁ x₂ : EuclideanSpace ℝ ι}
    {w₁ w₂ z₁ z₂ : ForcingPath a b (EuclideanSpace ℝ ι)}
    (hz₁ : IsForcedReversePath prior eta hab x₁ w₁ z₁)
    (hz₂ : IsForcedReversePath prior eta hab x₂ w₂ z₂)
    (h₁ : ‖z₁‖ ≤ H) (h₂ : ‖z₂‖ ≤ H) (K : ℝ≥0)
    (hK : ∀ t ∈ Icc a b, LipschitzOnWith K (reverseDrift prior eta t) (Metric.closedBall 0 H)) :
    ‖z₁-z₂‖ ≤ (‖x₁-x₂‖+2*‖w₁-w₂‖)*Real.exp (K*(b-a)) := by
  let Y₁ := fun t => forcingExtension hab z₁ t - forcingIncrement hab w₁ t
  let Y₂ := fun t => forcingExtension hab z₂ t - forcingIncrement hab w₂ t
  let e := 2*‖w₁-w₂‖
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hparts : ∀ t, ‖forcingExtension hab z₁ t - forcingExtension hab z₂ t‖ ≤
      ‖Y₁ t-Y₂ t‖+e := by
    intro t
    have heq : forcingExtension hab z₁ t - forcingExtension hab z₂ t =
        (Y₁ t-Y₂ t) + (forcingIncrement hab w₁ t-forcingIncrement hab w₂ t) := by
      dsimp [Y₁,Y₂]; abel
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (forcingIncrement_norm_sub_le hab w₁ w₂ t))
  have hc : Continuous (fun t => Y₁ t-Y₂ t) :=
    ((forcingExtension hab z₁).continuous.sub (forcingIncrement hab w₁).continuous).sub
      ((forcingExtension hab z₂).continuous.sub (forcingIncrement hab w₂).continuous)
  have hd : ∀ t ∈ Icc a b, HasDerivWithinAt (fun r => Y₁ r-Y₂ r)
      (forcedDriftIntegrand prior eta hab z₁ t - forcedDriftIntegrand prior eta hab z₂ t)
      (Icc a b) t := by
    intro t ht
    exact (hz₁.centered_derivative prior hprior ht).sub (hz₂.centered_derivative prior hprior ht)
  have ha : ‖Y₁ a-Y₂ a‖ ≤ ‖x₁-x₂‖ := by
    simp only [Y₁,Y₂,forcingExtension_of_mem hab z₁ ⟨le_rfl,hab⟩,
      forcingExtension_of_mem hab z₂ ⟨le_rfl,hab⟩,forcingIncrement_left,
      hz₁.initial prior,hz₂.initial prior,sub_zero,le_refl]
  have hb : ∀ t ∈ Icc a b,
      ‖forcedDriftIntegrand prior eta hab z₁ t-forcedDriftIntegrand prior eta hab z₂ t‖ ≤
        K*‖Y₁ t-Y₂ t‖+K*e := by
    intro t ht
    have hz₁B : forcingExtension hab z₁ t ∈ Metric.closedBall 0 H := by
      simpa only [Metric.mem_closedBall,dist_zero_right] using (forcingExtension_norm_le hab z₁ t).trans h₁
    have hz₂B : forcingExtension hab z₂ t ∈ Metric.closedBall 0 H := by
      simpa only [Metric.mem_closedBall,dist_zero_right] using (forcingExtension_norm_le hab z₂ t).trans h₂
    have h := (lipschitzOnWith_iff_norm_sub_le.mp (hK t ht)) hz₁B hz₂B
    exact h.trans ((mul_le_mul_of_nonneg_left (hparts t) K.coe_nonneg).trans_eq (mul_add _ _ _))
  have hg := interval_ode_norm_le hc.continuousOn hd ha hb
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  change ‖z₁ t-z₂ t‖ ≤ _
  have hp := hparts (t:ℝ)
  rw [forcingExtension_of_mem hab z₁ t.2,forcingExtension_of_mem hab z₂ t.2] at hp
  calc
    _ ≤ ‖Y₁ t-Y₂ t‖+e := hp
    _ ≤ gronwallBound ‖x₁-x₂‖ K (K*e) (b-a)+e := by
      apply add_le_add _ le_rfl
      exact (hg t t.2).trans (gronwallBound_mono (norm_nonneg _) (mul_nonneg K.coe_nonneg he)
        K.coe_nonneg (sub_le_sub_right t.2.2 a))
    _ = _ := gronwallBound_mul_add _ _ _ _

end SqrtDiffusion.Diffusion
