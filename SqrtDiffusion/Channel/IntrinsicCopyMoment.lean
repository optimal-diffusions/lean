import SqrtDiffusion.Channel.IntrinsicInfimum
import SqrtDiffusion.Channel.PosteriorCopyFiniteCover
import SqrtDiffusion.Channel.ExternalSupportCover
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
noncomputable def posteriorCopyExponentialMoment (μ : Measure E) [IsFiniteMeasure μ] (u : ℝ) : ℝ :=
  ∫ p : E × (E × E), Real.exp ((1/32:ℝ)*
    (‖Real.exp u • p.2.2-Real.exp u • p.2.1‖^2+|posteriorCopyNoiseInner μ u p.1 p.2.1 p.2.2|))
    ∂posteriorCopyLaw μ u
lemma one_le_posteriorCopyExponentialMoment (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) :
    1 ≤ posteriorCopyExponentialMoment μ u := by
  have h := integral_mono (μ := posteriorCopyLaw μ u) (integrable_const (1:ℝ))
    (posteriorCopy_ambient_exponential μ u).1 (fun p => Real.one_le_exp_iff.mpr (by positivity))
  simpa only [posteriorCopyExponentialMoment, integral_const, probReal_univ, one_smul] using h
lemma log_posteriorCopyExponentialMoment_le_cover (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) {δ : ℝ} (_hδ : 0 < δ) (hscale : (Real.exp u)^2 ≤ 1/δ)
    (r : ℝ≥0) {n : ℕ} (hn : Metric.externalCoveringNumber r μ.support = n) :
    Real.log (posteriorCopyExponentialMoment μ u)/16 ≤ max 1 (Real.log n+(r:ℝ)^2/δ) := by
  obtain ⟨hn1,c,hc⟩ := external_support_cover_witness μ r hn
  have hnpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n from hn1)
  have hM : 0 < posteriorCopyExponentialMoment μ u := lt_of_lt_of_le zero_lt_one (one_le_posteriorCopyExponentialMoment μ u)
  have hb := posteriorCopy_finite_cover_exponential μ u c r.coe_nonneg hc
  have hl := Real.log_le_log hM hb
  rw [Real.log_mul (by positivity) hnpos.ne', Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hl
  have hs : (Real.exp u*(r:ℝ))^2 ≤ (r:ℝ)^2/δ := by
    calc
      _ = (Real.exp u)^2*(r:ℝ)^2 := mul_pow _ _ _
      _ ≤ (1/δ)*(r:ℝ)^2 := mul_le_mul_of_nonneg_right hscale (sq_nonneg _)
      _ = _ := by ring
  have hnlog : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hl2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have hmax1 : (1:ℝ) ≤ max 1 (Real.log n+(r:ℝ)^2/δ) := le_max_left _ _
  have hmax2 : Real.log n+(r:ℝ)^2/δ ≤ max 1 (Real.log n+(r:ℝ)^2/δ) := le_max_right _ _
  change Real.log (posteriorCopyExponentialMoment μ u) ≤ _ at hl
  linarith
lemma posteriorCopyExponentialMoment_le_intrinsic (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) {δ : ℝ} (hδ : 0 < δ) (hscale : (Real.exp u)^2 ≤ 1/δ) :
    posteriorCopyExponentialMoment μ u ≤ Real.exp (16*intrinsicDimension (Fintype.card ι) δ μ.support) := by
  have hM : 0 < posteriorCopyExponentialMoment μ u := lt_of_lt_of_le zero_lt_one (one_le_posteriorCopyExponentialMoment μ u)
  have ha := (Real.log_le_iff_le_exp hM).mpr (posteriorCopy_ambient_exponential μ u).2
  have hL : Real.log (posteriorCopyExponentialMoment μ u)/16 ≤ intrinsicDimension (Fintype.card ι) δ μ.support := by
    apply le_intrinsicDimension_of_le_covers
    · have hd : 0 ≤ (Fintype.card ι:ℝ) := Nat.cast_nonneg _
      have hh : (Fintype.card ι:ℝ) ≤ max 1 (Fintype.card ι:ℝ) := le_max_right _ _
      linarith
    · intro r _
      by_cases ht : Metric.externalCoveringNumber r μ.support = ⊤
      · simp [coveringDimensionCost, externalCoverEntropy_infinite r μ.support ht]
      · obtain ⟨n,hn⟩ := ENat.ne_top_iff_exists.mp ht
        have hn1 := (external_support_cover_witness μ r hn.symm).1
        have hcost : coveringDimensionCost δ r μ.support = ENNReal.ofReal (Real.log n+(r:ℝ)^2/δ) := by
          rw [coveringDimensionCost, externalCoverEntropy_nat hn.symm, ENNReal.ofReal_add]
          · exact Real.log_nonneg (by exact_mod_cast hn1)
          · positivity
        rw [hcost, ← ENNReal.ofReal_one, ← ENNReal.ofReal_max]
        exact ENNReal.ofReal_le_ofReal (log_posteriorCopyExponentialMoment_le_cover μ u hδ hscale r hn.symm)
  apply (Real.log_le_iff_le_exp hM).mp
  linarith
lemma exp_sq_le_inv_of_logSNR_le {u δ : ℝ} (hδ : 0 < δ)
    (hu : u ≤ -Real.log δ/2) : (Real.exp u)^2 ≤ 1/δ := by
  have h : Real.exp (2*u) ≤ Real.exp (-Real.log δ) := Real.exp_le_exp.mpr (by linarith)
  rw [Real.exp_neg, Real.exp_log hδ] at h
  have he : Real.exp (2*u) = (Real.exp u)^2 := by
    rw [show 2*u=u+u by ring, Real.exp_add, pow_two]
  simpa only [he, one_div] using h
lemma posteriorCopyExponentialMoment_le_intrinsic_of_time (μ : Measure E) [IsProbabilityMeasure μ]
    {u δ : ℝ} (hδ : 0 < δ) (hu : u ≤ -Real.log δ/2) :
    posteriorCopyExponentialMoment μ u ≤ Real.exp (16*intrinsicDimension (Fintype.card ι) δ μ.support) :=
  posteriorCopyExponentialMoment_le_intrinsic μ u hδ (exp_sq_le_inv_of_logSNR_le hδ hu)
end SqrtDiffusion.Channel
