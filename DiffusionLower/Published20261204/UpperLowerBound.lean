import DiffusionLower.Revision20261203.IntrinsicHellingerQuery
import DiffusionLower.Main.RevisedIntrinsicForward
import DiffusionLower.Main.RevisedGaussianTVNecessity

/-! # Theorem 1.2 of the December 4 upper manuscript

The Hellinger query lower bound uses the original positive-query model,
including zero padding. The total variation obstruction uses a common
entire oracle field, independently of the Hellinger bound.
-/
open MeasureTheory SqrtDiffusion
open scoped ENNReal
namespace DiffusionLower.Published20261204
open RevisedPadding
noncomputable section

universe u

private theorem printed_window {D esc : ℝ} (hD : 2 ≤ D)
    (he : 0 < esc) (he₁ : esc ≤ 1) (hp : D ^ (-(100 : ℝ)) ≤ esc) :
    Real.sqrt (D / Real.log D) ≤ 16 * windowTerm D esc := by
  have hD₀ : 0 < D := by linarith
  have hD₁ : 1 < D := by linarith
  have hlog := Real.log_pos hD₁
  have hdiv : 1 < D / esc := (lt_div_iff₀ he).2 (by linarith)
  have hlog' := Real.log_pos hdiv
  have h := Real.log_le_log (Real.rpow_pos_of_pos hD₀ (-(100 : ℝ))) hp
  rw [Real.log_rpow hD₀] at h
  have hu : Real.log (D / esc) ≤ 256 * Real.log D := by
    rw [Real.log_div hD₀.ne' he.ne']
    linarith
  have hcmp : D / Real.log D ≤ 256 * (D / Real.log (D / esc)) := by
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hlog hlog').2
    nlinarith only [mul_le_mul_of_nonneg_left hu hD₀.le]
  have hs := Real.sqrt_le_sqrt hcmp
  have hs256 : Real.sqrt (256 : ℝ) = 16 := by norm_num
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 256), hs256] at hs
  simpa only [windowTerm, ite_eq_left he] using hs

/-- One common positive constant for the printed Hellinger query bound and
the no-query-limit TV impossibility. Setting D=d gives the ambient statement. -/
theorem published_upper_theorem_1_2 :
    ∃ D₀ c CLip : ℝ, 2 ≤ D₀ ∧ 0 < c ∧ 1 ≤ CLip ∧
      (∀ (d : ℕ) (D δ esc η : ℝ), D₀ ≤ D → D ≤ d → 0 < δ → δ ≤ 1 →
        0 < η → η ≤ 1 → D^(-(100:ℝ)) ≤ esc → esc ≤ c * Real.sqrt η →
        ∀ (Ω : Type u) [MeasurableSpace Ω]
          (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
          (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Set (Input d D δ esc)),
          intrinsicBothScoresClass d D δ esc CLip ⊆ S →
          positiveTerminatesOn A μ S →
          positiveSquaredHellingerOn A μ S ≤ (esc / Real.sqrt η)^2 →
          ENNReal.ofReal (c * max (Real.sqrt (D / Real.log D)) (D*η)) ≤
            positiveCountOn A μ S) ∧
      (∀ (d : ℕ) (D δ esc : ℝ), 0 < d → 1 ≤ D → 0 < δ → δ ≤ 1 →
        0 < esc → esc ≤ 1 →
        ∀ (Ω : Type u) [MeasurableSpace Ω]
          (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
          (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Set (Input d D δ esc)),
          intrinsicBothScoresClass d D δ esc CLip ⊆ S →
          ¬ positiveTVOn A μ S ≤ c*esc) := by
  obtain ⟨d₀, CLip, hC, _, hMain⟩ := intrinsic_query_hellinger_with_remainder.{u}
  obtain ⟨R, _, hTail⟩ := exists_poly_remainder_absorption 100 1 (by norm_num)
  let D₀ : ℝ := max 2 (max (d₀:ℝ) R)
  let c := min (1/16 : ℝ) (min (intrinsicQueryConstant/32) (TwoGaussians.centralDensity/2))
  have hcpos : 0 < c := lt_min (by norm_num)
    (lt_min (div_pos intrinsicQueryConstant_pos (by norm_num))
      (div_pos TwoGaussians.centralDensity_pos (by norm_num)))
  refine ⟨D₀,c,CLip,le_max_left _ _,hcpos,hC,?_,?_⟩
  · intro d D δ esc η hD hDd hδ hδ₁ hη hη₁ hp hsc Ω _ A μ _ S hClass hstop hRisk
    have hD₂ : 2 ≤ D := (le_max_left _ _).trans hD
    have hD₀ : 0 < D := by linarith
    have he : 0 < esc := (Real.rpow_pos_of_pos hD₀ _).trans_le hp
    have hs : 0 < Real.sqrt η := Real.sqrt_pos.2 hη
    have hs₁ : Real.sqrt η ≤ 1 := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hη₁
    have hc₁ : c ≤ (1/16:ℝ) := min_le_left _ _
    have hsc₁ : esc ≤ 1 := calc
      esc ≤ c * Real.sqrt η := hsc
      _ ≤ c := mul_le_of_le_one_right hcpos.le hs₁
      _ ≤ 1 := hc₁.trans (by norm_num)
    let eps := esc / Real.sqrt η
    have heps : 0 < eps := div_pos he hs
    have heps₁ : eps ≤ 1/16 := ((div_le_iff₀ hs).2 hsc).trans hc₁
    have hsmall : esc ≤ eps := (le_div_iff₀ hs).2 (mul_le_of_le_one_right he.le hs₁)
    have hT : intrinsicTail D ≤ eps^2 := hTail D esc eps
      ((le_max_right (d₀:ℝ) R).trans ((le_max_right (2:ℝ) _).trans hD))
      hp (by simpa only [one_mul] using (sq_le_sq₀ he.le heps.le).2 hsmall)
    let T := intrinsicBothScoresClass d D δ esc CLip
    have hRiskT : positiveSquaredHellingerOn A μ T ≤ eps^2 := by
      apply Real.iSup_le _ (sq_nonneg eps)
      intro I
      exact (positive_squaredHellinger_le_on A μ S ⟨I.val,hClass I.property⟩).trans hRisk
    have hq := hMain d D δ esc eps
      ((le_max_left (d₀:ℝ) R).trans ((le_max_right (2:ℝ) _).trans hD))
      hDd hδ hδ₁ he.le hsc₁ heps heps₁ Ω A μ (term_mono A μ hClass hstop) hRiskT
    have heta : D*esc^2/eps^2 = D*η := by
      dsimp only [eps]
      rw [div_pow,Real.sq_sqrt hη.le]
      field_simp [ne_of_gt he,ne_of_gt hη]
    have hm := undamped_mass_lt_two (esc := esc) hD₀.le heps hT
    rw [heta] at hm
    let B := max 1 (max (windowTerm D esc) (massTerm D esc eps))
    have hB : 0 ≤ B := zero_le_one.trans (le_max_left _ _)
    have hwB : windowTerm D esc ≤ B := (le_max_left _ _).trans (le_max_right _ _)
    have hmB : max 1 (massTerm D esc eps) ≤ B :=
      max_le (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _))
    have hrate : max (Real.sqrt (D / Real.log D)) (D*η) ≤ 16*B := by
      refine max_le ((printed_window hD₂ he hsc₁ hp).trans (mul_le_mul_of_nonneg_left hwB (by norm_num))) ?_
      have hh := hm.trans (mul_le_mul_of_nonneg_left hmB (by norm_num : (0:ℝ) ≤ 2))
      linarith only [hh,hB]
    have hcc : c ≤ intrinsicQueryConstant/32 := (min_le_right _ _).trans (min_le_left _ _)
    have hcost : c * max (Real.sqrt (D / Real.log D)) (D*η) ≤ intrinsicQueryConstant*B := by
      calc
        _ ≤ c*(16*B) := mul_le_mul_of_nonneg_left hrate hcpos.le
        _ ≤ (intrinsicQueryConstant/32)*(16*B) := mul_le_mul_of_nonneg_right hcc (by positivity)
        _ ≤ intrinsicQueryConstant*B := by nlinarith only [mul_nonneg intrinsicQueryConstant_pos.le hB]
    exact (ENNReal.ofReal_le_ofReal hcost).trans (hq.trans (count_mono A μ hClass))
  · intro d D δ esc hd hD hδ hδ₁ he he₁ Ω _ A μ _ S hClass hTV
    have h := gaussian_score_necessity_tv hd hδ hδ₁ hD hC (show esc ∈ Set.Icc (0:ℝ) 1 from ⟨he.le,he₁⟩)
      A μ S hClass hTV
    have h' := (le_div_iff₀ TwoGaussians.centralDensity_pos).1 h
    have hcTV : c ≤ TwoGaussians.centralDensity/2 :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hu := h'.trans (mul_le_mul_of_nonneg_right hcTV he.le)
    nlinarith only [hu,mul_pos he TwoGaussians.centralDensity_pos]

end
end DiffusionLower.Published20261204
