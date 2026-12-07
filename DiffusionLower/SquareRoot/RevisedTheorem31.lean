import DiffusionLower.SquareRoot.RevisedLower

/-! Revised Theorem 3.1, with independent absolute and inverse-polynomial constants. -/

noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion
open scoped ENNReal

namespace DiffusionLower.SquareRoot.Revised

def queryRate : ℝ := sizeRate / (128*windowConstant)

theorem queryRate_pos : 0 < queryRate := by
  unfold queryRate windowConstant
  have := sizeRate_pos
  positivity

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

theorem count_ge_source_rate {m : ℕ} {δ esc M : ℝ}
    (A : Algorithm Ω (PositiveQuery m) (Euc m) (Euc m))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {S : Set (Input m m δ esc)} (hm : 4 ≤ m)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (he : 0 < esc) (he1 : esc ≤ 1)
    (hM : 0 ≤ M) (hχ : ∀ y, |deriv Dense.cutoff y| ≤ M)
    (hS : strongClass m δ esc (14+40*M) ⊆ S)
    (htrue : Real.exp (-(m:ℝ)/20) ≤ 1/8)
    (hfalse : 2*Real.exp (-(DiffusionLower.Cloud.Revised.falseHitRate-sizeRate)*m) ≤ 1/16)
    (hterm : positiveTerminatesOn A μ S) (htv : positiveTVOn A μ S ≤ 3/16) :
    ENNReal.ofReal (queryRate * max 1 (Real.sqrt ((m:ℝ)/scale m esc))) ≤ positiveCountOn A μ S := by
  have h := (count_scale_bounds (d:=m) (esc:=esc) (κ:=sizeRate)
    (C:=windowConstant) (scale_pos (by omega) he he1) sizeRate_pos sizeRate_le_one
    (by norm_num [windowConstant])).1
  have hb : queryRate * max 1 (Real.sqrt ((m:ℝ)/scale m esc)) ≤
      (count m sizeRate (width m esc windowConstant):ℝ)/16 := by
    calc
      _ = (sizeRate/(8*windowConstant)*max 1 (Real.sqrt ((m:ℝ)/scale m esc)))/16 := by
        unfold queryRate
        ring
      _ ≤ _ := div_le_div_of_nonneg_right h (by norm_num)
  exact (ENNReal.ofReal_le_ofReal hb).trans
    (count_ge_window_fraction A μ hm hδ hδ1 he he1 hM hχ hS htrue hfalse hterm htv)

private theorem source_scaledRarity_le_polynomial {m : ℕ} (hm : 4 ≤ m)
    {esc a : ℝ} (he : 0 < esc) (he1 : esc ≤ 1) (ha : 0 < a) (hpoly : (m:ℝ)^(-a) ≤ esc) :
    (queryRate / Real.sqrt (1+a))*Real.sqrt ((m:ℝ)/Real.log m) ≤
      queryRate * max 1 (Real.sqrt ((m:ℝ)/scale m esc)) := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hlog : 0 < Real.log (m:ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  have ha1 : 0 < 1+a := by positivity
  have hscale := scale_pos (show 2 ≤ m by omega) he he1
  have hL := scale_poly_upper (show 0 < m by omega) he hpoly
  have hvar : Real.sqrt ((m:ℝ)/((1+a)*Real.log m)) ≤ Real.sqrt ((m:ℝ)/scale m esc) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hm0.le hscale hL)
  have heq : (queryRate/Real.sqrt (1+a))*Real.sqrt ((m:ℝ)/Real.log m) =
      queryRate * Real.sqrt ((m:ℝ)/((1+a)*Real.log m)) := by
    rw [show (m:ℝ)/((1+a)*Real.log m) = ((m:ℝ)/Real.log m)/(1+a) by
        rw [div_div,mul_comm (Real.log m) (1+a)],
      Real.sqrt_div (by positivity) (1+a)]
    ring
  rw [heq]
  exact mul_le_mul_of_nonneg_left (hvar.trans (le_max_right _ _)) queryRate_pos.le

/-- Both (3.3) and (3.2), even with the quantitative smooth exact/approximate
score constraint (2.4). The theorem also applies to the bare pointwise class. -/
theorem revised_theorem_3_1 :
    ∃ C : ℝ, 0 < C ∧ ∃ d₀ : ℕ, 4 ≤ d₀ ∧
      ∀ (m : ℕ) (δ esc : ℝ) (Ω : Type u) [MeasurableSpace Ω]
        (A : Algorithm Ω (PositiveQuery m) (Euc m) (Euc m))
        (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Set (Input m m δ esc)),
      d₀ ≤ m → 0 < δ → δ ≤ 1 → 0 < esc → esc ≤ 1 →
      strongClass m δ esc C ⊆ S → positiveTerminatesOn A μ S →
      (positiveTVOn A μ S ≤ 1/8 ∨
        positiveForwardKLOn A μ S ≤ ENNReal.ofReal (1/32) ∨
        positiveReverseKLOn A μ S ≤ ENNReal.ofReal (1/32)) →
      ENNReal.ofReal (queryRate * max 1 (Real.sqrt ((m:ℝ)/scale m esc))) ≤ positiveCountOn A μ S ∧
      ∀ a : ℝ, 0 < a → (m:ℝ)^(-a) ≤ esc →
        ENNReal.ofReal ((queryRate / Real.sqrt (1+a))*Real.sqrt ((m:ℝ)/Real.log m)) ≤
          positiveCountOn A μ S := by
  obtain ⟨M,hM,hχ⟩ := Dense.exists_bound_deriv_cutoff
  obtain ⟨d₀,hd₀,hT⟩ := exists_absolute_terminal_threshold
  refine ⟨14+40*M,by positivity,d₀,hd₀,?_⟩
  intro m δ esc Ω hΩ A μ hmprob S hm hδ hδ1 he he1 hS hterm hacc
  have hTV : positiveTVOn A μ S ≤ 3/16 := by
    rcases hacc with htv | hacc
    · exact htv.trans (by norm_num)
    · unfold positiveTVOn
      have hOne : 1 ≤ m := by omega
      let I₀ : S := ⟨referenceInput hOne hδ hδ1 he.le,
        hS (referenceInput_strongClass hOne hδ hδ1 he.le (by linarith))⟩
      let _ : Nonempty S := ⟨I₀⟩
      refine ciSup_le fun I => ?_
      have hval : Real.sqrt (1/32:ℝ) ≤ 3/16 :=
        (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
      rcases hacc with hf | hr
      · exact (totalVariationDistance_le_sqrt_of_klDiv_le _ _ (1/32) (by norm_num)
          ((positive_forwardKL_le_on A μ S I).trans hf)).trans hval
      · rw [totalVariationDistance_comm]
        exact (totalVariationDistance_le_sqrt_of_klDiv_le _ _ (1/32) (by norm_num)
          ((positive_reverseKL_le_on A μ S I).trans hr)).trans hval
  have hrate := count_ge_source_rate A μ (hd₀.trans hm) hδ hδ1 he he1 hM hχ hS
    (hT m hm).1 (hT m hm).2 hterm hTV
  exact ⟨hrate, fun a ha hp =>
    (ENNReal.ofReal_le_ofReal (source_scaledRarity_le_polynomial (hd₀.trans hm) he he1 ha hp)).trans hrate⟩

/-- Literal class inclusions for the three public uses; the theorem's cost
is evaluated on the selected class, never on the ambient class by default. -/
theorem strongClass_le_pointwise (m : ℕ) (δ esc C : ℝ) :
    strongClass m δ esc C ⊆ revisedPointwiseClass m m δ esc :=
  Set.inter_subset_left

theorem strongClass_le_bothScores (m : ℕ) (δ esc C : ℝ) :
    strongClass m δ esc C ⊆ revisedBothScoresClass m m δ esc C :=
  Set.inter_subset_right

theorem strongClass_le_approxScore (m : ℕ) (δ esc C : ℝ) :
    strongClass m δ esc C ⊆ revisedApproxScoreClass m m δ esc C :=
  fun _ h => h.2.1

/-- The coefficient in (3.2) depends on a alone and is strictly positive. -/
theorem polynomial_queryRate_pos {a : ℝ} (ha : 0 < a) : 0 < queryRate/Real.sqrt (1+a) :=
  div_pos queryRate_pos (Real.sqrt_pos.2 (by positivity))

end DiffusionLower.SquareRoot.Revised
