import DiffusionLower.Main.RevisedAmbientAccuracy
import DiffusionLower.Dense.RevisedTheorem41Public
import DiffusionLower.Reduction.RevisedFirstQuery
import DiffusionLower.Main.RevisedTradeoffPaper
import DiffusionLower.Main.RevisedRobustnessPaper

/-! # Published December 4 diffusion lower paper

This additive entry point follows the numbering of the pinned public PDF.
It reuses the conditioned-Gaussian and common two-atom constructions from
the earlier checked public-style manuscript. In particular, Theorem 5.1
is not the different logistic construction in the December 3 draft.
-/

noncomputable section

open MeasureTheory InformationTheory
open scoped ENNReal
namespace DiffusionLower.Published20261204

open RevisedPadding

/-- Published Theorem 1.1, in either KL direction. -/
alias published_theorem_1_1 := RevisedPadding.ambient_main_either_kl

universe u

/-- The ambient headline with one absolute score Lipschitz cap chosen before
the inverse-polynomial exponent. Only the dimension threshold and lower
bound coefficient depend on that exponent. -/
theorem published_theorem_1_1_absolute_lip :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a : ℝ, 0 < a →
      ∃ d₀ : ℕ, ∃ c : ℝ, 2 ≤ d₀ ∧ 0 < c ∧
        ∀ (d : ℕ) (δ esc eps : ℝ), d₀ ≤ d → 0 < δ → δ ≤ 1 →
        (d:ℝ)^(-a) ≤ esc → esc ≤ 1 → 0 < eps → eps ≤ 1/16 →
        ∀ (Ω : Type u) [MeasurableSpace Ω]
          (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
          (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Set (Input d d δ esc)),
          revisedBothScoresClass d d δ esc C ⊆ S → positiveTerminatesOn A μ S →
          (positiveForwardKLOn A μ S ≤ ENNReal.ofReal (eps^2) ∨
            positiveReverseKLOn A μ S ≤ ENNReal.ofReal (eps^2)) →
          ENNReal.ofReal (c*max (Real.sqrt ((d:ℝ)/Real.log d)) ((d:ℝ)*esc^2/eps^2)) ≤
            positiveCountOn A μ S := by
  obtain ⟨d₁,C,hC,hd₁,hcount⟩ := RevisedPadding.intrinsic_query_both_kl
  refine ⟨C,hC,?_⟩
  intro a ha
  obtain ⟨R,hR,hpoly⟩ := RevisedPadding.exists_poly_remainder_absorption a
    RevisedPadding.gaussianFeasibilityConstant RevisedPadding.gaussianFeasibilityConstant_pos
  obtain ⟨n,hn⟩ := exists_nat_ge R
  let d₀ := max 2 (max d₁ n)
  let F := Real.sqrt (1+a)
  have hF : 1 ≤ F :=
    (Real.le_sqrt zero_le_one (by positivity : 0 ≤ 1+a)).2 (by nlinarith)
  let c := (RevisedPadding.intrinsicQueryConstant/2)/F
  have hc : 0 < c := div_pos
    (div_pos RevisedPadding.intrinsicQueryConstant_pos (by norm_num)) (zero_lt_one.trans_le hF)
  refine ⟨d₀,c,le_max_left _ _,hc,?_⟩
  intro d δ esc eps hd hδ hδ' hp hesc' heps heps' Ω _ A μ _ S hS hterm hKL
  have hd2 : 2 ≤ d := (le_max_left _ _).trans hd
  have hd0 : 0 < d := by omega
  have hdn : n ≤ d := (le_max_right d₁ n).trans ((le_max_right 2 _).trans hd)
  have hd1 : d₁ ≤ d := (le_max_left d₁ n).trans ((le_max_right 2 _).trans hd)
  have hdR : R ≤ (d:ℝ) := hn.trans (Nat.cast_le.mpr hdn)
  have hdpos : (0:ℝ) < d := by exact_mod_cast hd0
  have hesc : 0 < esc := (Real.rpow_pos_of_pos hdpos _).trans_le hp
  let T := RevisedPadding.intrinsicBothScoresClass d (d:ℝ) δ esc C
  have hTS : T ⊆ S := hS
  have hT := term_mono A μ hTS hterm
  have hKLT := hKL.imp (fun h => (forward_mono A μ hTS).trans h)
    (fun h => (reverse_mono A μ hTS).trans h)
  have hfeas := RevisedPadding.gaussian_score_necessity hd0 hδ hδ'
    (hR.trans hdR) hC ⟨hesc.le,hesc'⟩ heps.le A μ hKLT
  have htail := hpoly d esc eps hdR hp hfeas
  have hq := hcount d d δ esc eps (Nat.cast_le.mpr hd1) le_rfl hδ hδ'
    hesc.le hesc' heps heps' Ω A μ hT hKLT
  have hQ := RevisedPadding.remove_rate (by norm_num : (1:ℝ) ≤ 2)
    RevisedPadding.intrinsicQueryConstant_pos
    (RevisedPadding.undamped_mass_lt_two ((by norm_num : (0:ℝ) ≤ 1).trans (hR.trans hdR)) heps htail) hq
  have hQ' := hQ.trans (count_mono A μ hTS)
  have hW := RevisedPadding.ambient_window_comparison hd2 ha hesc hesc' hp
  rw [max_comm (RevisedPadding.windowTerm d esc)] at hQ'
  have hR' := RevisedPadding.remove_rate hF
    (div_pos RevisedPadding.intrinsicQueryConstant_pos (by norm_num)) hW hQ'
  rw [max_comm ((d:ℝ)*esc^2/eps^2)] at hR'
  apply (ENNReal.ofReal_le_ofReal ?_).trans hR'
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hc.le

/-- Published Lemma 2.9: one cannot avoid a constant paid cost, even for the
literal exact-score witnesses. -/
alias published_lemma_2_9 := DiffusionLower.revised_first_query_tv

/-- Published Theorem 3.1, both the full-window and inverse-polynomial forms.
The test class can be the actual pointwise class or its intersection with
the simultaneous exact/approximate-score regularity class. -/
alias published_theorem_3_1 := SquareRoot.Revised.revised_theorem_3_1

/-- Published Theorem 4.1 for the full measurable input class. -/
alias published_theorem_4_1 := Dense.Revised.measurable_accuracy_dependent

/-- Published Theorem 4.1 under the simultaneous score regularity restriction. -/
alias published_theorem_4_1_both_scores := Dense.Revised.regular_accuracy_dependent

/-- Published Theorem 5.1 for an adaptive algorithm on the same input class. -/
alias published_theorem_5_1 := Ambiguity.Revised.revised_theorem_5_1

/-- Published Theorem 5.1, directly for an arbitrary probability-valued rule
of the entire approximate field, with the printed physical accuracy log.
A stopping, computability or finite-query promise is not required. -/
theorem published_theorem_5_1_entire_score :
    ∃ CScore CLip eps₀ : ℝ, 0 < CScore ∧ 0 < CLip ∧ 0 < eps₀ ∧ eps₀ ≤ 1/4 ∧
      ∀ (d : ℕ) (D δ eps esc : ℝ), 0 < d → 1 ≤ D → 0 < δ → δ ≤ 1 →
        0 < eps → eps ≤ eps₀ →
        ∀ (out : Field d → Measure (Euc d)), (∀ s, IsProbabilityMeasure (out s)) →
          (∀ I : Input d D δ esc,
            I ∈ Ambiguity.Revised.commonApproxScoreClass d D δ esc CLip →
            klDiv I.target (out I.field) ≤ ENNReal.ofReal (eps^2)) →
          esc^2 ≤ CScore*eps^2/RevisedPadding.paperAccuracyLog d δ eps := by
  obtain ⟨M,hM,hχ⟩ := Dense.exists_bound_deriv_cutoff
  refine ⟨Ambiguity.Revised.accuracyCoefficient M,Ambiguity.Revised.commonClassCoefficient M,
    Ambiguity.Revised.allowedAccuracy,Ambiguity.Revised.accuracyCoefficient_pos M,
    Ambiguity.Revised.commonClassCoefficient_pos hM,Ambiguity.Revised.allowedAccuracy_pos,
    (min_le_left _ _).trans (by norm_num),?_⟩
  intro d D δ eps esc hd hD hδ hδ1 he he₀ out hProb hAcc
  by_contra! hbad
  have hbad' : Ambiguity.Revised.accuracyCoefficient M * eps^2 /
      Ambiguity.Revised.targetRarity d δ eps ≤ esc^2 := hbad.le
  obtain ⟨s,_,_,hobs⟩ := Ambiguity.Revised.entire_common_score_obstruction
    (esc := esc) hd hD hδ hδ1 he he₀ hM hχ hbad'
  obtain ⟨I,hs,hclass,_,hKL⟩ := hobs (out s) (hProb s)
  exact (not_lt_of_ge (by simpa only [hs] using hAcc I hclass)) hKL

/-- Published Theorem 5.4, including zero score error and the exact
approximate-score Lipschitz class. -/
alias published_theorem_5_4 := RevisedPadding.revised_theorem_5_4

/-- The finite actual budget consequence below equation (5.5). -/
alias published_theorem_5_4_budget := RevisedPadding.revised_actual_finite_budget_risk

/-- Published Theorem 6.1 on an arbitrary larger class, including the
unrestricted class and the approximate-score regularity class. -/
alias published_theorem_6_1 := RevisedPadding.intrinsic_forward_paper

/-- Theorem 6.1 with simultaneous score regularity: the literal remainder. -/
alias published_theorem_6_1_both_scores := RevisedPadding.intrinsic_query_both_kl

/-- Theorem 6.1 with simultaneous score regularity at inverse-polynomial
tolerance: the exponential remainder is absorbed. -/
alias published_theorem_6_1_both_scores_polynomial := RevisedPadding.intrinsic_query_both_kl_polynomial

/-- The constant floor in Theorem 6.1 uses true point targets, even at zero
score error and for the smallest intrinsic cap. It applies on the same
selected class for either KL direction. -/
theorem published_theorem_6_1_constant {d : ℕ} {D δ esc C ε : ℝ}
    (hd : 0 < d) (hD : 1 ≤ D) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hC : 1 ≤ C)
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
    (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Set (Input d D δ esc))
    (hClass : RevisedPadding.intrinsicBothScoresClass d D δ esc C ⊆ S)
    (hTerm : positiveTerminatesOn A μ S) (he : 0 ≤ ε) (he16 : ε ≤ 1/16)
    (hKL : positiveForwardKLOn A μ S ≤ ENNReal.ofReal (ε^2) ∨
      positiveReverseKLOn A μ S ≤ ENNReal.ofReal (ε^2)) :
    ENNReal.ofReal (1/4) ≤ positiveCountOn A μ S := by
  have hPoint (v : Euc d) : SpatialLipschitzOn δ (C*D/δ) (pointField v) := by
    intro t ht x y
    have ht0 : 0 < t := hδ.trans_le ht
    have hCD : 1 ≤ C*D := hC.trans (le_mul_of_one_le_right (zero_le_one.trans hC) hD)
    have hle : t⁻¹ ≤ C*D/δ := by
      rw [← one_div]
      exact (div_le_div_of_nonneg_left zero_le_one hδ ht).trans
        (div_le_div_of_nonneg_right hCD hδ.le)
    unfold pointField
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr ht0.le)]
    have hdiff : (v-x)-(v-y) = -(x-y) := by abel
    rw [hdiff,norm_neg]
    exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  have hmem (b : Bool) : literalSignInput (esc := esc) hd hD hδ hδ1 b ∈ S := by
    apply hClass
    refine ⟨⟨isSmoothField_pointField _,hPoint _⟩,?_⟩
    intro t ht x y
    change ‖exactScore (Measure.dirac (literalSignPoint hd δ b)) t x -
      exactScore (Measure.dirac (literalSignPoint hd δ b)) t y‖ ≤ _
    rw [exactScore_dirac (hδ.trans_le ht)]
    exact hPoint (literalSignPoint hd δ b) t ht x y
  have hs : 1 ≤ Real.sqrt (2:ℝ) :=
    (Real.le_sqrt zero_le_one (by norm_num : (0:ℝ) ≤ 2)).2 (by norm_num)
  exact revised_first_query_kl A μ hd hD hδ hδ1 hmem hTerm he
    (he16.trans (by linarith)) hKL

/-- Published Corollary 6.2 in the positive-query optimum model. This reuses
the independently checked earlier attainable upper-bound programs. -/
alias published_corollary_6_2 := RevisedPadding.positive_query_tradeoff_paper

/-- Published Section 6.3, with the calibrated amplification (B) and the
actual same-class worst-case count of the supplied algorithm. -/
alias published_section_6_3 := RevisedPadding.robustness_paper

end DiffusionLower.Published20261204
