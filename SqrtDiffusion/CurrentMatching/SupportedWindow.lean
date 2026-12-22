import DiffusionLower.CurrentManuscript.WindowQuery
import DiffusionLower.CurrentManuscript.SupportWitnesses

/-! The same actual window proof needs only its bounded-support witnesses. -/
noncomputable section
open MeasureTheory SqrtDiffusion
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript
open SquareRoot.Revised Cloud.Revised

theorem currentReferenceInput_fitsBall {d : ℕ} (hd : 1 ≤ d) {esc : ℝ} (he : 0 ≤ esc) :
    RevisedPadding.fitsBall (currentReferenceInput hd he) := by
  change ∀ᵐ y ∂Cloud.Revised.reference d, ‖y‖ ≤ Real.sqrt (1*(d:ℝ))
  simpa only [one_mul] using Cloud.Revised.ae_norm_reference_le d

theorem supported_window_unit_query_lower {d : ℕ} (hd : 1 ≤ d) {esc κ M : ℝ}
    (he : 0 < esc) (he1 : esc ≤ 1) (hκ : 0 < κ) (hM : 0 ≤ M)
    (hχ : ∀ z, |deriv Dense.cutoff z| ≤ M)
    (hMiss : Real.exp (-recognitionMissRate * d) ≤ 1 / 1000)
    (hHit : 2 * Real.exp (-(falseHitRate - κ) * d) ≤ 1 / 1000)
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
    (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Set (Input d d 1 esc))
    (hClass : (allTimePointwiseBothScoresClass d d 1 esc (13 + 32 * M) ∩ {I | RevisedPadding.fitsBall I}) ⊆ S)
    (hterm : positiveTerminatesOn A μ S) (hacc : positiveTVOn A μ S ≤ 49 / 100) :
    ENNReal.ofReal ((1 / (1000 * currentRevelationConstant κ)) *
      Real.sqrt ((d : ℝ) / currentScoreLog esc)) ≤ positiveCountOn A μ S := by
  let N := currentSizeCount d κ
  let ν := dyadicHiddenLaw d N
  let := isProbabilityMeasure_dyadicHiddenLaw hd (currentSizeCount_pos d κ)
  let I : DyadicHidden d N → S := fun h => ⟨dyadicHiddenInput hd he h,
    hClass ⟨⟨currentCodebookInput_pointwise hd (by positivity) h.2 he,
      currentCodebookInput_both hd (by positivity) h.2 he hM hχ le_rfl⟩,
      currentCodebookInput_fitsBall hd (by positivity) h.2 he⟩⟩
  let J : S := ⟨currentReferenceInput hd he.le, hClass
    ⟨⟨currentReferenceInput_pointwise hd he.le,
      currentReferenceInput_both hd he.le (by linarith)⟩,currentReferenceInput_fitsBall hd he.le⟩⟩
  let W := fun h => {q : PositiveQuery d | (I h).val.positiveOracle q ≠ J.val.positiveOracle q}
  let Γ := fun h : DyadicHidden d N => dyadicPrivateSet h
  let L := currentScoreLog esc
  let C := currentRevelationConstant κ
  let R := C * Real.sqrt (L / d)
  let q := (1 / (1000 * C)) * Real.sqrt ((d : ℝ) / L)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC : 0 < C := by dsimp only [C, currentRevelationConstant]; positivity
  have hL : 0 < L := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
    (current_window_reserves hd he he1).1
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hproduct : R * q = 1 / 1000 := by
    have hroot : Real.sqrt (L / d) * Real.sqrt ((d : ℝ) / L) = 1 := by
      rw [← Real.sqrt_mul (by positivity : 0 ≤ L / d)]
      have hh : L / d * ((d : ℝ) / L) = 1 := by field_simp
      rw [hh, Real.sqrt_one]
    dsimp only [R, q]
    calc
      _ = (1 / 1000) * (Real.sqrt (L / d) * Real.sqrt ((d : ℝ) / L)) := by field_simp
      _ = _ := by rw [hroot, mul_one]
  have hI : Measurable (fun p : DyadicHidden d N × PositiveQuery d => (I p.1).val.positiveOracle p.2) := by
    change Measurable (fun p : DyadicHidden d N × PositiveQuery d =>
      dyadicHiddenOracle p.1 esc p.2.val.1 p.2.val.2)
    exact (measurable_dyadicHiddenOracle hd esc).comp
      (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd))
  have hW : MeasurableSet {p : DyadicHidden d N × PositiveQuery d | p.2 ∈ W p.1} :=
    (measurableSet_eq_fun hI (J.val.measurable_positiveOracle.comp measurable_snd)).compl
  have hΓ : MeasurableSet {p : DyadicHidden d N × Euc d | p.2 ∈ Γ p.1} :=
    measurableSet_joint_dyadicPrivateSet d N
  have hagree (h : DyadicHidden d N) (z : PositiveQuery d) (hz : z ∉ W h) :
      (I h).val.positiveOracle z = J.val.positiveOracle z := not_ne_iff.mp hz
  have hρ (z : PositiveQuery d) : ν {h | z ∈ W h} ≤ ENNReal.ofReal R := by
    change dyadicHiddenLaw d N {h | dyadicHiddenOracle h esc z.val.1 z.val.2 ≠
      referenceField d z.val.1 z.val.2} ≤ _
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal (current_hidden_revelation_rate hd hκ z.property he he1 z.val.2)
  have hu (x : Euc d) : ν {h | x ∈ Γ h} ≤ ENNReal.ofReal (1 / 1000) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal ((dyadicHiddenLaw_private_hit hd hκ.le x).trans hHit)
  have ha (h : DyadicHidden d N) : (999 / 2000 : ℝ) ≤ (I h).val.target.real (Γ h) := by
    have hh := dyadic_private_mass_sharp hd h
    have hconst : (999 / 2000 : ℝ) ≤ (1 - Real.exp (-recognitionMissRate * d)) / 2 := by linarith
    have hle := (ENNReal.ofReal_le_ofReal hconst).trans hh
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hle
  by_contra! hsmall
  have hcap : ENNReal.ofReal R * A.expectedCount J.val.positiveOracle μ + ENNReal.ofReal (1 / 1000) ≤
      ENNReal.ofReal (1 / 500) := by
    have hreference := (positive_expectedCount_le_countOn A μ S J).trans hsmall.le
    calc
      _ ≤ ENNReal.ofReal R * ENNReal.ofReal q + ENNReal.ofReal (1 / 1000) :=
        add_le_add (mul_le_mul' le_rfl hreference) le_rfl
      _ = _ := by
        rw [← ENNReal.ofReal_mul hR, ← ENNReal.ofReal_add (mul_nonneg hR hq) (by norm_num)]
        congr 1
        rw [hproduct]
        norm_num
  obtain ⟨h, htv⟩ := A.reference_tv J.val.measurable_positiveOracle hI hW hΓ hagree hρ hu
    (hterm J) (fun h => (I h).val.target) (b := 1 / 500) (by norm_num) ha hcap
  have hupper := (positive_tv_le_on A μ S (I h)).trans hacc
  change (999 / 2000 : ℝ) - 1 / 500 ≤
    totalVariationDistance (I h).val.target (positiveOutput A μ (I h).val) at htv
  linarith

private theorem exp_negative_mul_bound {a K d : ℝ} (ha : 0 < a) (hK : 0 < K)
    (hd : K / a ≤ d) : Real.exp (-a * d) ≤ 1 / K := by
  have hAd := (div_le_iff₀ ha).mp hd
  have hExp : K ≤ Real.exp (a * d) := by
    have hh := Real.add_one_le_exp (a * d)
    nlinarith
  rw [neg_mul, Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le hK hExp

universe u

/-- The sharpened unit-terminal lower bound with one absolute threshold and
one absolute paired-score coefficient chosen before all public parameters. -/
theorem supported_window_unit_query_allTime :
    ∃ d₀ : ℕ, ∃ c C : ℝ, 1 ≤ d₀ ∧ 0 < c ∧ 1 ≤ C ∧
      ∀ (d : ℕ) (esc : ℝ), d₀ ≤ d → 0 < esc → esc ≤ 1 →
      ∀ (Ω : Type u) [MeasurableSpace Ω]
        (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
        (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Set (Input d d 1 esc)),
        (allTimePointwiseBothScoresClass d d 1 esc C ∩ {I | RevisedPadding.fitsBall I}) ⊆ S →
        positiveTerminatesOn A μ S → positiveTVOn A μ S ≤ 49 / 100 →
        ENNReal.ofReal (c * Real.sqrt ((d : ℝ) / currentScoreLog esc)) ≤
          positiveCountOn A μ S := by
  obtain ⟨M, hM, hχ⟩ := Dense.exists_bound_deriv_cutoff
  let κ := falseHitRate / 2
  have hκ : 0 < κ := div_pos falseHitRate_pos (by norm_num)
  have hr : 0 < falseHitRate - κ := by dsimp only [κ]; linarith [falseHitRate_pos]
  have hmiss : 0 < recognitionMissRate := by
    have hs : Real.sqrt 2 < Real.sqrt 3 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact div_pos (sq_pos_of_pos (sub_pos.mpr hs)) (by norm_num)
  let R := max (1000 / recognitionMissRate) (2000 / (falseHitRate - κ))
  obtain ⟨n, hn⟩ := exists_nat_ge R
  let d₀ := max 1 n
  let C := 13 + 32 * M
  let c := 1 / (1000 * currentRevelationConstant κ)
  have hc : 0 < c := by
    dsimp only [c, currentRevelationConstant]
    have hh : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  refine ⟨d₀, c, C, le_max_left _ _, hc, by dsimp only [C]; linarith, ?_⟩
  intro d esc hd he he1 Ω _ A μ _ S hClass hterm hacc
  have hd1 : 1 ≤ d := (le_max_left 1 n).trans hd
  have hnd : n ≤ d := (le_max_right 1 n).trans hd
  have hRd : R ≤ (d : ℝ) := hn.trans (Nat.cast_le.mpr hnd)
  have hMiss := exp_negative_mul_bound hmiss (by norm_num : (0 : ℝ) < 1000)
    ((le_max_left _ _).trans hRd)
  have hHit' := exp_negative_mul_bound hr (by norm_num : (0 : ℝ) < 2000)
    ((le_max_right _ _).trans hRd)
  have hHit : 2 * Real.exp (-(falseHitRate - κ) * d) ≤ 1 / 1000 := by linarith
  exact supported_window_unit_query_lower hd1 he he1 hκ hM hχ hMiss hHit A μ S hClass hterm hacc

end DiffusionLower.CurrentManuscript
