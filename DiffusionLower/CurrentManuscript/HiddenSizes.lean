import DiffusionLower.CurrentManuscript.DyadicWindowCount
import DiffusionLower.SquareRoot.RevisedHidden

/-! Literal dyadic hidden-size experiment of Appendix O. The count includes
the index zero, so the smallest candidate is the one-word codebook.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators

namespace DiffusionLower.CurrentManuscript
open SquareRoot.Revised

def currentSizeCount (d : ℕ) (κ : ℝ) : ℕ := 1 + ⌊κ * d / Real.log 2⌋₊

abbrev DyadicHidden (d N : ℕ) := Σ j : Fin N, Cloud d (2 ^ (j : ℕ))

def dyadicHiddenLaw (d N : ℕ) : Measure (DyadicHidden d N) :=
  ∑ j : Fin N, ENNReal.ofReal ((N : ℝ)⁻¹) •
    (cloudLaw d (2 ^ (j : ℕ))).map (fun S => (⟨j, S⟩ : DyadicHidden d N))

theorem currentSizeCount_pos (d : ℕ) (κ : ℝ) : 0 < currentSizeCount d κ := by
  unfold currentSizeCount
  omega

theorem currentSizeCount_lower {d : ℕ} {κ : ℝ} (_hκ : 0 ≤ κ) :
    κ * d / Real.log 2 ≤ (currentSizeCount d κ : ℝ) := by
  have h : κ * d / Real.log 2 < ⌊κ * d / Real.log 2⌋₊ + 1 :=
    Nat.lt_floor_add_one _
  simpa only [currentSizeCount, Nat.cast_add, Nat.cast_one, add_comm] using h.le

theorem current_size_cap {d : ℕ} {κ : ℝ} (hκ : 0 ≤ κ)
    (j : Fin (currentSizeCount d κ)) : ((2 : ℝ) ^ (j : ℕ)) ≤ Real.exp (κ * d) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hj : (j : ℕ) ≤ ⌊κ * d / Real.log 2⌋₊ := by
    have h := j.isLt
    unfold currentSizeCount at h
    omega
  have hjR : (j : ℝ) ≤ κ * d / Real.log 2 :=
    (Nat.cast_le.mpr hj).trans (Nat.floor_le (by positivity))
  have hm := (le_div_iff₀ hlog).mp hjR
  have he : (2 : ℝ) ^ (j : ℕ) = Real.exp ((j : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  rw [he]
  exact Real.exp_le_exp.mpr hm

theorem isProbabilityMeasure_dyadicHiddenLaw {d N : ℕ} (hd : 1 ≤ d) (hN : 0 < N) :
    IsProbabilityMeasure (dyadicHiddenLaw d N) := by
  have hp (j : Fin N) : IsProbabilityMeasure
      ((cloudLaw d (2 ^ (j : ℕ))).map (fun S => (⟨j, S⟩ : DyadicHidden d N))) := by
    let := isProbabilityMeasure_cloudLaw (N := 2 ^ (j : ℕ)) hd
    have hmeas : Measurable (fun S : Cloud d (2 ^ (j : ℕ)) => (⟨j, S⟩ : DyadicHidden d N)) :=
      SquareRoot.measurable_sigma_mk j
    exact (Measure.isProbabilityMeasure_map_iff (μ := cloudLaw d (2 ^ (j : ℕ))) hmeas.aemeasurable).mpr inferInstance
  constructor
  simp only [dyadicHiddenLaw, Measure.finsetSum_apply, Measure.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg N)),
    SquareRoot.sum_empiricalWeight hN, ENNReal.ofReal_one]

theorem dyadicHiddenLaw_real_apply {d N : ℕ} (hd : 1 ≤ d)
    {E : Set (DyadicHidden d N)} (hE : MeasurableSet E) :
    (dyadicHiddenLaw d N).real E = ∑ j : Fin N, (N : ℝ)⁻¹ *
      (cloudLaw d (2 ^ (j : ℕ))).real {S | (⟨j, S⟩ : DyadicHidden d N) ∈ E} := by
  have hp (j : Fin N) := isProbabilityMeasure_cloudLaw (N := 2 ^ (j : ℕ)) hd
  simp only [Measure.real, dyadicHiddenLaw, Measure.finsetSum_apply, Measure.smul_apply,
    smul_eq_mul, Measure.map_apply (SquareRoot.measurable_sigma_mk _) hE]
  rw [ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr (Nat.cast_nonneg N))]
  rfl

def selectDyadicCloud {d N : ℕ} (j : Fin N) (h : DyadicHidden d N) : Cloud d (2 ^ (j : ℕ)) :=
  if he : h.1 = j then he ▸ h.2 else zeroCloud d (2 ^ (j : ℕ))

theorem measurable_selectDyadicCloud {d N : ℕ} (j : Fin N) : Measurable (selectDyadicCloud (d := d) j) := by
  apply SquareRoot.measurable_sigma_elim
  intro i
  by_cases hi : i = j
  · subst i
    convert (measurable_id : Measurable (fun S : Cloud d (2 ^ (j : ℕ)) => S)) using 1
    funext S
    simp [selectDyadicCloud]
  · simpa only [selectDyadicCloud, hi, dite_false] using
      (measurable_const : Measurable (fun _ : Cloud d (2 ^ (i : ℕ)) => zeroCloud d (2 ^ (j : ℕ))))

theorem measurable_dyadic_joint {d N : ℕ} {Q B : Type*} [MeasurableSpace Q]
    [NormedAddCommGroup B] [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology B]
    (f : ∀ j : Fin N, Cloud d (2 ^ (j : ℕ)) → Q → B)
    (hf : ∀ j : Fin N, Measurable (fun p : Cloud d (2 ^ (j : ℕ)) × Q => f j p.1 p.2)) :
    Measurable (fun p : DyadicHidden d N × Q => f p.1.1 p.1.2 p.2) := by
  classical
  have hi : Measurable (fun h : DyadicHidden d N => h.1) :=
    SquareRoot.measurable_sigma_elim (fun _ => measurable_const)
  have he : (fun p : DyadicHidden d N × Q => f p.1.1 p.1.2 p.2) =
      fun p => ∑ j : Fin N, if p.1.1 = j then f j (selectDyadicCloud j p.1) p.2 else 0 := by
    funext p
    symm
    rw [Finset.sum_eq_single p.1.1]
    · simp [selectDyadicCloud]
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  rw [he]
  apply Finset.measurable_sum
  intro j _
  exact Measurable.ite (measurableSet_eq_fun (hi.comp measurable_fst) measurable_const)
    ((hf j).comp (((measurable_selectDyadicCloud j).comp measurable_fst).prodMk measurable_snd))
    measurable_const

def dyadicHiddenOracle {d N : ℕ} (h : DyadicHidden d N) (esc : ℝ) : Field d :=
  pointwiseOracle h.2 esc

theorem measurable_dyadicHiddenOracle {d N : ℕ} (hd : 1 ≤ d) (esc : ℝ) :
    Measurable (fun p : DyadicHidden d N × Query d => dyadicHiddenOracle p.1 esc p.2.1 p.2.2) :=
  measurable_dyadic_joint
    (fun j (S : Cloud d (2 ^ (j : ℕ))) (q : Query d) => pointwiseOracle S esc q.1 q.2)
    (fun j => measurable_pointwiseOracle hd (2 ^ (j : ℕ)) esc)

theorem dyadicHiddenLaw_difference_probability {d N : ℕ} (hd : 1 ≤ d) (hN : 0 < N)
    {t esc : ℝ} (ht : 0 < t) (he : 0 < esc) (he1 : esc ≤ 1) (x : Euc d) :
    (dyadicHiddenLaw d N).real {h | dyadicHiddenOracle h esc t x ≠ referenceField d t x} ≤
      min 1 (((1 + 2 / Real.log 2) * currentWindowWidth d esc) / N) := by
  let := isProbabilityMeasure_dyadicHiddenLaw hd hN
  have hquery : Measurable (fun _ : DyadicHidden d N => ((t, x) : Query d)) := measurable_const
  have hmeas : Measurable (fun h : DyadicHidden d N => dyadicHiddenOracle h esc t x) :=
    (measurable_dyadicHiddenOracle hd esc).comp (measurable_id.prodMk hquery)
  have hE : MeasurableSet {h : DyadicHidden d N |
      dyadicHiddenOracle h esc t x ≠ referenceField d t x} :=
    (measurableSet_eq_fun hmeas measurable_const).compl
  apply le_min measureReal_le_one
  rw [dyadicHiddenLaw_real_apply hd hE]
  change (∑ j : Fin N, (N : ℝ)⁻¹ * dyadicReplyProbability d esc t x j) ≤ _
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (dyadicReplyProbability d esc t x)]
  have hh := mul_le_mul_of_nonneg_left (actual_dyadic_probability_sum hd N ht he he1 x)
    (inv_nonneg.mpr (Nat.cast_nonneg N))
  exact hh.trans_eq (by ring)

theorem current_window_fraction_bound {d : ℕ} (hd : 1 ≤ d) {κ esc : ℝ}
    (hκ : 0 < κ) (he : 0 < esc) (he1 : esc ≤ 1) :
    min 1 (((1 + 2 / Real.log 2) * currentWindowWidth d esc) / currentSizeCount d κ) ≤
      (1 + 1024 * (Real.log 2 + 2) / κ) * Real.sqrt (currentScoreLog esc / d) := by
  let L := currentScoreLog esc
  let r := Real.sqrt (L / d)
  let n := (currentSizeCount d κ : ℝ)
  let B := 1 + 2 / Real.log 2
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hn : 0 < n := by
    dsimp only [n]
    exact_mod_cast currentSizeCount_pos d κ
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB : 0 < B := by dsimp only [B]; positivity
  have hL : 1 ≤ L := (current_window_reserves hd he he1).1
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = L / d := Real.sq_sqrt (by positivity)
  have hnκ : κ * d ≤ n * Real.log 2 :=
    (div_le_iff₀ hlog).mp (currentSizeCount_lower hκ.le)
  by_cases hLd : L ≤ d
  · have hS : Real.sqrt ((d : ℝ) * L) = r * d := by
      apply (Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).2
      have hh := (eq_div_iff hd0.ne').mp hr2
      nlinarith
    have hLr : L ≤ r * d := by
      have hh := (eq_div_iff hd0.ne').mp hr2
      nlinarith [sq_nonneg (L - r * d)]
    have hw : currentWindowWidth d esc ≤ 1024 * r * d := by
      change 512 * (Real.sqrt ((d : ℝ) * L) + L) ≤ _
      rw [hS]
      linarith
    have hfrac : B * currentWindowWidth d esc / n ≤ (1024 * B * Real.log 2 / κ) * r := by
      apply (div_le_iff₀ hn).2
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
      apply (le_div_iff₀ hκ).2
      have hscale := mul_le_mul_of_nonneg_left hnκ (show 0 ≤ 1024 * B * r by positivity)
      have hscaleW := mul_le_mul_of_nonneg_left hw (show 0 ≤ B * κ by positivity)
      nlinarith
    apply (min_le_right 1 _).trans (hfrac.trans ?_)
    have heq : 1024 * B * Real.log 2 / κ = 1024 * (Real.log 2 + 2) / κ := by
      dsimp only [B]
      field_simp
    rw [heq]
    nlinarith
  · have hratio : 1 ≤ L / d := (le_div_iff₀ hd0).2 (by linarith)
    have hr1 : 1 ≤ r := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hratio
    apply (min_le_left 1 _).trans
    have hcoef : 1 ≤ 1 + 1024 * (Real.log 2 + 2) / κ := by
      have hh : 0 ≤ 1024 * (Real.log 2 + 2) / κ := by positivity
      linarith
    nlinarith

theorem current_hidden_revelation_rate {d : ℕ} (hd : 1 ≤ d) {κ t esc : ℝ}
    (hκ : 0 < κ) (ht : 0 < t) (he : 0 < esc) (he1 : esc ≤ 1) (x : Euc d) :
    (dyadicHiddenLaw d (currentSizeCount d κ)).real
      {h | dyadicHiddenOracle h esc t x ≠ referenceField d t x} ≤
      (1 + 1024 * (Real.log 2 + 2) / κ) * Real.sqrt (currentScoreLog esc / d) :=
  (dyadicHiddenLaw_difference_probability hd (currentSizeCount_pos d κ) ht he he1 x).trans
    (current_window_fraction_bound hd hκ he he1)

end DiffusionLower.CurrentManuscript
