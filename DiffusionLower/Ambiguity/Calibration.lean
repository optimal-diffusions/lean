import DiffusionLower.Ambiguity.Parameters

/-! # Scalar calibration for the actual common-score construction

These are arithmetic suppliers. The final source theorem must apply them to
proved score-energy and separation theorems for actual admissible priors.
-/

namespace DiffusionLower.Ambiguity

/-- The bias selected from the advertised score tolerance. -/
noncomputable def calibratedTilt (k esc n β : ℝ) : ℝ :=
  k * min 1 (esc * Real.sqrt (n / β))

 theorem calibratedTilt_nonneg {k esc n β : ℝ} (hk : 0 ≤ k) (he : 0 ≤ esc) :
    0 ≤ calibratedTilt k esc n β := by
  unfold calibratedTilt
  positivity

 theorem calibratedTilt_le_half {k esc n β : ℝ} (hk : 0 ≤ k) (hkhalf : k ≤ 1 / 2) :
    calibratedTilt k esc n β ≤ 1 / 2 := by
  unfold calibratedTilt
  exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hk).trans (by simpa using hkhalf)

@[simp] theorem calibratedTilt_zero (k n β : ℝ) : calibratedTilt k 0 n β = 0 := by
  simp [calibratedTilt]

 theorem calibratedTilt_sq_mass {k esc n β : ℝ} (he : 0 ≤ esc) (hn : 0 ≤ n) (hβ : 0 < β) :
    calibratedTilt k esc n β ^ 2 * β = k ^ 2 * min β (esc ^ 2 * n) := by
  let q := esc * Real.sqrt (n / β)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hs : q ^ 2 * β = esc ^ 2 * n := by
    dsimp [q]
    rw [mul_pow, Real.sq_sqrt (div_nonneg hn hβ.le)]
    field_simp
  by_cases h : q ≤ 1
  · have hmass : esc ^ 2 * n ≤ β := by
      have hq2 : q ^ 2 ≤ 1 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hq2 hβ.le]
    change (k * min 1 q) ^ 2 * β = _
    rw [min_eq_right h, min_eq_right hmass, mul_pow]
    nlinarith [congrArg (k ^ 2 * ·) hs]
  · have hmass : β ≤ esc ^ 2 * n := by
      have hq2 : 1 ≤ q ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hq2 hβ.le]
    change (k * min 1 q) ^ 2 * β = _
    rw [min_eq_left (by linarith), min_eq_left hmass]
    ring

/-- A universal score coefficient always admits an absolute positive bias
coefficient. The choice depends only on that universal coefficient. -/
 theorem exists_calibration_coefficient {C : ℝ} (hC : 0 ≤ C) :
    ∃ k : ℝ, 0 < k ∧ k ≤ 1 / 2 ∧ C * k ^ 2 ≤ 1 := by
  refine ⟨1 / (2 * (1 + C)), by positivity, ?_, ?_⟩
  · have hden : (2 : ℝ) ≤ 2 * (1 + C) := by linarith
    have h := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 2) hden
    linarith
  · have hp : 0 < 2 * (1 + C) := by positivity
    rw [div_pow, one_pow, mul_one_div]
    apply (div_le_iff₀ (pow_pos hp 2)).mpr
    nlinarith [sq_nonneg C]

 theorem calibratedTilt_score_budget {C k esc n β : ℝ} (_hC : 0 ≤ C)
    (hCk : C * k ^ 2 ≤ 1) (he : 0 ≤ esc) (hn : 0 < n) (hβ : 0 < β) :
    C * calibratedTilt k esc n β ^ 2 * β / n ≤ esc ^ 2 := by
  rw [mul_assoc C, calibratedTilt_sq_mass he hn.le hβ]
  have hm : min β (esc ^ 2 * n) ≤ esc ^ 2 * n := min_le_right _ _
  have hnonneg : 0 ≤ min β (esc ^ 2 * n) := le_min hβ.le (by positivity)
  apply (div_le_iff₀ hn).mpr
  calc
    C * (k ^ 2 * min β (esc ^ 2 * n)) = (C * k ^ 2) * min β (esc ^ 2 * n) := by ring
    _ ≤ min β (esc ^ 2 * n) := by nlinarith [mul_le_mul_of_nonneg_right hCk hnonneg]
    _ ≤ _ := hm

/-- The count comparison retains both branches of the rare-component bound. -/
 theorem rare_min_count_comparison {β esc n H : ℝ} (hβ : 0 ≤ β) (_hH : 0 ≤ H)
    (hn : H / 32 ≤ n) : (1 / 32 : ℝ) * min β (esc ^ 2 * H) ≤ min β (esc ^ 2 * n) := by
  apply le_min
  · have hm := min_le_left β (esc ^ 2 * H)
    nlinarith
  · have hm := min_le_right β (esc ^ 2 * H)
    nlinarith [mul_le_mul_of_nonneg_left hn (sq_nonneg esc)]

 theorem calibratedTilt_mass_lower {k esc n H β : ℝ} (he : 0 ≤ esc)
    (hH : 0 ≤ H) (hn : H / 32 ≤ n) (hβ : 0 < β) :
    (k ^ 2 / 32) * min β (esc ^ 2 * H) ≤ calibratedTilt k esc n β ^ 2 * β := by
  have hn0 : 0 ≤ n := by linarith
  rw [calibratedTilt_sq_mass he hn0 hβ]
  have hmin := rare_min_count_comparison (esc := esc) hβ.le hH hn
  nlinarith [mul_le_mul_of_nonneg_left hmin (sq_nonneg k)]

/-- Multiplying the rare mass by K loses at most half the logarithmic scale
under the explicit logarithmic margin used in the necessary-accuracy proof. -/
 theorem ambiguityScale_scaled_mass_ge_half {d : ℕ} {D δ ε K : ℝ}
    (hd : 0 < d) (hδ : 0 < δ) (hε : 0 < ε) (hK : 1 ≤ K)
    (hmargin : 2 * Real.log K ≤ Real.log (d / (δ * ε ^ 2))) :
    ambiguityScale d D δ (ε ^ 2) / 2 ≤ ambiguityScale d D δ (K * ε ^ 2) := by
  have hK0 : 0 < K := by linarith
  have hratio : 0 < (d : ℝ) / (δ * ε ^ 2) := div_pos (by exact_mod_cast hd) (by positivity)
  have hshift : Real.log (d / (δ * (K * ε ^ 2))) =
      Real.log (d / (δ * ε ^ 2)) - Real.log K := by
    rw [show (d : ℝ) / (δ * (K * ε ^ 2)) = ((d : ℝ) / (δ * ε ^ 2)) / K by field_simp]
    exact Real.log_div hratio.ne' hK0.ne'
  unfold ambiguityScale
  split_ifs
  · rw [hshift]
    apply le_min
    · have hm := min_le_left (Real.exp D) (Real.log (d / (δ * ε ^ 2)))
      have hp := Real.exp_pos D
      linarith
    · have hm := min_le_right (Real.exp D) (Real.log (d / (δ * ε ^ 2)))
      linarith
  · rw [hshift]
    linarith

/-- The literal fixed-mass ambiguity parameter H_amb of the source. -/
noncomputable def tvAmbiguityScale (d : ℕ) (D δ : ℝ) : ℝ :=
  if D < d then min (Real.exp D) (Real.log (1 + d / δ)) else Real.log (1 + d / δ)

 theorem tvAmbiguityScale_pos {d : ℕ} {D δ : ℝ} (hd : 0 < d) (hδ : 0 < δ) :
    0 < tvAmbiguityScale d D δ := by
  have hx : 0 < (d : ℝ) / δ := div_pos (by exact_mod_cast hd) hδ
  have hl : 0 < Real.log (1 + d / δ) := Real.log_pos (by linarith)
  unfold tvAmbiguityScale
  split_ifs
  · exact lt_min (Real.exp_pos _) hl
  · exact hl

 theorem fixed_mass_log_comparison {d : ℕ} {δ β : ℝ} (hd : 0 < d)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hβ : 0 < β) (hβhalf : β ≤ 1 / 2) :
    Real.log (1 + d / δ) ≤ Real.log (d / (δ * β)) ∧
      Real.log (d / (δ * β)) ≤
        (1 + Real.log (1 / β) / Real.log 2) * Real.log (1 + d / δ) := by
  let x := (d : ℝ) / δ
  have hx : 0 < x := div_pos (by exact_mod_cast hd) hδ
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hx1 : 1 ≤ x := (le_div_iff₀ hδ).mpr (by simpa using hδ1.trans hd1)
  have hratio : (d : ℝ) / (δ * β) = x / β := by dsimp [x]; field_simp
  have hcompare : 1 + x ≤ x / β := by
    apply (le_div_iff₀ hβ).mpr
    nlinarith [mul_le_mul_of_nonneg_right hβhalf hx.le]
  have hlo : Real.log (1 + x) ≤ Real.log (x / β) := Real.log_le_log (by positivity) hcompare
  have hβ1 : β ≤ 1 := by linarith
  have hB : 0 ≤ Real.log (1 / β) := Real.log_nonneg ((le_div_iff₀ hβ).mpr (by simpa))
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2base : Real.log 2 ≤ Real.log (1 + x) := Real.log_le_log (by norm_num) (by linarith)
  have hlogx : Real.log x ≤ Real.log (1 + x) := Real.log_le_log hx (by linarith)
  have hconstant : Real.log (1 / β) / Real.log 2 * Real.log 2 = Real.log (1 / β) :=
    div_mul_cancel₀ _ h2.ne'
  have hBscale : Real.log (1 / β) ≤ Real.log (1 / β) / Real.log 2 * Real.log (1 + x) := by
    have h := mul_le_mul_of_nonneg_left h2base (div_nonneg hB h2.le)
    linarith
  have hlogratio : Real.log (x / β) = Real.log x + Real.log (1 / β) := by
    rw [Real.log_div hx.ne' hβ.ne', one_div, Real.log_inv]
    ring
  rw [hratio]
  change Real.log (1 + x) ≤ Real.log (x / β) ∧ _
  refine ⟨hlo, ?_⟩
  rw [hlogratio]
  change Real.log x + Real.log (1 / β) ≤ (1 + Real.log (1 / β) / Real.log 2) * Real.log (1 + x)
  nlinarith

 theorem fixed_mass_scale_comparison {d : ℕ} {D δ β : ℝ} (hd : 0 < d)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hβ : 0 < β) (hβhalf : β ≤ 1 / 2) :
    tvAmbiguityScale d D δ ≤ ambiguityScale d D δ β ∧
      ambiguityScale d D δ β ≤
        (1 + Real.log (1 / β) / Real.log 2) * tvAmbiguityScale d D δ := by
  have h := fixed_mass_log_comparison hd hδ hδ1 hβ hβhalf
  have hB : 0 ≤ Real.log (1 / β) := Real.log_nonneg ((le_div_iff₀ hβ).mpr (by linarith))
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC : 1 ≤ 1 + Real.log (1 / β) / Real.log 2 := by linarith [div_nonneg hB h2.le]
  unfold tvAmbiguityScale ambiguityScale
  split_ifs
  · refine ⟨min_le_min le_rfl h.1, ?_⟩
    rw [mul_min_of_nonneg _ _ (by linarith : 0 ≤ 1 + Real.log (1 / β) / Real.log 2)]
    apply min_le_min _ h.2
    nlinarith [mul_le_mul_of_nonneg_right hC (Real.exp_pos D).le]
  · exact h

 theorem tvAmbiguityScale_le_three {d : ℕ} {D δ : ℝ} (hDd : D < d) (hD : D ≤ Real.log 3) :
    tvAmbiguityScale d D δ ≤ 3 := by
  unfold tvAmbiguityScale
  simp only [hDd, ite_true]
  exact (min_le_left _ _).trans ((Real.exp_le_exp.mpr hD).trans_eq (Real.exp_log (by norm_num)))

/-- A single positive accuracy threshold supplies both source margins for
beta=K*epsilon², uniformly over every ambient dimension and noise variance. -/
 theorem exists_rare_accuracy_threshold {K β0 : ℝ} (hK : 1 ≤ K) (hβ0 : 0 < β0) :
    ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ (d : ℕ) (δ ε : ℝ), 0 < d → 0 < δ → δ ≤ 1 →
      0 < ε → ε ≤ ε0 → K * ε ^ 2 ≤ β0 ∧
        2 * Real.log K ≤ Real.log (d / (δ * ε ^ 2)) := by
  have hK0 : 0 < K := by linarith
  refine ⟨min (Real.sqrt (β0 / K)) (1 / K), lt_min (Real.sqrt_pos.mpr (div_pos hβ0 hK0)) (by positivity), ?_⟩
  intro d δ ε hd hδ hδ1 hε hε0
  have heps : ε ≤ Real.sqrt (β0 / K) := hε0.trans (min_le_left _ _)
  have hepsK : ε ≤ 1 / K := hε0.trans (min_le_right _ _)
  have hs : ε ^ 2 ≤ β0 / K := by
    have hsq := Real.sq_sqrt (div_nonneg hβ0.le hK0.le)
    nlinarith [Real.sqrt_nonneg (β0 / K)]
  have hmass : K * ε ^ 2 ≤ β0 := by
    have h := mul_le_mul_of_nonneg_left hs hK0.le
    have hc : K * (β0 / K) = β0 := by field_simp
    linarith
  have hKe : K * ε ≤ 1 := by
    have h := (le_div_iff₀ hK0).mp hepsK
    nlinarith
  have hKe2 : K ^ 2 * ε ^ 2 ≤ 1 := by
    simpa only [mul_pow, one_pow] using pow_le_pow_left₀ (by positivity : 0 ≤ K * ε) hKe 2
  have hδeps := mul_le_mul_of_nonneg_right hδ1 (sq_nonneg ε)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hratio : K ^ 2 ≤ (d : ℝ) / (δ * ε ^ 2) := by
    apply (le_div_iff₀ (by positivity : 0 < δ * ε ^ 2)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hδeps (sq_nonneg K)]
  refine ⟨hmass, ?_⟩
  have hlog := Real.log_le_log (by positivity : 0 < K ^ 2) hratio
  simpa only [Real.log_pow, Nat.cast_ofNat] using hlog

/-- Scalar conclusion of the two branches after the actual uniform-risk
lower bound has been proved and an accuracy upper bound is imposed. -/
 theorem necessary_score_accuracy {c K ε esc H Hscaled : ℝ}
    (hc : 0 < c) (hK : 1 < c * K) (hε : 0 < ε) (he : 0 ≤ esc) (hH : 0 < H)
    (hscale : H / 2 ≤ Hscaled)
    (hrisk : c * min (K * ε ^ 2) (esc ^ 2 * Hscaled) ≤ ε ^ 2) :
    esc ≤ Real.sqrt (2 / c) * ε / Real.sqrt H := by
  have hfirst : ε ^ 2 < c * (K * ε ^ 2) := by
    nlinarith [mul_lt_mul_of_pos_right hK (sq_pos_of_pos hε)]
  have hsecond : c * (esc ^ 2 * Hscaled) ≤ ε ^ 2 := by
    by_contra h
    have hboth : ε ^ 2 / c < min (K * ε ^ 2) (esc ^ 2 * Hscaled) := by
      apply lt_min
      · apply (div_lt_iff₀ hc).mpr
        nlinarith
      · apply (div_lt_iff₀ hc).mpr
        linarith
    have hmul := mul_lt_mul_of_pos_left hboth hc
    have heq : c * (ε ^ 2 / c) = ε ^ 2 := by field_simp
    linarith
  have hprod : c * esc ^ 2 * H ≤ 2 * ε ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hscale (mul_nonneg hc.le (sq_nonneg esc))]
  have hsH : 0 < Real.sqrt H := Real.sqrt_pos.mpr hH
  have hsC : 0 ≤ Real.sqrt (2 / c) := Real.sqrt_nonneg _
  have hsqH := Real.sq_sqrt hH.le
  have hsqC := Real.sq_sqrt (by positivity : 0 ≤ 2 / c)
  apply (le_div_iff₀ hsH).mpr
  have hcprod : c * (esc * Real.sqrt H) ^ 2 ≤ c * (Real.sqrt (2 / c) * ε) ^ 2 := by
    have heq : c * (2 / c) = 2 := by field_simp
    rw [mul_pow, mul_pow, hsqH, hsqC]
    calc
      _ ≤ 2 * ε ^ 2 := by nlinarith [hprod]
      _ = _ := by rw [← mul_assoc, heq]
  have hl : 0 ≤ esc * Real.sqrt H := by positivity
  have hr : 0 ≤ Real.sqrt (2 / c) * ε := by positivity
  exact (sq_le_sq₀ hl hr).mp (le_of_mul_le_mul_left hcprod hc)

 theorem min_one_product_lower {q x : ℝ} (hq : 0 ≤ q) (hx : 0 ≤ x) :
    min 1 q * min 1 x ≤ min 1 (q * x) := by
  apply le_min
  · have hq0 : 0 ≤ min 1 q := le_min (by norm_num) hq
    have hx0 : 0 ≤ min 1 x := le_min (by norm_num) hx
    have h := mul_le_mul (min_le_left 1 q) (min_le_left 1 x) hx0 (by norm_num : (0 : ℝ) ≤ 1)
    simpa using h
  · exact mul_le_mul (min_le_right 1 q) (min_le_right 1 x) (le_min (by norm_num) hx) hq

 theorem min_one_product_upper {q x K : ℝ} (hx : 0 ≤ x) (hK : 1 ≤ K) (hq : q ≤ K) :
    min 1 (x * q) ≤ K * min 1 x := by
  by_cases h : x ≤ 1
  · rw [min_eq_right h]
    exact (min_le_right _ _).trans (by nlinarith)
  · rw [min_eq_left (show 1 ≤ x by linarith)]
    exact (min_le_left _ _).trans (by simpa using hK)

 theorem min_sqrt_sq {esc H : ℝ} (he : 0 ≤ esc) (hH : 0 ≤ H) :
    min 1 (esc * Real.sqrt H) ^ 2 = min 1 (esc ^ 2 * H) := by
  simpa only [calibratedTilt, div_one, one_mul, one_pow, mul_one] using
    calibratedTilt_sq_mass (k := 1) he hH (by norm_num : (0 : ℝ) < 1)

/-- The linear terminal separation retains the fixed rare mass. -/
 theorem rare_tv_calibration_lower {k esc n H β : ℝ} (hk : 0 ≤ k) (he : 0 ≤ esc)
    (_hH : 0 ≤ H) (hn : H / 32 ≤ n) (hβ : 0 < β) :
    (k * β / 4 * min 1 (Real.sqrt (1 / (32 * β)))) * min 1 (esc * Real.sqrt H) ≤
      calibratedTilt k esc n β * β / 4 := by
  let q := Real.sqrt (1 / (32 * β))
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hx : 0 ≤ esc * Real.sqrt H := by positivity
  have hs : q * Real.sqrt H ≤ Real.sqrt (n / β) := by
    rw [show q * Real.sqrt H = Real.sqrt ((1 / (32 * β)) * H) by
      dsimp [q]
      rw [Real.sqrt_mul (by positivity : 0 ≤ 1 / (32 * β))]]
    apply Real.sqrt_le_sqrt
    apply (le_div_iff₀ hβ).mpr
    have heq : ((1 / (32 * β)) * H) * β = H / 32 := by field_simp
    rwa [heq]
  have hmin := min_one_product_lower hq hx
  have harg : q * (esc * Real.sqrt H) ≤ esc * Real.sqrt (n / β) := by
    nlinarith [mul_le_mul_of_nonneg_left hs he]
  have hle := hmin.trans (min_le_min le_rfl harg)
  have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ k * β / 4)
  unfold calibratedTilt
  dsimp [q] at hmul
  nlinarith

 theorem single_tv_calibration_lower {k esc H : ℝ} (hk : 0 ≤ k) (he : 0 ≤ esc)
    (hH : H ≤ 3) :
    (k / (4 * Real.sqrt 3)) * min 1 (esc * Real.sqrt H) ≤ (k * min 1 esc) / 4 := by
  have hroot : 1 ≤ Real.sqrt 3 := by
    have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    nlinarith [Real.sqrt_nonneg 3]
  have hmin := min_one_product_upper he hroot (Real.sqrt_le_sqrt hH)
  have hmul := mul_le_mul_of_nonneg_left hmin hk
  calc
    _ = (k * min 1 (esc * Real.sqrt H)) / (4 * Real.sqrt 3) := by ring
    _ ≤ (k * (Real.sqrt 3 * min 1 esc)) / (4 * Real.sqrt 3) :=
      div_le_div_of_nonneg_right hmul (by positivity)
    _ = _ := by field_simp [ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))]

end DiffusionLower.Ambiguity
