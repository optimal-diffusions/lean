import DiffusionLower.Ambiguity.Pairs
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Parameters of the actual multiscale rare-pair construction -/

open scoped BigOperators

namespace DiffusionLower.Ambiguity

noncomputable def ambiguityScale (d : ℕ) (dstar δ β : ℝ) : ℝ :=
  if dstar < d then min (Real.exp dstar) (Real.log (d / (δ * β)))
  else Real.log (d / (δ * β))

noncomputable def pairCount (a H : ℝ) : ℕ := max 1 ⌊a * H⌋₊
noncomputable def logFactor (β : ℝ) : ℝ := 1 + Real.log (1 / β)
noncomputable def pairRadius (δ : ℝ) (j : ℕ) : ℝ := Real.sqrt δ * 2 ^ j
noncomputable def largestRadius (δ : ℝ) (n : ℕ) : ℝ := pairRadius δ (n - 1)
noncomputable def centerSpacing (A : ℝ) (n : ℕ) (δ β : ℝ) : ℝ :=
  A * n ^ 2 * largestRadius δ n * logFactor β
noncomputable def atomBound (A : ℝ) (n : ℕ) (δ β : ℝ) : ℝ :=
  2 * n * centerSpacing A n δ β

 theorem pairCount_pos (a H : ℝ) : 0 < pairCount a H :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

 theorem pairCount_le {a H : ℝ} (ha : 0 ≤ a) (hH : 0 ≤ H) :
    (pairCount a H : ℝ) ≤ 1 + a * H := by
  unfold pairCount
  rw [Nat.cast_max, Nat.cast_one]
  exact max_le (by linarith [mul_nonneg ha hH]) ((Nat.floor_le (mul_nonneg ha hH)).trans (by linarith))

 theorem half_mul_le_pairCount (a H : ℝ) : a * H / 2 ≤ (pairCount a H : ℝ) := by
  have h1 : (1 : ℝ) ≤ pairCount a H := by exact_mod_cast (le_max_left 1 ⌊a * H⌋₊)
  have hf : (⌊a * H⌋₊ : ℝ) ≤ pairCount a H := by exact_mod_cast (le_max_right 1 ⌊a * H⌋₊)
  have hx := Nat.lt_floor_add_one (a * H)
  linarith

 theorem pairCount_le_mul_of_two_le {a H : ℝ} (h : 2 ≤ pairCount a H) :
    (pairCount a H : ℝ) ≤ a * H := by
  have hfloor : 1 < ⌊a * H⌋₊ := by
    unfold pairCount at h
    omega
  have heq : pairCount a H = ⌊a * H⌋₊ := max_eq_right (by omega)
  rw [heq]
  exact Nat.floor_le (le_trans (by norm_num) (Nat.one_le_floor_iff _ |>.mp (by omega)))

 theorem pairRadius_pos {δ : ℝ} (hδ : 0 < δ) (j : ℕ) : 0 < pairRadius δ j := by
  unfold pairRadius
  positivity

 theorem pairRadius_nonneg (δ : ℝ) (j : ℕ) : 0 ≤ pairRadius δ j := by
  unfold pairRadius
  positivity

 theorem pairRadius_le_largest {δ : ℝ} {n : ℕ} (j : Fin n) :
    pairRadius δ j.val ≤ largestRadius δ n := by
  unfold pairRadius largestRadius
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  exact pow_le_pow_right₀ (by norm_num) (by omega)

 theorem logFactor_ge_one {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) : 1 ≤ logFactor β := by
  have h : 1 ≤ 1 / β := (le_div_iff₀ hβ).mpr (by simpa)
  exact le_add_of_nonneg_right (Real.log_nonneg h)

 theorem spacing_ge_radius {A δ β : ℝ} {n : ℕ} (hA : 1 ≤ A) (hn : 0 < n)
    (hβ : 0 < β) (hβ1 : β ≤ 1) : largestRadius δ n ≤ centerSpacing A n δ β := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn1
  have hL := logFactor_ge_one hβ hβ1
  have hr : 0 ≤ largestRadius δ n := pairRadius_nonneg _ _
  unfold centerSpacing
  nlinarith [mul_le_mul hA hn2 (by norm_num : (0 : ℝ) ≤ 1) (by linarith : 0 ≤ A),
    mul_nonneg (sub_nonneg.mpr (show 1 ≤ A * (n : ℝ)^2 by nlinarith)) hr,
    mul_nonneg (sub_nonneg.mpr hL) (mul_nonneg (by positivity : 0 ≤ A * (n : ℝ)^2) hr)]

 theorem location_norm_le_atomBound {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    {A δ β : ℝ} (hA : 1 ≤ A) (hβ : 0 < β) (hβ1 : β ≤ 1) (j : Fin n) (s : Bool) :
    ‖location hd (centerSpacing A n δ β) (fun j => pairRadius δ j.val) (some (j,s))‖ ≤
      atomBound A n δ β := by
  have hr := pairRadius_le_largest (δ := δ) j
  have hR := spacing_ge_radius (δ := δ) hA hn hβ hβ1
  have hR0 : 0 ≤ centerSpacing A n δ β := (pairRadius_nonneg _ _).trans hR
  have hj0 : 0 ≤ (j.val : ℝ) + 1 := by positivity
  have hjn : (j.val : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [location_some, norm_line]
  calc
    _ ≤ |((j.val : ℝ) + 1) * centerSpacing A n δ β| + |sign s * pairRadius δ j.val| := abs_add_le _ _
    _ = ((j.val : ℝ) + 1) * centerSpacing A n δ β + pairRadius δ j.val := by
      rw [abs_of_nonneg (mul_nonneg hj0 hR0), abs_mul, abs_sign, one_mul,
        abs_of_nonneg (pairRadius_nonneg _ _)]
    _ ≤ n * centerSpacing A n δ β + centerSpacing A n δ β :=
      add_le_add (mul_le_mul_of_nonneg_right hjn hR0) (hr.trans hR)
    _ ≤ atomBound A n δ β := by unfold atomBound; nlinarith

/-- The cardinality cutoff uses three atoms when the floor truncates to one. -/
 theorem pairCount_log_bound {a H D : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 3)
    (hH : H ≤ Real.exp D) (hD : Real.log 3 ≤ D) :
    Real.log (2 * pairCount a H + 1 : ℕ) ≤ D := by
  have he : (3 : ℝ) ≤ Real.exp D := (Real.log_le_iff_le_exp (by norm_num)).mp hD
  apply (Real.log_le_iff_le_exp (by positivity)).mpr
  by_cases hn : pairCount a H = 1
  · simpa [hn] using he
  · have hn2 : 2 ≤ pairCount a H := by have := pairCount_pos a H; omega
    have hcount := pairCount_le_mul_of_two_le hn2
    have hprod : (pairCount a H : ℝ) ≤ (1 / 3) * Real.exp D :=
      hcount.trans ((mul_le_mul_of_nonneg_left hH ha).trans
        (mul_le_mul_of_nonneg_right ha' (Real.exp_pos _).le))
    push_cast
    nlinarith

 theorem atomBound_sq {A δ β : ℝ} {n : ℕ} (hn : 0 < n) (hδ : 0 ≤ δ) :
    atomBound A n δ β ^ 2 = A ^ 2 * (n : ℝ) ^ 6 * δ * (4 : ℝ) ^ n * logFactor β ^ 2 := by
  have hp : (2 : ℝ) * 2 ^ (n - 1) = 2 ^ n := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  have hp4 : ((2 : ℝ) ^ n) ^ 2 = (4 : ℝ) ^ n := by rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
  unfold atomBound centerSpacing largestRadius pairRadius
  calc
    _ = A ^ 2 * (n : ℝ) ^ 6 * (Real.sqrt δ) ^ 2 *
        ((2 : ℝ) * 2 ^ (n - 1)) ^ 2 * logFactor β ^ 2 := by ring
    _ = _ := by rw [hp, hp4, Real.sq_sqrt hδ]

 theorem ambiguityScale_le_log (d : ℕ) (D δ β : ℝ) :
    ambiguityScale d D δ β ≤ Real.log (d / (δ * β)) := by
  unfold ambiguityScale
  split_ifs
  · exact min_le_right _ _
  · exact le_rfl

 theorem ambiguityScale_nonneg {d : ℕ} {D δ β : ℝ} (hd : 0 < d)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hβ : 0 < β) (hβ1 : β ≤ 1) :
    0 ≤ ambiguityScale d D δ β := by
  have hdb : δ * β ≤ 1 := (mul_le_mul_of_nonneg_right hδ1 hβ.le).trans (by simpa using hβ1)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hlog : 0 ≤ Real.log (d / (δ * β)) := Real.log_nonneg
    ((le_div_iff₀ (mul_pos hδ hβ)).mpr (by linarith))
  unfold ambiguityScale
  split_ifs
  · exact le_min (Real.exp_pos _).le hlog
  · exact hlog

/-- The explicit polynomial--exponential envelope for the moment budget. -/
 theorem moment_envelope {d n : ℕ} {A a δ β : ℝ} (hd : 0 < d) (hn : 0 < n)
    (_ha : 0 ≤ a) (ha1 : a ≤ 1) (halog : a * Real.log 4 ≤ 1 / 2)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hnle : (n : ℝ) ≤ 1 + a * Real.log (d / (δ * β))) :
    β * atomBound A n δ β ^ 2 ≤
      d * (4 * A ^ 2 * (1 + Real.log (d / (δ * β))) ^ 8 *
        Real.exp (-Real.log (d / (δ * β)) / 2)) := by
  let ℓ := Real.log (d / (δ * β))
  have hratio : 0 < (d : ℝ) / (δ * β) := div_pos (by exact_mod_cast hd) (mul_pos hδ hβ)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdb : δ * β ≤ 1 := (mul_le_mul_of_nonneg_right hδ1 hβ.le).trans (by simpa using hβ1)
  have hl : 0 ≤ ℓ := Real.log_nonneg ((le_div_iff₀ (mul_pos hδ hβ)).mpr (by linarith))
  have hL : logFactor β ≤ 1 + ℓ := by
    unfold logFactor
    have hr : 1 / β ≤ (d : ℝ) / (δ * β) := by
      apply (div_le_div_iff₀ hβ (mul_pos hδ hβ)).mpr
      nlinarith
    have := Real.log_le_log (div_pos zero_lt_one hβ) hr
    dsimp [ℓ]
    linarith
  have hn1 : (n : ℝ) ≤ 1 + ℓ := by nlinarith [mul_le_mul_of_nonneg_right ha1 hl]
  have hp : (n : ℝ) ^ 6 * logFactor β ^ 2 ≤ (1 + ℓ) ^ 8 := by
    calc
      _ ≤ (1 + ℓ) ^ 6 * (1 + ℓ) ^ 2 := by
        gcongr
        exact (logFactor_ge_one hβ hβ1).trans' (by norm_num)
      _ = _ := by ring
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hnlog : (n : ℝ) * Real.log 4 ≤ Real.log 4 + ℓ / 2 := by
    have h := mul_le_mul_of_nonneg_right hnle hlog4
    nlinarith [mul_le_mul_of_nonneg_right halog hl]
  have he : Real.exp (-ℓ + n * Real.log 4) ≤ 4 * Real.exp (-ℓ / 2) := by
    calc
      _ ≤ Real.exp (Real.log 4 + (-ℓ / 2)) := Real.exp_le_exp.mpr (by linarith)
      _ = _ := by rw [Real.exp_add, Real.exp_log (by norm_num)]
  have hprod : β * δ = d * Real.exp (-ℓ) := by
    dsimp [ℓ]
    rw [Real.exp_neg, Real.exp_log hratio]
    field_simp
  have hpow : (4 : ℝ) ^ n = Real.exp (n * Real.log 4) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  calc
    β * atomBound A n δ β ^ 2 =
        d * A ^ 2 * ((n : ℝ) ^ 6 * logFactor β ^ 2) * Real.exp (-ℓ + n * Real.log 4) := by
      rw [atomBound_sq hn hδ.le, Real.exp_add, ← hpow]
      calc
        _ = A ^ 2 * (n : ℝ)^6 * logFactor β ^ 2 * (β * δ) * (4 : ℝ)^n := by ring
        _ = _ := by rw [hprod]; ring
    _ ≤ d * A ^ 2 * (1 + ℓ) ^ 8 * (4 * Real.exp (-ℓ / 2)) := by gcongr
    _ = _ := by ring

/-- One absolute rare-mass threshold pays for all dimensions and all noise
variances simultaneously, for each fixed absolute center-spacing constant. -/
 theorem exists_uniform_moment_threshold (A : ℝ) : ∃ β0 : ℝ, 0 < β0 ∧ β0 ≤ 1 / 2 ∧
    ∀ (d : ℕ) (D δ β : ℝ), 0 < d → 0 < δ → δ ≤ 1 → 0 < β → β ≤ β0 →
      β * atomBound A (pairCount (1 / 16) (ambiguityScale d D δ β)) δ β ^ 2 ≤ d := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (8 : ℕ) (1 / 2) (by norm_num)).const_mul
    (1024 * A ^ 2)
  simp only [Real.rpow_natCast, mul_zero] at ht
  have hevent : ∀ᶠ x : ℝ in Filter.atTop, 1024 * A ^ 2 * (x ^ 8 * Real.exp (-(1 / 2) * x)) < 1 :=
    ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp hevent
  let b := max 1 B
  refine ⟨min (1 / 2) (Real.exp (-b)), lt_min (by norm_num) (Real.exp_pos _), min_le_left _ _, ?_⟩
  intro d D δ β hd hδ hδ1 hβ hβ0
  have hβ1 : β ≤ 1 := hβ0.trans ((min_le_left _ _).trans (by norm_num))
  let ℓ := Real.log (d / (δ * β))
  have hlogβ : Real.log β ≤ -b := by
    have := Real.log_le_log hβ (hβ0.trans (min_le_right _ _))
    simpa using this
  have hr : 1 / β ≤ (d : ℝ) / (δ * β) := by
    apply (div_le_div_iff₀ hβ (mul_pos hδ hβ)).mpr
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  have hlog : Real.log (1 / β) ≤ ℓ := Real.log_le_log (by positivity) hr
  have hlb : b ≤ ℓ := by
    rw [one_div, Real.log_inv] at hlog
    linarith
  have hl1 : 1 ≤ ℓ := (le_max_left _ _).trans hlb
  have hlB : B ≤ ℓ := (le_max_right _ _).trans hlb
  have hH := ambiguityScale_nonneg (D := D) hd hδ hδ1 hβ hβ1
  have hn : (pairCount (1 / 16) (ambiguityScale d D δ β) : ℝ) ≤ 1 + (1 / 16) * ℓ := by
    have := pairCount_le (by norm_num : (0 : ℝ) ≤ 1 / 16) hH
    exact this.trans (by dsimp [ℓ]; linarith [ambiguityScale_le_log d D δ β])
  have ha : (1 / 16 : ℝ) * Real.log 4 ≤ 1 / 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    linarith
  have hm := moment_envelope (A := A) hd (pairCount_pos _ _)
    (by norm_num : (0 : ℝ) ≤ 1 / 16) (by norm_num) ha hδ hδ1 hβ hβ1 hn
  have hpoly : (1 + ℓ) ^ 8 ≤ 256 * ℓ ^ 8 := by
    calc
      _ ≤ (2 * ℓ) ^ 8 := by gcongr; linarith
      _ = _ := by ring
  have hsmall : 4 * A ^ 2 * (1 + ℓ) ^ 8 * Real.exp (-ℓ / 2) ≤ 1 := by
    calc
      _ ≤ 1024 * A ^ 2 * (ℓ ^ 8 * Real.exp (-(1 / 2) * ℓ)) := by
        calc
          _ ≤ 4 * A ^ 2 * (256 * ℓ ^ 8) * Real.exp (-ℓ / 2) := by gcongr
          _ = _ := by rw [show -ℓ / 2 = -(1 / 2) * ℓ by ring]; ring
      _ ≤ 1 := (hB ℓ hlB).le
  exact hm.trans (by nlinarith [mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg d)])

 theorem spacing_ge_mul_radius {A δ β : ℝ} {n : ℕ} (hA : 0 ≤ A) (hn : 0 < n)
    (hβ : 0 < β) (hβ1 : β ≤ 1) :
    A * largestRadius δ n ≤ centerSpacing A n δ β := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn1
  have hL := logFactor_ge_one hβ hβ1
  have hr : 0 ≤ largestRadius δ n := pairRadius_nonneg _ _
  unfold centerSpacing
  calc
    _ ≤ (A * n ^ 2) * largestRadius δ n :=
      mul_le_mul_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_left hn2 hA]) hr
    _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr hL) (mul_nonneg (by positivity : 0 ≤ A * (n : ℝ)^2) hr)]

 theorem sqrt_le_pairRadius {δ : ℝ} (j : ℕ) : Real.sqrt δ ≤ pairRadius δ j := by
  have hp : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  exact (by simpa only [pairRadius, mul_one] using mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg δ))

end DiffusionLower.Ambiguity
