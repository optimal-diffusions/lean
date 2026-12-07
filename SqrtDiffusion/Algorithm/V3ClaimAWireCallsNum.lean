import SqrtDiffusion.Algorithm.V3ClaimAWireSampler

/-!
# Numerical bounds for the evaluation count of the corrector

`km_le`: the number `k * M` of score evaluations of the typed subdivision sampler (`k = subdivisionCount`, `M = truncationDepth`)
with `C = 512`, `R² H/η ≤ 2` and accuracy `εs ∈ (0, 1/4)` is at most `6 · 512⁴ (9 + log (1/εs))²`.
`log_inv_epsS_le`: `log (1/ε_s) ≤ (8 + C_tv + 2 C_{𝔏₂} + 2 C_W) 𝔏₁` for `ε_s = ξ²/(𝔏₁^{C_tv} W²)`.
`corrCount_le`: hence the count is at most `Kb 𝔏₁²`, `Kb = 6 · 512⁴ (17 + C_tv + 2 C_{𝔏₂} + 2 C_W)²`.
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace SqrtDiffusion.Algorithm.V3ClaimAWire
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Simulation.OneCoin
open SqrtDiffusion SqrtDiffusion.Parameters

theorem km_le (R η H εs : ℝ) (hη : 0 < η) (hH : 0 < H) (hε : 0 < εs) (hε1 : εs < 1 / 4)
    (hρ : R ^ 2 * H / η ≤ 2) :
    (((subdivisionCount 512 R η H (sourceMomentOrder 512 R η H εs) *
      truncationDepth 512 (sourceMomentOrder 512 R η H εs) : ℕ)) : ℝ) ≤
      6 * 512 ^ 4 * (9 + Real.log (1 / εs)) ^ 2 := by
  have hη' : η ≠ 0 := hη.ne'
  have hρ0 : 0 ≤ R ^ 2 * H / η := by positivity
  set ρ := R ^ 2 * H / η with hρdef
  set L := Real.log (1 / εs) with hL
  have hinv : 1 ≤ 1 / εs := by rw [le_div_iff₀ hε]; linarith
  have hL0 : 0 ≤ L := Real.log_nonneg hinv
  set p := sourceMomentOrder 512 R η H εs with hp
  have hplit : p = 512 * (1 + Real.log (512 * (1 + ρ) / εs)) := sourceMomentOrder_literal 512 R η H εs hη'
  have harg : 512 * (1 + ρ) / εs = (512 * (1 + ρ)) * (1 / εs) := by ring
  have hlog : Real.log (512 * (1 + ρ) / εs) ≤ 8 + L := by
    rw [harg, Real.log_mul (by positivity) (by positivity)]
    have h1 : Real.log (512 * (1 + ρ)) ≤ Real.log ((2 : ℝ) ^ 11) :=
      Real.log_le_log (by positivity) (by norm_num; linarith)
    rw [Real.log_pow] at h1
    have := Real.log_two_lt_d9
    push_cast at h1
    linarith
  have hlog0 : 0 ≤ Real.log (512 * (1 + ρ) / εs) := by
    apply Real.log_nonneg
    rw [harg]
    have : 1 ≤ 512 * (1 + ρ) := by linarith
    nlinarith
  have hp_le : p ≤ 512 * (9 + L) := by rw [hplit]; linarith
  have hp_ge : 512 ≤ p := by rw [hplit]; linarith
  have hk := subdivisionCount_literal 512 R η H p hη'
  have hkr : ((subdivisionCount 512 R η H p : ℕ) : ℝ) ≤ 512 * ρ * p + 1 := by
    rw [hk, Nat.cast_max]
    have h0 : 0 ≤ 512 * ρ * p := by positivity
    refine max_le (by simp; positivity) ?_
    have := Nat.ceil_lt_add_one h0
    have e : 512 * (R ^ 2 * H / η) * p = 512 * ρ * p := rfl
    rw [e]; linarith
  have hMr : ((truncationDepth 512 p : ℕ) : ℝ) ≤ 512 * p + 1 := by
    unfold truncationDepth
    have := Nat.ceil_lt_add_one (show 0 ≤ 512 * p by positivity)
    linarith
  have hkr2 : ((subdivisionCount 512 R η H p : ℕ) : ℝ) ≤ 1024 * p + 1 := by
    have : 512 * ρ * p ≤ 512 * 2 * p := by
      have := mul_le_mul_of_nonneg_right hρ (show (0 : ℝ) ≤ 512 * p by positivity)
      nlinarith
    linarith
  push_cast
  have hk0 : (0 : ℝ) ≤ ((subdivisionCount 512 R η H p : ℕ) : ℝ) := Nat.cast_nonneg _
  have hM0 : (0 : ℝ) ≤ ((truncationDepth 512 p : ℕ) : ℝ) := Nat.cast_nonneg _
  have hprod : ((subdivisionCount 512 R η H p : ℕ) : ℝ) * ((truncationDepth 512 p : ℕ) : ℝ) ≤
      (1024 * p + 1) * (512 * p + 1) := mul_le_mul hkr2 hMr hM0 (by positivity)
  have hp2 : p ^ 2 ≤ (512 * (9 + L)) ^ 2 := pow_le_pow_left₀ (by linarith) hp_le 2
  have hp1 : (1024 * p + 1) * (512 * p + 1) ≤ 1572864 * p ^ 2 := by nlinarith
  calc _ ≤ (1024 * p + 1) * (512 * p + 1) := hprod
    _ ≤ 1572864 * p ^ 2 := hp1
    _ ≤ 1572864 * (512 * (9 + L)) ^ 2 := by linarith
    _ = 6 * 512 ^ 4 * (9 + L) ^ 2 := by ring


/-- `log (1/ε_s) ≤ (8 + C_tv + 2 C_{𝔏₂} + 2 C_W) 𝔏₁` for `ε_s = ξ²/(𝔏₁^{C_tv} W²)`. -/
theorem log_inv_epsS_le (p : Common) (t : ℕ) :
    Real.log (1 / (p.problem.xi ^ 2 / (p.L1 ^ t * (p.W : ℝ) ^ 2))) ≤
      (8 + (t : ℝ) + 2 * (p.constants.CL2 : ℝ) + 2 * (p.constants.CW : ℝ)) * p.L1 := by
  have hx := p.problem.xi_pos
  have hW : (0 : ℝ) < p.W := by exact_mod_cast p.W_pos
  have hL1 := p.L1_pos
  have hL1' : 1 ≤ p.L1 := p.one_lt_L1.le
  have e : 1 / (p.problem.xi ^ 2 / (p.L1 ^ t * (p.W : ℝ) ^ 2)) = p.L1 ^ t * (p.W : ℝ) ^ 2 * (p.problem.xi ^ 2)⁻¹ := by
    field_simp
  rw [e, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_pow, Real.log_inv, Real.log_pow]
  have h1 := p.reservation_log_W_le
  have h2 := p.reservation_log_inputs.2.1
  have h3 := p.reservation_L0_le_L1
  have h4 := p.reservation_log_L1_le
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have h5 := mul_le_mul_of_nonneg_left h4 ht
  push_cast
  nlinarith

/-- **The count of the typed subdivision sampler** with the accuracy `ε_s` of the table: at most `Kb 𝔏₁²`. -/
def Kb (t q w : ℕ) : ℝ := 6 * 512 ^ 4 * (17 + (t : ℝ) + 2 * (q : ℝ) + 2 * (w : ℝ)) ^ 2

theorem corrCount_le (p : Common) (t : ℕ) (R η H : ℝ) (hη : 0 < η) (hH : 0 < H)
    (hρ : R ^ 2 * H / η ≤ 2)
    (hε : 0 < p.problem.xi ^ 2 / (p.L1 ^ t * (p.W : ℝ) ^ 2))
    (hε1 : p.problem.xi ^ 2 / (p.L1 ^ t * (p.W : ℝ) ^ 2) < 1 / 4) :
    ((subdivisionCount 512 R η H (sourceMomentOrder 512 R η H (p.problem.xi ^ 2 / (p.L1 ^ t * (p.W : ℝ) ^ 2))) *
      truncationDepth 512 (sourceMomentOrder 512 R η H (p.problem.xi ^ 2 / (p.L1 ^ t * (p.W : ℝ) ^ 2))) : ℕ) : ℝ) ≤
      Kb t p.constants.CL2 p.constants.CW * p.L1 ^ 2 := by
  have h1 := km_le R η H _ hη hH hε hε1 hρ
  have h2 := log_inv_epsS_le p t
  have hL1' : 1 ≤ p.L1 := p.one_lt_L1.le
  have hL0 : 0 ≤ Real.log (1 / (p.problem.xi ^ 2 / (p.L1 ^ t * (p.W : ℝ) ^ 2))) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hε]; linarith
  have h3 : 9 + Real.log (1 / (p.problem.xi ^ 2 / (p.L1 ^ t * (p.W : ℝ) ^ 2))) ≤
      (17 + (t : ℝ) + 2 * (p.constants.CL2 : ℝ) + 2 * (p.constants.CW : ℝ)) * p.L1 := by nlinarith
  have h4 := pow_le_pow_left₀ (by linarith) h3 2
  unfold Kb
  calc _ ≤ _ := h1
    _ ≤ 6 * 512 ^ 4 * ((17 + (t : ℝ) + 2 * (p.constants.CL2 : ℝ) + 2 * (p.constants.CW : ℝ)) * p.L1) ^ 2 := by
      gcongr
    _ = _ := by ring


theorem sq_le_two_pow (n : ℕ) (hn : 4 ≤ n) : (n : ℝ) ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h4 : (4 : ℝ) ≤ m := by exact_mod_cast hm
    push_cast
    rw [pow_succ (2 : ℝ) m]
    nlinarith

theorem self_le_two_pow (n : ℕ) : (n : ℝ) ≤ 2 ^ n := by
  exact_mod_cast (Nat.lt_two_pow_self (n := n)).le

/-- **`A_loc` dominates the predictor and the corrector** for `C_loc` large: the polynomial inequality
`C₄ 𝔏₁^{C_{𝔏₂}} + ⌈Kb 𝔏₁²⌉ ≤ 𝔏₁^{C_loc}`, for `𝔏₁ ≥ 10⁵⁴` and `C_loc ≥ ⌈C₄⌉ + 1 + (23 + C_tv + 10 C_{𝔏₂} + 2 w₀)² + 44 + 100 C_{𝔏₂}`,
where `C_W ≤ w₀ + C_loc + 4 C_{𝔏₂} + 2`. -/
theorem aloc_dom (x C4 : ℝ) (hx : (10 : ℝ) ^ 54 ≤ x) (q n t w0 CW : ℕ) (hq : 2 ≤ q)
    (hCW : CW ≤ w0 + n + 4 * q + 2)
    (hn : ⌈C4⌉₊ + 1 + (23 + t + 10 * q + 2 * w0) ^ 2 + 44 + 100 * q ≤ n) :
    C4 * x ^ q + ((⌈Kb t q CW * x ^ 2⌉₊ : ℕ) : ℝ) ≤ x ^ n := by
  have hx1 : (1 : ℝ) ≤ x := le_trans (by norm_num) hx
  have hx2 : (2 : ℝ) ^ 100 ≤ x := le_trans (by norm_num) hx
  set U : ℕ := 23 + t + 10 * q + 2 * w0 with hU
  set V : ℕ := ⌈C4⌉₊ + 1 + U ^ 2 with hV
  have hn4 : 4 ≤ n := by omega
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hqn : q ≤ n := by omega
  have hCWr : (CW : ℝ) ≤ w0 + n + 4 * q + 2 := by exact_mod_cast hCW
  have hKb : Kb t q CW ≤ 2 ^ 39 * (U : ℝ) ^ 2 * (n : ℝ) ^ 2 := by
    unfold Kb
    have h0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
    have h0q : (0 : ℝ) ≤ q := Nat.cast_nonneg _
    have h0w : (0 : ℝ) ≤ w0 := Nat.cast_nonneg _
    have hUr : (U : ℝ) = 23 + t + 10 * q + 2 * w0 := by rw [hU]; push_cast; ring
    have h1 : (17 + (t : ℝ) + 2 * q + 2 * CW) ≤ (U : ℝ) * n := by
      rw [hUr]
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ 21 + t + 10 * q + 2 * w0 by positivity) (sub_nonneg.2 hn1)]
    have h2 : (17 + (t : ℝ) + 2 * q + 2 * CW) ^ 2 ≤ ((U : ℝ) * n) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    calc 6 * (512 : ℝ) ^ 4 * (17 + (t : ℝ) + 2 * q + 2 * CW) ^ 2 ≤ 2 ^ 39 * ((U : ℝ) * n) ^ 2 := by
          have : (6 : ℝ) * 512 ^ 4 ≤ 2 ^ 39 := by norm_num
          calc _ ≤ 6 * (512 : ℝ) ^ 4 * ((U : ℝ) * n) ^ 2 := by gcongr
            _ ≤ _ := by gcongr
      _ = _ := by ring
  have hKb0 : 0 ≤ Kb t q CW := by unfold Kb; positivity
  have hceil : ((⌈Kb t q CW * x ^ 2⌉₊ : ℕ) : ℝ) ≤ 2 ^ 39 * (U : ℝ) ^ 2 * (n : ℝ) ^ 2 * x ^ 2 + 1 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ Kb t q CW * x ^ 2 by positivity)
    have h2 : Kb t q CW * x ^ 2 ≤ 2 ^ 39 * (U : ℝ) ^ 2 * (n : ℝ) ^ 2 * x ^ 2 := by gcongr
    linarith
  have hxq2 : x ^ 2 ≤ x ^ q := pow_le_pow_right₀ hx1 hq
  have hxq1 : 1 ≤ x ^ q := one_le_pow₀ hx1
  have hxq0 : 0 ≤ x ^ q := by positivity
  have hstep1 : C4 * x ^ q + ((⌈Kb t q CW * x ^ 2⌉₊ : ℕ) : ℝ) ≤
      (C4 + 2 ^ 39 * (U : ℝ) ^ 2 * (n : ℝ) ^ 2 + 1) * x ^ q := by
    have h3 : 2 ^ 39 * (U : ℝ) ^ 2 * (n : ℝ) ^ 2 * x ^ 2 ≤ 2 ^ 39 * (U : ℝ) ^ 2 * (n : ℝ) ^ 2 * x ^ q := by gcongr
    nlinarith
  have hC4 : C4 ≤ (⌈C4⌉₊ : ℝ) := Nat.le_ceil C4
  have hVr : (V : ℝ) = ⌈C4⌉₊ + 1 + (U : ℝ) ^ 2 := by rw [hV]; push_cast; ring
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hV0 : (0 : ℝ) ≤ V := Nat.cast_nonneg _
  have hcoef : C4 + 2 ^ 39 * (U : ℝ) ^ 2 * (n : ℝ) ^ 2 + 1 ≤ 2 ^ 40 * V * (n : ℝ) ^ 2 := by
    have hU2 : (U : ℝ) ^ 2 ≤ V := by rw [hVr]; have := Nat.cast_nonneg (α := ℝ) ⌈C4⌉₊; linarith
    have h1 : 2 ^ 39 * (U : ℝ) ^ 2 * (n : ℝ) ^ 2 ≤ 2 ^ 39 * V * (n : ℝ) ^ 2 := by gcongr
    have h2 : (V : ℝ) ≤ 2 ^ 39 * V * (n : ℝ) ^ 2 := by nlinarith [mul_nonneg hV0 (sub_nonneg.2 hn2)]
    have h3 : C4 + 1 ≤ V := by rw [hVr]; have := sq_nonneg (U : ℝ); linarith
    nlinarith
  have hcoef2 : 2 ^ 40 * (V : ℝ) * (n : ℝ) ^ 2 ≤ 2 ^ (V + 40 + n) := by
    have h1 := self_le_two_pow V
    have h2 := sq_le_two_pow n hn4
    have e : (2 : ℝ) ^ (V + 40 + n) = 2 ^ V * 2 ^ 40 * 2 ^ n := by rw [pow_add, pow_add]
    calc 2 ^ 40 * (V : ℝ) * (n : ℝ) ^ 2 ≤ 2 ^ 40 * 2 ^ V * 2 ^ n := by gcongr
      _ = 2 ^ (V + 40 + n) := by rw [e, mul_comm ((2 : ℝ) ^ 40) ((2 : ℝ) ^ V)]
  have hxn : (2 : ℝ) ^ (V + 40 + n) ≤ x ^ (n - q) := by
    have h1 : (2 : ℝ) ^ (V + 40 + n) ≤ (2 : ℝ) ^ (100 * (n - q)) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : ((2 : ℝ) ^ 100) ^ (n - q) ≤ x ^ (n - q) := pow_le_pow_left₀ (by positivity) hx2 _
    rw [← pow_mul] at h2
    exact h1.trans h2
  have hxe : x ^ n = x ^ q * x ^ (n - q) := by rw [← pow_add]; congr 1; omega
  calc _ ≤ _ := hstep1
    _ ≤ (2 ^ (V + 40 + n)) * x ^ q := by
      gcongr
      exact hcoef.trans hcoef2
    _ ≤ x ^ (n - q) * x ^ q := by gcongr
    _ = x ^ n := by rw [hxe]; ring

end SqrtDiffusion.Algorithm.V3ClaimAWire
