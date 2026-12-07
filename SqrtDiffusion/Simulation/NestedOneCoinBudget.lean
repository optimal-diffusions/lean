import SqrtDiffusion.Simulation.DriftSubdivision
noncomputable section
namespace SqrtDiffusion.Simulation.OneCoin

/-- The literal v3 count, expressed through the existing normalized-clock subdivision. -/
def subdivisionCount (C β eta H p : ℝ) : ℕ :=
  driftSubdivisionCount C (β/eta) (eta*H) p

def truncationDepth (C p : ℝ) : ℕ := ⌈C*p⌉₊

def sourceMomentOrder (C β eta H ε : ℝ) : ℝ :=
  driftSourceMomentOrder C (β/eta) (eta*H) ε

theorem normalized_activity (β eta H : ℝ) (heta : eta ≠ 0) :
    (β/eta)^2*(eta*H) = β^2*H/eta := by field_simp

theorem subdivisionCount_literal (C β eta H p : ℝ) (heta : eta ≠ 0) :
    subdivisionCount C β eta H p = max 1 ⌈C*(β^2*H/eta)*p⌉₊ := by
  unfold subdivisionCount driftSubdivisionCount
  rw [show C*(β/eta)^2*(eta*H)*p = C*((β/eta)^2*(eta*H))*p by ring,
    normalized_activity β eta H heta]

theorem sourceMomentOrder_literal (C β eta H ε : ℝ) (heta : eta ≠ 0) :
    sourceMomentOrder C β eta H ε = C*(1+Real.log (C*(1+β^2*H/eta)/ε)) := by
  unfold sourceMomentOrder driftSourceMomentOrder
  rw [normalized_activity β eta H heta]

/-- The prescribed subdivision pays both distinct local gates used by the actual Renyi theorem. -/
theorem subdivision_local_gates (C β eta H p : ℝ)
    (hC : 128 ≤ C) (heta : 0 < eta) (hH : 0 < H) (hp : 2 ≤ p) :
    let k := subdivisionCount C β eta H p
    let h := H/(k:ℝ)
    0 < h ∧ β^2*h/eta*p ≤ 1/50 ∧ (β/eta)^2*(eta*h)*2 ≤ 1/128 := by
  let k := subdivisionCount C β eta H p
  have hk : 0 < (k:ℝ) := driftSubdivisionCount_pos _ _ _ _
  have hn := driftSubdivision_smallness (β := β/eta) hC (mul_pos heta hH) hp
  have he : (β/eta)^2*((eta*H)/(k:ℝ))*p = β^2*(H/(k:ℝ))/eta*p := by
    dsimp [k,subdivisionCount]
    field_simp
  change (β/eta)^2*((eta*H)/(k:ℝ))*p ≤ 1/128 at hn
  rw [he] at hn
  have hnon : 0 ≤ β^2*(H/(k:ℝ))/eta := by positivity
  have htwo := mul_le_mul_of_nonneg_left hp hnon
  have hident : (β/eta)^2*(eta*(H/(k:ℝ)))*2 = (β^2*(H/(k:ℝ))/eta)*2 := by
    rw [normalized_activity β eta (H/(k:ℝ)) heta.ne']
  refine ⟨div_pos hH hk,le_trans hn (by norm_num),?_⟩
  rw [hident]
  exact htwo.trans hn
end SqrtDiffusion.Simulation.OneCoin
noncomputable section
namespace SqrtDiffusion.Simulation.OneCoin

/-- The literal ceiling choices have the claimed deterministic polynomial count scale. -/
theorem subdivision_depth_product_bound (C β eta H p : ℝ)
    (hC : 128 ≤ C) (heta : 0 < eta) (hH : 0 < H) (hp : 2 ≤ p) :
    (subdivisionCount C β eta H p : ℝ)*(truncationDepth C p : ℝ) ≤
      (C+1)*p+C*(C+1)*(β^2*H/eta)*p^2 := by
  have hC0 : 0 ≤ C := by linarith
  have hp0 : 0 ≤ p := by linarith
  have hr0 : 0 ≤ β^2*H/eta := by positivity
  have ha : 0 ≤ C*(β^2*H/eta)*p := by positivity
  have hk : (subdivisionCount C β eta H p : ℝ) ≤ 1+C*(β^2*H/eta)*p := by
    rw [subdivisionCount_literal C β eta H p heta.ne',Nat.cast_max,Nat.cast_one]
    apply max_le
    · linarith
    · have hh := Nat.ceil_lt_add_one ha
      linarith
  have hm : (truncationDepth C p : ℝ) ≤ (C+1)*p := by
    have hh := Nat.ceil_lt_add_one (mul_nonneg hC0 hp0)
    unfold truncationDepth
    nlinarith
  calc
    _ ≤ (1+C*(β^2*H/eta)*p)*((C+1)*p) :=
      mul_le_mul hk hm (Nat.cast_nonneg _) (by positivity)
    _ = _ := by ring
end SqrtDiffusion.Simulation.OneCoin
noncomputable section
namespace SqrtDiffusion.Simulation.OneCoin

private theorem half_le_log_two : (1/2:ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1/2)
  rw [Real.log_div (by norm_num) (by norm_num),Real.log_one] at h
  linarith

/-- The already proved local error has an explicit exponential envelope. -/
theorem local_renyi_error_le_exp (p : ℝ) (m : ℕ) (hp : 0 ≤ p) (hm : p ≤ (m:ℝ)) :
    8*((1/2:ℝ)^m)^2+8*(2:ℝ)^(-p-2) ≤ 16*Real.exp (-p/2) := by
  have hl := half_le_log_two
  have hm0 : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
  have hfirst : ((1/2:ℝ)^m)^2 ≤ Real.exp (-p/2) := by
    rw [← pow_mul,← Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num)]
    rw [Real.log_div (by norm_num) (by norm_num),Real.log_one]
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith
  have hsecond : (2:ℝ)^(-p-2) ≤ Real.exp (-p/2) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    apply Real.exp_le_exp.mpr
    nlinarith
  linarith

/-- The source logarithmic choice absorbs the number of subdivisions with an explicit universal constant. -/
theorem source_accumulated_error (C β eta H ε : ℝ)
    (hC : 512 ≤ C) (heta : 0 < eta) (hH : 0 < H) (hε : 0 < ε) (hεhi : ε < 1/4) :
    let p := sourceMomentOrder C β eta H ε
    let k := subdivisionCount C β eta H p
    let m := truncationDepth C p
    (k:ℝ)*(8*((1/2:ℝ)^m)^2+8*(2:ℝ)^(-p-2)) ≤ ε^2 := by
  let A := C*(1+β^2*H/eta)/ε
  let p := sourceMomentOrder C β eta H ε
  let k := subdivisionCount C β eta H p
  let m := truncationDepth C p
  have hC0 : 0 < C := by linarith
  have hr0 : 0 ≤ β^2*H/eta := by positivity
  have hA0 : 0 < A := by dsimp [A]; positivity
  have hA1 : 1 ≤ A := by
    dsimp [A]
    rw [le_div_iff₀ hε]
    nlinarith
  have hlogA := Real.log_nonneg hA1
  have hpEq : p = C*(1+Real.log A) := sourceMomentOrder_literal C β eta H ε heta.ne'
  have hp2 : 2 ≤ p := by rw [hpEq]; nlinarith
  have hp0 : 0 ≤ p := by linarith
  have hmp : p ≤ (m:ℝ) := by
    have hc := Nat.le_ceil (C*p)
    dsimp [m,truncationDepth]
    nlinarith
  have he := local_renyi_error_le_exp p m hp0 hmp
  have hk : (k:ℝ) ≤ A*(1+p) := by
    have ha : 0 ≤ C*(β^2*H/eta)*p := by positivity
    have hk0 : (k:ℝ) ≤ 1+C*(β^2*H/eta)*p := by
      dsimp [k]
      rw [subdivisionCount_literal C β eta H p heta.ne',Nat.cast_max,Nat.cast_one]
      apply max_le
      · linarith
      · linarith [Nat.ceil_lt_add_one ha]
    have hc : C*(β^2*H/eta) ≤ A := by
      dsimp [A]
      rw [le_div_iff₀ hε]
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hc hp0]
  have hpExp : 1+p ≤ 5*Real.exp (p/4) := by
    have h1 := Real.add_one_le_exp (p/4)
    have h2 : 1 ≤ Real.exp (p/4) := Real.one_le_exp_iff.mpr (by positivity)
    linarith
  have hlogeps : -Real.log ε ≤ Real.log A := by
    have heps : ε⁻¹ ≤ A := by
      dsimp [A]
      rw [← one_div ε]
      apply (div_le_div_iff_of_pos_right hε).mpr
      nlinarith
    have hh := Real.log_le_log (inv_pos.mpr hε) heps
    simpa only [Real.log_inv] using hh
  have hexp : 80*A*Real.exp (-p/4) ≤ ε^2 := by
    have h80 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<80)
    have hgate : Real.log 80+Real.log A-p/4 ≤ 2*Real.log ε := by
      rw [hpEq]
      nlinarith
    have hx := Real.exp_le_exp.mpr hgate
    rw [Real.exp_sub,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<80),Real.exp_log hA0,
      show (2:ℝ)*Real.log ε = Real.log ε+Real.log ε by ring,Real.exp_add,Real.exp_log hε] at hx
    rw [show -p/4 = -(p/4) by ring,Real.exp_neg]
    simpa only [div_eq_mul_inv,pow_two] using hx
  change (k:ℝ)*(8*((1/2:ℝ)^m)^2+8*(2:ℝ)^(-p-2)) ≤ ε^2
  calc
    _ ≤ (k:ℝ)*(16*Real.exp (-p/2)) := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)
    _ ≤ (A*(5*Real.exp (p/4)))*(16*Real.exp (-p/2)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact hk.trans (mul_le_mul_of_nonneg_left hpExp hA0.le)
    _ = 80*A*Real.exp (-p/4) := by
      rw [show (A*(5*Real.exp (p/4)))*(16*Real.exp (-p/2)) =
        80*A*(Real.exp (p/4)*Real.exp (-p/2)) by ring,← Real.exp_add]
      congr 2; ring
    _ ≤ ε^2 := hexp
end SqrtDiffusion.Simulation.OneCoin
