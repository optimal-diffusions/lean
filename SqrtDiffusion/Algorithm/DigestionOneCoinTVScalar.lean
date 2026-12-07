import SqrtDiffusion.Probability.RenyiDistance

/-! Convert the relative-moment bound for the unchanged nested coin into
its required Appendix E.3 rate at the manuscript's depth ceiling. -/

noncomputable section
open MeasureTheory

namespace SqrtDiffusion.Algorithm.Digestion

theorem oneCoin_clipping_rpow (n : ℕ) :
    (2:ℝ)^(-(2*((n:ℝ)+1))-2) = ((1/2:ℝ)^n)^2/16 := by
  rw [show -(2*((n:ℝ)+1))-2 = -((2*n+4 : ℕ):ℝ) by push_cast; ring,
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast, pow_add, pow_mul]
  norm_num [div_pow, one_div]
  have hp : ((2:ℝ)^n)^2 = 4^n := by
    rw [← pow_mul, mul_comm n 2, pow_mul]
    norm_num
  rw [hp]
  ring

/-- The same finite coin controls the event-TV at exponential depth.
The reserve constant is harmless at the prescribed n=⌈2ℓ⌉ depth. -/
theorem oneCoin_totalVariation_of_renyi {A : Type*} [MeasurableSpace A]
    (P S : Measure A) [IsProbabilityMeasure P] [IsProbabilityMeasure S]
    {n : ℕ} (hn : 2 ≤ n) (hac : P ≪ S)
    (hi : Integrable (fun x => ((P.rnDeriv S x).toReal)^2) S)
    (hlog : Real.log (∫ x, ((P.rnDeriv S x).toReal)^2 ∂S) ≤
      8*(1/4:ℝ)^n+8*(2:ℝ)^(-(2*((n:ℝ)+1))-2)) :
    totalVariationDistance P S ≤ 3*(1/2:ℝ)^n := by
  let t : ℝ := (1/2:ℝ)^n
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have ht : t ≤ 1/4 := by
    calc
      _ ≤ (1/2:ℝ)^2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
      _ = _ := by norm_num
  have hpow : (1/4:ℝ)^n = t^2 := by
    unfold t
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [oneCoin_clipping_rpow n, hpow] at hlog
  have hB0 : 0 ≤ 9*t^2 := by positivity
  have ht2 : t^2 ≤ (1/4:ℝ)^2 := pow_le_pow_left₀ ht0 ht _
  have hB1 : 9*t^2 ≤ 1 := by linarith only [ht2]
  have hB := hlog.trans (show 8*t^2+8*(t^2/16) ≤ 9*t^2 by linarith [sq_nonneg t])
  have hexp0 := Real.abs_exp_sub_one_sub_id_le (show |9*t^2| ≤ 1 by
    rwa [abs_of_nonneg hB0])
  have hexp : Real.exp (9*t^2)-1 ≤ (6*t)^2 := by
    have hx := (abs_le.mp hexp0).2
    have hm := mul_le_mul_of_nonneg_left hB1 hB0
    nlinarith only [hx,hm,sq_nonneg t]
  have hs := Real.sqrt_le_sqrt hexp
  rw [Real.sqrt_sq (by positivity : 0 ≤ 6*t)] at hs
  have hTV := Simulation.OneCoin.totalVariation_le_half_sqrt_exp_renyi P S hac
    (9*t^2) hi hB
  linarith only [hTV,hs]

theorem oneCoin_depth_absorbs {n : ℕ} {ell : ℝ} (hℓ : 2 ≤ ell)
    (hn : 2*ell ≤ (n:ℝ)) : 3*(1/2:ℝ)^n ≤ (2:ℝ)^(-ell) := by
  have ht0 : 0 ≤ (2:ℝ)^(-ell) := by positivity
  have ht : (2:ℝ)^(-ell) ≤ 1/4 := by
    calc
      _ ≤ (2:ℝ)^(-2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = _ := by norm_num
  have hm : (1/2:ℝ)^n ≤ ((2:ℝ)^(-ell))^2 := by
    rw [show (1/2:ℝ)^n = (2:ℝ)^(-(n:ℝ)) by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow],
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
  calc
    _ ≤ 3*((2:ℝ)^(-ell))^2 := by gcongr
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left ht ht0,ht0]

end SqrtDiffusion.Algorithm.Digestion
