import SqrtDiffusion.November.PrescribedHalfEtaCap
import Mathlib.Analysis.SpecialFunctions.Log.Base

open Real SqrtDiffusion.Algorithm.UniformDyadicSelector
noncomputable section
namespace SqrtDiffusion.November

/-- Appendix D upper rounding for the literal natural ceiling and binary
logarithm floor. The fine-cell count and both lengths start from U and σ. -/
theorem visit_schedule_coarse_upper {U d₁ σ η : ℝ} (hU : 0<U) (hd : 1≤d₁)
    (hs : 0<σ) (hη : η≤1) :
    let N := ⌈U*d₁/(4*σ)⌉₊
    let hf := U/N
    let m := max (η*d₁) (sqrt d₁)
    let J := ⌊logb 2 (4*σ/(hf*m))⌋₊
    0 < hf ∧ 0 < step hf J ∧ step hf J ≤ 4*σ/m := by
  intro N hf m J
  have dp : 0<d₁ := lt_of_lt_of_le zero_lt_one hd
  have npos : 0<N := Nat.ceil_pos.mpr (by positivity)
  have npos' : 0<(N:ℝ) := by exact_mod_cast npos
  have fp : 0<hf := div_pos hU npos'
  have mp : 0<m := lt_of_lt_of_le (sqrt_pos.mpr dp) (le_max_right _ _)
  have ma : m≤d₁ := max_le ((mul_le_mul_of_nonneg_right hη dp.le).trans_eq (one_mul _))
    ((sqrt_le_iff).mpr ⟨dp.le,by nlinarith only [mul_nonneg dp.le (sub_nonneg.mpr hd)]⟩)
  have coarseFine : hf*d₁≤4*σ := by
    have h := (div_le_iff₀ (show 0<4*σ by positivity)).mp (Nat.le_ceil (U*d₁/(4*σ)))
    change U/N*d₁ ≤ 4*σ
    rw [div_mul_eq_mul_div,div_le_iff₀ npos']
    simpa only [N,mul_comm] using h
  let x := 4*σ/(hf*m)
  have x1 : 1≤x := (one_le_div (mul_pos fp mp)).mpr ((mul_le_mul_of_nonneg_left ma fp.le).trans coarseFine)
  have lg : 0≤logb 2 x := logb_nonneg (by norm_num) x1
  have hj : (J:ℝ)≤logb 2 x := Nat.floor_le lg
  have bound := (le_logb_iff_rpow_le (by norm_num : (1:ℝ)<2) (zero_lt_one.trans_le x1)).mp hj
  rw [Real.rpow_natCast] at bound
  have hpow := (le_div_iff₀ (mul_pos fp mp)).mp bound
  refine ⟨fp,step_pos fp J,(le_div_iff₀ mp).mpr ?_⟩
  simpa only [step,cells,Nat.cast_pow,Nat.cast_ofNat,mul_assoc] using hpow

/-- No overflow is possible on the manuscript's actual rounded schedule
when η≥1/2, even for adversarial selector estimates and at η=1. -/
theorem physical_schedule_half_eta_cap {η U d₁ d σ p CM : ℝ}
    (hη : 1/2≤η) (hη1 : η≤1) (hU : 0<U) (hd : 1≤d₁) (hσ : 0<σ)
    (hp : 0≤p) (hCM : 2≤CM) :
    let N := ⌈U*d₁/(4*σ)⌉₊
    let hf := U/N
    let J := ⌊logb 2 (4*σ/(hf*max (η*d₁) (sqrt d₁)))⌋₊
    let M := prescribedCap CM U (step hf J) J p d
    N≤M ∧ ∀ est : ℕ → ℝ, fullVisits N J hf σ est ≤ M ∧
      run N J hf σ est (min M (fullVisits N J hf σ est)) = N := by
  intro N hf J M
  have grid := visit_schedule_coarse_upper hU hd hσ hη1
  exact prescribed_half_eta_cannot_exhaust hη hU.le (lt_of_lt_of_le zero_lt_one hd) hσ
    grid.2.1 hp hCM grid.2.2 J

end SqrtDiffusion.November
