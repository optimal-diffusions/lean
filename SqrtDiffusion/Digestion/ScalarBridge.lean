import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Quantitative changes of log and error tolerances in digestion.pdf, §1. -/

noncomputable section
namespace SqrtDiffusion.Digestion

def accuracyDivisor (K : ℝ) : ℝ := 4 * (1 + Real.sqrt K)

/-- Absolute multiplier in the paper's `ℓ = C⋆ log(2d/(ηδε))`. -/
def logConstant (K : ℝ) : ℝ :=
  (4 + 4*K + Real.sqrt K) * (1 + Real.log (accuracyDivisor K) / Real.log 2)

def paperLog (K d η δ ε : ℝ) : ℝ := logConstant K * Real.log (2*d/(η*δ*ε))

def novemberAccuracy (K ε : ℝ) : ℝ := ε / accuracyDivisor K

theorem accuracyDivisor_ge_four (K : ℝ) : 4 ≤ accuracyDivisor K := by
  unfold accuracyDivisor
  nlinarith [Real.sqrt_nonneg K]

theorem novemberAccuracy_pos (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    0 < novemberAccuracy K ε :=
  div_pos hε ((by norm_num : (0:ℝ) < 4).trans_le (accuracyDivisor_ge_four K))

theorem novemberAccuracy_lt_quarter (K : ℝ) {ε : ℝ} (hε : ε < 1) :
    novemberAccuracy K ε < 1/4 := by
  have h := accuracyDivisor_ge_four K
  apply (div_lt_iff₀ ((by norm_num : (0:ℝ)<4).trans_le h)).mpr
  linarith

theorem sqrt_mul_novemberAccuracy_le (K : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    Real.sqrt K * novemberAccuracy K ε ≤ ε := by
  have hR : 0 < accuracyDivisor K :=
    (by norm_num : (0:ℝ)<4).trans_le (accuracyDivisor_ge_four K)
  unfold novemberAccuracy
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hR).2
  unfold accuracyDivisor
  nlinarith [mul_nonneg hε (Real.sqrt_nonneg K)]

/-- The old calibrated logarithm is paid even if the ambient dimension is
doubled to pad a one-dimensional caller. -/
theorem novemberLog_scaled_le {K d D η δ ε : ℝ} (hK : 0 ≤ K)
    (hd : 1 ≤ d) (hD : 0 < D) (hDpad : D ≤ 2*d)
    (hη : 0 < η) (hη' : η ≤ 1) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hε : 0 < ε) (hε' : ε ≤ 1) :
    (4+4*K+Real.sqrt K) * Real.log (D/(η*Real.sqrt δ*novemberAccuracy K ε)) ≤
      paperLog K d η δ ε := by
  let R := accuracyDivisor K
  let A := 2*d/(η*δ*ε)
  have hR : 0 < R := (by norm_num : (0:ℝ)<4).trans_le (accuracyDivisor_ge_four K)
  have hR1 : 1 ≤ R := (by norm_num : (1:ℝ)≤4).trans (accuracyDivisor_ge_four K)
  have hlogR : 0 ≤ Real.log R := Real.log_nonneg hR1
  have hlog2 : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hden : 0 < η*δ*ε := by positivity
  have hden1 : η*δ*ε ≤ 1 := by
    calc
      η*δ*ε ≤ 1*1*1 :=
        mul_le_mul (mul_le_mul hη' hδ' hδ.le zero_le_one) hε' hε.le (by norm_num)
      _ = 1 := by norm_num
  have hA2 : 2 ≤ A := by
    dsimp only [A]
    apply (le_div_iff₀ hden).2
    linarith
  have hA : 0 < A := (by norm_num : (0:ℝ)<2).trans_le hA2
  have hlogA : Real.log 2 ≤ Real.log A := Real.log_le_log (by norm_num) hA2
  have hsδ : δ ≤ Real.sqrt δ := by
    have hz := Real.sqrt_nonneg δ
    have hz1 : Real.sqrt δ ≤ 1 := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hδ'
    nlinarith [Real.sq_sqrt hδ.le, mul_nonneg hz (sub_nonneg.mpr hz1)]
  have hden' : 0 < η*Real.sqrt δ*novemberAccuracy K ε := by
    exact mul_pos (mul_pos hη (Real.sqrt_pos.mpr hδ)) (novemberAccuracy_pos K hε)
  have hstep :
      D/(η*Real.sqrt δ*novemberAccuracy K ε) ≤ A*R := by
    change D/(η*Real.sqrt δ*(ε/R)) ≤ (2*d/(η*δ*ε))*R
    have hSd : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
    have hfrac :
        D/(η*Real.sqrt δ*ε) ≤ 2*d/(η*δ*ε) := by
      refine (div_le_div_of_nonneg_right hDpad (by positivity : 0 ≤ η*Real.sqrt δ*ε)).trans ?_
      exact div_le_div_of_nonneg_left (by linarith : 0 ≤ 2*d) hden
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsδ hη.le) hε.le)
    have hEq :
        D/(η*Real.sqrt δ*(ε/R)) = (D/(η*Real.sqrt δ*ε))*R := by
      field_simp [hR.ne', hη.ne', hSd.ne', hε.ne']
    rw [hEq]
    exact mul_le_mul_of_nonneg_right hfrac hR.le
  have hlog := Real.log_le_log (div_pos hD hden') hstep
  rw [Real.log_mul hA.ne' hR.ne'] at hlog
  have hfactor : Real.log A + Real.log R ≤
      (1+Real.log R / Real.log 2)*Real.log A := by
    have he : (Real.log R / Real.log 2)*Real.log 2 = Real.log R :=
      div_mul_cancel₀ _ hlog2.ne'
    have hh := mul_le_mul_of_nonneg_left hlogA (div_nonneg hlogR hlog2.le)
    nlinarith
  have hmult : 0 ≤ 4+4*K+Real.sqrt K := by positivity
  unfold paperLog logConstant
  change (4+4*K+Real.sqrt K)*Real.log (D/(η*Real.sqrt δ*novemberAccuracy K ε))
    ≤ ((4+4*K+Real.sqrt K)*(1+Real.log R / Real.log 2))*Real.log A
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hlog.trans hfactor) hmult

theorem tv_error_absorb {K L ell η ε εsc H TV : ℝ} (hK : 0 ≤ K)
    (hL : 0 ≤ L) (hη : 0 < η) (hε : 0 ≤ ε) (hsc : 0 ≤ εsc)
    (hell : (4+4*K+Real.sqrt K)*L ≤ ell)
    (hTV : TV ≤ Real.sqrt H)
    (hH : H ≤ K*((novemberAccuracy K ε)^2+L^6/η*εsc^2)) :
    TV ≤ ε + εsc/Real.sqrt η*ell^3 := by
  let A := 4+4*K+Real.sqrt K
  have hA1 : 1 ≤ A := by dsimp only [A]; linarith [Real.sqrt_nonneg K]
  have hA0 : 0 ≤ A := zero_le_one.trans hA1
  have hell0 : 0 ≤ ell := (mul_nonneg hA0 hL).trans hell
  have hA3 : Real.sqrt K ≤ A^3 :=
    (by dsimp only [A]; linarith : Real.sqrt K ≤ A).trans
      (le_self_pow₀ hA1 (by norm_num))
  have hp : Real.sqrt K * L^3 ≤ ell^3 := by
    calc
      _ ≤ A^3*L^3 := mul_le_mul_of_nonneg_right hA3 (by positivity)
      _ = (A*L)^3 := (mul_pow _ _ _).symm
      _ ≤ ell^3 := pow_le_pow_left₀ (mul_nonneg hA0 hL) hell _
  have hs := sqrt_mul_novemberAccuracy_le K hε
  have hξ : 0 ≤ novemberAccuracy K ε :=
    div_nonneg hε ((by norm_num : (0:ℝ)≤4).trans (accuracyDivisor_ge_four K))
  have hsq1 := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg K) hξ) hs 2
  rw [mul_pow, Real.sq_sqrt hK] at hsq1
  let B := εsc/Real.sqrt η*ell^3
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have ht : Real.sqrt K*L^3*(εsc/Real.sqrt η) ≤ B := by
    have h' := mul_le_mul_of_nonneg_right hp (div_nonneg hsc (Real.sqrt_nonneg η))
    dsimp only [B]
    simpa only [mul_comm (ell^3)] using h'
  have ht0 : 0 ≤ Real.sqrt K*L^3*(εsc/Real.sqrt η) := by positivity
  have hsq2 := pow_le_pow_left₀ ht0 ht 2
  rw [mul_pow, mul_pow, Real.sq_sqrt hK, ← pow_mul, div_pow, Real.sq_sqrt hη.le] at hsq2
  norm_num at hsq2
  have hre : K*(L^6/η*εsc^2) ≤ B^2 := by
    convert hsq2 using 1
    ring
  refine hTV.trans ((Real.sqrt_le_iff).2 ⟨add_nonneg hε hB, hH.trans ?_⟩)
  nlinarith [mul_nonneg hε hB]

theorem query_rate_absorb {K s S η L ell Q : ℝ} (hK : 0 ≤ K)
    (hs : 1 ≤ s) (hS' : S ≤ 2*s)
    (hη : 0 ≤ η) (hL : 1 ≤ L)
    (hell : (4+4*K+Real.sqrt K)*L ≤ ell)
    (hQ : Q ≤ K*L^5*(η*S+Real.sqrt S+L)) :
    Q ≤ (Real.sqrt s+η*s)*ell^6 := by
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  have hs1 : 1 ≤ Real.sqrt s := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hs
  have hss : Real.sqrt S ≤ 2*Real.sqrt s := by
    apply (Real.sqrt_le_iff).2
    constructor
    · positivity
    · nlinarith [Real.sq_sqrt hs0]
  let B := Real.sqrt s+η*s
  have hB : 1 ≤ B := by dsimp only [B]; linarith [mul_nonneg hη hs0]
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hBL : B ≤ B*L := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hL hB0
  have hLB : L ≤ B*L := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hB hL0
  have hin : η*S+Real.sqrt S+L ≤ 4*B*L := by
    have t := mul_le_mul_of_nonneg_left hS' hη
    have hsum : η*S+Real.sqrt S ≤ 2*B := by
      dsimp only [B]; linarith
    nlinarith [mul_nonneg hB0 hL0]
  let A := 4+4*K+Real.sqrt K
  have hA1 : 1 ≤ A := by dsimp only [A]; linarith [Real.sqrt_nonneg K]
  have hA0 : 0 ≤ A := zero_le_one.trans hA1
  have hA6 : 4*K ≤ A^6 :=
    (by dsimp only [A]; linarith [Real.sqrt_nonneg K] : 4*K ≤ A).trans
      (le_self_pow₀ hA1 (by norm_num))
  have hpow : 4*K*L^6 ≤ ell^6 := by
    calc
      _ ≤ A^6*L^6 := mul_le_mul_of_nonneg_right hA6 (by positivity)
      _ = (A*L)^6 := (mul_pow _ _ _).symm
      _ ≤ ell^6 := pow_le_pow_left₀ (mul_nonneg hA0 hL0) hell _
  calc
    Q ≤ K*L^5*(η*S+Real.sqrt S+L) := hQ
    _ ≤ K*L^5*(4*B*L) := mul_le_mul_of_nonneg_left hin (by positivity)
    _ = B*(4*K*L^6) := by ring
    _ ≤ B*ell^6 := mul_le_mul_of_nonneg_left hpow hB0

end SqrtDiffusion.Digestion
