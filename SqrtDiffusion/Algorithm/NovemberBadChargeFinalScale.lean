import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Final scalar normalization for the bad-visit score coefficient and
conditional Hellinger comparison. The three probability/accuracy inputs
are kept explicit; this theorem does not establish the bad-visit or tail
estimates by itself. -/
namespace SqrtDiffusion.NovemberGridPadding.SinglePath

theorem paper_bad_charge_log6 {L0 L1 T η P J conf Cpred Cgrid : ℝ}
    (hL0 : 1 ≤ L0) (hL1 : 0 ≤ L1) (hT : 0 ≤ T)
    (hP : 0 ≤ P) (hJ : 0 ≤ J) (hη : 0 < η)
    (hconf : 0 ≤ conf) (hpred : 0 ≤ Cpred) (_hgrid : 0 ≤ Cgrid)
    (h1 : L1 ≤ conf*L0) (hPbound : P ≤ Cpred*L0^3)
    (hTbound : T ≤ L0) (hJbound : J ≤ Cgrid*L0) :
    L1*(P+L1)*T*J/η ≤ (conf*(Cpred+conf)*Cgrid)*L0^6/η := by
  have h0 : 0 ≤ L0 := le_trans zero_le_one hL0
  have hcub : L0 ≤ L0^3 := by
    have hy := mul_nonneg (sub_nonneg.mpr hL0) (mul_nonneg h0 h0)
    have hz := mul_nonneg (sub_nonneg.mpr hL0) h0
    nlinarith only [hy,hz]
  have hPL : P+L1 ≤ (Cpred+conf)*L0^3 := by
    have hx := add_le_add hPbound (h1.trans (mul_le_mul_of_nonneg_left hcub hconf))
    linarith only [hx]
  apply div_le_div_of_nonneg_right _ hη.le
  calc
    _ ≤ ((conf*L0)*((Cpred+conf)*L0^3))*L0*(Cgrid*L0) := by
      apply mul_le_mul _ hJbound hJ _
      · apply mul_le_mul _ hTbound hT _
        · exact mul_le_mul h1 hPL (add_nonneg hP hL1) (by positivity)
        · positivity
      · positivity
    _ = _ := by ring

theorem paper_hellinger_of_paid_inputs
    {loss ξ η L0 T M Num Bad Late CB : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) (hL0 : 1 ≤ L0)
    (hT : 0 ≤ T) (hTbound : T ≤ L0) (hM : 0 ≤ M)
    (hNum : Num ≤ ξ^2) (hBad : Bad ≤ ξ^2+CB*L0^6/η*M)
    (hLate : Late ≤ ξ^2)
    (hMain : loss ≤ 2*(ξ^2+4*(Num+2*Bad+4*(1+η)^2/η*(T*M)))+4*Late) :
    loss ≤ 30*ξ^2+(16*CB+128)*L0^6/η*M := by
  have h0 : 0 ≤ L0 := le_trans zero_le_one hL0
  have hp : L0 ≤ L0^6 := by
    calc
      L0 = L0^1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hL0 (by decide : 1 ≤ (6:ℕ))
  have hh : (1+η)^2 ≤ 4 := by
    convert pow_le_pow_left₀ (show 0 ≤ 1+η by positivity)
      (show 1+η ≤ 2 by linarith) 2 using 1
    norm_num
  have hcoef : (4*(1+η)^2/η)*(T*M) ≤ (16*L0^6/η)*M := by
    have hT6 : T ≤ L0^6 := hTbound.trans hp
    calc
      _ = (4/η)*(((1+η)^2*T)*M) := by ring
      _ ≤ (4/η)*((4*L0^6)*M) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul hh hT6 hT (by norm_num)) hM
      _ = _ := by ring
  calc
    loss ≤ _ := hMain
    _ ≤ 30*ξ^2+(16*CB+128)*L0^6/η*M := by
      have heq : (16*CB+128)*L0^6/η*M =
          16*(CB*L0^6/η*M)+8*((16*L0^6/η)*M) := by ring
      rw [heq]
      linarith only [hNum,hBad,hLate,hcoef]

end SqrtDiffusion.NovemberGridPadding.SinglePath
