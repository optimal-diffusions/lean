import SqrtDiffusion.Algorithm.NovemberCappedRejectionForwardKLTape
import SqrtDiffusion.Algorithm.NovemberFORSSourceHeatGrid
import SqrtDiffusion.Algorithm.NovemberFORSSourcePoissonCut
import SqrtDiffusion.Algorithm.NovemberPaperVisitClockTail

/-! Hard pathwise query count for the doubly capped FORS program, at the
actual geometric heat grid and the explicit accuracy-driven Poisson and
attempt caps. No relation between the logarithmic and dimensional scales
is assumed. -/
noncomputable section
open MeasureTheory SqrtDiffusion.Simulation SqrtDiffusion.Algorithm.Execution
open scoped NNReal
namespace SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS

def hardLogCoeff (C : ℝ) := Real.log 4+Real.log (2*(4*C+1)+1)+5
def hardFactorCoeff (C : ℝ) := (2+hardLogCoeff C)/Real.log 2+1
def hardAttemptCoeff (C p : ℝ) := hardLogCoeff C/(p/2)+1
def hardQueryCoeff (C p : ℝ) := (hardFactorCoeff C*hardAttemptCoeff C p+1)*(4*C+1)

theorem full_cap_log_le {C ds L ξ : ℝ} (hC : 1 ≤ C) (hL : 1 ≤ L)
    (hdsL : ds ≤ Real.exp L) (hξ : 0 < ξ) (hξL : Real.exp (-2*L) ≤ ξ^2)
    (k : ℕ) (hk : (k:ℝ) ≤ (4*C+1)*(ds*L^2+L^3)) :
    Real.log (1/rejectionRowTolerance k (ξ^2/2)) ≤ hardLogCoeff C*L := by
  let A := 4*C+1
  have hA : 1 ≤ A := by dsimp [A]; linarith only [hC]
  have hA0 := zero_le_one.trans hA
  have hL0 := zero_le_one.trans hL
  have he := Real.exp_pos L
  have hLe : L ≤ Real.exp L := by linarith only [Real.add_one_le_exp L]
  have hE3 : Real.exp L ^ 3 = Real.exp (3*L) := by simpa only [Nat.cast_ofNat] using (Real.exp_nat_mul L 3).symm
  have hdse : ds*L^2 ≤ Real.exp L ^ 3 := by
    calc
      _ ≤ Real.exp L*(Real.exp L)^2 := mul_le_mul hdsL (pow_le_pow_left₀ hL0 hLe 2) (sq_nonneg _) he.le
      _ = _ := by ring
  have hkeep : (k:ℝ)+1 ≤ (2*A+1)*Real.exp (3*L) := by
    have hki : (k:ℝ) ≤ A*(Real.exp L^3+Real.exp L^3) := hk.trans
      (mul_le_mul_of_nonneg_left (add_le_add hdse (pow_le_pow_left₀ hL0 hLe 3)) hA0)
    rw [hE3] at hki
    have he3 := Real.one_le_exp (by positivity : 0 ≤ 3*L)
    linarith only [hki,he3]
  have hkp : 0 < (k:ℝ)+1 := by positivity
  have hAb : 0 < 2*A+1 := by positivity
  have hklog := Real.log_le_log hkp hkeep
  rw [Real.log_mul hAb.ne' (Real.exp_pos _).ne',Real.log_exp] at hklog
  have hξp := sq_pos_of_pos hξ
  have hξlog := Real.log_le_log (Real.exp_pos _) hξL
  rw [Real.log_exp] at hξlog
  have hEq : 1/rejectionRowTolerance k (ξ^2/2) = 4*((k:ℝ)+1)/ξ^2 := by
    unfold rejectionRowTolerance
    field_simp
    ring
  rw [hEq,Real.log_div (by positivity : 0 < 4*((k:ℝ)+1)).ne' hξp.ne',
    Real.log_mul (by norm_num : (4:ℝ) ≠ 0) hkp.ne']
  have hb : 0 ≤ Real.log 4 + Real.log (2*A+1) :=
    add_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by linarith only [hA]))
  have hbl : Real.log 4 + Real.log (2*A+1) ≤ (Real.log 4+Real.log (2*A+1))*L := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hL hb
  change _ ≤ (Real.log 4+Real.log (2*A+1)+5)*L
  linarith only [hklog,hξlog,hbl]

theorem doubly_capped_paid_query_count {d : ℕ} (X : PaperPhysicalInput d) {C p : ℝ}
    (hC : 1 ≤ C) (hp : 0 < p) :
    let k := X.forsCount (C*(X.ds+X.L)*X.L)
    let e := rejectionRowTolerance k (X.ξ^2/2)
    let n := CCDR.innerQueryCutoff e
    let R := finiteRejectionAttemptCap k (X.ξ^2/2) (p/2)
    (((n*R+1)*k : ℕ):ℝ) ≤ hardQueryCoeff C p*(X.ds*X.L^4+X.L^5) := by
  intro k e n R
  let L := X.L
  let ds := X.ds
  let H := hardLogCoeff C
  let A := 4*C+1
  have hLs := paper_query_log_bounds X.hAmbient X.etaPos X.etaLe X.deltaPos X.deltaLe X.xiPos X.xiLt
  have hL : 1 ≤ L := hLs.1
  have hL0 := zero_le_one.trans hL
  have hdL : ds ≤ Real.exp L := X.intrinsicAmbient.trans hLs.2.1
  have hξ := (paper_visit_clock_tail_from_inputs X.hAmbient X.deltaPos X.deltaLe X.etaPos X.etaLe
    X.xiPos X.xiLt).2.2.2.2.1
  have hk : (k:ℝ) ≤ A*(ds*L^2+L^3) := X.fors_count_query_shape hC
  have hlog : Real.log (1/e) ≤ H*L := full_cap_log_le hC hL hdL X.xiPos hξ k hk
  have he : 0 < e := rejectionRowTolerance_pos k (half_pos (sq_pos_of_pos X.xiPos))
  have hε : X.ξ^2/2 ≤ 1 := by
    nlinarith only [X.xiPos,X.xiLt,mul_nonneg X.xiPos.le (sub_nonneg.mpr X.xiLt.le)]
  have heh : e ≤ 1/2 := rejectionRowTolerance_half k hε
  have hlog0 : 0 ≤ Real.log (1/e) := Real.log_nonneg ((le_div_iff₀ he).2 (by linarith only [heh]))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd := half_pos hp
  have hN : (n:ℝ) ≤ hardFactorCoeff C * L := by
    have hn : (n:ℝ) ≤ (2+Real.log (1/e))/Real.log 2 + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hnl : 2+Real.log (1/e) ≤ (2+H)*L := by linarith only [hL,hlog]
    have hdiv := div_le_div_of_nonneg_right hnl hlog2.le
    calc
      _ ≤ _ := hn
      _ ≤ ((2+H)*L)/Real.log 2+L := add_le_add hdiv hL
      _ = _ := by unfold hardFactorCoeff; dsimp only [H]; ring
  have hR : (R:ℝ) ≤ hardAttemptCoeff C p * L := by
    have hR₀ : (R:ℝ) ≤ Real.log (1/e)/(p/2)+1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hdiv := div_le_div_of_nonneg_right hlog hd.le
    calc
      _ ≤ _ := hR₀
      _ ≤ H*L/(p/2)+L := add_le_add hdiv hL
      _ = _ := by unfold hardAttemptCoeff; dsimp only [H]; ring
  have hN0 : 0 ≤ hardFactorCoeff C * L := (Nat.cast_nonneg n).trans hN
  have hNR := mul_le_mul hN hR (Nat.cast_nonneg R) hN0
  have hpair : (n:ℝ)*(R:ℝ)+1 ≤ (hardFactorCoeff C*hardAttemptCoeff C p+1)*L^2 := by
    have hl2 := one_le_pow₀ hL (n:=2)
    nlinarith only [hNR,hl2]
  have hpair0 := (show 0 ≤ (n:ℝ)*(R:ℝ)+1 by positivity).trans hpair
  push_cast
  calc
    _ ≤ ((hardFactorCoeff C*hardAttemptCoeff C p+1)*L^2)*(A*(ds*L^2+L^3)) :=
      mul_le_mul hpair hk (Nat.cast_nonneg k) hpair0
    _ = _ := by unfold hardQueryCoeff; dsimp only [ds,L,A]; ring

theorem hardQueryCoeff_pos {C p : ℝ} (hC : 1 ≤ C) (hp : 0 < p) : 0 < hardQueryCoeff C p := by
  have hc : 0 < C := zero_lt_one.trans_le hC
  have hA : 0 ≤ Real.log (2*(4*C+1)+1) := Real.log_nonneg (by linarith)
  have hB : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold hardQueryCoeff hardFactorCoeff hardAttemptCoeff hardLogCoeff
  positivity

/-- The scalar estimate applies to every actual adaptive sequence of oracle
replies, hence to the hard count rather than an expectation or tail bound. -/
theorem paidFiniteFORS_replies_hard_query_shape {d : ℕ} (X : PaperPhysicalInput d) {C p : ℝ}
    (hC : 1 ≤ C) (hp : 0 < p) :
    let k := X.forsCount (C*(X.ds+X.L)*X.L)
    let n := CCDR.innerQueryCutoff (rejectionRowTolerance k (X.ξ^2/2))
    let R := finiteRejectionAttemptCap k (X.ξ^2/2) (p/2)
    ∀ (uInit : ℝ) (clock : Fin k → ℝ × ℝ) (w : FullTape d k R n)
      (x : EuclideanSpace ℝ (Fin d)) (tr : List (ScoreEvent (Fin d))),
      ScoreProgram.Replies (paidFiniteFORS 1 uInit clock w) x tr →
        (tr.length : ℝ) ≤ hardQueryCoeff C p*(X.ds*X.L^4+X.L^5) := by
  intro k n R uInit clock w x tr hr
  have h := (paidFiniteFORS_calls 1 uInit clock w).replies_length hr
  exact (show (tr.length:ℝ) ≤ (((n*R+1)*k:ℕ):ℝ) by exact_mod_cast h).trans
    (doubly_capped_paid_query_count X hC hp)

end SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
