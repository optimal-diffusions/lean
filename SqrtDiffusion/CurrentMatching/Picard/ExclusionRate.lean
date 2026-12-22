import SqrtDiffusion.CurrentMatching.Picard.Exclusion
import SqrtDiffusion.Algorithm.NovemberIndependentPaperPredata

/-! Absolute exponential exclusion for the literal ceil(16 ell)+1 tests. -/
noncomputable section
open MeasureTheory Set Real
open scoped ENNReal
namespace SqrtDiffusion.CurrentMatching.Picard
open SqrtDiffusion.NovemberGridPadding.SinglePath
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

def exclusionConstant : ℝ := 162*transportConstant*exp 3

theorem exclusionConstant_pos : 0<exclusionConstant := by
  have h:=transportConstant_pos
  unfold exclusionConstant
  positivity

set_option maxHeartbeats 1200000 in
theorem retained_exclusion_rate (P : Parameters) (s : ℝ) (hprior : MemLp id 2 prior)
    (hAmp : P.cA≤1/128) (hL : P.p*P.h*P.L≤transportReserve)
    (hD : P.p*P.h*sqrt P.D≤transportReserve) (hτ : P.τ≤1/(P.p*P.D))
    {ell : ℝ} (hell : 1≤ell) (hBank : log P.D≤ell) (hκ : P.κ=paperFixedSpacing*ell) :
    (SqrtDiffusion.Channel.outputLaw prior s)
      (initialSet prior s P.D 128 P.L\retainedSet prior P s (Nat.ceil (16*ell)+1))≤
        ENNReal.ofReal (exclusionConstant*exp (-ell)) := by
  have he0 : 0≤ell:=by linarith
  have hD0 : 0<P.D:=by linarith [P.dimension]
  have hT:=transportConstant_pos
  let N:=Nat.ceil (16*ell)+1
  have hn : (N:ℝ)≤18*ell := by
    have H:=(Nat.ceil_lt_add_one (show 0≤16*ell by positivity)).le
    dsimp [N]
    push_cast
    linarith
  have hn' : (N:ℝ≥0∞)≤ENNReal.ofReal (18*ell) := by exact_mod_cast (ENNReal.ofReal_le_ofReal hn)
  have hInv : (ENNReal.ofReal (exp (P.κ-3)))⁻¹=ENNReal.ofReal (exp (3-P.κ)) := by
    rw [← ENNReal.ofReal_inv_of_pos (exp_pos _),← exp_neg]
    congr 1
    ring
  have hPrefactor : (N:ℝ≥0∞)*ENNReal.ofReal (9*P.D)*
      (ENNReal.ofReal transportConstant/ENNReal.ofReal (exp (P.κ-3)))≤
      ENNReal.ofReal (exclusionConstant*ell*P.D*exp (-P.κ)) := by
    rw [div_eq_mul_inv,hInv]
    calc
      _≤ENNReal.ofReal (18*ell)*ENNReal.ofReal (9*P.D)*
        (ENNReal.ofReal transportConstant*ENNReal.ofReal (exp (3-P.κ))) := by gcongr
      _=ENNReal.ofReal ((18*ell)*(9*P.D)*(transportConstant*exp (3-P.κ))) := by
        simp only [ENNReal.ofReal_mul (show 0≤18*ell by positivity),
          ENNReal.ofReal_mul (show 0≤transportConstant from hT.le),
          ENNReal.ofReal_mul (show 0≤18*ell*(9*P.D) by positivity)]
      _=_ := by
        congr 1
        rw [show 3-P.κ=3+(-P.κ) by ring,exp_add]
        unfold exclusionConstant
        ring
  have hDim : P.D≤exp ell := by rw [← exp_log hD0]; exact exp_le_exp.2 hBank
  have hEll : ell≤exp ell := by linarith [add_one_le_exp ell]
  have hRate : ell*P.D*exp (-P.κ)≤exp (-ell) := by
    calc
      _≤exp ell*exp ell*exp (-P.κ) := by gcongr
      _=exp (2*ell-P.κ) := by rw [← exp_add,← exp_add]; congr 1; ring
      _≤_ := exp_le_exp.2 (by rw [hκ]; norm_num [paperFixedSpacing]; linarith)
  apply (retained_exclusion prior P s hprior hAmp hL hD hτ N).trans
  apply hPrefactor.trans
  apply ENNReal.ofReal_le_ofReal
  have H:=mul_le_mul_of_nonneg_left hRate exclusionConstant_pos.le
  convert H using 1; ring

end SqrtDiffusion.CurrentMatching.Picard
