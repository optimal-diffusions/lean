import SqrtDiffusion.Algorithm.NovemberFORSScoreTransferHeat
import SqrtDiffusion.Algorithm.NovemberFORSLocalBudgetSum

/-! The literal F.2 bound in exactly the real budget shape consumed by
the manuscript clock and two-score telescope. The score losses are
converted to reals only after their finiteness has been established. -/
noncomputable section
set_option maxHeartbeats 3700000
open MeasureTheory ProbabilityTheory InformationTheory SqrtDiffusion.Algorithm.Execution Set
open SqrtDiffusion.Simulation
open scoped ENNReal
namespace SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

def physicalFORSKLAbsoluteConstant : ℝ :=
  physicalFORSKLBaseConstant 1 + physicalFORSKLMeanConstant 1 + 2*physicalFORSKLRiskConstant 1

theorem physicalFORSKLAbsoluteConstant_nonneg : 0≤physicalFORSKLAbsoluteConstant := by
  unfold physicalFORSKLAbsoluteConstant physicalFORSKLBaseConstant physicalFORSKLMeanConstant
    physicalFORSKLRiskConstant physicalFORSKLCostConstant
  positivity

set_option maxHeartbeats 4700000 in
/-- Finite input defect and finite hot/cold raw risks yield an actual
non-totalized finite forward KL budget on the same heat bridge. -/
theorem heatRowKL_score_transfer_budget (π : Measure V) [IsProbabilityMeasure π]
    (score : ℝ → V → V) (hs : Measurable (Function.uncurry score))
    (u v : ℝ) (huv : u<v) {r : ℝ} (hr : 0≤r)
    (hRef : heatRowKL π (exactVarianceScore π) (measurable_exactVarianceScore π) (u,v) ≤ ENNReal.ofReal r)
    (hhot : PaperPhysicalInput.forsRawLoss π score u ≠ ∞)
    (hcold : PaperPhysicalInput.forsRawLoss π score v ≠ ∞) :
    let Δ := Oracle.noiseVariance u-Oracle.noiseVariance v
    let H := Δ*Oracle.noiseVariance u/Oracle.noiseVariance v
    heatRowKL π score hs (u,v) ≤ ENNReal.ofReal (physicalFORSKLAbsoluteConstant *
      (r+ (H*(PaperPhysicalInput.forsRawLoss π score u).toReal +
        Δ*(PaperPhysicalInput.forsRawLoss π score v).toReal))) := by
  intro Δ H
  let A := physicalFORSKLBaseConstant 1
  let M := physicalFORSKLMeanConstant 1
  let D := physicalFORSKLRiskConstant 1
  let C := physicalFORSKLAbsoluteConstant
  let Lh := PaperPhysicalInput.forsRawLoss π score u
  let Lc := PaperPhysicalInput.forsRawLoss π score v
  let Sh := H*Lh.toReal
  let Sc := Δ*Lc.toReal
  have hD : 0≤D := by dsimp only [D,physicalFORSKLRiskConstant,physicalFORSKLCostConstant]; positivity
  have hM : 0≤M := by dsimp only [M,physicalFORSKLMeanConstant]; positivity
  have hA : 0≤A := by dsimp only [A,physicalFORSKLBaseConstant]; positivity
  have hΔ : 0≤Δ := by
    change 0≤Real.exp (-2*u)-Real.exp (-2*v)
    exact sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith only [huv]))
  have hH : 0≤H := div_nonneg (mul_nonneg hΔ (Real.exp_nonneg _)) (Real.exp_nonneg _)
  have hSh : 0≤Sh := mul_nonneg hH ENNReal.toReal_nonneg
  have hSc : 0≤Sc := mul_nonneg hΔ ENNReal.toReal_nonneg
  have h := heatRowKL_score_transfer π score hs u v huv
  change heatRowKL π score hs (u,v) ≤
    ENNReal.ofReal A*heatRowKL π (exactVarianceScore π) (measurable_exactVarianceScore π) (u,v) +
    ENNReal.ofReal (M+D)*(ENNReal.ofReal H*Lh) + ENNReal.ofReal D*(ENNReal.ofReal Δ*Lc) at h
  have hHot : ENNReal.ofReal H*Lh = ENNReal.ofReal Sh := by
    change Lh ≠ ∞ at hhot
    rw [←ENNReal.ofReal_toReal hhot, ←ENNReal.ofReal_mul hH]
  have hCold : ENNReal.ofReal Δ*Lc = ENNReal.ofReal Sc := by
    change Lc ≠ ∞ at hcold
    rw [←ENNReal.ofReal_toReal hcold, ←ENNReal.ofReal_mul hΔ]
  rw [hHot,hCold] at h
  apply h.trans
  change _ ≤ ENNReal.ofReal (C*(r+(Sh+Sc)))
  calc
    _ ≤ ENNReal.ofReal A*ENNReal.ofReal r+ENNReal.ofReal (M+D)*ENNReal.ofReal Sh+
      ENNReal.ofReal D*ENNReal.ofReal Sc :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hRef bot_le) le_rfl) le_rfl
    _ = ENNReal.ofReal (A*r+(M+D)*Sh+D*Sc) := by
      rw [←ENNReal.ofReal_mul hA,←ENNReal.ofReal_mul (add_nonneg hM hD),←ENNReal.ofReal_mul hD,
        ←ENNReal.ofReal_add (mul_nonneg hA hr) (mul_nonneg (add_nonneg hM hD) hSh),
        ←ENNReal.ofReal_add (add_nonneg (mul_nonneg hA hr) (mul_nonneg (add_nonneg hM hD) hSh))
          (mul_nonneg hD hSc)]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hCA : A≤C := by
        change A≤A+M+2*D
        linarith only [hM,hD]
      have hCM : M+D≤C := by
        change M+D≤A+M+2*D
        linarith only [hA,hD]
      have hCD : D≤C := by
        change D≤A+M+2*D
        linarith only [hA,hM,hD]
      have h₁ := mul_le_mul_of_nonneg_right hCA hr
      have h₂ := mul_le_mul_of_nonneg_right hCM hSh
      have h₃ := mul_le_mul_of_nonneg_right hCD hSc
      linarith only [h₁,h₂,h₃]

end SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS

namespace SqrtDiffusion.NovemberGridPadding.SinglePath.PaperPhysicalInput
open CappedFORS
variable {d : ℕ} (X : PaperPhysicalInput d)
local notation "V" => EuclideanSpace ℝ (Fin d)

theorem forsClock_succ_lt_of_pos {K : ℕ} (hK : 0<K) (i : ℕ) :
    X.forsClock K (i+1) < X.forsClock K i := by
  have hk : 0<(K:ℝ) := by exact_mod_cast hK
  have hi : (i:ℝ) < ((i+1:ℕ):ℝ) := by exact_mod_cast Nat.lt_succ_self i
  have h := mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hi hk) X.fors_horizon_pos
  unfold forsClock
  linarith only [h]

/-- Adapter: an exact-score local error bound on the actual row and the
variance-weighted raw contract imply the local bound required by the
checked manuscript budget sum. No assumption on pointwise score risk. -/
theorem forsScoreTransfer_on_clock (π : Measure V) [IsProbabilityMeasure π]
    (score : ℝ → V → V) (hs : Measurable (Function.uncurry score))
    (εsc : ℝ) (hraw : ∀ u∈Icc X.a X.b, ENNReal.ofReal (Oracle.noiseVariance u) *
      forsRawLoss π score u ≤ ENNReal.ofReal (εsc^2))
    {K : ℕ} (hK : 0<K) {i : ℕ} (hi : i<K) {r : ℝ} (hr : 0≤r)
    (hRef : heatRowKL π (exactVarianceScore π) (measurable_exactVarianceScore π)
      (X.forsClock K (i+1), X.forsClock K i) ≤ ENNReal.ofReal r) :
    heatRowKL π score hs (X.forsClock K (i+1),X.forsClock K i) ≤
      ENNReal.ofReal (physicalFORSKLAbsoluteConstant*(r+X.localPhysicalScoreCharge π score K i)) := by
  have h1 := (X.fors_raw_score_contract π score εsc hraw _ (X.forsClock_mem hK hi)).1
  have h2 := (X.fors_raw_score_contract π score εsc hraw _ (X.forsClock_mem hK hi.le)).1
  have h := heatRowKL_score_transfer_budget π score hs _ _ (X.forsClock_succ_lt_of_pos hK i) hr hRef h1 h2
  change _ ≤ ENNReal.ofReal (physicalFORSKLAbsoluteConstant*
    (r+(((X.forsVariance K (i+1)-X.forsVariance K i)*X.forsVariance K (i+1)/X.forsVariance K i) *
        (forsRawLoss π score (X.forsClock K (i+1))).toReal +
      (X.forsVariance K (i+1)-X.forsVariance K i) *
        (forsRawLoss π score (X.forsClock K i)).toReal))) at h
  simpa only [localPhysicalScoreCharge,forsIncrement,mul_div_assoc] using h

end SqrtDiffusion.NovemberGridPadding.SinglePath.PaperPhysicalInput
