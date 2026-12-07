import SqrtDiffusion.Published20261204.UncutCCDRChain
import SqrtDiffusion.Algorithm.NovemberFORSSourceHeatRowAccuracy
import SqrtDiffusion.Algorithm.NovemberFORSScoreTransferBudget

/-! Direct Appendix L.2 analytic ledger on an arbitrary published
physical clock. There is no intermediate finite rejection approximation
or legacy constraint on the ambient dimension. -/
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxRecDepth 4000
open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal
namespace SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS

local notation "V[" d "]" => EuclideanSpace ℝ (Fin d)

def uncutHeatCharge {d : ℕ} (π : Measure (V[d])) [IsProbabilityMeasure π]
    (score : ℝ → V[d] → V[d]) (u v : ℝ) : ℝ :=
  let Δ := Oracle.noiseVariance u - Oracle.noiseVariance v
  let H := Δ * Oracle.noiseVariance u / Oracle.noiseVariance v
  H*(PaperPhysicalInput.forsRawLoss π score u).toReal +
    Δ*(PaperPhysicalInput.forsRawLoss π score v).toReal

theorem uncutHeatCharge_nonneg {d : ℕ} (π : Measure (V[d])) [IsProbabilityMeasure π]
    (score : ℝ → V[d] → V[d]) (u v : ℝ) (h : u ≤ v) :
    0 ≤ uncutHeatCharge π score u v := by
  have hΔ : 0 ≤ Oracle.noiseVariance u-Oracle.noiseVariance v := by
    change 0 ≤ Real.exp (-2*u)-Real.exp (-2*v)
    exact sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith only [h]))
  unfold uncutHeatCharge
  have hu : 0 ≤ Oracle.noiseVariance u := Real.exp_nonneg _
  have hv : 0 ≤ Oracle.noiseVariance v := Real.exp_nonneg _
  exact add_nonneg
    (mul_nonneg (div_nonneg (mul_nonneg hΔ hu) hv) ENNReal.toReal_nonneg)
    (mul_nonneg hΔ ENNReal.toReal_nonneg)

/-- Analytic row and initializer ledger for the same genuinely
unbounded, counted CCDR chain. The actual printed mesh supplies these
hypotheses directly. -/
theorem trueUncutCountedSampler_KL_of_mesh_score (d k : ℕ)
    (π : Measure (V[d])) [IsProbabilityMeasure π]
    (score : ℝ → V[d] → V[d]) (hs : Measurable (Function.uncurry score))
    (c : ℕ → ℝ) (hc : ∀ j, c j ≤ c (j+1)) (hstrict : ∀ j<k, c j < c (j+1))
    {D δ ds s B Q : ℝ} (hD : 0 ≤ D)
    (hm : (∫⁻ z, ENNReal.ofReal (‖z‖^2) ∂π) ≤ ENNReal.ofReal D)
    (hδ : 0 < δ) (hd : 1 ≤ ds)
    (hds : Channel.intrinsicDimension (Fintype.card (Fin d)) δ π.support ≤ ds)
    (hS : 1 ≤ s) (hB : 0 ≤ B) (hQ : 0 ≤ Q)
    (hEnd : c k = -Real.log δ/2)
    (hinit : klDiv (Oracle.physicalOutputLaw π (c 0)) (physicalGaussianStart d (c 0)) ≤
      ENNReal.ofReal B)
    (hmesh : ∀ j<k, sourceNumericalMesh*(ds*s+s^2)*heatDelta (c j) (c (j+1)) ≤
      Oracle.noiseVariance (c (j+1)))
    (hrawFin : ∀ j≤k, PaperPhysicalInput.forsRawLoss π score (c j) ≠ ⊤)
    (hscore : (∑ j ∈ Finset.range k, uncutHeatCharge π score (c j) (c (j+1))) ≤ Q) :
    klDiv (gaussianVarianceTarget π δ)
        ((trueUncutCountedSampler d k (c 0) (fun j => (c j,c (j+1)))).outputLaw score) ≤
      ENNReal.ofReal (B + physicalFORSKLAbsoluteConstant*((k:ℝ)*Real.exp (-s) + Q)) := by
  let M := physicalFORSKLAbsoluteConstant
  have hM : 0 ≤ M := physicalFORSKLAbsoluteConstant_nonneg
  have hExp : 0 ≤ Real.exp (-s) := Real.exp_nonneg _
  have hmono : Monotone c := monotone_nat_of_le_succ hc
  let q := fun j => uncutHeatCharge π score (c j) (c (j+1))
  have hq (j : ℕ) : 0 ≤ q j := uncutHeatCharge_nonneg π score _ _ (hc j)
  have hrow (j : ℕ) (hj : j < k) :
      heatRowKL π score hs (c j,c (j+1)) ≤ ENNReal.ofReal (M*(Real.exp (-s)+q j)) := by
    have hlast : c j ≤ -Real.log δ/2 :=
      (hmono hj.le).trans_eq hEnd
    have hnum := heatRowKL_exact_numerical π hD hm (hstrict j hj) hδ hlast hd hds hS (hmesh j hj)
    exact heatRowKL_score_transfer_budget π score hs (c j) (c (j+1)) (hstrict j hj)
      hExp hnum (hrawFin j hj.le) (hrawFin (j+1) (Nat.succ_le_of_lt hj))
  have hBudget : (∑ j ∈ Finset.range k, heatRowKL π score hs (c j,c (j+1))) ≤
      ENNReal.ofReal (M*((k:ℝ)*Real.exp (-s)+Q)) := by
    calc
      _ ≤ ∑ j ∈ Finset.range k, ENNReal.ofReal (M*(Real.exp (-s)+q j)) :=
        Finset.sum_le_sum fun j hj => hrow j (Finset.mem_range.mp hj)
      _ = ENNReal.ofReal (M*((k:ℝ)*Real.exp (-s)+∑ j ∈ Finset.range k, q j)) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg hM (add_nonneg hExp (hq j))),
          ← Finset.mul_sum,Finset.sum_add_distrib]
        simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (add_le_add_right hscore _) hM)
  have he : Oracle.physicalOutputLaw π (c k) = gaussianVarianceTarget π δ := by
    rw [hEnd,physicalOutputLaw_eq_gaussianVarianceTarget]
    congr 1
    unfold Oracle.noiseVariance
    rw [show -2*(-Real.log δ/2) = Real.log δ by ring,Real.exp_log hδ]
  rw [← he]
  refine (trueUncutCountedSampler_KL_from_local d k π score hs c hc).trans
    ((add_le_add hinit hBudget).trans_eq ?_)
  exact (ENNReal.ofReal_add hB (mul_nonneg hM (add_nonneg
    (mul_nonneg (Nat.cast_nonneg k) hExp) hQ))).symm

end SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
