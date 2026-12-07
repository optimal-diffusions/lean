import SqrtDiffusion.Legacy.Diffusion.ReverseDriftQuadrature
import SqrtDiffusion.Legacy.Diffusion.ReverseLaplacianQuadrature
import SqrtDiffusion.Legacy.Diffusion.ReverseTaylorCell

/-! # Literal finite-mesh expectation identity on the original experiment -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory Set Brownian
open scoped ENNReal BigOperators
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H]

private theorem sum_fin_sub_eq {N : ℕ} (g : Fin (N+1) → ℝ) :
    ∑ k : Fin N,(g k.succ-g k.castSucc)=g (Fin.last N)-g 0 := by
  have h₁ := Fin.sum_univ_succ g
  have h₂ := Fin.sum_univ_castSucc g
  rw [Finset.sum_sub_distrib]
  linarith

variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {D eta a b : ℝ} (hD : 0≤D)
variable (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂prior)≤ENNReal.ofReal D)
variable (heta : 0≤eta) (hab : a≤b) (x : H → EuclideanSpace ℝ ι)

def reverseDyadicTaylorError (f : EuclideanSpace ℝ ι → ℝ) (s t : Icc a b) (hst : s≤t)
    (n : ℕ) (ω : H × VectorPath a b ι) : ℝ :=
  ∑ k : Fin (2^n), reverseTaylorCellError prior hD hm heta hab x f
    (dyadicMeshTime s t hst n k.castSucc) (dyadicMeshTime s t hst n k.succ) ω

variable (μ : Measure H) [IsProbabilityMeasure μ]
variable {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
include hf hc

theorem integrable_reverseDyadicTaylorError (hx : Measurable x) (hx2 : MemLp x 2 μ)
    (s t : Icc a b) (hst : s≤t) (n : ℕ) :
    Integrable (reverseDyadicTaylorError prior hD hm heta hab x f s t hst n)
      (μ.prod (vectorPathLaw hab ι)) := by
  apply integrable_finsetSum
  intro k _
  exact integrable_reverseTaylorCellError prior hD hm heta hab x μ hf hc hx hx2
    (monotone_dyadicMeshPoint hst n (Nat.le_succ k.val))

theorem integral_reverseMesh (hx : Measurable x) (hx2 : MemLp x 2 μ)
    (s t : Icc a b) (hst : s≤t) (n : ℕ) :
    (∫ ω,f (reverseHistoryValue prior hD hm heta hab x t ω) ∂μ.prod (vectorPathLaw hab ι))-
      (∫ ω,f (reverseHistoryValue prior hD hm heta hab x s ω) ∂μ.prod (vectorPathLaw hab ι))=
      (∫ ω,reverseDyadicGradientDrift prior hD hm heta hab x f s t hst n ω ∂μ.prod (vectorPathLaw hab ι))+
      eta*reverseDyadicExpectedLaplacian prior hD hm heta hab x μ f s t hst n+
      (∫ ω,reverseDyadicTaylorError prior hD hm heta hab x f s t hst n ω ∂μ.prod (vectorPathLaw hab ι)) := by
  let P := μ.prod (vectorPathLaw hab ι)
  let q := dyadicMeshTime s t hst n
  have hq0 : q 0=s := by ext; simp [q,dyadicMeshTime]
  have hqN : q (Fin.last (2^n))=t := by ext; simp [q,dyadicMeshTime]
  have hcell (k : Fin (2^n)) := integral_reverseTaylorCell prior hD hm heta hab x μ hf hc hx hx2
    (s := q k.castSucc) (t := q k.succ) (monotone_dyadicMeshPoint hst n (Nat.le_succ k.val))
  have hsum := congrArg (fun F : Fin (2^n) → ℝ => ∑ k,F k) (funext hcell)
  have htel := sum_fin_sub_eq (fun k => ∫ ω,f (reverseHistoryValue prior hD hm heta hab x (q k) ω) ∂P)
  rw [hq0,hqN] at htel
  have hA (k : Fin (2^n)) : Integrable (fun ω => fderiv ℝ f
      (reverseHistoryValue prior hD hm heta hab x (q k.castSucc) ω)
      (reverseDriftIncrement prior hD hm heta hab x (q k.castSucc) (q k.succ) ω)) P :=
    Channel.integrable_compactTest_fderiv_apply hf hc
      ((adapted_reverseHistoryValue prior hD hm heta hab x hx _).mono ((brownianHistoryFiltration hab).le _) le_rfl)
      ((memLp_reverseDriftIncrement_two prior hD hm heta hab x μ hx hx2 _ _).integrable (by norm_num))
  have hE (k : Fin (2^n)) : Integrable (reverseTaylorCellError prior hD hm heta hab x f (q k.castSucc) (q k.succ)) P :=
    integrable_reverseTaylorCellError prior hD hm heta hab x μ hf hc hx hx2
      (monotone_dyadicMeshPoint hst n (Nat.le_succ k.val))
  simp only [reverseDyadicGradientDrift,reverseDyadicTaylorError]
  rw [integral_finsetSum _ (fun k _ => hA k),integral_finsetSum _ (fun k _ => hE k)]
  unfold reverseDyadicExpectedLaplacian
  simp only [Finset.sum_add_distrib] at hsum
  dsimp only [q,dyadicMeshTime] at hsum
  simp only [Fin.val_succ,Fin.val_castSucc,dyadicMeshPoint_succ_sub,← Finset.mul_sum] at hsum
  simpa only [q,P,dyadicMeshTime,Fin.val_succ,Fin.val_castSucc,mul_assoc] using htel.symm.trans hsum

end SqrtDiffusion.Diffusion
