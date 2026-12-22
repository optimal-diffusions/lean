import DiffusionLower.CurrentManuscript.LikelihoodJointKernel
import DiffusionLower.CurrentManuscript.DyadicShiftedWindow

/-! Sum the actual empirical probabilities over literal dyadic sizes before taking tails. -/

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace DiffusionLower.CurrentManuscript
open SquareRoot.ImportanceCutoff
set_option maxHeartbeats 1200000

theorem likelihood_joint_dyadic_sum {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {m N : ℕ}
    (W : α → ℝ) (f : α → EuclideanSpace ℝ (Fin m))
    (hW : Measurable W) (hWp : ∀y,0<W y) (hWi : Integrable W μ)
    (hW1 : ∫y,W y ∂μ=1) (hf : Measurable f)
    (C : ℝ) (hC : 0≤C) (hBound : ∀y,‖f y‖≤C)
    (hmean : ∀A,0<A → (∫y,truncatedWeightedVector W f A y ∂μ)=0)
    {D ξ w I : ℝ} (hD : 0<D) (hξ : 0<ξ) (hw : 0≤w)
    (s : Finset ℕ) (hs : s⊆Finset.range N)
    (hout : ∀j∈s,2*w < |Real.log (ξ/D)+j*Real.log 2-I|) :
    (∑j∈s,(iidLaw μ (2^j)).real {X | 2<likelihoodAverage W (2^j) X ∨ ξ<‖weightedAverage W f (2^j) X‖})≤
      (2*D/ξ+ξ/D+4*C^2/(D*ξ))*(4*(weightedLaw μ W).real {y | w < |Real.log (W y)-I|}+4*Real.exp (-w/2)) := by
  let ν := weightedLaw μ W
  let _ : IsProbabilityMeasure ν := weightedLaw_isProbabilityMeasure μ hWi (fun y => (hWp y).le) hW1
  let B := 2*D/ξ+ξ/D+4*C^2/(D*ξ)
  have hB : 0≤B := by dsimp [B]; positivity
  have hEach (j : ℕ) :
      (iidLaw μ (2^j)).real {X | 2<likelihoodAverage W (2^j) X ∨ ξ<‖weightedAverage W f (2^j) X‖}≤
        B*(∫y,Real.exp (-|Real.log (W y)-(Real.log (ξ/D)+j*Real.log 2)|) ∂ν) := by
    let n : ℕ := 2^j
    let A : ℝ := (n:ℝ)*ξ/D
    have hn : 0<n := by dsimp [n]; positivity
    have hnR : 0<(n:ℝ) := Nat.cast_pos.mpr hn
    have hA : 0<A := by dsimp [A]; positivity
    have hp := likelihood_joint_probability_kernel μ W f hW hWp hWi hW1 hf C hC hBound hA hξ hn (hmean A hA)
    have hcoeff : 2*(n:ℝ)/A+A/(n:ℝ)+4*A*C^2/((n:ℝ)*ξ^2)=B := by
      dsimp [A,B]
      field_simp
    have hlog : Real.log A=Real.log (ξ/D)+j*Real.log 2 := by
      rw [show A=(ξ/D)*(n:ℝ) by dsimp [A]; ring,Real.log_mul (div_pos hξ hD).ne' hnR.ne']
      dsimp [n]
      rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    rw [hcoeff,hlog] at hp
    exact hp
  have hsum := Finset.sum_le_sum (fun j (_hj : j∈s) => hEach j)
  rw [← Finset.mul_sum] at hsum
  apply hsum.trans
  exact mul_le_mul_of_nonneg_left (integrated_dyadic_shifted_window ν s hs (fun y => Real.log (W y))
    (by fun_prop) (Real.log (ξ/D)) I w hw hout) hB

end DiffusionLower.CurrentManuscript
