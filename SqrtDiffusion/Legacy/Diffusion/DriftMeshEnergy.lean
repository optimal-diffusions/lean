import SqrtDiffusion.Diffusion.DyadicMesh
import SqrtDiffusion.Diffusion.IntervalEnergy

/-! # Genuine drift-cell energy on the common dyadic mesh -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace SqrtDiffusion.Diffusion
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The literal finite sum of squared drift integrals on all cells. -/
def dyadicDriftEnergy (v : ℝ → V) (s t : ℝ) (n : ℕ) : ℝ :=
  ∑ k : Fin (2^n), ‖∫ u in dyadicMeshPoint s t n k.val..
    dyadicMeshPoint s t n (k.val+1), v u‖^2

theorem dyadicDriftEnergy_nonneg (v : ℝ → V) (s t : ℝ) (n : ℕ) :
    0 ≤ dyadicDriftEnergy v s t n := Finset.sum_nonneg (fun _ _ => sq_nonneg _)

@[simp] theorem dyadicDriftEnergy_self (v : ℝ → V) (s : ℝ) (n : ℕ) :
    dyadicDriftEnergy v s s n = 0 := by simp [dyadicDriftEnergy,dyadicMeshPoint]

omit [NormedSpace ℝ V] in
/-- Every actual cell has genuine vector and squared-norm integrals. -/
theorem dyadicDriftEnergy_cell_integrable {v : ℝ → V} {s t : ℝ} (hst : s ≤ t)
    (hv : ContinuousOn v (Icc s t)) (n k : ℕ) (hk : k < 2^n) :
    IntervalIntegrable v volume (dyadicMeshPoint s t n k) (dyadicMeshPoint s t n (k+1)) ∧
    IntervalIntegrable (fun u => ‖v u‖^2) volume
      (dyadicMeshPoint s t n k) (dyadicMeshPoint s t n (k+1)) := by
  have hsub : Icc (dyadicMeshPoint s t n k) (dyadicMeshPoint s t n (k+1)) ⊆ Icc s t :=
    Icc_subset_Icc (dyadicMeshPoint_mem hst n k (by omega)).1
      (dyadicMeshPoint_mem hst n (k+1) (by omega)).2
  exact intervalEnergy_integrable (monotone_dyadicMeshPoint hst n (Nat.le_succ k)) (hv.mono hsub)

variable [CompleteSpace V]

/-- The squared cell integrals are paid by mesh width times the true drift energy. -/
theorem dyadicDriftEnergy_le {v : ℝ → V} {s t : ℝ} (hst : s ≤ t)
    (hv : ContinuousOn v (Icc s t)) (n : ℕ) :
    dyadicDriftEnergy v s t n ≤ dyadicMeshWidth s t n*(∫ u in s..t, ‖v u‖^2) := by
  have hcell (k : ℕ) (hk : k < 2^n) :
      ‖∫ u in dyadicMeshPoint s t n k..dyadicMeshPoint s t n (k+1), v u‖^2 ≤
        dyadicMeshWidth s t n*(∫ u in dyadicMeshPoint s t n k..
          dyadicMeshPoint s t n (k+1), ‖v u‖^2) := by
    have hsub : Icc (dyadicMeshPoint s t n k) (dyadicMeshPoint s t n (k+1)) ⊆ Icc s t :=
      Icc_subset_Icc (dyadicMeshPoint_mem hst n k (by omega)).1
        (dyadicMeshPoint_mem hst n (k+1) (by omega)).2
    simpa only [dyadicMeshPoint_succ_sub] using
      norm_intervalIntegral_sq_le (monotone_dyadicMeshPoint hst n (Nat.le_succ k)) (hv.mono hsub)
  have hadd : (∑ k : Fin (2^n), ∫ u in dyadicMeshPoint s t n k.val..
      dyadicMeshPoint s t n (k.val+1), ‖v u‖^2) = ∫ u in s..t, ‖v u‖^2 := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => ∫ u in dyadicMeshPoint s t n k..
      dyadicMeshPoint s t n (k+1), ‖v u‖^2) (2^n)]
    simpa only [dyadicMeshPoint_zero,dyadicMeshPoint_last] using
      intervalIntegral.sum_integral_adjacent_intervals
        (fun k hk => (dyadicDriftEnergy_cell_integrable hst hv n k hk).2)
  calc dyadicDriftEnergy v s t n ≤ ∑ k : Fin (2^n), dyadicMeshWidth s t n*
      (∫ u in dyadicMeshPoint s t n k.val..dyadicMeshPoint s t n (k.val+1), ‖v u‖^2) :=
        Finset.sum_le_sum (fun k _ => hcell k.val k.isLt)
       _ = _ := by rw [← Finset.mul_sum,hadd]

end SqrtDiffusion.Diffusion
