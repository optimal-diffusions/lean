import SqrtDiffusion.Diffusion.DyadicMesh
import Mathlib.Topology.UniformSpace.HeineCantor

/-! # Scalar continuous left Riemann sums on the shared dyadic proof mesh -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory Set Filter
open scoped Topology BigOperators

def dyadicLeftRiemannSum (g : ℝ → ℝ) (s t : ℝ) (n : ℕ) : ℝ :=
  dyadicMeshWidth s t n*∑ k ∈ Finset.range (2^n),g (dyadicMeshPoint s t n k)

theorem dyadicLeftRiemannSum_error_le {g : ℝ → ℝ} (hg : Continuous g)
    {s t ε : ℝ} (hst : s≤t) (n : ℕ)
    (hosc : ∀ k<2^n,∀ u∈Icc (dyadicMeshPoint s t n k) (dyadicMeshPoint s t n (k+1)),
      ‖g (dyadicMeshPoint s t n k)-g u‖≤ε) :
    ‖dyadicLeftRiemannSum g s t n-∫ u in s..t,g u‖≤ε*(t-s) := by
  have hc (k : ℕ) : dyadicMeshPoint s t n k≤dyadicMeshPoint s t n (k+1) :=
    monotone_dyadicMeshPoint hst n (Nat.le_succ k)
  have hcell (k : ℕ) (hk : k<2^n) :
      ‖dyadicMeshWidth s t n*g (dyadicMeshPoint s t n k)-
        ∫ u in dyadicMeshPoint s t n k..dyadicMeshPoint s t n (k+1),g u‖≤ε*dyadicMeshWidth s t n := by
    have he : dyadicMeshWidth s t n*g (dyadicMeshPoint s t n k)-
        (∫ u in dyadicMeshPoint s t n k..dyadicMeshPoint s t n (k+1),g u)=
        ∫ u in dyadicMeshPoint s t n k..dyadicMeshPoint s t n (k+1),g (dyadicMeshPoint s t n k)-g u := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hg.intervalIntegrable _ _),
        intervalIntegral.integral_const,smul_eq_mul,dyadicMeshPoint_succ_sub]
    rw [he]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun u => g (dyadicMeshPoint s t n k)-g u) (a := dyadicMeshPoint s t n k)
      (b := dyadicMeshPoint s t n (k+1)) (C := ε) (fun u hu => ?_)
    · simpa only [dyadicMeshPoint_succ_sub,abs_of_nonneg (dyadicMeshWidth_nonneg hst n)] using hb
    · rw [uIoc_of_le (hc k)] at hu
      exact hosc k hk u ⟨hu.1.le,hu.2⟩
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals
    (μ := volume) (a := dyadicMeshPoint s t n) (n := 2^n) (f := g) (fun k _ => hg.intervalIntegrable _ _)
  simp only [dyadicMeshPoint_zero,dyadicMeshPoint_last] at hsplit
  rw [dyadicLeftRiemannSum,Finset.mul_sum,← hsplit,← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (fun k hk => hcell k (Finset.mem_range.mp hk))).trans_eq
  have he : (∑ k ∈ Finset.range (2^n),ε*dyadicMeshWidth s t n)=ε*(t-s) := by
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    unfold dyadicMeshWidth
    push_cast
    field_simp
  exact he

theorem tendsto_dyadicLeftRiemannSum {g : ℝ → ℝ} (hg : Continuous g)
    {s t : ℝ} (hst : s≤t) :
    Tendsto (dyadicLeftRiemannSum g s t) atTop (𝓝 (∫ u in s..t,g u)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hT : 0<t-s+1 := by linarith
  have hbase : 0<ε/(t-s+1) := div_pos hε hT
  obtain ⟨δ,hδ,hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg.continuousOn) _ hbase
  filter_upwards [(tendsto_dyadicMeshWidth s t).eventually (gt_mem_nhds hδ)] with n hn
  have hosc : ∀ k<2^n,∀ u∈Icc (dyadicMeshPoint s t n k) (dyadicMeshPoint s t n (k+1)),
      ‖g (dyadicMeshPoint s t n k)-g u‖≤ε/(t-s+1) := by
    intro k hk u hu
    have hl := dyadicMeshPoint_mem hst n k hk.le
    have hr := dyadicMeshPoint_mem hst n (k+1) (by omega)
    have hu' : u∈Icc s t := ⟨hl.1.trans hu.1,hu.2.trans hr.2⟩
    have hd : dist (dyadicMeshPoint s t n k) u<δ := by
      rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hu.1)]
      have he := dyadicMeshPoint_succ_sub s t n k
      linarith [hu.2]
    exact (hmod _ hl _ hu' hd).le
  rw [Real.dist_eq,← Real.norm_eq_abs]
  apply (dyadicLeftRiemannSum_error_le hg hst n hosc).trans_lt
  rw [div_mul_eq_mul_div]
  apply (div_lt_iff₀ hT).mpr
  nlinarith

end SqrtDiffusion.Diffusion
