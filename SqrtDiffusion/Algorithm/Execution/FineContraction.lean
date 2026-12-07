import SqrtDiffusion.Algorithm.Execution.FineTrajectoryRegime
import SqrtDiffusion.Predictor.PicardContractionLog

/-! # Spatial Lipschitz bound and Picard contraction of the exact-score fine iterates (T4 / F4)

Source: `lem:single-panel-fine`, last paragraph of its proof ("Together with the covariance bound on connecting
segments, this gives a Picard contraction factor at most `C h J d₁ ≤ 1/4`").

The route mirrors the coarse chain and the generic deterministic layer (`PicardContractionAbstract`,
`DirectPicardContraction`): the only field-level input of the contraction is the real Lipschitz bound

`‖m_u(Y') - m_u(Y)‖ ≤ L ‖Y' - Y‖`,   `L = D d₁`,

for consecutive canonical iterates at every real `u ∈ [s, s+h]`.  It is derived (nothing is assumed) from the
real identity `D m_u = C_u` (`Channel.hasFDerivAt_posteriorMean`), the covariance bound `|C_u(x)|_F ≤ D d₁`
at every real point `x` of the spatial ball around the Euler point (`fineLocal_interval_real_bounds`, T3), and the
segment mean value inequality (`norm_sub_le_of_hasFDerivAt_segment`).  The segment between two iterates stays in the
closed ball, which is convex, because both iterates are within `K (u-s)² d₁^{3/2}` of the Euler point
(`fineTrajectory_real_displacement`).  No complex variable is needed for the contraction.

With `Λ = lebesgueLog N = 6 + 2 log N` (the real nodal operator bound of the fine integral), the contraction factor
is `κ = Λ h D d₁ ≤ 1/10` under `FineDensityRegime` (field `jac`).
-/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory Set
open Predictor Posterior
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- **Spatial Lipschitz bound of the posterior mean on the local ball** (real variable): if `x`, `y` are within
`c₁/√d₁` of the Euler point `Z^E(u)`, then `‖m_u(y) - m_u(x)‖ ≤ D d₁ ‖y - x‖`.  The covariance bound
`|C_u|_F ≤ D d₁` is used at every point of the segment `[x, y]`, which lies in the (convex) ball. -/
theorem fine_posteriorMean_lipschitz_of_ball (hp : MemLp id 2 prior) (s : ℝ) (z : EuclideanSpace ℝ ι)
    {c C d1 h : ℝ} (hc : 0 < c) (hC : 1 ≤ C) (hd1 : 1 ≤ d1)
    (hm : LocalMoments prior s z c C d1) {u : ℝ} (hu : u ∈ Icc s (s + h))
    (hmargin : h * d1 ≤ fineLocalRadius c C) {x y : EuclideanSpace ℝ ι}
    (hx : ‖x - eulerMap prior s (u - s) z‖ ≤ fineLocalRadius c C / Real.sqrt d1)
    (hy : ‖y - eulerMap prior s (u - s) z‖ ≤ fineLocalRadius c C / Real.sqrt d1) :
    ‖Channel.posteriorMean prior u y - Channel.posteriorMean prior u x‖ ≤
      fineLocalCovConstant c C * d1 * ‖y - x‖ := by
  refine norm_sub_le_of_hasFDerivAt_segment (f := Channel.posteriorMean prior u)
    (C := Channel.posteriorCovariance prior u) ?_ ?_
  · intro w _
    exact Channel.hasFDerivAt_posteriorMean prior hp u w
  · intro w hw
    have hball : w ∈ Metric.closedBall (eulerMap prior s (u - s) z)
        (fineLocalRadius c C / Real.sqrt d1) := by
      refine (convex_closedBall _ _).segment_subset ?_ ?_ hw
      · rw [Metric.mem_closedBall, dist_eq_norm]
        exact hx
      · rw [Metric.mem_closedBall, dist_eq_norm]
        exact hy
    rw [Metric.mem_closedBall, dist_eq_norm] at hball
    have hb := (fineLocal_interval_real_bounds prior s u z (w - eulerMap prior s (u - s) z) hc hC hd1
      hm hu hmargin hball).2
    rw [channelEulerPoint_eq_eulerMap_add, add_sub_cancel] at hb
    refine (norm_le_sqrt_clmFrobeniusSq _).trans ?_
    rw [clmFrobeniusSq_posteriorCovariance]
    exact hb

section Trajectory
variable {c C d1 h : ℝ} (hJ : 2 ≤ J) (s : ℝ) (z : EuclideanSpace ℝ ι)

omit [DecidableEq ι] in
/-- The perturbation of an iterate is its distance to the Euler point. -/
theorem canonicalFinePicard_sub_eulerMap (k : ℕ) (u : ℝ) :
    canonicalFinePicard prior hJ s h k u z - eulerMap prior s (u - s) z =
      finePicardPerturbation prior hJ s h k u z := rfl

/-- **Lipschitz bound of the exact field along consecutive canonical iterates** (the hypothesis `hLip` of the
generic contraction and residual theorems, with `L = D d₁`): for every `k` and every real `u ∈ [s, s+h]`,
`‖m_u(Z^{[k+1]}_u) - m_u(Z^{[k]}_u)‖ ≤ D d₁ ‖Z^{[k+1]}_u - Z^{[k]}_u‖`. -/
theorem fineTrajectory_lipschitz (hp : MemLp id 2 prior) (reg : FineRegime c C d1 h J)
    (hm : LocalMoments prior s z c C d1) (k : ℕ) {u : ℝ} (hu : u ∈ Icc s (s + h)) :
    ‖Channel.posteriorMean prior u (canonicalFinePicard prior hJ s h (k + 1) u z) -
        Channel.posteriorMean prior u (canonicalFinePicard prior hJ s h k u z)‖ ≤
      fineLocalCovConstant c C * d1 *
        ‖canonicalFinePicard prior hJ s h (k + 1) u z - canonicalFinePicard prior hJ s h k u z‖ := by
  have hτ0 : 0 ≤ u - s := by linarith [hu.1]
  have hτh : u - s ≤ h := by linarith [hu.2]
  have hd0 : 0 < d1 := by linarith [reg.d1_one]
  have hc1 := fineLocalRadius_pos reg.c_pos reg.C_one
  have hmargin : h * d1 ≤ fineLocalRadius c C := by linarith [reg.margin]
  refine fine_posteriorMean_lipschitz_of_ball prior hp s z reg.c_pos reg.C_one reg.d1_one hm hu
    hmargin ?_ ?_
  · rw [canonicalFinePicard_sub_eulerMap]
    exact fine_radius_of_disp reg hτ0 (by linarith [reg.h_pos])
      (fineTrajectory_real_bounds prior hJ s z reg hm k ⟨hu.1, hu.2⟩).1
  · rw [canonicalFinePicard_sub_eulerMap]
    exact fine_radius_of_disp reg hτ0 (by linarith [reg.h_pos])
      (fineTrajectory_real_bounds prior hJ s z reg hm (k + 1) ⟨hu.1, hu.2⟩).1

omit [DecidableEq ι] in
/-- The nodal data of every canonical iterate are bounded by `2 A h d₁^{3/2}`: the centered field of the iterate
at a node `t ∈ [s, s+h]` (`directFineSamples`) is bounded by the mean bound of `fineTrajectory_real_bounds`. -/
theorem fineTrajectory_nodal_bound (reg : FineRegime c C d1 h J) (hm : LocalMoments prior s z c C d1)
    (k : ℕ) (j : Fin J) :
    ‖directFineSamples hJ s h (Channel.posteriorMean prior s z) (Channel.posteriorMean prior)
        (directFinePicard hJ s h z (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) k) j‖ ≤
      2 * fineLocalMeanTimeConstant c C * h * (d1 * Real.sqrt d1) := by
  have ht : lobattoNode J hJ s (s + h) j ∈ Icc s (s + h) := directFineNode_mem hJ s reg.h_pos j
  have hb := (fineTrajectory_real_bounds prior hJ s z reg hm k ht).2.1
  have hA := fineLocalMeanTimeConstant_pos reg.c_pos reg.C_one
  have hd0 : 0 ≤ d1 := by linarith [reg.d1_one]
  have hτh : lobattoNode J hJ s (s + h) j - s ≤ h := by linarith [ht.2]
  have hP : 0 ≤ 2 * fineLocalMeanTimeConstant c C * (d1 * Real.sqrt d1) := by positivity
  refine (le_of_eq_of_le ?_ hb).trans ?_
  · rfl
  · calc 2 * fineLocalMeanTimeConstant c C * (lobattoNode J hJ s (s + h) j - s) * (d1 * Real.sqrt d1)
        = (2 * fineLocalMeanTimeConstant c C * (d1 * Real.sqrt d1)) *
            (lobattoNode J hJ s (s + h) j - s) := by ring
      _ ≤ (2 * fineLocalMeanTimeConstant c C * (d1 * Real.sqrt d1)) * h :=
          mul_le_mul_of_nonneg_left hτh hP
      _ = 2 * fineLocalMeanTimeConstant c C * h * (d1 * Real.sqrt d1) := by ring

end Trajectory

section Contraction
variable {c C d1 h : ℝ} {N : ℕ} (hJ : 2 ≤ N + 1) (s : ℝ) (z : EuclideanSpace ℝ ι)

/-- The contraction factor `κ = Λ h D d₁`, `Λ = lebesgueLog N = 6 + 2 log N`. -/
def fineContractionFactor (c C d1 h : ℝ) (N : ℕ) : ℝ :=
  lebesgueLog N * h * (fineLocalCovConstant c C * d1)

theorem fineContractionFactor_nonneg (hc : 0 < c) (hC : 1 ≤ C) (hd1 : 1 ≤ d1) (hh : 0 < h) (N : ℕ) :
    0 ≤ fineContractionFactor c C d1 h N := by
  have := fineLocalCovConstant_nonneg hc hC
  have := lebesgueLog_nonneg N
  unfold fineContractionFactor
  have : 0 ≤ d1 := by linarith
  positivity

/-- Under the numerical regime, `κ ≤ 1/10` (in particular `κ ≤ 1/4`). -/
theorem fineContractionFactor_le (reg : FineDensityRegime c C d1 h N) :
    fineContractionFactor c C d1 h N ≤ 1 / 10 := by
  have hjac := reg.jac
  have hΛ := lebesgueLog_nonneg N
  unfold fineContractionFactor
  linarith

/-- **Geometric decay of consecutive differences** (exact-score fine iterates):
`‖Z^{[k+1]}_u - Z^{[k]}_u‖ ≤ κ^k Λ B₀ h` for every `u ∈ [s, s+h]`, `B₀ = 2 A h d₁^{3/2}`. -/
theorem fineTrajectory_diff_le (hp : MemLp id 2 prior) (hN : 0 < N)
    (reg : FineRegime c C d1 h (N + 1)) (hm : LocalMoments prior s z c C d1) (k : ℕ) :
    ∀ u ∈ Icc s (s + h),
      ‖canonicalFinePicard prior hJ s h (k + 1) u z - canonicalFinePicard prior hJ s h k u z‖ ≤
        fineContractionFactor c C d1 h N ^ k *
          (lebesgueLog N * (2 * fineLocalMeanTimeConstant c C * h * (d1 * Real.sqrt d1)) * h) := by
  have hA := fineLocalMeanTimeConstant_pos reg.c_pos reg.C_one
  have hd0 : 0 ≤ d1 := by linarith [reg.d1_one]
  have hD := fineLocalCovConstant_nonneg reg.c_pos reg.C_one
  have hB0 : 0 ≤ 2 * fineLocalMeanTimeConstant c C * h * (d1 * Real.sqrt d1) := by
    have := reg.h_pos
    positivity
  exact directFinePicard_diff_le hJ s reg.h_pos (lebesgueLog_nonneg N)
    (directFine_nodal_bound_log hN s reg.h_pos) z (Channel.posteriorMean prior s z)
    (Channel.posteriorMean prior) (mul_nonneg hD hd0) hB0
    (fun j => fineTrajectory_nodal_bound prior hJ s z reg hm 0 j) k
    (fun j _ u hu => fineTrajectory_lipschitz prior hJ s z hp reg hm j hu)

/-- **The Picard contraction** `‖Z^{[k+2]} - Z^{[k+1]}‖_{[s,s+h]} ≤ κ ‖Z^{[k+1]} - Z^{[k]}‖_{[s,s+h]}`
(`segSup` is the supremum over `[s, s+h]`) with `κ = Λ h D d₁ ≤ 1/10 ≤ 1/4`. -/
theorem fineTrajectory_contraction (hp : MemLp id 2 prior) (hN : 0 < N)
    (reg : FineRegime c C d1 h (N + 1)) (hm : LocalMoments prior s z c C d1) (k : ℕ) :
    segSup s h (fun u => canonicalFinePicard prior hJ s h (k + 2) u z -
        canonicalFinePicard prior hJ s h (k + 1) u z) ≤
      fineContractionFactor c C d1 h N *
        segSup s h (fun u => canonicalFinePicard prior hJ s h (k + 1) u z -
          canonicalFinePicard prior hJ s h k u z) := by
  have hd0 : 0 ≤ d1 := by linarith [reg.d1_one]
  have hD := fineLocalCovConstant_nonneg reg.c_pos reg.C_one
  exact directFinePicard_contraction hJ s reg.h_pos (lebesgueLog_nonneg N)
    (directFine_nodal_bound_log hN s reg.h_pos) z (Channel.posteriorMean prior s z)
    (Channel.posteriorMean prior) (mul_nonneg hD hd0) k
    (fun u hu => fineTrajectory_lipschitz prior hJ s z hp reg hm k hu)

/-- Uniform geometric-sum bound: `‖Z^{[n]} - Z^E‖ ≤ (4/3) Λ B₀ h` for all `n` (`κ ≤ 1/4`). -/
theorem fineTrajectory_sub_euler_le_four_thirds (hp : MemLp id 2 prior) (hN : 0 < N)
    (reg : FineDensityRegime c C d1 h N) (hm : LocalMoments prior s z c C d1) (n : ℕ) :
    ∀ u ∈ Icc s (s + h),
      ‖canonicalFinePicard prior hJ s h n u z - eulerMap prior s (u - s) z‖ ≤
        4 / 3 * (lebesgueLog N * (2 * fineLocalMeanTimeConstant c C * h * (d1 * Real.sqrt d1)) * h) := by
  have hd0 : 0 ≤ d1 := by linarith [reg.d1_one]
  have hD := fineLocalCovConstant_nonneg reg.c_pos reg.C_one
  have hA := fineLocalMeanTimeConstant_pos reg.c_pos reg.C_one
  have hB0 : 0 ≤ 2 * fineLocalMeanTimeConstant c C * h * (d1 * Real.sqrt d1) := by
    have := reg.h_pos
    positivity
  have hκ : lebesgueLog N * h * (fineLocalCovConstant c C * d1) ≤ 1 / 4 := by
    have := fineContractionFactor_le reg
    unfold fineContractionFactor at this
    linarith
  intro u hu
  exact directFinePicard_sub_le_four_thirds hJ s reg.h_pos (lebesgueLog_nonneg N)
    (directFine_nodal_bound_log hN s reg.h_pos) z (Channel.posteriorMean prior s z)
    (Channel.posteriorMean prior) (mul_nonneg hD hd0) hB0
    (fun j => fineTrajectory_nodal_bound prior hJ s z reg.toFineRegime hm 0 j)
    (fun k u hu => fineTrajectory_lipschitz prior hJ s z hp reg.toFineRegime hm k hu) hκ n u hu

end Contraction

end SqrtDiffusion.Algorithm.Execution
