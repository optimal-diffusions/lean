import SqrtDiffusion.Predictor.Mesh

/-! Actual dyadic panels in the two source guiding times' window. -/
noncomputable section
namespace SqrtDiffusion.Predictor
open Set

/-- A panel meeting the nearby-time window has width at least one quarter of tau.
No division by tau is used, so tau=0 is included. -/
theorem directCoarsePanel_width_ge_nearby {J : ℕ} (s h : ℝ)
    {eta tau x : ℝ} (htau : 0 ≤ tau) (heta : eta ≤ 1/2) (i : Fin J)
    (hx : x ∈ directCoarsePanel J s h i)
    (hwindow : x ∈ Icc (s+(1-eta)*tau) (s+tau)) :
    tau/4 ≤ directCoarseEndpoint J s h i.succ - directCoarseEndpoint J s h i.castSucc := by
  rw [directCoarsePanel_width]
  have hr := hx.2
  simp only [directCoarseEndpoint, Fin.val_succ, pow_succ] at hr
  have hl := hwindow.1
  have hh := mul_nonneg (show 0 ≤ (1:ℝ)/2-eta by linarith) htau
  nlinarith

/-- Any two actual endpoints in the closed nearby window have indices at most one apart.
The symmetric statement follows by exchanging i and j; two adjacent endpoints are allowed. -/
theorem directCoarseEndpoint_nearby_index_le {J : ℕ} (s : ℝ) {h : ℝ} (hh : 0 < h)
    {eta tau : ℝ} (htau : 0 ≤ tau) (heta : eta ≤ 1/2)
    (i j : Fin (J+1))
    (hi : directCoarseEndpoint J s h i ∈ Icc (s+(1-eta)*tau) (s+tau))
    (hj : directCoarseEndpoint J s h j ∈ Icc (s+(1-eta)*tau) (s+tau)) :
    j.val ≤ i.val+1 := by
  by_contra hbad
  have hij : i.val+2 ≤ j.val := by omega
  have hd : 0 < directCoarseStartup J h := directCoarseStartup_pos J hh
  have hp := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hij) hd.le
  norm_num [pow_add] at hp
  have hlow := hi.1
  have hhigh := hj.2
  simp only [directCoarseEndpoint] at hlow hhigh
  have hhalf := mul_nonneg (show 0 ≤ (1:ℝ)/2-eta by linarith) htau
  have hpos : 0 < (2:ℝ)^j.val * directCoarseStartup J h :=
    mul_pos (pow_pos (by norm_num) _) hd
  nlinarith

/-- Below final time, every point after startup belongs to an actual half-open panel.
A shared right endpoint is assigned to the next panel, preserving literal selection. -/
theorem exists_directCoarsePanel_halfOpen {J : ℕ} (hJ : 2 ≤ J) (s : ℝ)
    {h u : ℝ} (hh : 0 < h)
    (hu : u ∈ Ico (s+directCoarseStartup J h) (s+h)) :
    ∃ i : Fin J, u ∈ Ico (directCoarseEndpoint J s h i.castSucc)
      (directCoarseEndpoint J s h i.succ) := by
  have hc : u ∈ ⋃ i : Fin J, directCoarsePanel J s h i := by
    rw [iUnion_directCoarsePanel hJ s hh]
    exact ⟨hu.1, hu.2.le⟩
  rcases mem_iUnion.mp hc with ⟨i, hi⟩
  by_cases hright : u < directCoarseEndpoint J s h i.succ
  · exact ⟨i, hi.1, hright⟩
  · have he : u = directCoarseEndpoint J s h i.succ :=
      le_antisymm hi.2 (le_of_not_gt hright)
    have hnext : i.val+1 < J := by
      by_contra hn
      have heq : i.succ = Fin.last J := Fin.ext (by simp; omega)
      have hb := hu.2
      rw [he, heq, directCoarseEndpoint_last] at hb
      exact (lt_irrefl _) hb
    let j : Fin J := ⟨i.val+1, hnext⟩
    have hshared : directCoarseEndpoint J s h i.succ = directCoarseEndpoint J s h j.castSucc :=
      directCoarsePanel_shared_endpoint J s h (show j.val=i.val+1 from rfl)
    refine ⟨j, ?_, ?_⟩
    · rw [← hshared, ← he]
    · rw [he, hshared]
      exact sub_pos.mp (directCoarsePanel_width_pos J s hh j)

end SqrtDiffusion.Predictor
