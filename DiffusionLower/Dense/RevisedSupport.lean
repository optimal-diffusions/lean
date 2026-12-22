import DiffusionLower.Dense.RevisedConstruction
import DiffusionLower.Cloud.RevisedSupport

/-! The literal closed physical support of each revised dense input. -/

open MeasureTheory Metric
open scoped ENNReal

namespace DiffusionLower.Dense.Revised
noncomputable section

variable {d M : ℕ}

/-- The public mixture has the entire ambient raw ball, including its boundary. -/
theorem support_prior (hd : 0 < d) (C : Book d M) {β : ℝ} (hβ : β < 1) :
    (prior C β).support = Cloud.Revised.publicBall d := by
  apply subset_antisymm
  · apply Measure.support_subset_of_isClosed isClosed_closedBall
    filter_upwards [ae_norm_prior_le C β] with y hy
    simpa only [mem_closedBall, dist_zero_right] using hy
  · rw [← Cloud.Revised.support_reference hd]
    have he : (ENNReal.ofReal (1-β) • Cloud.Revised.reference d).support =
        (Cloud.Revised.reference d).support := by
      rw [Measure.support_eq_forall_isOpen, Measure.support_eq_forall_isOpen]
      ext x
      change (∀ s : Set (Euc d), x ∈ s → IsOpen s → 0 <
        ENNReal.ofReal (1-β) * Cloud.Revised.reference d s) ↔ _
      simp only [ENNReal.mul_pos_iff, ENNReal.ofReal_pos, sub_pos.mpr hβ, true_and]
      rfl
    rw [← he]
    apply Measure.support_mono
    unfold prior
    exact Measure.le_add_right le_rfl

/-- The raw ball scales to the actual physical public ball. -/
theorem support_dilate_ball {δ : ℝ} (hδ : 0 < δ) (ν : Measure (Euc d))
    (hν : ν.support = Cloud.Revised.publicBall d)
    (hae : ∀ᵐ y ∂ν, ‖y‖ ≤ Real.sqrt d) :
    (Cloud.dilate (Real.sqrt δ) ν).support = Metric.closedBall 0 (Real.sqrt (δ*(d:ℝ))) := by
  let l := Real.sqrt δ
  have hl : 0 < l := Real.sqrt_pos.2 hδ
  have hm : Measurable (fun y : Euc d => l • y) := continuous_const_smul l |>.measurable
  rw [Real.sqrt_mul hδ.le]
  apply subset_antisymm
  · apply Measure.support_subset_of_isClosed isClosed_closedBall
    have h := (ae_map_iff hm.aemeasurable isClosed_closedBall.measurableSet).2
      (hae.mono fun y hy => show l • y ∈ Metric.closedBall 0 (l*Real.sqrt d) from by
        simpa only [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hl] using
          mul_le_mul_of_nonneg_left hy hl.le)
    exact h
  · intro x hx
    rw [Measure.support_eq_forall_isOpen]
    intro s hxs hs
    let y : Euc d := l⁻¹ • x
    have hy : y ∈ ν.support := by
      rw [hν]
      change y ∈ Metric.closedBall 0 (Real.sqrt d)
      rw [mem_closedBall,dist_zero_right] at hx ⊢
      dsimp [y]
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hl)]
      rwa [← div_eq_inv_mul,div_le_iff₀ hl,mul_comm]
    have hxy : l • y = x := by dsimp [y]; rw [smul_smul,mul_inv_cancel₀ hl.ne',one_smul]
    have hs' : IsOpen ((fun y : Euc d => l • y) ⁻¹' s) :=
      hs.preimage (continuous_const_smul l)
    have hp : 0 < ν ((fun y : Euc d => l • y) ⁻¹' s) := by
      rw [Measure.support_eq_forall_isOpen] at hy
      exact hy _ (show l • y ∈ s from hxy ▸ hxs) hs'
    unfold Cloud.dilate
    rwa [Measure.map_apply hm hs.measurableSet]

theorem support_physical_prior {δ β : ℝ} (hd : 0 < d) (hδ : 0 < δ)
    (C : Book d M) (hβ : β < 1) :
    (Cloud.dilate (Real.sqrt δ) (prior C β)).support =
      Metric.closedBall 0 (Real.sqrt (δ*(d:ℝ))) :=
  support_dilate_ball hδ _ (support_prior hd C hβ) (ae_norm_prior_le C β)

theorem support_physical_reference {δ : ℝ} (hd : 0 < d) (hδ : 0 < δ) :
    (Cloud.dilate (Real.sqrt δ) (Cloud.Revised.reference d)).support =
      Metric.closedBall 0 (Real.sqrt (δ*(d:ℝ))) :=
  support_dilate_ball hδ _ (Cloud.Revised.support_reference hd) (Cloud.Revised.ae_norm_reference_le d)

end
end DiffusionLower.Dense.Revised
