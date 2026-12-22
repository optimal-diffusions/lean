import DiffusionLower.Revision20261203.CompactHeatLaws
import DiffusionLower.Revision20261203.CompactParameters
import DiffusionLower.Model.Class

/-! The actual compact latent laws embedded on a line meet the old
repository's moment and cover-based intrinsic dimension promises. -/

open MeasureTheory Set SqrtDiffusion.Channel Filter
open scoped ENNReal

namespace DiffusionLower.Revision20261203

noncomputable def compactLineMap {E : Type*} [SMul ℝ E] (e : E) (δ y : ℝ) : E :=
  (Real.sqrt δ*y) • e

private theorem compactLine_dist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {e : E} (he : ‖e‖=1) (δ x y : ℝ) :
    dist (compactLineMap e δ x) (compactLineMap e δ y) = Real.sqrt δ*dist x y := by
  rw [dist_eq_norm, Real.dist_eq, compactLineMap, compactLineMap, ← sub_smul,
    ← mul_sub, norm_smul, he, mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]

theorem compact_intrinsic_geometry {d : ℕ} {r R b A B δ k : ℝ} (e : Euc d)
    (he : ‖e‖=1) (hr : 0 < r) (hrR : r ≤ R) (hb : 0 ≤ b)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hB2 : B ≤ 2)
    (hMass : A+B*(b*Real.log (R/r))=1)
    (hδ : 0 < δ) (hMom : δ*b*R^2 ≤ d) (hk : 1 ≤ k)
    (hCover : 1+Real.log (2+R) ≤ k) :
    IsAdmissiblePrior d k δ ((compactPrior r R b A B).map (compactLineMap e δ)) := by
  classical
  let P := compactPrior r R b A B
  let f := compactLineMap e δ
  let ν := P.map f
  let s := Real.sqrt δ
  have hs : 0 < s := Real.sqrt_pos.mpr hδ
  have hR : 0 ≤ R := hr.le.trans hrR
  have hcont : Continuous f := (continuous_const.mul continuous_id).smul continuous_const
  let _ : IsProbabilityMeasure P := compact_prior_probability hr hrR hb hA hB hMass
  let _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hcont.measurable.aemeasurable).2 inferInstance
  refine ⟨inferInstance, ?_, ?_⟩
  · have hM (y : ℝ) : ‖f y‖^2 = (s*y)^2 := by
      unfold f compactLineMap s
      rw [norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
    obtain ⟨hi, hI⟩ := compact_prior_second_moment hr hrR hb hA hB hδ.le
    rw [lintegral_map (by fun_prop) hcont.measurable]
    simp_rw [hM]
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun y => sq_nonneg _), hI]
    rw [← ENNReal.ofReal_natCast]
    apply ENNReal.ofReal_le_ofReal
    refine le_trans ?_ hMom
    have h0 : 0 ≤ δ*b := mul_nonneg hδ.le hb
    have hX : B*(R^2-r^2) ≤ 2*R^2 := by
      calc
        _ ≤ B*R^2 := mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) hB
        _ ≤ _ := mul_le_mul_of_nonneg_right hB2 (sq_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left hX h0]
  · let K : Set (Euc d) := f '' Icc 0 R
    have hK : IsClosed K := (isCompact_Icc.image hcont).isClosed
    have hSupp : ν.support ⊆ K := by
      apply Measure.support_subset_of_isClosed hK
      apply (ae_map_iff hcont.measurable.aemeasurable hK.measurableSet).2
      filter_upwards [compact_prior_ae_mem (b := b) (A := A) (B := B) hr hrR] with y hy
      exact ⟨y,hy,rfl⟩
    let C := (Finset.range (⌈R⌉₊+1)).image (fun j : ℕ => f (j:ℝ))
    have hC : Metric.IsCover (Real.toNNReal s) ν.support (C : Set (Euc d)) := by
      rw [Metric.isCover_iff_subset_iUnion_closedBall]
      intro x hx
      obtain ⟨y,hy,rfl⟩ := hSupp hx
      obtain ⟨j,hj,hball⟩ := (compact_line_cover f hR hs.le
        (compactLine_dist he δ)).2 y hy
      apply Set.mem_iUnion.2
      refine ⟨f (j:ℝ), Set.mem_iUnion.2 ⟨?_,?_⟩⟩
      · exact Finset.mem_image.2 ⟨j,hj,rfl⟩
      · simpa only [Real.coe_toNNReal s hs.le] using hball
    let v := Metric.externalCoveringNumber (Real.toNNReal s) ν.support
    have hv : v ≤ (C.card : ℕ∞) := by
      simpa using hC.externalCoveringNumber_le_encard
    have hvf : v ≠ ⊤ := ne_of_lt (hv.trans_lt (ENat.natCast_lt_top _))
    let n := v.toNat
    have hn : v = n := (ENat.natCast_toNat hvf).symm
    have hn1 : 1 ≤ n := by
      have hvP : 0 < v := Metric.externalCoveringNumber_pos_iff.mpr
        (Measure.nonempty_support (IsProbabilityMeasure.ne_zero ν))
      rw [hn] at hvP
      exact_mod_cast hvP
    have hNC : n ≤ C.card := by
      rw [hn] at hv
      exact_mod_cast hv
    have hNr : (n:ℝ) ≤ 2+R := by
      have hN : n ≤ (Finset.range (⌈R⌉₊+1)).card := hNC.trans Finset.card_image_le
      have hCount := (compact_line_cover f hR hs.le (compactLine_dist he δ)).1
      linarith [(show (n:ℝ) ≤ ((Finset.range (⌈R⌉₊+1)).card:ℝ) by exact_mod_cast hN)]
    have h := intrinsicDimension_le_cover_cost (d := d) δ hδ _ (Real.toNNReal_pos.mpr hs) _ hn hn1
    have hs2 : s^2=δ := Real.sq_sqrt hδ.le
    rw [Real.coe_toNNReal _ hs.le, hs2, div_self hδ.ne'] at h
    refine h.trans (max_le hk ?_)
    have hLog := Real.log_le_log (show 0 < (n:ℝ) by exact_mod_cast hn1) hNr
    linarith

end DiffusionLower.Revision20261203
