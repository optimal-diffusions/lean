import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.Probability.Martingale.Basic

open MeasureTheory ProbabilityTheory Filter Set

open scoped ENNReal NNReal Topology
noncomputable section
namespace SqrtDiffusion.November.SamePathPrefix

theorem dynkin_uniform_integrability {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f : ℕ → Ω → ℝ) (K : ℝ≥0∞) (hK : K≠∞) (h : ∀ n, eLpNorm (f n) 2 P≤K) :
    UnifIntegrable f 1 P := by
  unfold UnifIntegrable
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos hK (by norm_num : (0:ℝ)<1/2))
    (fun _ ↦ bot_le)
  intro δ
  refine iSup_le fun n ↦ iSup_le fun s ↦ iSup_le fun hs ↦ ?_
  have b := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (μ := P.restrict s) (f := f n)
    (by norm_num : (1:ℝ≥0∞)≤2) (by norm_num)
  rw [Measure.restrict_apply_univ] at b
  norm_num at b
  exact b.trans (mul_le_mul' ((eLpNorm_mono_measure _ P.restrict_le_self).trans (h n))
    (ENNReal.rpow_le_rpow hs (by norm_num)))

/-- Bounded second moments and a pathwise limit preserve the physical filtration. -/
theorem dynkin_martingale_limit {Ω I : Type*} [MeasurableSpace Ω] [Preorder I]
    (P : Measure Ω) [IsFiniteMeasure P] (ℱ : Filtration I ‹MeasurableSpace Ω›)
    (m : ℕ → I → Ω → ℝ) (M : I → Ω → ℝ) (ma : ∀ n, Martingale (m n) ℱ P)
    (ad : StronglyAdapted ℱ M) (h2 : ∀ n t, MemLp (m n t) 2 P)
    (bd : ∀ t, ∃ K : ℝ, ∀ n, (∫ ω, (m n t ω)^2 ∂P)≤K)
    (lim : ∀ t, ∀ᵐ ω ∂P, Tendsto (fun n ↦ m n t ω) atTop (𝓝 (M t ω))) :
    Martingale M ℱ P ∧ ∀ t, MemLp (M t) 2 P := by
  have step t : MemLp (M t) 2 P ∧ ∀ A : Set Ω, Tendsto (fun n ↦ ∫ ω in A, m n t ω ∂P)
      atTop (𝓝 (∫ ω in A, M t ω ∂P)) := by
    obtain ⟨B,hB⟩ := bd t
    let K := ENNReal.ofReal (Real.sqrt B)
    have hk : K≠∞ := ENNReal.ofReal_ne_top
    have u n : eLpNorm (m n t) 2 P ≤ K := by
      rw [← Lp.enorm_toLp (h2 n t),← ofReal_norm]
      apply ENNReal.ofReal_le_ofReal
      apply Real.le_sqrt_of_sq_le
      have q : ‖(h2 n t).toLp _‖^2 = ∫ ω, ‖m n t ω‖^2 ∂P := by
        rw [←real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
        apply integral_congr_ae
        filter_upwards [(h2 n t).coeFn_toLp] with ω hω
        rw [hω,real_inner_self_eq_norm_sq]
      rw [q]
      simpa only [Real.norm_eq_abs,sq_abs] using (show (∫ ω, (m n t ω)^2 ∂P)≤B from hB n)
    have am := ((ad t).mono (ℱ.le t)).aestronglyMeasurable (μ := P)
    have v := Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall u) (fun n ↦ (h2 n t).aestronglyMeasurable) am (lim t)
    have hm : MemLp (M t) 2 P := v.trans_lt (lt_top_iff_ne_top.mpr hk)
    have l := tendsto_Lp_finite_of_tendsto_ae (by norm_num : (1:ℝ≥0∞)≤1) (by norm_num)
      (fun n ↦ (h2 n t).aestronglyMeasurable) (hm.mono_exponent (by norm_num)) (dynkin_uniform_integrability P _ K hk u) (lim t)
    refine ⟨hm,fun A ↦ tendsto_integral_of_L1' _ (Eventually.of_forall fun n ↦ ((ma n).integrable t).integrableOn) ?_⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l (fun _ ↦ bot_le)
      (fun _ ↦ eLpNorm_mono_measure _ P.restrict_le_self)
  refine ⟨⟨ad,fun s t hst ↦ ?_⟩,fun t ↦ (step t).1⟩
  apply EventuallyEq.symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) ((step t).1.integrable (by norm_num))
    (fun _ _ _ ↦ ((step s).1.integrable (by norm_num)).integrableOn) _ (ad s).aestronglyMeasurable
  intro A hA _
  exact tendsto_nhds_unique ((step s).2 A) (((step t).2 A).congr fun n ↦ ((ma n).setIntegral_eq hst hA).symm)

end SqrtDiffusion.November.SamePathPrefix
