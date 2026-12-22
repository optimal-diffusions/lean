import DiffusionLower.Revision20261203.CompactHeatLaws
import DiffusionLower.Revision20261203.CompactIntrinsicGeometry
import DiffusionLower.Dense.Embedding

/-! The real terminal target of the original ambient model projects, after
division by √δ, to the concrete scalar Gaussian mixtures. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace DiffusionLower.Revision20261203

theorem compact_terminal_scalar_density {r R b A B : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hb : 0 ≤ b) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hMass : A+B*(b*Real.log (R/r)) = 1) :
    let μ := compactPrior r R b A B
    ((μ.prod (gaussianReal 0 1)).map (fun p => p.1+p.2)) =
      volume.withDensity (fun x => ENNReal.ofReal
        (A*compactNormal x+B*compactTail r R b x)) := by
  let μ := compactPrior r R b A B
  let _ : IsProbabilityMeasure μ := compact_prior_probability hr hrR hb hA hB hMass
  intro μ'
  change ((μ.prod (gaussianReal 0 1)).map _) = _
  ext S hS
  let f := fun p : ℝ × ℝ => p.1+p.2
  have hF : Measurable f := by fun_prop
  have hφ : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (compactNormal (p.2-p.1))) :=
    (compactNormal_continuous.measurable.comp (measurable_snd.sub measurable_fst)).ennreal_ofReal
  rw [Measure.map_apply hF hS, Measure.prod_apply (hF hS), withDensity_apply _ hS]
  have hM (y : ℝ) : (gaussianReal 0 1) (Prod.mk y ⁻¹' (f ⁻¹' S)) =
      ∫⁻ x in S, ENNReal.ofReal (compactNormal (x-y)) := by
    change (gaussianReal 0 1) ((fun x => y+x) ⁻¹' S) = _
    rw [← Measure.map_apply (show Measurable (fun x : ℝ => y+x) by fun_prop) hS,
      gaussianReal_map_const_add, zero_add, gaussianReal_of_var_ne_zero _ one_ne_zero,
      withDensity_apply _ hS]
    simp only [gaussianPDF, compactNormal, gaussianPDFReal_sub, zero_add]
  simp_rw [hM]
  rw [lintegral_lintegral_swap hφ.aemeasurable]
  apply lintegral_congr
  intro x
  have hC : Continuous (fun y => compactNormal (x-y)) :=
    compactNormal_continuous.comp (continuous_const.sub continuous_id)
  obtain ⟨hi,hI⟩ := compact_prior_integral hr hrR hb hA hB hC
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun y => (compactNormal_pos _).le), hI]
  simp only [sub_zero, compactTail, logUniformTail]

theorem compact_ambient_terminal_projection {d : ℕ} (i : Fin d)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {δ : ℝ} (hδ : 0 < δ) :
    let e := EuclideanSpace.single i (1:ℝ)
    let π := μ.map (compactLineMap e δ)
    (smoothed π δ).map (fun x => x i / Real.sqrt δ) =
      (μ.prod (gaussianReal 0 1)).map (fun p => p.1+p.2) := by
  let s := Real.sqrt δ
  let e := EuclideanSpace.single i (1:ℝ)
  let f := compactLineMap e δ
  let h := fun x : Euc d => x i / s
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr hδ).ne'
  have hf : Measurable f := by unfold f compactLineMap; fun_prop
  have hG : Measurable (fun x : Euc d => x i) := by fun_prop
  have hg : (stdGaussian (Euc d)).map (fun x => x i) = gaussianReal 0 1 := by
    rw [← map_pi_eq_stdGaussian, Measure.map_map hG (by fun_prop)]
    exact (measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) i).map_eq
  change (smoothed (μ.map f) δ).map h = _
  have hp1 : (μ.map f).prod (stdGaussian (Euc d)) =
      (μ.prod (stdGaussian (Euc d))).map (Prod.map f id) := by
    simpa only [Measure.map_id] using
      Measure.map_prod_map μ (stdGaussian (Euc d)) hf measurable_id
  have hp2 : μ.prod ((stdGaussian (Euc d)).map (fun x => x i)) =
      (μ.prod (stdGaussian (Euc d))).map (Prod.map id (fun x => x i)) := by
    simpa only [Measure.map_id] using
      Measure.map_prod_map μ (stdGaussian (Euc d)) measurable_id hG
  rw [smoothed, Measure.map_map (by unfold h; fun_prop) (by fun_prop),
    hp1,
    Measure.map_map (by unfold h; fun_prop) (hf.prodMap measurable_id),
    ← hg, hp2,
    Measure.map_map (by fun_prop) (measurable_id.prodMap hG)]
  congr 1
  funext p
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq]
  change (f p.1 + s • p.2) i / s = _
  unfold f compactLineMap e
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, ite_true, smul_eq_mul,
    mul_one]
  field_simp [hs]
  change s*p.1+s*p.2 i = _
  ring

end DiffusionLower.Revision20261203
