import DiffusionLower.Revision20261203.PreprocessingSineActualCoordinates
import DiffusionLower.Revision20261203.PreprocessingSineMoment

/-! Exact antecedent moment and L2 regularity for the unbounded original
Euclidean small-smoothing family. The odd sine tilt preserves the
second moment, not merely an order-d upper bound. -/
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1800000
variable {r : ℕ}

theorem physicalSinePrior_memLp {h : ℝ} (hh : 0<h) (sg : Orthant r → Bool) (w : Orthant r → ℝ) :
    MemLp id 2 (physicalSinePrior h sg w) := by
  let G := stdGaussian (Euc (r+1))
  have hG : MemLp id 2 G := IsGaussian.memLp_two_id
  have H : physicalSinePrior h sg w ≤ ENNReal.ofReal (3/2:ℝ) • G := by
    rw [← withDensity_const]
    apply withDensity_mono
    exact Filter.Eventually.of_forall fun x =>
      ENNReal.ofReal_le_ofReal (orthantSineRatio_interval hh sg w _ _).2
  exact hG.of_measure_le_smul ENNReal.ofReal_ne_top H

theorem physicalSineCoordinates_norm_sq (p : Euc (r+1)) :
    ‖p‖^2=‖(physicalSineCoordinates p).1‖^2+(physicalSineCoordinates p).2^2 := by
  rw [physicalBlockSplit_norm_sq p]
  have h (x : Euc 1) : ‖x‖^2=(x 0)^2 := by
    rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_one,Real.norm_eq_abs,sq_abs]
  rw [h ((physicalBlockSplit r 1 p).2)]
  rfl

theorem physicalSinePrior_actual_second_moment {h : ℝ} (hh : 0<h)
    (sg : Orthant r → Bool) (w : Orthant r → ℝ) :
    (∫ p : Euc (r+1), ‖p‖^2 ∂physicalSinePrior h sg w)=(r+1:ℕ) := by
  let P := physicalSinePrior h sg w
  let f := fun p : Euc r × ℝ => ‖p.1‖^2
  let g := fun p : Euc r × ℝ => p.2^2
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := by unfold g; fun_prop
  have hQ := physicalSinePrior_coordinates h sg w
  have hM : Integrable (fun p : Euc (r+1) => ‖p‖^2) P := (physicalSinePrior_memLp hh sg w).norm.integrable_sq
  have hf0 (p : Euc r × ℝ) : 0≤f p := sq_nonneg _
  have hg0 (p : Euc r × ℝ) : 0≤g p := sq_nonneg _
  have hA : Integrable (f ∘ physicalSineCoordinates) P := by
    refine hM.mono' (hf.comp physicalSineCoordinates_measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun p => ?_))
    rw [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (hf0 _),physicalSineCoordinates_norm_sq]
    exact le_add_of_nonneg_right (hg0 _)
  have hB : Integrable (g ∘ physicalSineCoordinates) P := by
    refine hM.mono' (hg.comp physicalSineCoordinates_measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun p => ?_))
    rw [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (hg0 _),physicalSineCoordinates_norm_sq]
    exact le_add_of_nonneg_left (hf0 _)
  simp_rw [physicalSineCoordinates_norm_sq]
  change (∫ p, (f ∘ physicalSineCoordinates) p+(g ∘ physicalSineCoordinates) p ∂P)=_
  rw [integral_add hA hB]
  have hF := (integral_map (μ:=P) physicalSineCoordinates_measurable.aemeasurable
    (hf.aestronglyMeasurable (μ:=P.map physicalSineCoordinates))).symm
  have hG := (integral_map (μ:=P) physicalSineCoordinates_measurable.aemeasurable
    (hg.aestronglyMeasurable (μ:=P.map physicalSineCoordinates))).symm
  change P.map physicalSineCoordinates=orthantSinePrior h sg w at hQ
  rw [hQ] at hF hG
  rw [Nat.cast_add,Nat.cast_one]
  calc
    _ = (∫ x, f x ∂orthantSinePrior h sg w)+(∫ x,g x ∂orthantSinePrior h sg w) :=
      congrArg₂ (·+·) hF hG
    _ = _ := congrArg₂ (·+·) (orthant_sine_label_second_moment hh sg w)
      (orthant_sine_payload_second_moment hh sg w)

end
end DiffusionLower.Revision20261203
