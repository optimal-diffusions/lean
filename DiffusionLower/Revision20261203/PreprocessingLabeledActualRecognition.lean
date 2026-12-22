import DiffusionLower.Revision20261203.PreprocessingLabeledAmbientPrior
import DiffusionLower.Revision20261203.PreprocessingLabelNoise
import DiffusionLower.Cloud.RevisedRecognition

/-! Genuine terminal law and recognition event from Remark 3.8.
The fresh event is in the original phase-free ambient target, not
a test on the auxiliary generating label. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1800000

variable {I : Type*} [Fintype I] [Nonempty I] {r m M : ℕ}

theorem actual_smoothed_ambientLabeled_split (c : I → Euc r)
    (ν : I → Measure (Euc m)) (hν : ∀ i, IsProbabilityMeasure (ν i))
    {t : ℝ} (ht : 0<t) :
    (smoothed (ambientLabeledPrior c ν) t).map (physicalBlockSplit r m) =
      ∑ i, (Fintype.card I:ℝ≥0∞)⁻¹ •
        ((smoothed (Measure.dirac (c i)) t).prod (smoothed (ν i) t)) := by
  let _ : ∀ i, IsProbabilityMeasure (ν i) := hν
  let _ := ambientLabeledPrior_probability c ν hν
  let e := (physicalBlockSplit r m).toHomeomorph.toMeasurableEquiv
  let D := fun y => ENNReal.ofReal (smoothedDensity (ambientLabeledPrior c ν) t y)
  let A := fun (i : I) (z : Euc r) => ENNReal.ofReal (gaussianKernel r t (z-c i))
  let B := fun (i : I) (x : Euc m) => ENNReal.ofReal (smoothedDensity (ν i) t x)
  let W := (Fintype.card I:ℝ≥0∞)⁻¹
  have hD : Measurable D := ((Dense.PhysicalChannel.measurable_smoothedDensity
    (ambientLabeledPrior c ν)).comp (show Measurable (fun y : Euc (r+m) => (t,y)) by fun_prop)).ennreal_ofReal
  have hA (i : I) : Measurable (A i) := by unfold A gaussianKernel; fun_prop
  have hB (i : I) : Measurable (B i) := ((Dense.PhysicalChannel.measurable_smoothedDensity
    (ν i)).comp (show Measurable (fun x : Euc m => (t,x)) by fun_prop)).ennreal_ofReal
  have hAB (i : I) : Measurable (fun p : Euc r × Euc m => A i p.1*B i p.2) :=
    (hA i |>.comp measurable_fst).mul (hB i |>.comp measurable_snd)
  have hPT (p : Euc r × Euc m) : D (e.symm p)=∑ i, W*(A i p.1*B i p.2) := by
    have hDen := ambientLabeledPrior_density c ν hν ht (e.symm p)
    change smoothedDensity (ambientLabeledPrior c ν) t (e.symm p)=
      (Fintype.card I:ℝ)⁻¹*∑ i, gaussianKernel r t ((e (e.symm p)).1-c i)*
        smoothedDensity (ν i) t (e (e.symm p)).2 at hDen
    rw [e.apply_symm_apply] at hDen
    unfold D
    have hN : 0 < (Fintype.card I:ℝ) := Nat.cast_pos.2 (Fintype.card_pos_iff.mpr ‹Nonempty I›)
    rw [hDen,ENNReal.ofReal_mul (inv_pos.2 hN).le,ENNReal.ofReal_inv_of_pos hN,
      ENNReal.ofReal_natCast,ENNReal.ofReal_sum_of_nonneg (fun i _ =>
        mul_nonneg (gaussianKernel_pos ht _).le
          (Dense.PhysicalChannel.smoothedDensity_pos (ν i) ht p.2).le),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [ENNReal.ofReal_mul (gaussianKernel_pos ht _).le]
  have hV : (volume : Measure (Euc (r+m))).map e = volume := (physicalBlockSplit_volume r m).map_eq
  change (smoothed (ambientLabeledPrior c ν) t).map e=_
  rw [Dense.PhysicalChannel.smoothed_eq_withDensity _ ht]
  change (volume.withDensity D).map e=_
  rw [SqrtDiffusion.Channel.map_withDensity_equiv _ e D hD,hV]
  ext E hE
  rw [withDensity_apply _ hE,Measure.finsetSum_apply]
  simp only [Measure.smul_apply,smul_eq_mul]
  simp_rw [hPT]
  have hW (i : I) : Measurable (fun p : Euc r × Euc m => W*(A i p.1*B i p.2)) :=
    measurable_const.mul (hAB i)
  rw [lintegral_finsetSum _ (fun i _ => hW i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [lintegral_const_mul _ (hAB i),Dense.PhysicalChannel.smoothed_eq_withDensity _ ht,
    Dense.PhysicalChannel.smoothed_eq_withDensity _ ht]
  have hK (z : Euc r) : ENNReal.ofReal (smoothedDensity (Measure.dirac (c i)) t z)=A i z := by
    rw [smoothedDensity_dirac]
  simp_rw [hK]
  change W*(∫⁻ p in E, A i p.1*B i p.2)=
    W*(((volume : Measure (Euc r)).withDensity (A i)).prod
      ((volume : Measure (Euc m)).withDensity (B i))) E
  rw [prod_withDensity (hA i) (hB i),withDensity_apply _ hE]
  rfl

def labeledFreshRecognition (L : I → Set (Euc r)) (B : I → Set (Euc m))
    (unexposed : Finset I) : Set (Euc r × Euc m) :=
  ⋃ i ∈ unexposed, (L i) ×ˢ (B i)

theorem actual_labeled_fresh_recognition_lower (c : I → Euc r)
    (ν : I → Measure (Euc m)) (hν : ∀ i, IsProbabilityMeasure (ν i))
    (L : I → Set (Euc r)) (B : I → Set (Euc m)) (U : Finset I)
    (hL : ∀ i, MeasurableSet (L i)) (hB : ∀ i, MeasurableSet (B i))
    {t : ℝ} (ht : 0<t) {p q : ℝ≥0∞}
    (hl : ∀ i ∈ U, p ≤ (smoothed (Measure.dirac (c i)) t) (L i))
    (hb : ∀ i ∈ U, q ≤ (smoothed (ν i) t) (B i)) :
    ((Fintype.card I:ℝ≥0∞)⁻¹ * U.card)*(p*q) ≤
      (smoothed (ambientLabeledPrior c ν) t)
        ((physicalBlockSplit r m) ⁻¹' labeledFreshRecognition L B U) := by
  classical
  let E := labeledFreshRecognition L B U
  have hE : MeasurableSet E := by
    unfold E labeledFreshRecognition
    exact MeasurableSet.iUnion (fun i => MeasurableSet.iUnion (fun _ => (hL i).prod (hB i)))
  change _ ≤ (smoothed (ambientLabeledPrior c ν) t) ((physicalBlockSplit r m) ⁻¹' E)
  rw [← Measure.map_apply (physicalBlockSplit r m).continuous.measurable hE,
    actual_smoothed_ambientLabeled_split c ν hν ht,Measure.finsetSum_apply]
  simp only [Measure.smul_apply,smul_eq_mul]
  let w := (Fintype.card I:ℝ≥0∞)⁻¹
  change w*(U.card:ℝ≥0∞)*(p*q)≤_
  rw [mul_assoc,← nsmul_eq_mul,← Finset.sum_const,Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U)
    (fun _ _ _ => zero_le))
  apply Finset.sum_le_sum
  intro i hi
  let _ := hν i
  let _ := isProbabilityMeasure_smoothed (ν i) t
  apply mul_le_mul' le_rfl
  have hSub : L i ×ˢ B i ⊆ E := by
    intro z hz
    exact mem_iUnion.2 ⟨i,mem_iUnion.2 ⟨hi,hz⟩⟩
  exact ((mul_le_mul' (hl i hi) (hb i hi)).trans_eq
    (Measure.prod_prod (μ:=smoothed (Measure.dirac (c i)) t) (ν:=smoothed (ν i) t) _ _).symm).trans
    (measure_mono hSub)

end
end DiffusionLower.Revision20261203
