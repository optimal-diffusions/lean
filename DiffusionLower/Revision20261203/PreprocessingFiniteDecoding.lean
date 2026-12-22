import DiffusionLower.Revision20261203.PreprocessingLinearScore
import SqrtDiffusion.Probability.TotalVariation

/-! Paired-sign reconstruction for the actual A.4 exact-score prior.
The decoder loss is accounted in TV before recovering the signed vector. -/

open MeasureTheory Set SqrtDiffusion
open scoped ENNReal

namespace DiffusionLower.Revision20261203

noncomputable section

theorem finite_tv_controls_discrete_L1 {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    (∑ i : X, |P.real {i} - Q.real {i}|) ≤ 2*totalVariationDistance P Q := by
  classical
  let v := fun i : X => P.real {i}-Q.real {i}
  let A := Finset.univ.filter (fun i => 0 ≤ v i)
  have he (s : Finset X) : (∑ i ∈ s, v i)=P.real s-Q.real s := by
    unfold v
    simp only [measureReal_def,Finset.sum_sub_distrib]
    rw [← ENNReal.toReal_sum (fun i _ => measure_ne_top P {i}),
      ← ENNReal.toReal_sum (fun i _ => measure_ne_top Q {i}),
      sum_measure_singleton,sum_measure_singleton]
  have hz : ∑ i : X, v i = 0 := by simpa using he Finset.univ
  have hAbs : (∑ i : X, |v i|) = 2*(∑ i ∈ A, v i) := by
    have H (i : X) : |v i| = (if 0 ≤ v i then 2*v i else 0)-v i := by
      by_cases hi : 0 ≤ v i
      · simp [hi,abs_of_nonneg hi]; ring
      · simp [hi,abs_of_neg (lt_of_not_ge hi)]
    simp_rw [H]
    rw [Finset.sum_sub_distrib,hz,sub_zero,← Finset.sum_filter]
    exact Finset.mul_sum _ _ _ |>.symm
  have hs : MeasurableSet (↑A : Set X) := A.finite_toSet.measurableSet
  have hGap := (le_abs_self (P.real A-Q.real A)).trans
    (abs_measureReal_sub_le_totalVariationDistance P Q A hs)
  change (∑ i : X, |v i|) ≤ _
  rw [hAbs,he A]
  exact mul_le_mul_of_nonneg_left hGap (by norm_num)

/-- The signed vector read from any proposed decoded probability law. -/
def signedPairEstimate {M : ℕ} (B : ℝ) (Q : Measure (Fin M × Bool)) (i : Fin M) : ℝ :=
  B*M*(Q.real {(i,true)}-Q.real {(i,false)})

theorem signedPair_reconstruction_error {M : ℕ} (hM : 0 < M) {B : ℝ} (hB : 0 < B)
    (u : Fin M → ℝ) (P Q : Measure (Fin M × Bool)) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hP : ∀ (i : Fin M) (s : Bool), P.real {(i,s)}=signWeight M B (u i) s) :
    (∑ i, |u i-signedPairEstimate B Q i|)/(2*B*M) ≤ totalVariationDistance P Q := by
  have hMR : 0 < (M:ℝ) := by exact_mod_cast hM
  have hId (i : Fin M) : u i = B*M*(P.real {(i,true)}-P.real {(i,false)}) := by
    rw [hP,hP]
    unfold signWeight
    simp only [ite_true,one_mul,Bool.false_eq_true,ite_false]
    field_simp
    ring
  have h₁ (i : Fin M) : |u i-signedPairEstimate B Q i| ≤ B*M*
      (|P.real {(i,true)}-Q.real {(i,true)}|+|P.real {(i,false)}-Q.real {(i,false)}|) := by
    unfold signedPairEstimate
    rw [show u i-B*M*(Q.real {(i,true)}-Q.real {(i,false)}) =
      B*M*((P.real {(i,true)}-Q.real {(i,true)})-(P.real {(i,false)}-Q.real {(i,false)})) by
        rw [hId i]; ring, abs_mul,abs_of_pos (mul_pos hB hMR)]
    exact mul_le_mul_of_nonneg_left (abs_sub _ _) (mul_pos hB hMR).le
  have hSum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h₁ i)
  rw [← Finset.mul_sum] at hSum
  have hFold : (∑ i : Fin M, (|P.real {(i,true)}-Q.real {(i,true)}|+
      |P.real {(i,false)}-Q.real {(i,false)}|)) =
      ∑ x : Fin M × Bool, |P.real {x}-Q.real {x}| := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Fintype.sum_bool,add_comm]
  rw [hFold] at hSum
  apply (div_le_iff₀ (by positivity)).2
  have hf := finite_tv_controls_discrete_L1 P Q
  exact hSum.trans ((mul_le_mul_of_nonneg_left hf (mul_pos hB hMR).le).trans_eq (by ring))

/-- Actual data processing, allowing an explicit error for decoding noisy
terminal draws to their generating discrete centers. -/
theorem signedPair_reconstruction_from_terminal_TV {X : Type*} [MeasurableSpace X]
    {M : ℕ} (hM : 0 < M) {B : ℝ} (hB : 0 < B) (u : Fin M → ℝ)
    (T Q : Measure X) [IsProbabilityMeasure T] [IsProbabilityMeasure Q]
    (decode : X → Fin M × Bool) (hD : Measurable decode)
    (P : Measure (Fin M × Bool)) [IsProbabilityMeasure P]
    (hP : ∀ i s, P.real {(i,s)} = signWeight M B (u i) s)
    {decodingError : ℝ} (hE : let _ : IsProbabilityMeasure (T.map decode) :=
      (Measure.isProbabilityMeasure_map_iff hD.aemeasurable).2 inferInstance;
      totalVariationDistance P (T.map decode) ≤ decodingError) :
    (∑ i, |u i-signedPairEstimate B (Q.map decode) i|)/(2*B*M) ≤
      totalVariationDistance T Q + decodingError := by
  let _ : IsProbabilityMeasure (T.map decode) := (Measure.isProbabilityMeasure_map_iff hD.aemeasurable).2 inferInstance
  let _ : IsProbabilityMeasure (Q.map decode) := (Measure.isProbabilityMeasure_map_iff hD.aemeasurable).2 inferInstance
  have h1 := signedPair_reconstruction_error hM hB u P (Q.map decode) hP
  have h2 := (totalVariationDistance_triangle P (T.map decode) (Q.map decode)).trans
    (add_le_add hE (totalVariationDistance_map_le T Q decode hD))
  exact h1.trans (h2.trans_eq (add_comm _ _))

end
end DiffusionLower.Revision20261203
