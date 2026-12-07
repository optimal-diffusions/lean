import SqrtDiffusion.Diffusion.ResamplingConsistencyBound
import SqrtDiffusion.Diffusion.ContinuousPathModulus

/-! # Literal increments inside an original interpolation cell -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory Set Preorder
variable {ι : Type*} [Fintype ι] {a b : ℝ} {N : ℕ}
local notation "E" => EuclideanSpace ℝ ι
local notation "History" => RecordedHistory (E × Brownian.VectorPath a b ι) E

/-- The actual interpolated cell increment has its literal scalar weight and once-scaled noise. -/
theorem resamplingInterpolationPath_sub_node {eta delta : ℝ} (hd : 0 < delta) (hab : a ≤ b)
    (times : Fin (N+1) → Icc a b) (htimes : ∀ i, (times i).val = a+(i.val:ℝ)*delta)
    (h : History N) (i : Fin N) (t : Icc a b)
    (ht : t.val ∈ Icc (times i.castSucc).val (times i.succ).val) :
    resamplingInterpolationPath eta delta hab times h t-resamplingNodeState eta delta times i.castSucc h =
      ((t.val-(times i.castSucc).val)/delta) • resamplingDataStep eta delta times i h+
      resamplingNoiseCoefficient eta delta • ((recordedBase N h).2 t-(recordedBase N h).2 (times i.castSucc)) := by
  let V := fun j => resamplingDataStep eta delta times j h
  have hl : a+(i.val:ℝ)*delta ≤ t.val := by simpa only [htimes,Fin.val_castSucc] using ht.1
  have hu : t.val ≤ a+((i.val:ℝ)+1)*delta := by
    simpa only [htimes,Fin.val_succ,Nat.cast_add,Nat.cast_one] using ht.2
  have hW : cellInterpolationValue a delta V t.val =
      cellInterpolationValue a delta V (times i.castSucc).val+
        ((t.val-(times i.castSucc).val)/delta) • V i := by
    rw [htimes i.castSucc]
    simp only [Fin.val_castSucc]
    have hn := cellInterpolationValue_node (a := a) hd V i.castSucc
    simp only [Fin.val_castSucc] at hn
    rw [cellInterpolationValue_eq hd V i hl hu,hn,cellPartialSum_succ]
    module
  rw [← resamplingInterpolationPath_node hd hab times htimes h i.castSucc]
  change ((recordedBase N h).1+cellInterpolationValue a delta V t.val+
      resamplingNoiseCoefficient eta delta • ((recordedBase N h).2 t-(recordedBase N h).2 ⟨a,le_rfl,hab⟩))-
    ((recordedBase N h).1+cellInterpolationValue a delta V (times i.castSucc).val+
      resamplingNoiseCoefficient eta delta • ((recordedBase N h).2 (times i.castSucc)-(recordedBase N h).2 ⟨a,le_rfl,hab⟩)) = _
  rw [hW]
  module

/-- Every actual within-cell oscillation is controlled by genuine drift, coefficient,
posterior partial maximum and the original whole-path modulus. -/
theorem norm_resamplingInterpolationPath_sub_node_le
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    {eta delta A : ℝ} (heta : 0 ≤ eta) (hd : 0 < delta) (hab : a ≤ b)
    (times : Fin (N+1) → Icc a b) (htimes : ∀ i, (times i).val = a+(i.val:ℝ)*delta)
    (h : History N)
    (hpost : ∀ k : Fin (N+1),
      ‖cellPartialSum (fun j => resamplingPosteriorStep prior eta delta times j h) k‖ ≤ A)
    (i : Fin N) (t : Icc a b) (ht : t.val ∈ Icc (times i.castSucc).val (times i.succ).val) :
    ‖resamplingInterpolationPath eta delta hab times h t-resamplingNodeState eta delta times i.castSucc h‖ ≤
      delta*‖reverseDrift prior eta (times i.castSucc).val (resamplingNodeState eta delta times i.castSucc h)‖+
      ‖resamplingCoefficientError prior eta delta times i h‖+2*A+
      Real.sqrt (2*eta)*continuousPathModulus delta (recordedBase N h).2 := by
  let r := (t.val-(times i.castSucc).val)/delta
  have hr0 : 0 ≤ r := div_nonneg (sub_nonneg.mpr ht.1) hd.le
  have hr1 : r ≤ 1 := by
    apply (div_le_one hd).mpr
    have hu := ht.2
    rw [htimes i.succ] at hu
    rw [htimes i.castSucc]
    simp only [Fin.val_castSucc,Fin.val_succ,Nat.cast_add,Nat.cast_one] at *
    linarith
  have hp : ‖resamplingPosteriorStep prior eta delta times i h‖ ≤ 2*A := by
    have he : resamplingPosteriorStep prior eta delta times i h =
        cellPartialSum (fun j => resamplingPosteriorStep prior eta delta times j h) i.succ-
        cellPartialSum (fun j => resamplingPosteriorStep prior eta delta times j h) i.castSucc := by
      rw [cellPartialSum_succ]
      abel
    rw [he]
    exact (norm_sub_le _ _).trans (by linarith [hpost i.succ,hpost i.castSucc])
  have hdata : ‖resamplingDataStep eta delta times i h‖ ≤
      delta*‖reverseDrift prior eta (times i.castSucc).val (resamplingNodeState eta delta times i.castSucc h)‖+
      ‖resamplingCoefficientError prior eta delta times i h‖+2*A := by
    have he : resamplingDataStep eta delta times i h =
        resamplingMeanStep prior eta delta times i h+resamplingPosteriorStep prior eta delta times i h :=
      resamplingDataStep_centered prior eta delta times i h
    rw [he,resamplingMeanStep_eq]
    apply (norm_add_le _ _).trans
    apply (add_le_add (norm_add_le _ _) hp).trans_eq
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hd]
  have hdist : |t.val-(times i.castSucc).val| ≤ delta := by
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
    exact (div_le_one hd).mp hr1
  have hb := norm_sub_le_continuousPathModulus delta (recordedBase N h).2 t (times i.castSucc) hdist
  have hbeta := resamplingNoiseCoefficient_bounds heta hd
  rw [resamplingInterpolationPath_sub_node hd hab times htimes h i t ht]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr0]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr1).trans hdata
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hbeta.1]
    exact mul_le_mul hbeta.2 hb (norm_nonneg _) (Real.sqrt_nonneg _)

end SqrtDiffusion.Diffusion
