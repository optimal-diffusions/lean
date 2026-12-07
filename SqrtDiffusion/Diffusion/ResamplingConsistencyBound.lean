import SqrtDiffusion.Diffusion.ResamplingForcingError

/-! # Deterministic consistency on a fixed spatial ball

The local spatial/time bounds and cell oscillation are honest deterministic
bounds. No probability limit, q-law or forcing equation is a premise.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory Set Preorder
open scoped ENNReal BigOperators
variable {ι : Type*} [Fintype ι] {a b : ℝ} {N : ℕ}
local notation "E" => EuclideanSpace ℝ ι
local notation "Base" => E × Brownian.VectorPath a b ι
local notation "History" => RecordedHistory Base E

private theorem norm_cellDeviationSum_le {a delta t C : ℝ} (hd : 0 < delta) (hN : 0 < N)
    (_hC : 0 ≤ C) (F : Fin N → E) {g : ℝ → E} (hg : Continuous g)
    (ht : t ∈ Icc a (a+(N:ℝ)*delta))
    (hbound : ∀ i : Fin N, ∀ u ∈ Icc (a+(i.val:ℝ)*delta) (a+((i.val:ℝ)+1)*delta), ‖F i-g u‖ ≤ C) :
    ‖∑ i : Fin N, ∫ u in (a+(i.val:ℝ)*delta)..cellClamp a delta i t, F i-g u‖ ≤ C*(t-a) := by
  have hi (i : Fin N) : ‖∫ u in (a+(i.val:ℝ)*delta)..cellClamp a delta i t, F i-g u‖ ≤
      C*(cellClamp a delta i t-(a+(i.val:ℝ)*delta)) := by
    have hl : a+(i.val:ℝ)*delta ≤ cellClamp a delta i t := le_max_left _ _
    have hu : cellClamp a delta i t ≤ a+((i.val:ℝ)+1)*delta :=
      max_le (by linarith) (min_le_left _ _)
    have hint : IntervalIntegrable (fun u : ℝ => F i-g u) volume
        (a+(i.val:ℝ)*delta) (cellClamp a delta i t) :=
      (continuous_const.sub hg).intervalIntegrable _ _
    apply (intervalIntegral.norm_integral_le_integral_norm hl).trans
    have hm := intervalIntegral.integral_mono_on hl hint.norm intervalIntegrable_const
      (fun u hu' => hbound i u ⟨hu'.1,hu'.2.trans hu⟩)
    simpa only [intervalIntegral.integral_const,smul_eq_mul,mul_comm] using hm
  have hs : (∑ i : Fin N, (cellClamp a delta i t-(a+(i.val:ℝ)*delta))) = t-a := by
    have he := cellIntegralSum_eq hd hN (g := fun _ => (1:ℝ)) continuous_const ht
    simpa only [cellIntegralSum,intervalIntegral.integral_const,smul_eq_mul,mul_one] using he
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (fun i _ => hi i)).trans
  rw [← Finset.mul_sum,hs]

variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- Original compact-ball spatial/time estimates control the literal consistency sum. -/
theorem norm_resamplingConsistencySum_le (hprior : MemLp id 2 prior)
    {eta delta K w osc R : ℝ} (hd : 0 < delta) (hab : a ≤ b) (hN : 0 < N)
    (hcover : b = a+(N:ℝ)*delta) (times : Fin (N+1) → Icc a b)
    (htimes : ∀ i, (times i).val = a+(i.val:ℝ)*delta) (h : History N)
    (hK : 0 ≤ K) (hw : 0 ≤ w) (hosc : 0 ≤ osc)
    (hZ : ‖resamplingInterpolationPath eta delta hab times h‖ ≤ R)
    (hspace : ∀ u ∈ Icc a b, ∀ z z' : E, ‖z‖ ≤ R → ‖z'‖ ≤ R →
      ‖reverseDrift prior eta u z-reverseDrift prior eta u z'‖ ≤ K*‖z-z'‖)
    (htime : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, ∀ z : E, ‖z‖ ≤ R → |u-v| ≤ delta →
      ‖reverseDrift prior eta u z-reverseDrift prior eta v z‖ ≤ w)
    (hcell : ∀ i : Fin N, ∀ u ∈ Icc (times i.castSucc).val (times i.succ).val,
      ‖forcingExtension hab (resamplingInterpolationPath eta delta hab times h) u-
        resamplingNodeState eta delta times i.castSucc h‖ ≤ osc)
    (t : Icc a b) :
    ‖∑ i : Fin N, ∫ u in (a+(i.val:ℝ)*delta)..cellClamp a delta i t.val,
      reverseDrift prior eta (times i.castSucc).val (resamplingNodeState eta delta times i.castSucc h)-
        resamplingInterpolatedDrift prior eta delta hab times h u‖ ≤ (b-a)*(K*osc+w) := by
  let Z := resamplingInterpolationPath eta delta hab times h
  let F : Fin N → E := fun i => reverseDrift prior eta (times i.castSucc).val (resamplingNodeState eta delta times i.castSucc h)
  let g := resamplingInterpolatedDrift prior eta delta hab times h
  have hC : 0 ≤ K*osc+w := by positivity
  have ht : t.val ∈ Icc a (a+(N:ℝ)*delta) := by simpa only [← hcover] using t.2
  have hpoint (i : Fin N) (u : ℝ) (hu : u ∈ Icc (a+(i.val:ℝ)*delta) (a+((i.val:ℝ)+1)*delta)) :
      ‖F i-g u‖ ≤ K*osc+w := by
    have hu' : u ∈ Icc (times i.castSucc).val (times i.succ).val := by
      simpa only [htimes,Fin.val_castSucc,Fin.val_succ,Nat.cast_add,Nat.cast_one] using hu
    have hub : u ∈ Icc a b := ⟨(times i.castSucc).2.1.trans hu'.1,hu'.2.trans (times i.succ).2.2⟩
    have hzi : ‖resamplingNodeState eta delta times i.castSucc h‖ ≤ R := by
      rw [← resamplingInterpolationPath_node hd hab times htimes h i.castSucc]
      exact (Z.norm_coe_le_norm _).trans hZ
    have hzu : ‖forcingExtension hab Z u‖ ≤ R := (forcingExtension_norm_le hab Z u).trans hZ
    have hdist : |(times i.castSucc).val-u| ≤ delta := by
      rw [abs_of_nonpos (sub_nonpos.mpr hu'.1)]
      rw [htimes i.castSucc]
      simp only [Fin.val_castSucc]
      linarith [hu.2]
    have ht' := htime (times i.castSucc).val (times i.castSucc).2 u hub
      (resamplingNodeState eta delta times i.castSucc h) hzi hdist
    have hs := hspace u hub (resamplingNodeState eta delta times i.castSucc h) (forcingExtension hab Z u) hzi hzu
    have ho := hcell i u hu'
    rw [norm_sub_rev] at ho
    have hm := mul_le_mul_of_nonneg_left ho hK
    change ‖F i-reverseDrift prior eta u (resamplingNodeState eta delta times i.castSucc h)‖ ≤ w at ht'
    change ‖reverseDrift prior eta u (resamplingNodeState eta delta times i.castSucc h)-g u‖ ≤
      K*‖resamplingNodeState eta delta times i.castSucc h-forcingExtension hab Z u‖ at hs
    exact (norm_sub_le_norm_sub_add_norm_sub (F i)
      (reverseDrift prior eta u (resamplingNodeState eta delta times i.castSucc h)) (g u)).trans (by linarith)
  have hb := norm_cellDeviationSum_le hd hN hC F
    (continuous_resamplingInterpolatedDrift prior hprior eta delta hab times h) ht hpoint
  exact hb.trans (by nlinarith [t.2.2])

/-- The literal four-term error path obeys the deterministic compact-ball bound.
The partial-sum, oscillation and modulus estimates are explicit deterministic inputs;
no probability or convergence conclusion is assumed. -/
theorem norm_resamplingForcingErrorPath_le (hprior : MemLp id 2 prior)
    {eta delta K w osc R A : ℝ} (hd : 0 < delta) (hab : a ≤ b) (hN : 0 < N)
    (hcover : b = a+(N:ℝ)*delta) (times : Fin (N+1) → Icc a b)
    (htimes : ∀ i, (times i).val = a+(i.val:ℝ)*delta) (h : History N)
    (hK : 0 ≤ K) (hw : 0 ≤ w) (hosc : 0 ≤ osc)
    (hpost : ∀ k : Fin (N+1),
      ‖cellPartialSum (fun i => resamplingPosteriorStep prior eta delta times i h) k‖ ≤ A)
    (hZ : ‖resamplingInterpolationPath eta delta hab times h‖ ≤ R)
    (hspace : ∀ u ∈ Icc a b, ∀ z z' : E, ‖z‖ ≤ R → ‖z'‖ ≤ R →
      ‖reverseDrift prior eta u z-reverseDrift prior eta u z'‖ ≤ K*‖z-z'‖)
    (htime : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, ∀ z : E, ‖z‖ ≤ R → |u-v| ≤ delta →
      ‖reverseDrift prior eta u z-reverseDrift prior eta v z‖ ≤ w)
    (hcell : ∀ i : Fin N, ∀ u ∈ Icc (times i.castSucc).val (times i.succ).val,
      ‖forcingExtension hab (resamplingInterpolationPath eta delta hab times h) u-
        resamplingNodeState eta delta times i.castSucc h‖ ≤ osc) :
    ‖resamplingForcingErrorPath prior hprior eta delta hab times h‖ ≤
      A+(∑ i : Fin N, ‖resamplingCoefficientError prior eta delta times i h‖)+
        2*|resamplingNoiseCoefficient eta delta-Real.sqrt (2*eta)| *‖(recordedBase N h).2‖+
        (b-a)*(K*osc+w) := by
  have hA : 0 ≤ A := by simpa only [cellPartialSum_zero,norm_zero] using hpost 0
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  have ht : t.val ∈ Icc a (a+(N:ℝ)*delta) := by simpa only [← hcover] using t.2
  have hp := norm_cellInterpolationValue_le hd hN
    (fun i => resamplingPosteriorStep prior eta delta times i h) hpost ht
  have hc := norm_cellInterpolationValue_le_sum a delta t.val
    (fun i => resamplingCoefficientError prior eta delta times i h)
  have hb : ‖(resamplingNoiseCoefficient eta delta-Real.sqrt (2*eta)) •
      (forcingExtension hab (recordedBase N h).2 t.val-(recordedBase N h).2 ⟨a,le_rfl,hab⟩)‖ ≤
      2*|resamplingNoiseCoefficient eta delta-Real.sqrt (2*eta)| *‖(recordedBase N h).2‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    have hn := (norm_sub_le (forcingExtension hab (recordedBase N h).2 t.val)
      ((recordedBase N h).2 ⟨a,le_rfl,hab⟩)).trans
        (add_le_add (forcingExtension_norm_le hab (recordedBase N h).2 t.val)
          ((recordedBase N h).2.norm_coe_le_norm ⟨a,le_rfl,hab⟩))
    calc
      _ ≤ |resamplingNoiseCoefficient eta delta-Real.sqrt (2*eta)| *
        (‖(recordedBase N h).2‖+‖(recordedBase N h).2‖) :=
          mul_le_mul_of_nonneg_left hn (abs_nonneg _)
      _ = _ := by ring
  have hi := norm_resamplingConsistencySum_le prior hprior hd hab hN hcover times htimes h
    hK hw hosc hZ hspace htime hcell t
  change ‖resamplingForcingErrorValue prior eta delta hab times h t.val‖ ≤ _
  unfold resamplingForcingErrorValue
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add hp hc)) hb)) hi)

end SqrtDiffusion.Diffusion
