import SqrtDiffusion.Diffusion.ResamplingFreshness
import SqrtDiffusion.Diffusion.BrownianSpatialLaw

/-! # A whole standard Gaussian vector from an actual positive Brownian increment

Joint Gaussianity comes from the constructed complete increment array, before
any covariance calculation. No independence or channel-law input is assumed.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian WithLp
variable {ι : Type*} [Fintype ι] {a b : ℝ}
local notation "E" => EuclideanSpace ℝ ι

/-- The noise used at a positive mesh step, on the original absolute-time path. -/
def normalizedBrownianIncrement (s t : Icc a b) (w : VectorPath a b ι) : E :=
  (Real.sqrt (t.val-s.val))⁻¹ • (w t-w s)

theorem measurable_normalizedBrownianIncrement (s t : Icc a b) :
    Measurable (normalizedBrownianIncrement (ι := ι) s t) := by
  unfold normalizedBrownianIncrement
  exact ((ContinuousMap.measurable_eval t).sub (ContinuousMap.measurable_eval s)).const_smul
    (Real.sqrt (t.val-s.val))⁻¹

/-- A genuine whole-vector standard Gaussian law, including empty coordinate type. -/
theorem normalizedBrownianIncrement_law (hab : a≤b) (s t : Icc a b) (hst : s<t) :
    (vectorPathLaw hab ι).map (normalizedBrownianIncrement s t) = stdGaussian E := by
  classical
  let times : Fin 2 → Icc a b := ![s,t]
  have ht : Monotone (fun k => (times k).val) := by
    intro j k hjk
    fin_cases j <;> fin_cases k <;> simp_all [times,hst.le]
  let L : ((Fin 1 × ι) → ℝ) →L[ℝ] (ι → ℝ) :=
    ContinuousLinearMap.pi (fun i => (Real.sqrt (t.val-s.val))⁻¹ •
      (ContinuousLinearMap.proj ((0 : Fin 1),i)))
  have hjoint := (incrementValues_hasGaussianLaw (ι := ι) hab 1 times).map_of_measurable L (by fun_prop)
  have hG : HasGaussianLaw
      (fun w : VectorPath a b ι => fun i => (Real.sqrt (t.val-s.val))⁻¹*(w t i-w s i))
      (vectorPathLaw hab ι) := by
    rw [noisePathLaw_one] at hjoint
    exact hjoint.congr (by filter_upwards [] with w; funext i; rfl)
  have hreal := gaussian_vector_law hG (Matrix.PosSemidef.one (n := ι) (R := ℝ))
    (fun i => by
      have hm := incrementValues_mean (ι := ι) hab 1 times ((0 : Fin 1),i)
      simp only [noisePathLaw_one,incrementValues,times,Fin.isValue,Fin.succ_zero_eq_one,
        Fin.castSucc_zero,Matrix.cons_val_zero,Matrix.cons_val_one] at hm
      rw [integral_const_mul,hm,mul_zero])
    (fun i j => by
      have hc := incrementValues_covariance (ι := ι) hab 1 times ht ((0 : Fin 1),i) ((0 : Fin 1),j)
      simp only [noisePathLaw_one,incrementValues,times,Fin.isValue,Fin.succ_zero_eq_one,
        Fin.castSucc_zero,Matrix.cons_val_zero,Matrix.cons_val_one,one_pow,one_mul,
        Prod.mk.injEq,true_and] at hc
      rw [covariance_const_mul_left,covariance_const_mul_right,hc]
      by_cases hij : i=j
      · subst j
        simp only [ite_true,Matrix.one_apply_eq]
        have hsqrt : Real.sqrt (t.val-s.val) ^ 2 = t.val-s.val :=
          Real.sq_sqrt (sub_nonneg.mpr hst.le)
        have hpos : 0<Real.sqrt (t.val-s.val) := Real.sqrt_pos.mpr (sub_pos.mpr hst)
        field_simp
        exact hsqrt.symm
      · simp [hij])
  rw [multivariateGaussian_zero_one] at hreal
  convert hreal using 1
  congr 1

/-- Freshness after the actual posterior draws gives the independent entire noise vector. -/
theorem resamplingHistory_normalizedNoise_factorization
    (prior : Measure E) [IsProbabilityMeasure prior]
    (eta delta : ℝ) (hab : a≤b) {N : ℕ} (times : Fin (N+1) → Icc a b)
    (hmono : Monotone (fun j => (times j).val)) (i : Fin (N+1))
    (k : ℕ) (hk : k ≤ i.val+1) (t : Icc a b) (ht : times i<t) :
    (resamplingHistoryLaw prior eta delta times
      ((Channel.outputLaw prior a).prod (vectorPathLaw hab ι)) k).map
      (fun h => ((resamplingBasePast (times i) (recordedBase k h),recordedDraws k h),
        normalizedBrownianIncrement (times i) t (recordedBase k h).2)) =
      ((resamplingHistoryLaw prior eta delta (resamplingCutTimes times hmono i)
        ((Channel.outputLaw prior a).prod (vectorPathLaw (times i).2.1 ι)) k).map
          (recordedFlat k)).prod (stdGaussian E) := by
  let c := times i
  let tc : Icc c.val b := ⟨c.val,le_rfl,c.2.2⟩
  let tt : Icc c.val b := ⟨t.val,ht.le,t.2.2⟩
  let noise := normalizedBrownianIncrement (ι := ι) tc tt
  have hn : Measurable noise := measurable_normalizedBrownianIncrement tc tt
  have hnLaw : (vectorPathLaw c.2.2 ι).map noise = stdGaussian E :=
    normalizedBrownianIncrement_law c.2.2 tc tt ht
  have hm : Measurable (fun h : RecordedHistory (E × VectorPath a b ι) E k =>
      ((resamplingBasePast c (recordedBase k h),recordedDraws k h),
        resamplingBaseFuture c (recordedBase k h))) :=
    (((measurable_resamplingBasePast c).comp (measurable_recordedBase k)).prodMk
      (measurable_recordedDraws k)).prodMk
      ((measurable_resamplingBaseFuture c).comp (measurable_recordedBase k))
  calc
    _ = ((resamplingHistoryLaw prior eta delta times
        ((Channel.outputLaw prior a).prod (vectorPathLaw hab ι)) k).map
        (fun h => ((resamplingBasePast c (recordedBase k h),recordedDraws k h),
          resamplingBaseFuture c (recordedBase k h)))).map (Prod.map id noise) := by
      rw [Measure.map_map (measurable_id.prodMap hn) hm]
      congr 1
      funext h
      apply Prod.ext
      · rfl
      · change normalizedBrownianIncrement c t (recordedBase k h).2 =
          noise (resamplingBaseFuture c (recordedBase k h))
        simp [noise,normalizedBrownianIncrement,resamplingBaseFuture,vectorFuture,
          tc,tt,forcingRestriction_apply]
    _ = _ := by
      rw [resamplingHistory_future_factorization prior eta delta hab times hmono i k hk,
        ←Measure.map_prod_map _ _ measurable_id hn,Measure.map_id,hnLaw]

end SqrtDiffusion.Diffusion
