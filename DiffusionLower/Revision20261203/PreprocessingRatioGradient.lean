import DiffusionLower.Revision20261203.PreprocessingRatioBasic
import DiffusionLower.Revision20261203.PreprocessingBridgeLaw
import SqrtDiffusion.Probability.MeanHellinger
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! The dimension-free, physical high-time gradient estimate: the
conditional directional variance is s, not the trace m*s. -/

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ENNReal RealInnerProductSpace

namespace DiffusionLower.Revision20261203
noncomputable section

variable {m : ℕ}
local notation "Pst" => Dense.PhysicalChannel.posterior
local notation "Mst" => Dense.PhysicalChannel.posteriorMean
local notation "pos" => Dense.PhysicalChannel.smoothedDensity_pos

theorem actual_posterior_ratio_measure (μ ν : Measure (Euc m))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (f : Euc m → ℝ)
    (hf : Measurable f) (hf0 : ∀ y, 0 ≤ f y)
    (hν : ν=μ.withDensity (fun y => ENNReal.ofReal (f y)))
    {s : ℝ} (hs : 0 < s) (x : Euc m) :
    Pst ν s x = (Pst μ s x).withDensity (fun y => ENNReal.ofReal (f y/nativeDensityRatio μ ν s x)) := by
  have hA : Measurable (fun y => ENNReal.ofReal
      (gaussianKernel m s (x-y)/smoothedDensity μ s x)) := by unfold gaussianKernel; fun_prop
  have hP : 0 < nativeDensityRatio μ ν s x := div_pos (pos ν hs x) (pos μ hs x)
  rw [Dense.PhysicalChannel.posterior_eq_withDensity ν hs,
    Dense.PhysicalChannel.posterior_eq_withDensity μ hs]
  conv_lhs => rw [show ν.withDensity _ =
      (μ.withDensity (fun y => ENNReal.ofReal (f y))).withDensity
        (fun y => ENNReal.ofReal (gaussianKernel m s (x-y)/smoothedDensity ν s x)) from
      congrArg (fun ww : Measure (Euc m) => ww.withDensity _) hν]
  rw [← withDensity_mul μ hf.ennreal_ofReal (by unfold gaussianKernel; fun_prop),
    ← withDensity_mul μ hA (by fun_prop)]
  congr 1
  funext y
  rw [Pi.mul_apply,Pi.mul_apply,← ENNReal.ofReal_mul (hf0 y),
    ← ENNReal.ofReal_mul (div_nonneg (gaussianKernel_pos hs _).le (pos μ hs x).le)]
  congr 1
  unfold nativeDensityRatio
  field_simp [(pos μ hs x).ne',(pos ν hs x).ne']

def nativeRatioGradient (μ ν : Measure (Euc m)) (s : ℝ) (x : Euc m) : Euc m :=
  (nativeDensityRatio μ ν s x/s) • (Mst ν s x-Mst μ s x)

theorem nativeDensityRatio_hasFDerivAt (μ ν : Measure (Euc m))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) {s : ℝ} (hs : 0 < s) (x : Euc m) :
    HasFDerivAt (nativeDensityRatio μ ν s) (innerSL ℝ (nativeRatioGradient μ ν s x)) x := by
  have hP := Dense.PhysicalChannel.hasFDerivAt_smoothedDensity ν hν hs x
  have hQ := Dense.PhysicalChannel.hasFDerivAt_smoothedDensity μ hμ hs x
  have hD := hP.mul ((hasFDerivAt_inv (pos μ hs x).ne').comp x hQ)
  change HasFDerivAt (fun y => smoothedDensity ν s y / smoothedDensity μ s y)
    (innerSL ℝ (nativeRatioGradient μ ν s x)) x
  simp_rw [div_eq_mul_inv]
  convert hD using 1
  · funext y
    simp only [Pi.mul_apply, Function.comp_def]
  · ext y : 1
    simp only [nativeRatioGradient,nativeDensityRatio,innerSL_apply_apply,
      smul_apply,smul_eq_mul,add_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply,Function.comp_apply,real_inner_smul_left,inner_sub_left]
    field_simp [(pos μ hs x).ne',hs.ne']
    ring

theorem native_ratio_gradient_posterior_energy (μ ν : Measure (Euc m))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (f : Euc m → ℝ)
    (hf : Measurable f) (hf0 : ∀ y, 0 ≤ f y)
    (hν : ν=μ.withDensity (fun y => ENNReal.ofReal (f y)))
    (hY : MemLp id 2 μ) (hF : MemLp (fun y => f y-1) 2 μ)
    {s : ℝ} (hs : 0 < s) (x : Euc m)
    (hCov : ∀ v : Euc m, variance (fun y => ⟪v,y⟫) (Pst μ s x) ≤ s*‖v‖^2) :
    s*‖nativeRatioGradient μ ν s x‖^2 ≤ ∫ y, (f y-1)^2 ∂Pst μ s x := by
  let P := Pst μ s x
  let _ := Dense.PhysicalChannel.isProbabilityMeasure_posterior μ s x
  let a := Mst μ s x
  let b := Mst ν s x
  let A := nativeDensityRatio μ ν s x
  let V : Euc m := ∫ y, (f y-1) • (y-a) ∂P
  have ha : 0 < A := div_pos (pos ν hs x) (pos μ hs x)
  have hL : MemLp id 2 P := actual_gaussian_posterior_memLp μ hs x hY
  have hZ : MemLp (fun y => f y-1) 2 P := actual_gaussian_posterior_memLp μ hs x hF
  have hFY : Integrable (fun y => f y • (y-a)) P := by
    have hl : MemLp f 2 P :=
      (memLp_congr_ae (show ((fun y => f y-1)+(fun _ => (1:ℝ))) =ᵐ[P] f from
        Filter.Eventually.of_forall (fun y => by simp [Pi.add_apply]))).1 (hZ.add (memLp_const (1:ℝ)))
    exact (show MemLp (fun y => f y • (y-a)) 1 P from hl.smul (hL.sub (memLp_const a))).integrable
      (by norm_num)
  have hy : Integrable (fun y => y-a) P :=
    (hL.sub (memLp_const a)).integrable (by norm_num)
  have hVIt : Integrable (fun y => (f y-1) • (y-a)) P :=
    (show MemLp (fun y => (f y-1) • (y-a)) 1 P from hZ.smul (hL.sub (memLp_const a))).integrable
      (by norm_num)
  have hMuMean : (∫ y, y-a ∂P)=0 := by
    change (∫ y, id y-a ∂P)=0
    rw [integral_sub (hL.integrable (by norm_num)) (integrable_const _)]
    simp only [integral_const,probReal_univ,one_smul]
    exact sub_self _
  have hRatio : Pst ν s x=P.withDensity (fun y => ENNReal.ofReal (f y/A)) :=
    actual_posterior_ratio_measure μ ν f hf hf0 hν hs x
  have hMean : A • (b-a)=∫ y, f y • (y-a) ∂P := by
    let _ := Dense.PhysicalChannel.isProbabilityMeasure_posterior ν s x
    have hIntDiv : Integrable (fun y => (f y/A) • (y-a)) P := by
      apply (Integrable.smul A⁻¹ hFY).congr
      exact Filter.Eventually.of_forall (fun y => by
        change A⁻¹ • (f y • (y-a))=(f y/A) • (y-a)
        rw [smul_smul,div_eq_inv_mul])
    have hINT : Integrable (fun y => y-a) (Pst ν s x) := by
      rw [hRatio]
      apply (integrable_withDensity_iff_integrable_smul'
        ((hf.div_const A).ennreal_ofReal)
        (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))).2
      exact hIntDiv.congr (Filter.Eventually.of_forall (fun y => by
        change (f y/A) • (y-a)=(ENNReal.ofReal (f y/A)).toReal • (y-a)
        rw [ENNReal.toReal_ofReal (div_nonneg (hf0 y) ha.le)]))
    have hbInt : Integrable (fun y : Euc m => y) (Pst ν s x) := by
      apply (hINT.add (integrable_const a)).congr
      exact Filter.Eventually.of_forall (fun y => sub_add_cancel y a)
    have hb : b-a=∫ y, y-a ∂Pst ν s x := by
      rw [integral_sub hbInt (integrable_const _)]
      simp only [integral_const,probReal_univ,one_smul]
      rfl
    rw [hb,hRatio,integral_withDensity_eq_integral_toReal_smul ((hf.div_const A).ennreal_ofReal)
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)),
      ← integral_smul]
    apply integral_congr_ae
    filter_upwards [] with y
    rw [ENNReal.toReal_ofReal (div_nonneg (hf0 y) ha.le),smul_smul,
      mul_div_cancel₀ _ ha.ne']
  have hVec : V=A • (b-a) := by
    rw [hMean]
    unfold V
    simp_rw [sub_smul,one_smul]
    rw [integral_sub hFY hy,hMuMean,sub_zero]
  have hBound : ‖V‖^2 ≤ s*(∫ y, (f y-1)^2 ∂P) := by
    by_cases h0 : V=0
    · rw [h0,norm_zero,zero_pow (by norm_num)]
      exact mul_nonneg hs.le (integral_nonneg (fun y => sq_nonneg (f y-1)))
    have hDot : inner ℝ V V=∫ y, (f y-1)*inner ℝ V (y-a) ∂P := by
      conv_lhs => rw [show (inner ℝ V V)=inner ℝ V (∫ y, (f y-1) • (y-a) ∂P) by rfl]
      rw [← integral_inner hVIt]
      simp only [real_inner_smul_right]
    have hLp : MemLp (fun y => inner ℝ V (y-a)) 2 P :=
      (hL.sub (memLp_const a)).const_inner V
    have hVM : (∫ y, ⟪V,y⟫ ∂P)=⟪V,a⟫ := by
      change (∫ y, ⟪V,id y⟫ ∂P)=_
      rw [integral_inner (hL.integrable (by norm_num))]
      rfl
    have hVar : (∫ y, (inner ℝ V (y-a))^2 ∂P) ≤ s*‖V‖^2 := by
      have hv : variance (fun y => ⟪V,id y⟫) P ≤ s*‖V‖^2 := hCov V
      have hw : (∫ y, ⟪V,id y⟫ ∂P)=⟪V,a⟫ := hVM
      rw [variance_eq_integral (hL.const_inner V).aemeasurable,hw] at hv
      simpa only [inner_sub_right,id_eq] using hv
    have hCs := SqrtDiffusion.Probability.integral_mul_sq_le_integral_sq_mul_integral_sq
      P (fun y => f y-1) (fun y => ⟪V,y-a⟫) hZ hLp
    rw [← hDot,real_inner_self_eq_norm_sq] at hCs
    have hN : 0 < ‖V‖^2 := pow_pos (norm_pos_iff.2 h0) _
    apply (mul_le_mul_iff_right₀ hN).1
    calc
      _ = (‖V‖^2)^2 := by ring
      _ ≤ (∫ y, (f y-1)^2 ∂P) * (∫ y, ⟪V,y-a⟫^2 ∂P) := hCs
      _ ≤ (∫ y, (f y-1)^2 ∂P) * (s*‖V‖^2) :=
        mul_le_mul_of_nonneg_left hVar (integral_nonneg (fun y => sq_nonneg (f y-1)))
      _ = _ := by ring
  have hG : nativeRatioGradient μ ν s x=s⁻¹ • V := by
    unfold nativeRatioGradient
    rw [hVec,smul_smul,div_eq_inv_mul]
  rw [hG,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs)]
  calc
    _ = ‖V‖^2/s := by field_simp
    _ ≤ _ := (div_le_iff₀ hs).2 (hBound.trans_eq (mul_comm _ _))

end
end DiffusionLower.Revision20261203
