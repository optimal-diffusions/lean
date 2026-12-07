import SqrtDiffusion.Simulation.NestedOneCoinMoments
import Mathlib.MeasureTheory.Function.JacobianOneDim
import SqrtDiffusion.Algorithm.Execution.CorrectorSignedConditionalDensity
import SqrtDiffusion.Simulation.NestedOneCoinGaussian
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SqrtDiffusion.Simulation.OneCoin

/-- The literal nested-time clock, with its exact Jacobian. -/
theorem nestedTime_integral (t : ℝ) (ht : 0 < t) (g : ℝ → ℝ) :
    (∫ v in Icc (0:ℝ) 1, (2*t*v) * g (t*(1-v^2))) = ∫ u in Icc (0:ℝ) t, g u := by
  let F : ℝ → ℝ := fun v => t*(1-v^2)
  have hd (v : ℝ) : HasDerivAt F (-2*t*v) v := by
    convert ((hasDerivAt_const v 1).sub ((hasDerivAt_id v).pow 2)).const_mul t using 1 <;> simp [F]
    ring
  have h := integral_Icc_deriv_smul_of_deriv_nonpos
    (f := F) (f' := fun v => -2*t*v) (g := g)
    (by fun_prop) (fun v _ => hd v) (fun v hv => mul_nonpos_of_nonpos_of_nonneg (by linarith) hv.1.le) (by norm_num : (0:ℝ) ≤ 1)
  have he : (fun v => (-2*t*v) • g (F v)) = fun v => -((2*t*v) * g (t*(1-v^2))) := by
    funext v; simp only [smul_eq_mul,F]; ring
  rw [he,integral_neg] at h
  simpa [F] using neg_injective h
end SqrtDiffusion.Simulation.OneCoin
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SqrtDiffusion.Simulation.OneCoin

theorem nestedTime_integrable_iff (t : ℝ) (ht : 0 < t) (g : ℝ → ℝ) :
    IntegrableOn g (Icc (0:ℝ) t) ↔
      IntegrableOn (fun v => (2*t*v) * g (t*(1-v^2))) (Icc (0:ℝ) 1) := by
  let F : ℝ → ℝ := fun v => t*(1-v^2)
  have hd (v : ℝ) : HasDerivAt F (-2*t*v) v := by
    convert ((hasDerivAt_const v 1).sub ((hasDerivAt_id v).pow 2)).const_mul t using 1 <;> simp [F]
    ring
  have hanti : AntitoneOn F (Icc (0:ℝ) 1) := by
    intro a ha b hb hab
    dsimp [F]
    have hs : a^2 ≤ b^2 := by nlinarith [ha.1,hb.1]
    exact mul_le_mul_of_nonneg_left (by linarith) ht.le
  have himage : F '' Icc (0:ℝ) 1 = Icc (0:ℝ) t := by
    have hC : ContinuousOn F (Icc (0:ℝ) 1) := by fun_prop
    simpa [F] using hC.image_Icc_of_antitoneOn (by norm_num) hanti
  have hinj : InjOn F (Icc (0:ℝ) 1) := by
    intro a ha b hb he
    dsimp [F] at he
    have hs : a^2=b^2 := by nlinarith
    nlinarith [ha.1,hb.1]
  have h := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Icc
    (fun v _ => (hd v).hasDerivWithinAt) hinj g
  rw [himage] at h
  convert h using 1
  apply integrableOn_congr_fun _ measurableSet_Icc
  intro v hv
  simp only [smul_eq_mul,F]
  rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by linarith : -2*t ≤ 0) hv.1)]
  ring
end SqrtDiffusion.Simulation.OneCoin
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SqrtDiffusion.Simulation.OneCoin

/-- Change of variables under the actual chi-square-ratio coin, not a replacement random variable. -/
theorem actualCoin_time_integral (t : ℝ) (ht : 0 < t) (g : ℝ → ℝ) (hg : Measurable g) :
    (∫ c, (2*t*gaussianCoin c) * g (t*(1-(gaussianCoin c)^2)) ∂gaussianCoinLaw) =
      ∫ u in Icc (0:ℝ) t, g u := by
  have hm : Measurable (fun v : ℝ => (2*t*v) * g (t*(1-v^2))) := by fun_prop
  have H := integral_map (μ := gaussianCoinLaw) measurable_gaussianCoin.aemeasurable hm.aestronglyMeasurable
  rw [gaussianCoin_law] at H
  exact H.symm.trans (nestedTime_integral t ht g)

theorem actualCoin_time_integrable_iff (t : ℝ) (ht : 0 < t) (g : ℝ → ℝ) (hg : Measurable g) :
    IntegrableOn g (Icc (0:ℝ) t) ↔ Integrable
      (fun c => (2*t*gaussianCoin c) * g (t*(1-(gaussianCoin c)^2))) gaussianCoinLaw := by
  have hm : Measurable (fun v : ℝ => (2*t*v) * g (t*(1-v^2))) := by fun_prop
  rw [nestedTime_integrable_iff t ht g]
  have H := integrable_map_measure (μ := gaussianCoinLaw) hm.aestronglyMeasurable measurable_gaussianCoin.aemeasurable
  rw [gaussianCoin_law] at H
  exact H
end SqrtDiffusion.Simulation.OneCoin
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Simulation.OneCoin

/-- Literal outer Gaussian linear weight equals the positive forward heat factor. -/
theorem gaussian_factor_integral (d : ℕ) {δ : ℝ} (hδ : 0 < δ) (v x : E d)
    (φ : E d → ℝ) (hφ : Measurable φ) (L : ℝ) (hb : ∀ y, |φ y| ≤ L) :
    Integrable (fun y => φ y * heatForwardFactor d δ v x y) volume ∧
    (∫ g : E d, ⟪v,g⟫ * φ (x + Real.sqrt (2*δ) • g) ∂stdGaussian (E d)) =
      Real.sqrt (2*δ) * ∫ y, φ y * heatForwardFactor d δ v x y := by
  let a := Real.sqrt (2*δ)
  let A : E d → E d := fun g => x+a • g
  let F : E d → ℝ := fun y => φ y * (⟪v,y-x⟫/(2*δ))
  let ρ : E d → ℝ≥0∞ := fun y => ENNReal.ofReal (heatDensity d δ (y-x))
  have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have hA : Measurable A := by fun_prop
  have hF : Measurable F := by dsimp [F]; fun_prop
  have hρ : Measurable ρ := ((measurable_heatDensity d).comp
    (measurable_const.prodMk (measurable_id.sub measurable_const))).ennreal_ofReal
  have hfin : ∀ᵐ y ∂(volume : Measure (E d)), ρ y < ∞ :=
    Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  have hρreal (y) : (ρ y).toReal = heatDensity d δ (y-x) :=
    ENNReal.toReal_ofReal (heatDensity_pos d hδ _).le
  have hmap : (stdGaussian (E d)).map A = (volume : Measure (E d)).withDensity ρ := by
    simpa only [A,a,ρ,heatDensity,Oracle.affineGaussianDensity,sub_zero] using
      Oracle.gaussian_affine_eq_withDensity a ha x
  have heq (g : E d) : F (A g) = (⟪v,g⟫ * φ (x+a • g))/a := by
    have hs : a^2 = 2*δ := Real.sq_sqrt (by positivity)
    change φ (x+a • g) * (⟪v,x+a • g-x⟫/(2*δ)) = _
    rw [add_sub_cancel_left,inner_smul_right]
    field_simp [ha.ne',hδ.ne']
    rw [hs]
    ring
  have hi : Integrable (fun y => φ y * heatForwardFactor d δ v x y) volume := by
    apply ((integrable_heatForwardFactor_bound d hδ v x).1.norm.const_mul L).mono'
      ((hφ.mul (measurable_heatForwardFactor d
        measurable_const measurable_const measurable_const measurable_id)).aestronglyMeasurable)
    exact Eventually.of_forall fun y => by
      change ‖φ y * heatForwardFactor d δ v x y‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)
  have he : (∫ y, φ y * heatForwardFactor d δ v x y) =
      (∫ g : E d, ⟪v,g⟫ * φ (x+a • g) ∂stdGaussian (E d))/a := by
    calc
      _ = ∫ y, (ρ y).toReal • F y := by
        apply integral_congr_ae
        exact Eventually.of_forall fun y => by
          change φ y * heatForwardFactor d δ v x y = (ρ y).toReal • F y
          rw [hρreal]
          dsimp [F,heatForwardFactor]
          ring
      _ = ∫ y, F y ∂(volume : Measure (E d)).withDensity ρ :=
        (integral_withDensity_eq_integral_toReal_smul hρ hfin F).symm
      _ = ∫ g, F (A g) ∂stdGaussian (E d) := by
        rw [← hmap]
        exact integral_map hA.aemeasurable hF.aestronglyMeasurable
      _ = _ := by simp_rw [heq]; exact integral_div _ _
  refine ⟨hi, ?_⟩
  rw [he]
  exact (mul_div_cancel₀ _ ha.ne').symm
end SqrtDiffusion.Simulation.OneCoin
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace
namespace SqrtDiffusion.Simulation.OneCoin

/-- The outer scalar is exactly the Jacobian after the literal nested-time substitution. -/
theorem nested_gaussian_factor_integral (d : ℕ) (eta t c : ℝ)
    (heta : 0 < eta) (ht : 0 < t) (hc : 0 < c) (v x : E d)
    (φ : E d → ℝ) (hφ : Measurable φ) (L : ℝ) (hb : ∀ y, |φ y| ≤ L) :
    (∫ g : E d, Real.sqrt (2*t/eta) * ⟪v,g⟫ *
      φ (x + Real.sqrt (2*eta*(t-t*(1-c^2))) • g) ∂stdGaussian (E d)) =
    (2*t*c) * ∫ y, φ y * heatForwardFactor d (eta*(t-t*(1-c^2))) v x y := by
  have hgap : 0 < eta*(t-t*(1-c^2)) := by
    have he : eta*(t-t*(1-c^2)) = eta*t*c^2 := by ring
    rw [he]
    positivity
  have hs : Real.sqrt (2*t/eta) * Real.sqrt (2*(eta*(t-t*(1-c^2)))) = 2*t*c := by
    rw [← Real.sqrt_mul (by positivity)]
    have he : (2*t/eta) * (2*(eta*(t-t*(1-c^2)))) = (2*t*c)^2 := by field_simp; ring
    rw [he,Real.sqrt_sq (by positivity)]
  have H := (gaussian_factor_integral d hgap v x φ hφ L hb).2
  have he : 2*eta*(t-t*(1-c^2)) = 2*(eta*(t-t*(1-c^2))) := by ring
  simp_rw [he,mul_assoc]
  rw [integral_const_mul,H,← mul_assoc,hs]
  ring
end SqrtDiffusion.Simulation.OneCoin
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace SqrtDiffusion.Simulation.OneCoin

theorem fallback_integral_heat (d : ℕ) (t : ℝ) (ht : 0 < t) (x : E d)
    (φ : E d → ℝ) :
    (∫ y, φ y ∂fallbackLaw d 1 t x) = ∫ y, φ y * heatDensity d t (y-x) := by
  let ρ : E d → ℝ≥0∞ := fun y => ENNReal.ofReal (heatDensity d t (y-x))
  have hρ : Measurable ρ := ((measurable_heatDensity d).comp
    (measurable_const.prodMk (measurable_id.sub measurable_const))).ennreal_ofReal
  have he : fallbackLaw d 1 t x = (volume : Measure (E d)).withDensity ρ := by
    simpa only [fallbackLaw,ρ,heatDensity,Oracle.affineGaussianDensity,sub_zero,mul_one] using
      Oracle.gaussian_affine_eq_withDensity (Real.sqrt (2*t)) (Real.sqrt_pos.mpr (by positivity)) x
  rw [he,integral_withDensity_eq_integral_toReal_smul hρ
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    change (ρ y).toReal • φ y = _
    rw [ENNReal.toReal_ofReal (heatDensity_pos d ht _).le]
    simp only [smul_eq_mul,mul_comm]
end SqrtDiffusion.Simulation.OneCoin
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Simulation.OneCoin

/-- The tested actual shared statistic splits at its outer Gaussian, with genuine Fubini. -/
theorem statistic_tested_outer (d n : ℕ) (f : ℝ → E d → E d)
    (hf : Measurable (Function.uncurry f)) (eta H p β : ℝ)
    (heta : 0 < eta) (hp : 2 ≤ p) (hβ : 0 ≤ β)
    (hb : ∀ u ∈ Icc (0:ℝ) H, ∀ y, ‖f u y‖ ≤ β)
    (hrp : β^2*H/eta*p ≤ 1/50) (x : E d) (t : ℝ) (ht : t ∈ Icc (0:ℝ) H)
    (φ : E d → ℝ) (hφ : Measurable φ) (L : ℝ) (hφb : ∀ y, |φ y| ≤ L) :
    let T := fun c : GaussianCoinSeed => t*(1-(gaussianCoin c)^2)
    let K := fun w : GaussianCoinSeed × SkeletonSeed d n =>
      statistic d n f eta (T w.1) x w.2 *
        ∫ g : E d, Real.sqrt (2*t/eta) * ⟪f (T w.1) (proposal d n f eta (T w.1) x w.2),g⟫ *
          φ (proposal d n f eta (T w.1) x w.2 + Real.sqrt (2*eta*(t-T w.1)) • g) ∂stdGaussian (E d)
    Integrable K (gaussianCoinLaw.prod (skeletonLaw d n)) ∧
      (∫ w, φ (proposal d (n+1) f eta t x w) * statistic d (n+1) f eta t x w
        ∂skeletonLaw d (n+1)) =
      (∫ y, φ y ∂fallbackLaw d eta t x) + ∫ w, K w ∂gaussianCoinLaw.prod (skeletonLaw d n) := by
  dsimp only
  let μ := gaussianCoinLaw.prod (skeletonLaw d n)
  let G := stdGaussian (E d)
  let T := fun c : GaussianCoinSeed => t*(1-(gaussianCoin c)^2)
  let Z := fun w : GaussianCoinSeed × SkeletonSeed d n => proposal d n f eta (T w.1) x w.2
  let W := fun w : GaussianCoinSeed × SkeletonSeed d n => statistic d n f eta (T w.1) x w.2
  let P : ((GaussianCoinSeed × SkeletonSeed d n) × E d) → SkeletonSeed d (n+1) := fun q =>
    (Fin.cons (q.1.1,q.2) q.1.2.1,q.1.2.2)
  let Y := fun q : (GaussianCoinSeed × SkeletonSeed d n) × E d =>
    Z q.1 + Real.sqrt (2*eta*(t-T q.1.1)) • q.2
  let A := fun w : SkeletonSeed d (n+1) => φ (proposal d (n+1) f eta t x w)
  let B := fun q : (GaussianCoinSeed × SkeletonSeed d n) × E d =>
    W q.1 * (Real.sqrt (2*t/eta) * ⟪f (T q.1.1) (Z q.1),q.2⟫ * φ (Y q))
  have hmp : MeasurePreserving P (μ.prod G) (skeletonLaw d (n+1)) := outerGaussian_preserving d n
  have hprop := proposal_preserving d (n+1) f hf eta heta t ht.1 x
  have hA : Measurable A := hφ.comp hprop.measurable
  have hIA : Integrable A (skeletonLaw d (n+1)) := by
    apply (integrable_const L).mono' hA.aestronglyMeasurable
    exact Eventually.of_forall fun w => hφb _
  have hU := (statistic_centered_memLp_of_rp d f hf eta H p β heta hp hβ hb hrp x (n+1) t ht).2.2.1
  have hAU : Integrable (fun w => A w * statistic d (n+1) f eta t x w) (skeletonLaw d (n+1)) := by
    apply (hU.norm.const_mul L).mono' (hA.mul (measurable_statistic d (n+1) f hf eta t x)).aestronglyMeasurable
    exact Eventually.of_forall fun w => by
      change ‖A w * statistic d (n+1) f eta t x w‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hφb _) (norm_nonneg _)
  have hY (q) : A (P q) = φ (Y q) := by
    simp only [A,P,proposal,List.ofFn_cons,skeleton,Y,Z,T]
  have heq : (fun w => A w * statistic d (n+1) f eta t x w) ∘ P =
      (A ∘ P) + B := by
    funext q
    simp only [Function.comp_apply,Pi.add_apply,statistic,P,List.ofFn_cons,skeleton]
    rw [hY]
    dsimp [B,W,Z,T,Y,proposal,statistic]
    ring
  have hcomp := hmp.integrable_comp_of_integrable hAU
  rw [heq] at hcomp
  have hIAp := hmp.integrable_comp_of_integrable hIA
  have hIB : Integrable B (μ.prod G) := (hcomp.sub hIAp).congr (Eventually.of_forall fun q => by simp)
  have hi := integral_map hmp.aemeasurable (hmp.map_eq.symm ▸ hAU.aestronglyMeasurable)
  rw [hmp.map_eq] at hi
  change (∫ w, A w * statistic d (n+1) f eta t x w ∂skeletonLaw d (n+1)) =
    ∫ q, ((fun w => A w * statistic d (n+1) f eta t x w) ∘ P) q ∂μ.prod G at hi
  rw [heq] at hi
  simp only [Pi.add_apply] at hi
  rw [integral_add hIAp hIB,integral_prod _ hIB] at hi
  have hbase : (∫ q, (A ∘ P) q ∂μ.prod G) = ∫ y, φ y ∂fallbackLaw d eta t x := by
    have h1 := integral_map hmp.aemeasurable hA.aestronglyMeasurable
    rw [hmp.map_eq] at h1
    have h2 := integral_map hprop.aemeasurable hφ.aestronglyMeasurable
    rw [hprop.map_eq] at h2
    exact h1.symm.trans h2.symm
  have hsections : (fun w => ∫ g, B (w,g) ∂G) = fun w => W w *
      ∫ g : E d, Real.sqrt (2*t/eta) * ⟪f (T w.1) (Z w),g⟫ * φ (Y (w,g)) ∂G := by
    funext w
    change (∫ g : E d, W w * (Real.sqrt (2*t/eta) * ⟪f (T w.1) (Z w),g⟫ * φ (Y (w,g))) ∂G) = _
    exact integral_const_mul _ _
  rw [hbase,hsections] at hi
  refine ⟨?_,hi⟩
  simpa only [hsections] using hIB.integral_prod_left
end SqrtDiffusion.Simulation.OneCoin
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace
namespace SqrtDiffusion.Simulation.OneCoin

/-- Exact seedwise normalized-clock identity for the actual nested endpoint and statistic. -/
theorem skeleton_pair_rescale (d : ℕ) (f : ℝ → E d → E d) (eta : ℝ)
    (heta : 0 < eta) (x leaf : E d) (t : ℝ) (ht0 : 0 ≤ t) (qs : List (StepSeed d)) :
    (skeleton d f eta x leaf t qs).1 =
      (skeleton d (fun u z => eta⁻¹ • f (u/eta) z) 1 x leaf (eta*t) qs).1 ∧
    (skeleton d f eta x leaf t qs).2.1 =
      (skeleton d (fun u z => eta⁻¹ • f (u/eta) z) 1 x leaf (eta*t) qs).2.1 := by
  induction qs generalizing t with
  | nil =>
    simp only [skeleton]
    constructor
    · rw [show 2*eta*t = 2*1*(eta*t) by ring]
    · trivial
  | cons q qs ih =>
    let u := t*(1-(gaussianCoin q.1)^2)
    have hu : eta*t*(1-(gaussianCoin q.1)^2) = eta*u := by dsimp [u]; ring
    have ht : (eta*u)/eta = u := by field_simp
    have hg : 2*1*(eta*t-eta*u) = 2*eta*(t-u) := by ring
    have hw : Real.sqrt (2*(eta*t)/1) * eta⁻¹ = Real.sqrt (2*t/eta) := by
      rw [div_one]
      calc
        _ = Real.sqrt (2*(eta*t)) / Real.sqrt (eta^2) := by rw [Real.sqrt_sq heta.le]; rfl
        _ = Real.sqrt ((2*(eta*t))/(eta^2)) := (Real.sqrt_div (by positivity : 0 ≤ 2*(eta*t)) (eta^2)).symm
        _ = _ := by congr 1; field_simp
    obtain ⟨hi,hv⟩ := ih u (innerTime_mem (show t ∈ Icc (0:ℝ) t from ⟨ht0,le_rfl⟩) q.1).1
    simp only [skeleton,hu,ht]
    change _ = _ ∧ _ = _
    rw [← hi,← hv,hg]
    constructor
    · rfl
    · rw [real_inner_smul_left,← mul_assoc,hw]
end SqrtDiffusion.Simulation.OneCoin
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Simulation.OneCoin

/-- The exact Gaussian test seen by the inner weighted skeleton. -/
def outerTest (d : ℕ) (f : ℝ → E d → E d) (eta t u : ℝ) (φ : E d → ℝ) (z : E d) : ℝ :=
  ∫ g : E d, Real.sqrt (2*t/eta) * ⟪f u z,g⟫ *
    φ (z + Real.sqrt (2*eta*(t-u)) • g) ∂stdGaussian (E d)

theorem measurable_outerTest (d : ℕ) (f : ℝ → E d → E d)
    (hf : Measurable (Function.uncurry f)) (eta t : ℝ) (φ : E d → ℝ) (hφ : Measurable φ) :
    Measurable (fun q : ℝ × E d => outerTest d f eta t q.1 φ q.2) := by
  have hm : Measurable (fun q : (ℝ × E d) × E d =>
      Real.sqrt (2*t/eta) * ⟪f q.1.1 q.1.2,q.2⟫ *
        φ (q.1.2 + Real.sqrt (2*eta*(t-q.1.1)) • q.2)) := by fun_prop
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem outerTest_integrable_bound (d : ℕ) (f : ℝ → E d → E d)
    (_hf : Measurable (Function.uncurry f)) (eta t u β : ℝ)
    (hb : ∀ z, ‖f u z‖ ≤ β) (φ : E d → ℝ) (hφ : Measurable φ)
    (L : ℝ) (_hL : 0 ≤ L) (hφb : ∀ y, |φ y| ≤ L) (z : E d) :
    Integrable (fun g : E d => Real.sqrt (2*t/eta) * ⟪f u z,g⟫ *
      φ (z + Real.sqrt (2*eta*(t-u)) • g)) (stdGaussian (E d)) ∧
    |outerTest d f eta t u φ z| ≤ Real.sqrt (2*t/eta) * β * L *
      ∫ g : E d, ‖g‖ ∂stdGaussian (E d) := by
  have hG : Integrable (fun g : E d => ‖g‖) (stdGaussian (E d)) :=
    (IsGaussian.memLp_two_id (μ := stdGaussian (E d))).integrable (by norm_num) |>.norm
  have hβ : 0 ≤ β := (norm_nonneg (f u z)).trans (hb z)
  have hpt (g : E d) : ‖Real.sqrt (2*t/eta) * ⟪f u z,g⟫ *
      φ (z + Real.sqrt (2*eta*(t-u)) • g)‖ ≤
      (Real.sqrt (2*t/eta)*β*L) * ‖g‖ := by
    rw [norm_mul,norm_mul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    have hi : ‖⟪f u z,g⟫‖ ≤ β*‖g‖ :=
      (norm_inner_le_norm (f u z) g).trans (mul_le_mul_of_nonneg_right (hb z) (norm_nonneg _))
    calc
      _ ≤ (Real.sqrt (2*t/eta)*(β*‖g‖))*L := by gcongr; exact hφb _
      _ = _ := by ring
  have hi : Integrable (fun g : E d => Real.sqrt (2*t/eta) * ⟪f u z,g⟫ *
      φ (z + Real.sqrt (2*eta*(t-u)) • g)) (stdGaussian (E d)) := by
    apply (hG.const_mul (Real.sqrt (2*t/eta)*β*L)).mono' (by fun_prop)
    exact Eventually.of_forall hpt
  refine ⟨hi, ?_⟩
  exact (norm_integral_le_of_norm_le
    (hG.const_mul (Real.sqrt (2*t/eta)*β*L)) (Eventually.of_forall hpt)).trans_eq
      (integral_const_mul _ _)
end SqrtDiffusion.Simulation.OneCoin
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace SqrtDiffusion.Simulation.OneCoin

theorem measurable_partial (d m : ℕ) (f : DriftFunction d)
    (hf : Measurable (Function.uncurry f)) (x : E d) :
    Measurable (fun q : ℝ × E d => driftSignedEndpointPartial d f (h := q.1) x m q.2) := by
  unfold driftSignedEndpointPartial
  exact Finset.measurable_sum _ (fun n _ => measurable_driftSignedEndpointCorrection d n f hf x)

theorem partial_integrable_bound (d m : ℕ) (f : DriftFunction d) (H β : ℝ)
    (hβ : 0 ≤ β) (hf : Measurable (Function.uncurry f))
    (hb : ∀ u ∈ Icc (0:ℝ) H, ∀ z, ‖f u z‖ ≤ β)
    (hs : β^2*H*2 ≤ 1/128) (x : E d) (u : ℝ) (hu : u ∈ Ioc (0:ℝ) H) :
    Integrable (driftSignedEndpointPartial d f (h := u) x m) volume ∧
      (∫ z, |driftSignedEndpointPartial d f (h := u) x m z|) ≤ (m+1:ℕ) := by
  have hI (n : ℕ) := driftSignedEndpointCorrection_uniform d f hβ hf hb hs x n hu
  have hi : Integrable (driftSignedEndpointPartial d f (h := u) x m) volume :=
    integrable_finsetSum _ (fun n _ => (hI n).1)
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ z, ∑ n ∈ Finset.range (m+1), |driftSignedEndpointCorrection d n f u x z| := by
      apply integral_mono hi.abs (integrable_finsetSum _ (fun n _ => (hI n).1.abs))
      intro z
      exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ n ∈ Finset.range (m+1), ∫ z, |driftSignedEndpointCorrection d n f u x z| :=
      integral_finsetSum _ (fun n _ => (hI n).1.abs)
    _ ≤ ∑ _n ∈ Finset.range (m+1), (1:ℝ) := by
      apply Finset.sum_le_sum
      intro n _
      exact (hI n).2.trans (pow_le_one₀ (by norm_num) (by norm_num))
    _ = _ := by simp

theorem partial_forward_triple_integrable (d m : ℕ) (f : DriftFunction d) (H β : ℝ)
    (hβ : 0 ≤ β) (hf : Measurable (Function.uncurry f))
    (hb : ∀ u ∈ Icc (0:ℝ) H, ∀ z, ‖f u z‖ ≤ β)
    (hs : β^2*H*2 ≤ 1/128) (x : E d) (t : ℝ) (ht : t ∈ Ioc (0:ℝ) H) :
    Integrable (fun q : ℝ × (E d × E d) =>
      driftSignedEndpointPartial d f (h := q.1) x m q.2.1 * driftForwardKernel d f t q.1 q.2.1 q.2.2)
      (volume.prod (volume.prod volume)) := by
  exact (integrable_driftForward_triple_bound d f ht.1 ht.2 hβ
    (show (0:ℝ) ≤ (m+1:ℕ) by positivity)
    (hf.comp (measurable_subtype_coe.comp measurable_fst |>.prodMk measurable_snd)) hb
    (fun u z => driftSignedEndpointPartial d f (h := u) x m z)
    (measurable_partial d m f hf x).aestronglyMeasurable
    (fun u hu => (partial_integrable_bound d m f H β hβ hf hb hs x u hu).1)
    (fun u hu => (partial_integrable_bound d m f H β hβ hf hb hs x u hu).2)).1
end SqrtDiffusion.Simulation.OneCoin
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace SqrtDiffusion.Simulation.OneCoin

theorem partial_test_pairing (d m : ℕ) (f : DriftFunction d) (H β : ℝ)
    (hβ : 0 ≤ β) (hf : Measurable (Function.uncurry f))
    (hb : ∀ u ∈ Icc (0:ℝ) H, ∀ z, ‖f u z‖ ≤ β)
    (hs : β^2*H*2 ≤ 1/128) (x : E d) (t : ℝ) (ht : t ∈ Ioc (0:ℝ) H)
    (φ : E d → ℝ) (hφ : Measurable φ) (L : ℝ) (hφb : ∀ y, |φ y| ≤ L) :
    let r := fun u z => driftSignedEndpointPartial d f (h := u) x m z
    Integrable (fun q : ℝ × E d => r q.1 q.2 * ∫ y, φ y * driftForwardKernel d f t q.1 q.2 y)
      (volume.prod volume) ∧
    (∫ y, φ y * driftForwardOperator d f r t y) =
      ∫ q : ℝ × E d, r q.1 q.2 * (∫ y, φ y * driftForwardKernel d f t q.1 q.2 y)
        ∂(volume.prod volume) := by
  dsimp only
  let r := fun u z => driftSignedEndpointPartial d f (h := u) x m z
  have hassoc := measurePreserving_prodAssoc (volume : Measure ℝ)
    (volume : Measure (E d)) (volume : Measure (E d))
  have hiA : Integrable (fun q : (ℝ × E d) × E d =>
      r q.1.1 q.1.2 * driftForwardKernel d f t q.1.1 q.1.2 q.2)
      ((volume.prod volume).prod volume) :=
    hassoc.integrable_comp_of_integrable (partial_forward_triple_integrable d m f H β hβ hf hb hs x t ht)
  let F := fun q : (ℝ × E d) × E d =>
    φ q.2 * (r q.1.1 q.1.2 * driftForwardKernel d f t q.1.1 q.1.2 q.2)
  have hiF : Integrable F ((volume.prod volume).prod volume) := by
    apply (hiA.norm.const_mul L).mono'
      ((hφ.comp measurable_snd).aestronglyMeasurable.mul hiA.aestronglyMeasurable)
    exact Eventually.of_forall fun q => by
      change ‖φ q.2 * (r q.1.1 q.1.2 * driftForwardKernel d f t q.1.1 q.1.2 q.2)‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hφb _) (norm_nonneg _)
  have he (q : ℝ × E d) : (∫ y, F (q,y)) =
      r q.1 q.2 * ∫ y, φ y * driftForwardKernel d f t q.1 q.2 y := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by dsimp [F]; ring
  refine ⟨?_, ?_⟩
  · simpa only [he] using hiF.integral_prod_left
  · calc
      _ = ∫ y, ∫ q : ℝ × E d, F (q,y) ∂(volume.prod volume) := by
        unfold driftForwardOperator F
        simp only [integral_const_mul]
        rfl
      _ = ∫ q : ℝ × E d, (∫ y, F (q,y)) ∂(volume.prod volume) := (integral_integral_swap hiF).symm
      _ = _ := by simp only [he]; rfl
end SqrtDiffusion.Simulation.OneCoin
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace SqrtDiffusion.Simulation.OneCoin

def partialForwardTest (d m : ℕ) (f : DriftFunction d) (x : E d) (t : ℝ)
    (φ : E d → ℝ) (u : ℝ) : ℝ :=
  ∫ z, driftSignedEndpointPartial d f (h := u) x m z *
    ∫ y, φ y * driftForwardKernel d f t u z y

theorem measurable_partialForwardTest (d m : ℕ) (f : DriftFunction d)
    (hf : Measurable (Function.uncurry f)) (x : E d) (t : ℝ)
    (φ : E d → ℝ) (hφ : Measurable φ) :
    Measurable (partialForwardTest d m f x t φ) := by
  have hk : Measurable (fun q : (ℝ × E d) × E d => φ q.2 * driftForwardKernel d f t q.1.1 q.1.2 q.2) :=
    (hφ.comp measurable_snd).mul (measurable_driftForwardKernel_global d f hf
      measurable_const measurable_fst.fst measurable_fst.snd measurable_snd)
  have hm := (measurable_partial d m f hf x).mul (hk.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (E d)))).measurable
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem partialForwardTest_zero (d m : ℕ) (f : DriftFunction d) (x : E d)
    (t : ℝ) (φ : E d → ℝ) (u : ℝ) (hu : u ∉ Ioo (0:ℝ) t) :
    partialForwardTest d m f x t φ u = 0 := by
  simp [partialForwardTest,driftForwardKernel,hu]

theorem partialForwardTest_pairing (d m : ℕ) (f : DriftFunction d) (H β : ℝ)
    (hβ : 0 ≤ β) (hf : Measurable (Function.uncurry f))
    (hb : ∀ u ∈ Icc (0:ℝ) H, ∀ z, ‖f u z‖ ≤ β)
    (hs : β^2*H*2 ≤ 1/128) (x : E d) (t : ℝ) (ht : t ∈ Ioc (0:ℝ) H)
    (φ : E d → ℝ) (hφ : Measurable φ) (L : ℝ) (hφb : ∀ y, |φ y| ≤ L) :
    Integrable (partialForwardTest d m f x t φ) volume ∧
    (∫ u in Icc (0:ℝ) t, partialForwardTest d m f x t φ u) =
      ∫ y, φ y * driftForwardOperator d f
        (fun u z => driftSignedEndpointPartial d f (h := u) x m z) t y := by
  have H := partial_test_pairing d m f H β hβ hf hb hs x t ht φ hφ L hφb
  have he : (fun u => partialForwardTest d m f x t φ u) =
      (Icc (0:ℝ) t).indicator (partialForwardTest d m f x t φ) := by
    funext u
    by_cases hu : u ∈ Icc (0:ℝ) t
    · simp [hu]
    · rw [indicator_of_notMem hu,partialForwardTest_zero d m f x t φ u]
      intro hu'; exact hu ⟨hu'.1.le,hu'.2.le⟩
  refine ⟨H.1.integral_prod_left, ?_⟩
  calc
    _ = ∫ u, partialForwardTest d m f x t φ u := by
      rw [← integral_indicator measurableSet_Icc,← he]
    _ = ∫ q : ℝ × E d, driftSignedEndpointPartial d f (h := q.1) x m q.2 *
        (∫ y, φ y * driftForwardKernel d f t q.1 q.2 y) ∂(volume.prod volume) :=
      (integral_prod _ H.1).symm
    _ = _ := H.2.symm
end SqrtDiffusion.Simulation.OneCoin
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal RealInnerProductSpace
namespace SqrtDiffusion.Simulation.OneCoin

 theorem inner_partial_transfer (d m : ℕ) (f : DriftFunction d) (H β : ℝ)
    (hf : Measurable (Function.uncurry f))
    (hb : ∀ u ∈ Icc (0:ℝ) H, ∀ z, ‖f u z‖ ≤ β) (x : E d)
    (ih : ∀ u ∈ Ioc (0:ℝ) H, ∀ ψ : E d → ℝ, Measurable ψ → ∀ C : ℝ,
      (∀ z, |ψ z| ≤ C) →
      (∫ w, ψ (proposal d m f 1 u x w) * statistic d m f 1 u x w ∂skeletonLaw d m) =
        ∫ z, ψ z * driftSignedEndpointPartial d f (h := u) x m z)
    (t : ℝ) (ht : t ∈ Ioc (0:ℝ) H)
    (φ : E d → ℝ) (hφ : Measurable φ) (L : ℝ) (hφb : ∀ y, |φ y| ≤ L)
    (c : GaussianCoinSeed) (hc : gaussianCoin c ∈ Ioo (0:ℝ) 1) :
    let u := t*(1-(gaussianCoin c)^2)
    (∫ w, statistic d m f 1 u x w * outerTest d f 1 t u φ (proposal d m f 1 u x w)
      ∂skeletonLaw d m) =
      (2*t*gaussianCoin c) * partialForwardTest d m f x t φ u := by
  dsimp only
  let u := t*(1-(gaussianCoin c)^2)
  have hsq : (gaussianCoin c)^2 < 1 := by nlinarith [hc.1,hc.2]
  have hu0 : 0 < u := mul_pos ht.1 (sub_pos.mpr hsq)
  have hut : u < t := by
    have hp := mul_pos ht.1 (sq_pos_of_pos hc.1)
    dsimp [u]
    nlinarith
  have hu : u ∈ Ioc (0:ℝ) H := ⟨hu0,hut.le.trans ht.2⟩
  have hL : 0 ≤ L := (abs_nonneg (φ 0)).trans (hφb 0)
  let C := Real.sqrt (2*t/1)*β*L*(∫ g : E d, ‖g‖ ∂stdGaussian (E d))
  have hψ : Measurable (outerTest d f 1 t u φ) :=
    (measurable_outerTest d f hf 1 t φ hφ).comp (measurable_const.prodMk measurable_id)
  have hψb (z) : |outerTest d f 1 t u φ z| ≤ C :=
    (outerTest_integrable_bound d f hf 1 t u β (hb u ⟨hu0.le,hu.2⟩) φ hφ L hL hφb z).2
  have hI := ih u hu _ hψ C hψb
  have he (z : E d) : outerTest d f 1 t u φ z = (2*t*gaussianCoin c) *
      ∫ y, φ y * driftForwardKernel d f t u z y := by
    have h := nested_gaussian_factor_integral d 1 t (gaussianCoin c) (by norm_num) ht.1 hc.1
      (f u z) z φ hφ L hφb
    have hk : ∀ y, driftForwardKernel d f t u z y = heatForwardFactor d (t-u) (f u z) z y := by
      intro y
      simp only [driftForwardKernel,ite_eq_left (show u ∈ Ioo (0:ℝ) t from ⟨hu0,hut⟩)]
    simpa only [outerTest,u,mul_one,one_mul,hk] using h
  calc
    _ = ∫ w, outerTest d f 1 t u φ (proposal d m f 1 u x w) * statistic d m f 1 u x w ∂skeletonLaw d m := by
      apply integral_congr_ae
      exact Eventually.of_forall fun _ => mul_comm _ _
    _ = ∫ z, outerTest d f 1 t u φ z * driftSignedEndpointPartial d f (h := u) x m z := hI
    _ = _ := by
      simp_rw [he]
      unfold partialForwardTest
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by dsimp [u]; ring
end SqrtDiffusion.Simulation.OneCoin
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal RealInnerProductSpace
namespace SqrtDiffusion.Simulation.OneCoin

/-- Actual nested statistic tested against every bounded measurable endpoint test.
The finite signed heat-chain identity is proved by induction, not assumed. -/
theorem statistic_tested_partial_normalized (d : ℕ) (f : DriftFunction d) (H β : ℝ)
    (hβ : 0 ≤ β) (hf : Measurable (Function.uncurry f))
    (hb : ∀ u ∈ Icc (0:ℝ) H, ∀ z, ‖f u z‖ ≤ β)
    (hs : β^2*H*2 ≤ 1/128) (x : E d) (m : ℕ) :
    ∀ t ∈ Ioc (0:ℝ) H, ∀ φ : E d → ℝ, Measurable φ → ∀ L : ℝ,
      (∀ y, |φ y| ≤ L) →
      (∫ w, φ (proposal d m f 1 t x w) * statistic d m f 1 t x w ∂skeletonLaw d m) =
        ∫ y, φ y * driftSignedEndpointPartial d f (h := t) x m y := by
  induction m with
  | zero =>
    intro t ht φ hφ L hφb
    have he : statistic d 0 f 1 t x = fun _ => (1:ℝ) := by funext w; simp [statistic,skeleton]
    rw [he]
    simp only [mul_one]
    have hp := proposal_preserving d 0 f hf 1 (by norm_num) t ht.1.le x
    have hm := integral_map hp.aemeasurable hφ.aestronglyMeasurable
    rw [hp.map_eq] at hm
    rw [← hm,fallback_integral_heat d t ht.1 x φ]
    simp only [driftSignedEndpointPartial,zero_add,Finset.range_one,Finset.sum_singleton,
      driftSignedEndpointCorrection_zero]
  | succ m ih =>
    intro t ht φ hφ L hφb
    have hrp : β^2*H/1*2 ≤ 1/50 := by norm_num at ⊢; linarith
    have ho := statistic_tested_outer d m f hf 1 H 2 β (by norm_num) (by norm_num)
      hβ hb hrp x t ⟨ht.1.le,ht.2⟩ φ hφ L hφb
    let K := fun w : GaussianCoinSeed × SkeletonSeed d m =>
      statistic d m f 1 (t*(1-(gaussianCoin w.1)^2)) x w.2 *
        outerTest d f 1 t (t*(1-(gaussianCoin w.1)^2)) φ
          (proposal d m f 1 (t*(1-(gaussianCoin w.1)^2)) x w.2)
    have hIK : Integrable K (gaussianCoinLaw.prod (skeletonLaw d m)) := ho.1
    have hcoin : (∫ w, K w ∂gaussianCoinLaw.prod (skeletonLaw d m)) =
        ∫ u in Icc (0:ℝ) t, partialForwardTest d m f x t φ u := by
      rw [integral_prod _ hIK]
      calc
        _ = ∫ c, (2*t*gaussianCoin c) * partialForwardTest d m f x t φ (t*(1-(gaussianCoin c)^2)) ∂gaussianCoinLaw := by
          apply integral_congr_ae
          filter_upwards [gaussianCoin_interior_ae] with c hc
          exact inner_partial_transfer d m f H β hf hb x ih t ht φ hφ L hφb c hc
        _ = _ := actualCoin_time_integral t ht.1 _ (measurable_partialForwardTest d m f hf x t φ hφ)
    have hp := partialForwardTest_pairing d m f H β hβ hf hb hs x t ht φ hφ L hφb
    have heq := driftSignedEndpointPartial_succ d f hβ hf hb hs x m ht
    let r := fun u z => driftSignedEndpointPartial d f (h := u) x m z
    have hOp : Integrable (driftForwardOperator d f r t) volume :=
      (integrable_driftForwardOperator_bound d f ht.1 ht.2 hβ
        (show (0:ℝ) ≤ (m+1:ℕ) by positivity)
        (hf.comp (measurable_subtype_coe.comp measurable_fst |>.prodMk measurable_snd)) hb r
        (measurable_partial d m f hf x).aestronglyMeasurable
        (fun u hu => (partial_integrable_bound d m f H β hβ hf hb hs x u hu).1)
        (fun u hu => (partial_integrable_bound d m f H β hβ hf hb hs x u hu).2)).2.1
    have hmul (a : E d → ℝ) (ha : Integrable a volume) : Integrable (fun y => φ y * a y) volume := by
      apply (ha.norm.const_mul L).mono' (hφ.aestronglyMeasurable.mul ha.aestronglyMeasurable)
      exact Eventually.of_forall fun y => by
        change ‖φ y * a y‖ ≤ _
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hφb _) (norm_nonneg _)
    have hheat : Integrable (fun y => heatDensity d t (y-x)) volume := by
      have he : driftSignedEndpointPartial d f (h := t) x 0 = fun y => heatDensity d t (y-x) := by
        funext y
        simp [driftSignedEndpointPartial]
      rw [← he]
      exact (partial_integrable_bound d 0 f H β hβ hf hb hs x t ht).1
    calc
      _ = (∫ y, φ y ∂fallbackLaw d 1 t x) + ∫ w, K w ∂gaussianCoinLaw.prod (skeletonLaw d m) := ho.2
      _ = (∫ y, φ y * heatDensity d t (y-x)) + ∫ y, φ y * driftForwardOperator d f r t y := by
        rw [hcoin,hp.2,fallback_integral_heat d t ht.1 x φ]
      _ = ∫ y, φ y * (heatDensity d t (y-x) + driftForwardOperator d f r t y) := by
        rw [← integral_add (hmul _ hheat) (hmul _ hOp)]
        apply integral_congr_ae
        exact Eventually.of_forall fun _ => (mul_add _ _ _).symm
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [heq] with y hy
        rw [hy]
end SqrtDiffusion.Simulation.OneCoin
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal RealInnerProductSpace
namespace SqrtDiffusion.Simulation.OneCoin

/-- Exact finite signed identity for the actual eta-scaled nested sampler.
The normalized field and clock are derived seedwise from the original f and eta. -/
theorem statistic_tested_partial (d : ℕ) (f : DriftFunction d) (eta H β : ℝ)
    (heta : 0 < eta) (hβ : 0 ≤ β) (hf : Measurable (Function.uncurry f))
    (hb : ∀ u ∈ Icc (0:ℝ) H, ∀ z, ‖f u z‖ ≤ β)
    (hs : (β/eta)^2*(eta*H)*2 ≤ 1/128) (x : E d) (m : ℕ)
    (t : ℝ) (ht : t ∈ Ioc (0:ℝ) H)
    (φ : E d → ℝ) (hφ : Measurable φ) (L : ℝ) (hφb : ∀ y, |φ y| ≤ L) :
    (∫ w, φ (proposal d m f eta t x w) * statistic d m f eta t x w ∂skeletonLaw d m) =
      ∫ y, φ y * driftSignedEndpointPartial d (fun u z => eta⁻¹ • f (u/eta) z)
        (h := eta*t) x m y := by
  let g : DriftFunction d := fun u z => eta⁻¹ • f (u/eta) z
  have hg : Measurable (Function.uncurry g) :=
    (hf.comp ((measurable_fst.div_const eta).prodMk measurable_snd)).const_smul eta⁻¹
  have hgb : ∀ u ∈ Icc (0:ℝ) (eta*H), ∀ z, ‖g u z‖ ≤ β/eta := by
    intro u hu z
    have hu' : u/eta ∈ Icc (0:ℝ) H :=
      ⟨div_nonneg hu.1 heta.le, (div_le_iff₀ heta).mpr (by simpa [mul_comm] using hu.2)⟩
    change ‖eta⁻¹ • f (u/eta) z‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr heta)]
    simpa only [div_eq_mul_inv,mul_comm] using
      mul_le_mul_of_nonneg_left (hb _ hu' z) (inv_nonneg.mpr heta.le)
  have ht' : eta*t ∈ Ioc (0:ℝ) (eta*H) :=
    ⟨mul_pos heta ht.1,mul_le_mul_of_nonneg_left ht.2 heta.le⟩
  have hi := statistic_tested_partial_normalized d g (eta*H) (β/eta)
    (div_nonneg hβ heta.le) hg hgb hs x m (eta*t) ht' φ hφ L hφb
  calc
    _ = ∫ w, φ (proposal d m g 1 (eta*t) x w) * statistic d m g 1 (eta*t) x w ∂skeletonLaw d m := by
      apply integral_congr_ae
      exact Eventually.of_forall fun w => by
        obtain ⟨hY,hU⟩ := skeleton_pair_rescale d f eta heta x w.2 t ht.1.le (List.ofFn w.1)
        change φ ((skeleton d f eta x w.2 t (List.ofFn w.1)).1) *
          (skeleton d f eta x w.2 t (List.ofFn w.1)).2.1 = _
        rw [hY,hU]
        rfl
    _ = _ := hi
end SqrtDiffusion.Simulation.OneCoin
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal RealInnerProductSpace
namespace SqrtDiffusion.Simulation.OneCoin

/-- The literal finite signed identity, including both actual absolute-integrability conclusions. -/
theorem statistic_finite_signed_identity (d : ℕ) (f : DriftFunction d) (eta H β : ℝ)
    (heta : 0 < eta) (hβ : 0 ≤ β) (hf : Measurable (Function.uncurry f))
    (hb : ∀ u ∈ Icc (0:ℝ) H, ∀ z, ‖f u z‖ ≤ β)
    (hs : (β/eta)^2*(eta*H)*2 ≤ 1/128) (x : E d) (m : ℕ)
    (t : ℝ) (ht : t ∈ Ioc (0:ℝ) H)
    (φ : E d → ℝ) (hφ : Measurable φ) (L : ℝ) (hφb : ∀ y, |φ y| ≤ L) :
    Integrable (fun w => φ (proposal d m f eta t x w) * statistic d m f eta t x w) (skeletonLaw d m) ∧
    Integrable (fun y => φ y * driftSignedEndpointPartial d (fun u z => eta⁻¹ • f (u/eta) z)
      (h := eta*t) x m y) volume ∧
    (∫ w, φ (proposal d m f eta t x w) * statistic d m f eta t x w ∂skeletonLaw d m) =
      ∫ y, φ y * driftSignedEndpointPartial d (fun u z => eta⁻¹ • f (u/eta) z)
        (h := eta*t) x m y := by
  have he : (β/eta)^2*(eta*H)*2 = β^2*H/eta*2 := by field_simp
  have hrp : β^2*H/eta*2 ≤ 1/50 := by rw [he] at hs; linarith
  have hU := (statistic_centered_memLp_of_rp d f hf eta H 2 β heta (by norm_num)
    hβ hb hrp x m t ⟨ht.1.le,ht.2⟩).2.2.1
  have hP := proposal_preserving d m f hf eta heta t ht.1.le x
  have hAU : Integrable (fun w => φ (proposal d m f eta t x w) * statistic d m f eta t x w) (skeletonLaw d m) := by
    apply (hU.norm.const_mul L).mono'
      ((hφ.comp hP.measurable).aestronglyMeasurable.mul hU.aestronglyMeasurable)
    exact Eventually.of_forall fun w => by
      change ‖φ (proposal d m f eta t x w) * statistic d m f eta t x w‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hφb _) (norm_nonneg _)
  let g : DriftFunction d := fun u z => eta⁻¹ • f (u/eta) z
  have hg : Measurable (Function.uncurry g) :=
    (hf.comp ((measurable_fst.div_const eta).prodMk measurable_snd)).const_smul eta⁻¹
  have hgb : ∀ u ∈ Icc (0:ℝ) (eta*H), ∀ z, ‖g u z‖ ≤ β/eta := by
    intro u hu z
    have hu' : u/eta ∈ Icc (0:ℝ) H :=
      ⟨div_nonneg hu.1 heta.le,(div_le_iff₀ heta).mpr (by simpa [mul_comm] using hu.2)⟩
    change ‖eta⁻¹ • f (u/eta) z‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr heta)]
    simpa only [div_eq_mul_inv,mul_comm] using
      mul_le_mul_of_nonneg_left (hb _ hu' z) (inv_nonneg.mpr heta.le)
  have hd := (partial_integrable_bound d m g (eta*H) (β/eta) (div_nonneg hβ heta.le)
    hg hgb hs x (eta*t) ⟨mul_pos heta ht.1,mul_le_mul_of_nonneg_left ht.2 heta.le⟩).1
  refine ⟨hAU, ?_, statistic_tested_partial d f eta H β heta hβ hf hb hs x m t ht φ hφ L hφb⟩
  apply (hd.norm.const_mul L).mono' (hφ.aestronglyMeasurable.mul hd.aestronglyMeasurable)
  exact Eventually.of_forall fun y => by
    change ‖φ y * driftSignedEndpointPartial d g (h := eta*t) x m y‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hφb _) (norm_nonneg _)
end SqrtDiffusion.Simulation.OneCoin
