import SqrtDiffusion.Simulation.NestedOneCoinSignedTruncation
import SqrtDiffusion.Simulation.NestedOneCoinConditionalDensity
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal RealInnerProductSpace
namespace SqrtDiffusion.Simulation.OneCoin

/-- The highest-order product on the actual depth-n nested Brownian skeleton. -/
def coefficientStatistic (d : ℕ) (f : DriftFunction d) (eta : ℝ) (x : E d) :
    (n : ℕ) → ℝ → SkeletonSeed d n → ℝ
  | 0, _, _ => 1
  | n+1, t, w =>
    let u := t*(1-(gaussianCoin (w.1 0).1)^2)
    let innerSeed : SkeletonSeed d n := (Fin.tail w.1,w.2)
    Real.sqrt (2*t/eta) *
      ⟪f u (proposal d n f eta u x innerSeed), (w.1 0).2⟫ *
      coefficientStatistic d f eta x n u innerSeed

theorem measurable_coefficientStatistic (d : ℕ) (f : DriftFunction d)
    (hf : Measurable (Function.uncurry f)) (eta : ℝ) (x : E d) (n : ℕ) :
    Measurable (fun q : ℝ × SkeletonSeed d n => coefficientStatistic d f eta x n q.1 q.2) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    let T : ℝ × SkeletonSeed d (n+1) → ℝ := fun q => q.1*(1-(gaussianCoin (q.2.1 0).1)^2)
    let W : ℝ × SkeletonSeed d (n+1) → SkeletonSeed d n := fun q => (Fin.tail q.2.1,q.2.2)
    have hT : Measurable T := measurable_fst.mul
      (measurable_const.sub ((measurable_gaussianCoin.comp
        (((measurable_pi_apply 0).comp measurable_snd.fst).fst)).pow_const 2))
    have hW : Measurable W := by
      exact (Measurable.of_eval fun (i : Fin n) => (measurable_pi_apply i.succ).comp measurable_snd.fst).prodMk measurable_snd.snd
    have hZ := (measurable_skeleton_pair f hf eta n T (fun _ => x)
      (fun q => (W q).2) (fun q => (W q).1) hT measurable_const hW.snd hW.fst).fst
    have hu := hf.comp (hT.prodMk hZ)
    have hG : Measurable (fun q : ℝ × SkeletonSeed d (n+1) => (q.2.1 0).2) := ((measurable_pi_apply 0).comp measurable_snd.fst).snd
    exact ((((measurable_const.mul measurable_fst).div_const eta).sqrt).mul
      (hu.inner hG)).mul (ih.comp (hT.prodMk hW))
end SqrtDiffusion.Simulation.OneCoin
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal RealInnerProductSpace
namespace SqrtDiffusion.Simulation.OneCoin

theorem innerCoefficient_norm_le (d n : ℕ) (f : DriftFunction d)
    (hf : Measurable (Function.uncurry f)) (eta H p C : ℝ) (hp : 2 ≤ p) (x : E d)
    (ih : ∀ t ∈ Icc (0:ℝ) H, eLpNorm (coefficientStatistic d f eta x n t)
      (ENNReal.ofReal p) (skeletonLaw d n) ≤ ENNReal.ofReal C)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) H) :
    eLpNorm (fun w : GaussianCoinSeed × SkeletonSeed d n =>
      coefficientStatistic d f eta x n (t*(1-(gaussianCoin w.1)^2)) w.2)
      (ENNReal.ofReal p) (gaussianCoinLaw.prod (skeletonLaw d n)) ≤ ENNReal.ofReal C := by
  have hp0 : 0 < p := by linarith
  have hpne : ENNReal.ofReal p ≠ 0 := by positivity
  have htime : Measurable (fun w : GaussianCoinSeed × SkeletonSeed d n => t*(1-(gaussianCoin w.1)^2)) :=
    measurable_const.mul (measurable_const.sub ((measurable_gaussianCoin.comp measurable_fst).pow_const 2))
  have hm : Measurable (fun w : GaussianCoinSeed × SkeletonSeed d n =>
      coefficientStatistic d f eta x n (t*(1-(gaussianCoin w.1)^2)) w.2) := (measurable_coefficientStatistic d f hf eta x n).comp (htime.prodMk measurable_snd)
  have hint (c : GaussianCoinSeed) :
      (∫⁻ w, ‖coefficientStatistic d f eta x n (t*(1-(gaussianCoin c)^2)) w‖ₑ ^ p ∂skeletonLaw d n) ≤
        ENNReal.ofReal C ^ p := by
    have hb := ENNReal.rpow_le_rpow (ih _ (innerTime_mem ht c)) hp0.le
    have hcm : Measurable (coefficientStatistic d f eta x n (t*(1-(gaussianCoin c)^2))) := (measurable_coefficientStatistic d f hf eta x n).comp (measurable_const.prodMk measurable_id)
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hpne ENNReal.ofReal_ne_top hcm.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul, one_div,
      inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one] at hb
    exact hb
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hpne ENNReal.ofReal_ne_top hm.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le, lintegral_prod _ (hm.enorm.pow_const _).aemeasurable]
  calc
    _ ≤ (∫⁻ _ : GaussianCoinSeed, ENNReal.ofReal C ^ p ∂gaussianCoinLaw) ^ (1/p) := by
      exact ENNReal.rpow_le_rpow (lintegral_mono hint) (by positivity)
    _ = ENNReal.ofReal C := by simp [← ENNReal.rpow_mul, hp0.ne']
end SqrtDiffusion.Simulation.OneCoin
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace SqrtDiffusion.Simulation.OneCoin
theorem coefficient_step_estimate (d n : ℕ) (f : ℝ → E d → E d)
    (hf : Measurable (Function.uncurry f)) (eta H p β C : ℝ)
    (heta : 0 < eta) (hp : 2 ≤ p) (hβ : 0 ≤ β) (hC : 0 ≤ C)
    (hbound : ∀ t ∈ Icc (0:ℝ) H, ∀ y, ‖f t y‖ ≤ β) (x : E d)
    (ih : ∀ t ∈ Icc (0:ℝ) H, eLpNorm (coefficientStatistic d f eta x n t)
      (ENNReal.ofReal p) (skeletonLaw d n) ≤ ENNReal.ofReal C)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) H) :
    eLpNorm (fun w => coefficientStatistic d f eta x (n+1) t w)
      (ENNReal.ofReal p) (skeletonLaw d (n+1)) ≤
      ENNReal.ofReal (C * ((2 * Real.sqrt (H/eta) * β) * Real.sqrt (p-1) / Real.sqrt 2)) ∧
    (∫ w, coefficientStatistic d f eta x (n+1) t w ∂skeletonLaw d (n+1)) = 0 := by
  let T : GaussianCoinSeed × SkeletonSeed d n → ℝ := fun w => t*(1-(gaussianCoin w.1)^2)
  let W : GaussianCoinSeed × SkeletonSeed d n → ℝ := fun w => coefficientStatistic d f eta x n (T w) w.2
  let Z : GaussianCoinSeed × SkeletonSeed d n → E d := fun w =>
    (skeleton d f eta x w.2.2 (T w) (List.ofFn w.2.1)).1
  let u : GaussianCoinSeed × SkeletonSeed d n → E d := fun w =>
    (2 * Real.sqrt (t/eta)) • f (T w) (Z w)
  have hT : Measurable T := measurable_const.mul
    (measurable_const.sub ((measurable_gaussianCoin.comp measurable_fst).pow_const 2))
  have hr := measurable_skeleton_pair f hf eta n T (fun _ => x)
    (fun w => w.2.2) (fun w => w.2.1) hT measurable_const measurable_snd.snd measurable_snd.fst
  have hW : Measurable W := (measurable_coefficientStatistic d f hf eta x n).comp (hT.prodMk measurable_snd)
  have hu : Measurable u := by
    exact (hf.comp (hT.prodMk hr.fst)).const_smul (2 * Real.sqrt (t/eta))
  have hub (w) : ‖u w‖ ≤ 2 * Real.sqrt (H/eta) * β := by
    rw [show u w = (2 * Real.sqrt (t/eta)) • f (T w) (Z w) from rfl,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc
      _ ≤ (2 * Real.sqrt (t/eta)) * β := mul_le_mul_of_nonneg_left
        (hbound _ (innerTime_mem ht w.1) _) (by positivity)
      _ ≤ _ := by gcongr; exact ht.2
  have hwlp := innerCoefficient_norm_le d n f hf eta H p C hp x ih t ht
  have hb := adaptedGaussianStep_memLp_bound p (2 * Real.sqrt (H/eta) * β) C hp
    (by positivity) hC W u hW hu hub hwlp
  have hmp := outerGaussian_preserving d n
  have hscale : 2 * Real.sqrt (t/eta) / Real.sqrt 2 = Real.sqrt (2*t/eta) := by
    have h2 : Real.sqrt 2 ≠ 0 := by positivity
    rw [show 2*t/eta = 2*(t/eta) by ring, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    field_simp
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  have heq : (fun w => coefficientStatistic d f eta x (n+1) t w) ∘
      (fun q : (GaussianCoinSeed × SkeletonSeed d n) × E d =>
        (Fin.cons (q.1.1,q.2) q.1.2.1,q.1.2.2)) =
      fun q => W q.1 * (⟪u q.1,q.2⟫ / Real.sqrt 2) := by
    funext q
    simp only [Function.comp_apply, coefficientStatistic, Fin.cons_zero, Fin.tail_cons,
      real_inner_smul_left, W, u, Z, T, proposal]
    rw [← hscale]
    ring
  have hmeas : Measurable (coefficientStatistic d f eta x (n+1) t) :=
    (measurable_coefficientStatistic d f hf eta x (n+1)).comp (measurable_const.prodMk measurable_id)
  have hn := eLpNorm_comp_measurePreserving hmeas.aestronglyMeasurable hmp
      (p := ENNReal.ofReal p)
  rw [heq] at hn
  refine ⟨hn.symm.trans_le hb.2, ?_⟩
  have hz := adaptedGaussianStep_integral_eq_zero p (2 * Real.sqrt (H/eta) * β) C hp
    (by positivity) hC W u hW hu hub hwlp
  have hm : AEStronglyMeasurable (fun w => coefficientStatistic d f eta x (n+1) t w)
      (skeletonLaw d (n+1)) :=
    hmeas.aestronglyMeasurable
  unfold skeletonLaw at hm
  have hi := integral_map hmp.aemeasurable (hmp.map_eq.symm ▸ hm)
  rw [hmp.map_eq] at hi
  change (∫ w, coefficientStatistic d f eta x (n+1) t w ∂skeletonLaw d (n+1)) = _ at hi
  exact hi.trans ((integral_congr_ae (Filter.Eventually.of_forall
    (fun q => congrFun heq q))).trans hz.2)
end SqrtDiffusion.Simulation.OneCoin
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal RealInnerProductSpace
namespace SqrtDiffusion.Simulation.OneCoin

theorem coefficient_memLp_geometric (d : ℕ) (f : DriftFunction d)
    (hf : Measurable (Function.uncurry f)) (eta H p β : ℝ)
    (heta : 0 < eta) (hp : 2 ≤ p) (hβ : 0 ≤ β)
    (hb : ∀ t ∈ Icc (0:ℝ) H, ∀ y, ‖f t y‖ ≤ β) (x : E d) :
    ∀ n t, t ∈ Icc (0:ℝ) H →
      MemLp (coefficientStatistic d f eta x n t) (ENNReal.ofReal p) (skeletonLaw d n) ∧
      eLpNorm (coefficientStatistic d f eta x n t) (ENNReal.ofReal p) (skeletonLaw d n) ≤
        ENNReal.ofReal (((2*Real.sqrt (H/eta)*β)*Real.sqrt (p-1)/Real.sqrt 2)^n) := by
  let r := (2*Real.sqrt (H/eta)*β)*Real.sqrt (p-1)/Real.sqrt 2
  have hr : 0 ≤ r := by dsimp [r]; positivity
  intro n
  induction n with
  | zero =>
    intro t _
    constructor
    · exact memLp_const 1
    · have hpne : ENNReal.ofReal p ≠ 0 := by positivity
      change eLpNorm (fun _ : SkeletonSeed d 0 => (1:ℝ)) (ENNReal.ofReal p) (skeletonLaw d 0) ≤ ENNReal.ofReal (_^0)
      rw [eLpNorm_const (1:ℝ) hpne (NeZero.ne _)]
      simp
  | succ n ih =>
    intro t ht
    have hstep := coefficient_step_estimate d n f hf eta H p β (r^n) heta hp hβ
      (pow_nonneg hr _) hb x (fun u hu => (ih u hu).2) t ht
    have hnorm : eLpNorm (coefficientStatistic d f eta x (n+1) t) (ENNReal.ofReal p)
        (skeletonLaw d (n+1)) ≤ ENNReal.ofReal (r^(n+1)) := by
      simpa only [r,pow_succ] using hstep.1
    exact ⟨hnorm.trans_lt ENNReal.ofReal_lt_top,hnorm⟩

/-- Every positive-order actual product has zero expectation. -/
theorem coefficient_integral_succ (d n : ℕ) (f : DriftFunction d)
    (hf : Measurable (Function.uncurry f)) (eta H β : ℝ)
    (heta : 0 < eta) (hβ : 0 ≤ β)
    (hb : ∀ t ∈ Icc (0:ℝ) H, ∀ y, ‖f t y‖ ≤ β) (x : E d)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) H) :
    (∫ w, coefficientStatistic d f eta x (n+1) t w ∂skeletonLaw d (n+1)) = 0 := by
  exact (coefficient_step_estimate d n f hf eta H 2 β
    (((2*Real.sqrt (H/eta)*β)*Real.sqrt (2-1)/Real.sqrt 2)^n) heta (by norm_num) hβ
    (by positivity) hb x (fun u hu =>
      (coefficient_memLp_geometric d f hf eta H 2 β heta (by norm_num) hβ hb x n u hu).2) t ht).2
end SqrtDiffusion.Simulation.OneCoin
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Simulation.OneCoin

/-- The tested actual shared statistic splits at its outer Gaussian, with genuine Fubini. -/
theorem coefficient_tested_outer (d n : ℕ) (f : ℝ → E d → E d)
    (hf : Measurable (Function.uncurry f)) (eta H p β : ℝ)
    (heta : 0 < eta) (hp : 2 ≤ p) (hβ : 0 ≤ β)
    (hb : ∀ u ∈ Icc (0:ℝ) H, ∀ y, ‖f u y‖ ≤ β)
    (x : E d) (t : ℝ) (ht : t ∈ Icc (0:ℝ) H)
    (φ : E d → ℝ) (hφ : Measurable φ) (L : ℝ) (hφb : ∀ y, |φ y| ≤ L) :
    let T := fun c : GaussianCoinSeed => t*(1-(gaussianCoin c)^2)
    let K := fun w : GaussianCoinSeed × SkeletonSeed d n =>
      coefficientStatistic d f eta x n (T w.1) w.2 *
        ∫ g : E d, Real.sqrt (2*t/eta) * ⟪f (T w.1) (proposal d n f eta (T w.1) x w.2),g⟫ *
          φ (proposal d n f eta (T w.1) x w.2 + Real.sqrt (2*eta*(t-T w.1)) • g) ∂stdGaussian (E d)
    Integrable K (gaussianCoinLaw.prod (skeletonLaw d n)) ∧
      (∫ w, φ (proposal d (n+1) f eta t x w) * coefficientStatistic d f eta x (n+1) t w
        ∂skeletonLaw d (n+1)) =
      ∫ w, K w ∂gaussianCoinLaw.prod (skeletonLaw d n) := by
  dsimp only
  let μ := gaussianCoinLaw.prod (skeletonLaw d n)
  let G := stdGaussian (E d)
  let T := fun c : GaussianCoinSeed => t*(1-(gaussianCoin c)^2)
  let Z := fun w : GaussianCoinSeed × SkeletonSeed d n => proposal d n f eta (T w.1) x w.2
  let W := fun w : GaussianCoinSeed × SkeletonSeed d n => coefficientStatistic d f eta x n (T w.1) w.2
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
  have hUm : Measurable (coefficientStatistic d f eta x (n+1) t) :=
    (measurable_coefficientStatistic d f hf eta x (n+1)).comp (measurable_const.prodMk measurable_id)
  have hU := (coefficient_memLp_geometric d f hf eta H p β heta hp hβ hb x (n+1) t ht).1.integrable
    (show 1 ≤ ENNReal.ofReal p from ENNReal.one_le_ofReal.mpr (by linarith))
  have hAU : Integrable (fun w => A w * coefficientStatistic d f eta x (n+1) t w) (skeletonLaw d (n+1)) := by
    apply (hU.norm.const_mul L).mono' (hA.mul hUm).aestronglyMeasurable
    exact Eventually.of_forall fun w => by
      change ‖A w * coefficientStatistic d f eta x (n+1) t w‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hφb _) (norm_nonneg _)
  have hY (q) : A (P q) = φ (Y q) := by
    simp only [A,P,proposal,List.ofFn_cons,skeleton,Y,Z,T]
  have heq : (fun w => A w * coefficientStatistic d f eta x (n+1) t w) ∘ P = B := by
    funext q
    change A (P q) * coefficientStatistic d f eta x (n+1) t (P q) = B q
    rw [hY]
    simp only [coefficientStatistic,P,Fin.cons_zero,Fin.tail_cons,B,W,Z,T,Y,proposal]
    ring
  have hIB : Integrable B (μ.prod G) := by
    have h := hmp.integrable_comp_of_integrable hAU
    rwa [heq] at h
  have hi := integral_map hmp.aemeasurable (hmp.map_eq.symm ▸ hAU.aestronglyMeasurable)
  rw [hmp.map_eq] at hi
  change (∫ w, A w * coefficientStatistic d f eta x (n+1) t w ∂skeletonLaw d (n+1)) =
    ∫ q, ((fun w => A w * coefficientStatistic d f eta x (n+1) t w) ∘ P) q ∂μ.prod G at hi
  rw [heq] at hi
  rw [integral_prod _ hIB] at hi
  have hsections : (fun w => ∫ g, B (w,g) ∂G) = fun w => W w *
      ∫ g : E d, Real.sqrt (2*t/eta) * ⟪f (T w.1) (Z w),g⟫ * φ (Y (w,g)) ∂G := by
    funext w
    change (∫ g : E d, W w * (Real.sqrt (2*t/eta) * ⟪f (T w.1) (Z w),g⟫ * φ (Y (w,g))) ∂G) = _
    exact integral_const_mul _ _
  rw [hsections] at hi
  refine ⟨?_,hi⟩
  simpa only [hsections] using hIB.integral_prod_left
end SqrtDiffusion.Simulation.OneCoin
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace SqrtDiffusion.Simulation.OneCoin
theorem coefficient_forward_triple_integrable (d m : ℕ) (f : DriftFunction d) (H β : ℝ)
    (hβ : 0 ≤ β) (hf : Measurable (Function.uncurry f))
    (hb : ∀ u ∈ Icc (0:ℝ) H, ∀ z, ‖f u z‖ ≤ β)
    (hs : β^2*H*2 ≤ 1/128) (x : E d) (t : ℝ) (ht : t ∈ Ioc (0:ℝ) H) :
    Integrable (fun q : ℝ × (E d × E d) =>
      driftSignedEndpointCorrection d m f q.1 x q.2.1 * driftForwardKernel d f t q.1 q.2.1 q.2.2)
      (volume.prod (volume.prod volume)) := by
  exact (integrable_driftForward_triple_bound d f ht.1 ht.2 hβ
    (show (0:ℝ) ≤ (1/8:ℝ)^m by positivity)
    (hf.comp (measurable_subtype_coe.comp measurable_fst |>.prodMk measurable_snd)) hb
    (fun u z => driftSignedEndpointCorrection d m f u x z)
    (measurable_driftSignedEndpointCorrection d m f hf x).aestronglyMeasurable
    (fun u hu => (driftSignedEndpointCorrection_uniform d f hβ hf hb hs x m hu).1)
    (fun u hu => (driftSignedEndpointCorrection_uniform d f hβ hf hb hs x m hu).2)).1
end SqrtDiffusion.Simulation.OneCoin
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace SqrtDiffusion.Simulation.OneCoin

theorem coefficient_test_pairing (d m : ℕ) (f : DriftFunction d) (H β : ℝ)
    (hβ : 0 ≤ β) (hf : Measurable (Function.uncurry f))
    (hb : ∀ u ∈ Icc (0:ℝ) H, ∀ z, ‖f u z‖ ≤ β)
    (hs : β^2*H*2 ≤ 1/128) (x : E d) (t : ℝ) (ht : t ∈ Ioc (0:ℝ) H)
    (φ : E d → ℝ) (hφ : Measurable φ) (L : ℝ) (hφb : ∀ y, |φ y| ≤ L) :
    let r := fun u z => driftSignedEndpointCorrection d m f u x z
    Integrable (fun q : ℝ × E d => r q.1 q.2 * ∫ y, φ y * driftForwardKernel d f t q.1 q.2 y)
      (volume.prod volume) ∧
    (∫ y, φ y * driftForwardOperator d f r t y) =
      ∫ q : ℝ × E d, r q.1 q.2 * (∫ y, φ y * driftForwardKernel d f t q.1 q.2 y)
        ∂(volume.prod volume) := by
  dsimp only
  let r := fun u z => driftSignedEndpointCorrection d m f u x z
  have hassoc := measurePreserving_prodAssoc (volume : Measure ℝ)
    (volume : Measure (E d)) (volume : Measure (E d))
  have hiA : Integrable (fun q : (ℝ × E d) × E d =>
      r q.1.1 q.1.2 * driftForwardKernel d f t q.1.1 q.1.2 q.2)
      ((volume.prod volume).prod volume) :=
    hassoc.integrable_comp_of_integrable (coefficient_forward_triple_integrable d m f H β hβ hf hb hs x t ht)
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

def coefficientForwardTest (d m : ℕ) (f : DriftFunction d) (x : E d) (t : ℝ)
    (φ : E d → ℝ) (u : ℝ) : ℝ :=
  ∫ z, driftSignedEndpointCorrection d m f u x z *
    ∫ y, φ y * driftForwardKernel d f t u z y

theorem measurable_coefficientForwardTest (d m : ℕ) (f : DriftFunction d)
    (hf : Measurable (Function.uncurry f)) (x : E d) (t : ℝ)
    (φ : E d → ℝ) (hφ : Measurable φ) :
    Measurable (coefficientForwardTest d m f x t φ) := by
  have hk : Measurable (fun q : (ℝ × E d) × E d => φ q.2 * driftForwardKernel d f t q.1.1 q.1.2 q.2) :=
    (hφ.comp measurable_snd).mul (measurable_driftForwardKernel_global d f hf
      measurable_const measurable_fst.fst measurable_fst.snd measurable_snd)
  have hm := (measurable_driftSignedEndpointCorrection d m f hf x).mul (hk.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (E d)))).measurable
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem coefficientForwardTest_zero (d m : ℕ) (f : DriftFunction d) (x : E d)
    (t : ℝ) (φ : E d → ℝ) (u : ℝ) (hu : u ∉ Ioo (0:ℝ) t) :
    coefficientForwardTest d m f x t φ u = 0 := by
  simp [coefficientForwardTest,driftForwardKernel,hu]

theorem coefficientForwardTest_pairing (d m : ℕ) (f : DriftFunction d) (H β : ℝ)
    (hβ : 0 ≤ β) (hf : Measurable (Function.uncurry f))
    (hb : ∀ u ∈ Icc (0:ℝ) H, ∀ z, ‖f u z‖ ≤ β)
    (hs : β^2*H*2 ≤ 1/128) (x : E d) (t : ℝ) (ht : t ∈ Ioc (0:ℝ) H)
    (φ : E d → ℝ) (hφ : Measurable φ) (L : ℝ) (hφb : ∀ y, |φ y| ≤ L) :
    Integrable (coefficientForwardTest d m f x t φ) volume ∧
    (∫ u in Icc (0:ℝ) t, coefficientForwardTest d m f x t φ u) =
      ∫ y, φ y * driftForwardOperator d f
        (fun u z => driftSignedEndpointCorrection d m f u x z) t y := by
  have H := coefficient_test_pairing d m f H β hβ hf hb hs x t ht φ hφ L hφb
  have he : (fun u => coefficientForwardTest d m f x t φ u) =
      (Icc (0:ℝ) t).indicator (coefficientForwardTest d m f x t φ) := by
    funext u
    by_cases hu : u ∈ Icc (0:ℝ) t
    · simp [hu]
    · rw [indicator_of_notMem hu,coefficientForwardTest_zero d m f x t φ u]
      intro hu'; exact hu ⟨hu'.1.le,hu'.2.le⟩
  refine ⟨H.1.integral_prod_left, ?_⟩
  calc
    _ = ∫ u, coefficientForwardTest d m f x t φ u := by
      rw [← integral_indicator measurableSet_Icc,← he]
    _ = ∫ q : ℝ × E d, driftSignedEndpointCorrection d m f q.1 x q.2 *
        (∫ y, φ y * driftForwardKernel d f t q.1 q.2 y) ∂(volume.prod volume) :=
      (integral_prod _ H.1).symm
    _ = _ := H.2.symm
end SqrtDiffusion.Simulation.OneCoin
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal RealInnerProductSpace
namespace SqrtDiffusion.Simulation.OneCoin

 theorem inner_coefficient_transfer (d m : ℕ) (f : DriftFunction d) (H β : ℝ)
    (hf : Measurable (Function.uncurry f))
    (hb : ∀ u ∈ Icc (0:ℝ) H, ∀ z, ‖f u z‖ ≤ β) (x : E d)
    (ih : ∀ u ∈ Ioc (0:ℝ) H, ∀ ψ : E d → ℝ, Measurable ψ → ∀ C : ℝ,
      (∀ z, |ψ z| ≤ C) →
      (∫ w, ψ (proposal d m f 1 u x w) * coefficientStatistic d f 1 x m u w ∂skeletonLaw d m) =
        ∫ z, ψ z * driftSignedEndpointCorrection d m f u x z)
    (t : ℝ) (ht : t ∈ Ioc (0:ℝ) H)
    (φ : E d → ℝ) (hφ : Measurable φ) (L : ℝ) (hφb : ∀ y, |φ y| ≤ L)
    (c : GaussianCoinSeed) (hc : gaussianCoin c ∈ Ioo (0:ℝ) 1) :
    let u := t*(1-(gaussianCoin c)^2)
    (∫ w, coefficientStatistic d f 1 x m u w * outerTest d f 1 t u φ (proposal d m f 1 u x w)
      ∂skeletonLaw d m) =
      (2*t*gaussianCoin c) * coefficientForwardTest d m f x t φ u := by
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
    _ = ∫ w, outerTest d f 1 t u φ (proposal d m f 1 u x w) * coefficientStatistic d f 1 x m u w ∂skeletonLaw d m := by
      apply integral_congr_ae
      exact Eventually.of_forall fun _ => mul_comm _ _
    _ = ∫ z, outerTest d f 1 t u φ z * driftSignedEndpointCorrection d m f u x z := hI
    _ = _ := by
      simp_rw [he]
      unfold coefficientForwardTest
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
theorem coefficient_tested_correction_normalized (d : ℕ) (f : DriftFunction d) (H β : ℝ)
    (hβ : 0 ≤ β) (hf : Measurable (Function.uncurry f))
    (hb : ∀ u ∈ Icc (0:ℝ) H, ∀ z, ‖f u z‖ ≤ β)
    (hs : β^2*H*2 ≤ 1/128) (x : E d) (m : ℕ) :
    ∀ t ∈ Ioc (0:ℝ) H, ∀ φ : E d → ℝ, Measurable φ → ∀ L : ℝ,
      (∀ y, |φ y| ≤ L) →
      (∫ w, φ (proposal d m f 1 t x w) * coefficientStatistic d f 1 x m t w ∂skeletonLaw d m) =
        ∫ y, φ y * driftSignedEndpointCorrection d m f t x y := by
  induction m with
  | zero =>
    intro t ht φ hφ L hφb
    have he : coefficientStatistic d f 1 x 0 t = fun _ => (1:ℝ) := by funext w; simp [coefficientStatistic]
    rw [he]
    simp only [mul_one]
    have hp := proposal_preserving d 0 f hf 1 (by norm_num) t ht.1.le x
    have hm := integral_map hp.aemeasurable hφ.aestronglyMeasurable
    rw [hp.map_eq] at hm
    rw [← hm,fallback_integral_heat d t ht.1 x φ]
    simp only [driftSignedEndpointCorrection_zero]
  | succ m ih =>
    intro t ht φ hφ L hφb
    have ho := coefficient_tested_outer d m f hf 1 H 2 β (by norm_num) (by norm_num)
      hβ hb x t ⟨ht.1.le,ht.2⟩ φ hφ L hφb
    let K := fun w : GaussianCoinSeed × SkeletonSeed d m =>
      coefficientStatistic d f 1 x m (t*(1-(gaussianCoin w.1)^2)) w.2 *
        outerTest d f 1 t (t*(1-(gaussianCoin w.1)^2)) φ
          (proposal d m f 1 (t*(1-(gaussianCoin w.1)^2)) x w.2)
    have hIK : Integrable K (gaussianCoinLaw.prod (skeletonLaw d m)) := ho.1
    have hcoin : (∫ w, K w ∂gaussianCoinLaw.prod (skeletonLaw d m)) =
        ∫ u in Icc (0:ℝ) t, coefficientForwardTest d m f x t φ u := by
      rw [integral_prod _ hIK]
      calc
        _ = ∫ c, (2*t*gaussianCoin c) * coefficientForwardTest d m f x t φ (t*(1-(gaussianCoin c)^2)) ∂gaussianCoinLaw := by
          apply integral_congr_ae
          filter_upwards [gaussianCoin_interior_ae] with c hc
          exact inner_coefficient_transfer d m f H β hf hb x ih t ht φ hφ L hφb c hc
        _ = _ := actualCoin_time_integral t ht.1 _ (measurable_coefficientForwardTest d m f hf x t φ hφ)
    have hp := coefficientForwardTest_pairing d m f H β hβ hf hb hs x t ht φ hφ L hφb
    have heq := driftSignedEndpointCorrection_succ d m f ht.1 hβ
      (hf.comp (measurable_subtype_coe.comp measurable_fst |>.prodMk measurable_snd))
      (fun u hu z => hb u ⟨hu.1,hu.2.trans ht.2⟩ z) x
    calc
      _ = ∫ w, K w ∂gaussianCoinLaw.prod (skeletonLaw d m) := ho.2
      _ = ∫ y, φ y * driftForwardOperator d f
          (fun u z => driftSignedEndpointCorrection d m f u x z) t y := by rw [hcoin,hp.2]
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [heq] with y hy
        rw [hy]
end SqrtDiffusion.Simulation.OneCoin
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal RealInnerProductSpace
namespace SqrtDiffusion.Simulation.OneCoin

/-- Exact local-scale L2 geometric coefficient budget on the genuine nested skeleton. -/
theorem coefficient_norm_two_le (d : ℕ) (f : DriftFunction d)
    (hf : Measurable (Function.uncurry f)) (H β : ℝ) (hβ : 0 ≤ β)
    (hb : ∀ t ∈ Icc (0:ℝ) H, ∀ y, ‖f t y‖ ≤ β)
    (hs : β^2*H*2 ≤ 1/128) (x : E d) (n : ℕ) (t : ℝ) (ht : t ∈ Icc (0:ℝ) H) :
    eLpNorm (coefficientStatistic d f 1 x n t) 2 (skeletonLaw d n) ≤
      ENNReal.ofReal ((1/8:ℝ)^n) := by
  have hH : 0 ≤ H := ht.1.trans ht.2
  have hroot : (Real.sqrt H)^2 = H := Real.sq_sqrt hH
  have htwo : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have htwo0 : 0 < Real.sqrt 2 := by positivity
  have hr : 2*Real.sqrt H*β/Real.sqrt 2 ≤ 1/8 := by
    apply (div_le_iff₀ htwo0).mpr
    nlinarith [sq_nonneg (Real.sqrt H*β),mul_nonneg (Real.sqrt_nonneg H) hβ]
  have h := (coefficient_memLp_geometric d f hf 1 H 2 β (by norm_num) (by norm_num)
    hβ hb x n t ht).2
  norm_num only [div_one, sub_self, show (2:ℝ)-1=1 by norm_num,Real.sqrt_one,mul_one,
    ENNReal.ofReal_ofNat] at h
  exact h.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hr n))
end SqrtDiffusion.Simulation.OneCoin
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal RealInnerProductSpace
namespace SqrtDiffusion.Simulation.OneCoin
local instance (d m : ℕ) : StandardBorelSpace (SkeletonSeed d m) := by
  let : StandardBorelSpace (Fin m → StepSeed d) :=
    @StandardBorelSpace.pi_countable (Fin m) inferInstance (fun _ => StepSeed d)
      (fun _ => inferInstance) (fun _ => inferInstance)
  exact StandardBorelSpace.prod
local instance (d : ℕ) (eta t : ℝ) (x : E d) : IsProbabilityMeasure (fallbackLaw d eta t x) := by
  unfold fallbackLaw
  infer_instance

/-- Conditional Jensen transfers the actual highest-product bound to the literal coefficient ratio. -/
theorem correction_ratio_norm_two_le (d : ℕ) (f : DriftFunction d)
    (hf : Measurable (Function.uncurry f)) (H β : ℝ) (hβ : 0 ≤ β)
    (hb : ∀ t ∈ Icc (0:ℝ) H, ∀ y, ‖f t y‖ ≤ β)
    (hs : β^2*H*2 ≤ 1/128) (x : E d) (n : ℕ) (t : ℝ) (ht : t ∈ Ioc (0:ℝ) H) :
    eLpNorm (fun y => driftSignedEndpointCorrection d n f t x y / heatDensity d t (y-x))
      2 (fallbackLaw d 1 t x) ≤ ENNReal.ofReal ((1/8:ℝ)^n) := by
  let μ := skeletonLaw d n
  let G := fallbackLaw d 1 t x
  let Y := proposal d n f 1 t x
  let U := coefficientStatistic d f 1 x n t
  let κ := condDistrib id Y μ
  let C := fun y => ∫ w, U w ∂κ y
  let D := driftSignedEndpointCorrection d n f t x
  let q := fun y => heatDensity d t (y-x)
  have hY := proposal_preserving d n f hf 1 (by norm_num) t ht.1.le x
  have hUnorm := coefficient_norm_two_le d f hf H β hβ hb hs x n t ⟨ht.1.le,ht.2⟩
  have hUlp : MemLp U 2 μ := hUnorm.trans_lt ENNReal.ofReal_lt_top
  have hU := hUlp.integrable (by norm_num)
  have hmU : Measurable U :=
    (measurable_coefficientStatistic d f hf 1 x n).comp (measurable_const.prodMk measurable_id)
  have hC : Integrable C G := by
    have h := (hU.comp_snd_map_prodMk hY.measurable.aemeasurable).integral_condDistrib_map
      hY.measurable.aemeasurable measurable_id.aemeasurable
    rw [hY.map_eq] at h
    exact h
  have hCnorm : eLpNorm C 2 G ≤ eLpNorm U 2 μ := by
    have he := condExp_ae_eq_integral_condDistrib_id hY.measurable hU
    have hn := eLpNorm_comp_measurePreserving hC.aestronglyMeasurable hY (p := 2)
    calc
      _ = eLpNorm (fun w => C (Y w)) 2 μ := hn.symm
      _ = _ := (eLpNorm_congr_ae he).symm
      _ ≤ _ := eLpNorm_condExp_le_eLpNorm _ (by norm_num)
  have hCq : Integrable (fun y => C y*q y) volume := by
    simpa only [one_mul] using (fallback_integrable_heat d 1 t (by norm_num) ht.1 x C).mp hC
  have hD : Integrable D volume := (driftSignedEndpointCorrection_uniform d f hβ hf hb hs x n ht).1
  have heq : (fun y => C y*q y) =ᵐ[volume] D := by
    apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ hCq hD
    intro S hS _
    let φ : E d → ℝ := S.indicator (fun _ => 1)
    have hφ : Measurable φ := measurable_const.indicator hS
    have hφb : ∀ y, |φ y| ≤ 1 := fun y => by by_cases hy : y ∈ S <;> simp [φ,hy]
    let F : E d × SkeletonSeed d n → ℝ := fun p => φ p.1*U p.2
    have hmF : Measurable F := (hφ.comp measurable_fst).mul (hmU.comp measurable_snd)
    have hIU : Integrable (fun w => φ (Y w)*U w) μ := by
      apply hU.norm.mono' ((hφ.comp hY.measurable).mul hmU).aestronglyMeasurable
      exact Eventually.of_forall fun w => by
        change ‖φ (Y w)*U w‖ ≤ ‖U w‖
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hφb _)
    have hj : Integrable F (μ.map (fun w => (Y w,w))) :=
      (integrable_map_measure hmF.aestronglyMeasurable (hY.measurable.prodMk measurable_id).aemeasurable).mpr hIU
    have hc := compProd_map_condDistrib (μ := μ) hY.measurable.aemeasurable measurable_id.aemeasurable
    rw [hY.map_eq] at hc
    have hi := Measure.integral_compProd (show Integrable F (G ⊗ₘ κ) by rw [hc]; exact hj)
    rw [hc,integral_map (hY.measurable.prodMk measurable_id).aemeasurable hmF.aestronglyMeasurable] at hi
    have hi' : (∫ y, φ y*C y ∂G) = ∫ w, φ (Y w)*U w ∂μ := by
      simpa only [F,C,κ,integral_const_mul,id_eq] using hi.symm
    rw [fallback_integral_heat d t ht.1 x] at hi'
    rw [coefficient_tested_correction_normalized d f H β hβ hf hb hs x n t ht φ hφ 1 hφb] at hi'
    have hl : (fun y => φ y*C y*q y) = S.indicator (fun y => C y*q y) := by
      funext y; by_cases hy : y ∈ S <;> simp [φ,hy]
    have hr : (fun y => φ y*D y) = S.indicator D := by
      funext y; by_cases hy : y ∈ S <;> simp [φ,hy]
    change (∫ y, φ y*C y*q y) = ∫ y, φ y*D y at hi'
    rw [hl,hr,integral_indicator hS,integral_indicator hS] at hi'
    exact hi'
  have hratio : C =ᵐ[G] fun y => D y/q y := by
    have hac : G ≪ (volume : Measure (E d)) := by
      dsimp [G]
      rw [fallbackLaw_eq_heat d 1 t (by norm_num) ht.1 x]
      exact withDensity_absolutelyContinuous _ _
    filter_upwards [hac.ae_eq heq] with y hy
    exact (eq_div_iff (ne_of_gt (heatDensity_pos d ht.1 _))).mpr hy
  rw [← eLpNorm_congr_ae hratio]
  exact hCnorm.trans hUnorm
end SqrtDiffusion.Simulation.OneCoin
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace SqrtDiffusion.Simulation.OneCoin

/-- The literal infinite signed density has a Gaussian-relative L2 geometric tail. -/
theorem signedDensity_relative_tail (d : ℕ) (f : DriftFunction d)
    (hf : Measurable (Function.uncurry f)) (H β : ℝ) (hH : 0 < H) (hβ : 0 ≤ β)
    (hb : ∀ t ∈ Icc (0:ℝ) H, ∀ y, ‖f t y‖ ≤ β)
    (hs : β^2*H*2 ≤ 1/128) (x : E d) (m : ℕ) :
    eLpNorm (fun y =>
      (driftSignedEndpointDensity d f hH hβ
        (hf.comp (measurable_subtype_coe.prodMap measurable_id)) hb x y -
        driftSignedEndpointPartial d f (h := H) x m y) / heatDensity d H (y-x))
      2 (fallbackLaw d 1 H x) ≤ ENNReal.ofReal ((1/2:ℝ)^m) := by
  let G := fallbackLaw d 1 H x
  let q := fun y => heatDensity d H (y-x)
  let a := fun n y => driftSignedEndpointCorrection d n f H x y / q y
  have ha (n : ℕ) : eLpNorm (a n) 2 G ≤ ENNReal.ofReal ((1/8:ℝ)^n) :=
    correction_ratio_norm_two_le d f hf H β hβ hb hs x n H ⟨hH,le_rfl⟩
  have hmem (n : ℕ) : MemLp (a n) 2 G := (ha n).trans_lt ENNReal.ofReal_lt_top
  let F : ℕ → Lp ℝ 2 G := fun n => (hmem n).toLp (a n)
  have hnorm (n : ℕ) : ‖F n‖ ≤ (1/8:ℝ)^n := by
    rw [Lp.norm_toLp]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (ha n)).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hn : Summable (fun n => ‖F n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm
      (summable_geometric_of_abs_lt_one (by norm_num : |(1/8:ℝ)| < 1))
  have hsum : Summable F := hn.of_norm
  let S := ∑' n, F n
  let P := ∑ n ∈ Finset.range (m+1), F n
  have htail : ‖S-P‖ ≤ (1/2:ℝ)^m := by
    have ht : Summable (fun n => ‖F (n+(m+1))‖) := (summable_nat_add_iff (m+1)).mpr hn
    have hg := (summable_geometric_of_abs_lt_one (by norm_num : |(1/8:ℝ)| < 1)).mul_right ((1/8:ℝ)^(m+1))
    change ‖(∑' n, F n) - ∑ n ∈ Finset.range (m+1), F n‖ ≤ _
    rw [← hsum.sum_add_tsum_nat_add (m+1),add_sub_cancel_left]
    calc
      _ ≤ ∑' n, ‖F (n+(m+1))‖ := norm_tsum_le_tsum_norm ht
      _ ≤ ∑' n, (1/8:ℝ)^n*(1/8:ℝ)^(m+1) := ht.tsum_le_tsum
        (fun n => by simpa only [pow_add] using hnorm (n+(m+1))) hg
      _ = (1/7:ℝ)*(1/8:ℝ)^m := by
        rw [tsum_mul_right,tsum_geometric_of_abs_lt_one (by norm_num : |(1/8:ℝ)| < 1),pow_succ]
        ring
      _ ≤ (1/8:ℝ)^m := mul_le_of_le_one_left (by positivity) (by norm_num)
      _ ≤ (1/2:ℝ)^m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
  have hae := ae_all_iff.mpr (fun n => MemLp.coeFn_toLp (hmem n))
  have hS := Lp.coeFn_tsum (tsum_enorm_ne_top_iff_summable_norm.mpr hn)
  have hP := Lp.coeFn_fun_finsetSum (Finset.range (m+1)) F
  have hac : G ≪ volume := by
    rw [show G = fallbackLaw d 1 H x from rfl, fallbackLaw_eq_heat d 1 H (by norm_num) hH x]
    exact withDensity_absolutelyContinuous _ _
  have hd := hac.ae_eq (driftSignedEndpointDensity_ae_tsum d f hH hβ
    (hf.comp (measurable_subtype_coe.prodMap measurable_id)) hb x hs)
  have he : (S-P : Lp ℝ 2 G) =ᵐ[G] (fun y =>
      (driftSignedEndpointDensity d f hH hβ
        (hf.comp (measurable_subtype_coe.prodMap measurable_id)) hb x y -
        driftSignedEndpointPartial d f (h := H) x m y) / q y) := by
    filter_upwards [Lp.coeFn_sub S P,hS,hP,hae,hd] with y hsub hsy hpy hay hdy
    rw [hsub]
    change S y - P y = _
    change S y = _ at hsy
    change P y = _ at hpy
    rw [hsy,hpy,hdy]
    simp_rw [show ∀ n, F n y = a n y from hay]
    simp only [a,driftSignedEndpointPartial,← Finset.sum_div,← tsum_div_const,sub_div]
  rw [← eLpNorm_congr_ae he]
  rw [← Lp.enorm_def, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal htail

end SqrtDiffusion.Simulation.OneCoin
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace SqrtDiffusion.Simulation.OneCoin

/-- The actual physical Gaussian law uses precisely the eta-rescaled coefficient and clock. -/
theorem signedDensity_relative_tail_scaled (d : ℕ) (f : DriftFunction d)
    (hf : Measurable (Function.uncurry f)) (eta H β : ℝ)
    (heta : 0 < eta) (hH : 0 < H) (hβ : 0 ≤ β)
    (hb : ∀ t ∈ Icc (0:ℝ) H, ∀ y, ‖f t y‖ ≤ β)
    (hs : (β/eta)^2*(eta*H)*2 ≤ 1/128) (x : E d) (m : ℕ) :
    ∃ (hg : Measurable (fun q : Icc (0:ℝ) (eta*H) × E d =>
          eta⁻¹ • f (q.1.val/eta) q.2))
      (hgb : ∀ u ∈ Icc (0:ℝ) (eta*H), ∀ y, ‖eta⁻¹ • f (u/eta) y‖ ≤ β/eta),
    eLpNorm (fun y =>
      (driftSignedEndpointDensity d (fun u z => eta⁻¹ • f (u/eta) z)
        (mul_pos heta hH) (div_nonneg hβ heta.le) hg hgb x y -
        driftSignedEndpointPartial d (fun u z => eta⁻¹ • f (u/eta) z)
          (h := eta*H) x m y) / heatDensity d (eta*H) (y-x))
      2 (fallbackLaw d eta H x) ≤ ENNReal.ofReal ((1/2:ℝ)^m) := by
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
  refine ⟨hg.comp (measurable_subtype_coe.prodMap measurable_id),hgb,?_⟩
  have he : fallbackLaw d eta H x = fallbackLaw d 1 (eta*H) x := by
    rw [fallbackLaw_eq_heat d eta H heta hH x,
      fallbackLaw_eq_heat d 1 (eta*H) (by norm_num) (mul_pos heta hH) x]
    simp only [one_mul]
  rw [he]
  exact signedDensity_relative_tail d g hg (eta*H) (β/eta)
    (mul_pos heta hH) (div_nonneg hβ heta.le) hgb hs x m

end SqrtDiffusion.Simulation.OneCoin
