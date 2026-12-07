import SqrtDiffusion.Simulation.NestedOneCoinMixture
import SqrtDiffusion.Simulation.AdaptedGaussianMoments
import SqrtDiffusion.Algorithm.Execution.CorrectorRetardedDrift

noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SqrtDiffusion.Simulation.OneCoin

/-- Expose only the outer Gaussian while retaining its coin and the complete inner skeleton. -/
theorem outerGaussian_preserving (d n : ℕ) :
    MeasurePreserving
      (fun p : (GaussianCoinSeed × ((Fin n → StepSeed d) × E d)) × E d =>
        (Fin.cons (p.1.1,p.2) p.1.2.1,p.1.2.2))
      ((gaussianCoinLaw.prod
        ((Measure.pi fun _ : Fin n => gaussianCoinLaw.prod (stdGaussian (E d))).prod
          (stdGaussian (E d)))).prod (stdGaussian (E d)))
      ((Measure.pi fun _ : Fin (n+1) => gaussianCoinLaw.prod (stdGaussian (E d))).prod
        (stdGaussian (E d))) := by
  let C := gaussianCoinLaw
  let G := stdGaussian (E d)
  let T := Measure.pi fun _ : Fin n => C.prod G
  have hcons : MeasurePreserving
      (fun z : StepSeed d × (Fin n → StepSeed d) => Fin.cons z.1 z.2)
      ((C.prod G).prod T) (Measure.pi fun _ : Fin (n+1) => C.prod G) := by
    simpa only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero,
      Fin.consEquiv, Equiv.coe_fn_mk] using
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => C.prod G) 0).symm
  have h1 := measurePreserving_prodAssoc C (T.prod G) G
  have h2 := (MeasurePreserving.id C).prod
    (Measure.measurePreserving_swap (μ := T.prod G) (ν := G))
  have h3 := (measurePreserving_prodAssoc C G (T.prod G)).symm
  have h4 := (measurePreserving_prodAssoc (C.prod G) T G).symm
  have h5 := hcons.prod (MeasurePreserving.id G)
  convert h5.comp (h4.comp (h3.comp (h2.comp h1))) using 1
  rfl

/-- Inner time stays in the original interval on every raw coin seed. -/
theorem innerTime_mem {t H : ℝ} (ht : t ∈ Icc (0:ℝ) H) (c : GaussianCoinSeed) :
    t*(1-(gaussianCoin c)^2) ∈ Icc (0:ℝ) H := by
  have hc0 := gaussianCoin_nonneg c
  have hc1 := gaussianCoin_le_one c
  have hsq : (gaussianCoin c)^2 ≤ 1 := by nlinarith
  constructor
  · exact mul_nonneg ht.1 (sub_nonneg.mpr hsq)
  · have : t*(1-(gaussianCoin c)^2) ≤ t := by nlinarith [mul_nonneg ht.1 (sq_nonneg (gaussianCoin c))]
    exact this.trans ht.2
end SqrtDiffusion.Simulation.OneCoin
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace SqrtDiffusion.Simulation.OneCoin

def statistic (d m : ℕ) (f : ℝ → E d → E d) (eta t : ℝ) (x : E d)
    (w : SkeletonSeed d m) : ℝ := (skeleton d f eta x w.2 t (List.ofFn w.1)).2.1

theorem measurable_statistic (d m : ℕ) (f : ℝ → E d → E d)
    (hf : Measurable (Function.uncurry f)) (eta t : ℝ) (x : E d) :
    Measurable (statistic d m f eta t x) :=
  (measurable_skeleton_pair f hf eta m (fun _ : SkeletonSeed d m => t)
    (fun _ => x) Prod.snd Prod.fst measurable_const measurable_const measurable_snd measurable_fst).snd

/-- Conditional time mixing preserves a uniform inner-statistic real-p norm bound. -/
theorem innerStatistic_norm_le (d n : ℕ) (f : ℝ → E d → E d)
    (hf : Measurable (Function.uncurry f)) (eta H p C : ℝ) (hp : 2 ≤ p) (_hC : 0 ≤ C)
    (x : E d)
    (ih : ∀ t ∈ Icc (0:ℝ) H, eLpNorm (statistic d n f eta t x)
      (ENNReal.ofReal p) (skeletonLaw d n) ≤ ENNReal.ofReal C)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) H) :
    eLpNorm (fun w : GaussianCoinSeed × SkeletonSeed d n =>
      statistic d n f eta (t*(1-(gaussianCoin w.1)^2)) x w.2)
      (ENNReal.ofReal p) (gaussianCoinLaw.prod (skeletonLaw d n)) ≤ ENNReal.ofReal C := by
  have hp0 : 0 < p := by linarith
  have hpne : ENNReal.ofReal p ≠ 0 := by positivity
  have hm : Measurable (fun w : GaussianCoinSeed × SkeletonSeed d n =>
      statistic d n f eta (t*(1-(gaussianCoin w.1)^2)) x w.2) := by
    exact (measurable_skeleton_pair f hf eta n
      (fun w : GaussianCoinSeed × SkeletonSeed d n => t*(1-(gaussianCoin w.1)^2)) (fun _ => x)
      (fun w => w.2.2) (fun w => w.2.1)
      (measurable_const.mul (measurable_const.sub ((measurable_gaussianCoin.comp measurable_fst).pow_const 2)))
      measurable_const measurable_snd.snd measurable_snd.fst).snd
  have hint (c : GaussianCoinSeed) :
      (∫⁻ w, ‖statistic d n f eta (t*(1-(gaussianCoin c)^2)) x w‖ₑ ^ p ∂skeletonLaw d n) ≤
        ENNReal.ofReal C ^ p := by
    have hb := ENNReal.rpow_le_rpow (ih _ (innerTime_mem ht c)) hp0.le
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hpne ENNReal.ofReal_ne_top
      (measurable_statistic d n f hf eta _ x).aestronglyMeasurable,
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

theorem statistic_step_estimate (d n : ℕ) (f : ℝ → E d → E d)
    (hf : Measurable (Function.uncurry f)) (eta H p β C : ℝ)
    (heta : 0 < eta) (hp : 2 ≤ p) (hβ : 0 ≤ β) (hC : 0 ≤ C)
    (hbound : ∀ t ∈ Icc (0:ℝ) H, ∀ y, ‖f t y‖ ≤ β) (x : E d)
    (ih : ∀ t ∈ Icc (0:ℝ) H, eLpNorm (statistic d n f eta t x)
      (ENNReal.ofReal p) (skeletonLaw d n) ≤ ENNReal.ofReal C)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) H) :
    eLpNorm (fun w => statistic d (n+1) f eta t x w - 1)
      (ENNReal.ofReal p) (skeletonLaw d (n+1)) ≤
      ENNReal.ofReal (C * ((2 * Real.sqrt (H/eta) * β) * Real.sqrt (p-1) / Real.sqrt 2)) ∧
    (∫ w, statistic d (n+1) f eta t x w - 1 ∂skeletonLaw d (n+1)) = 0 := by
  let T : GaussianCoinSeed × SkeletonSeed d n → ℝ := fun w => t*(1-(gaussianCoin w.1)^2)
  let W : GaussianCoinSeed × SkeletonSeed d n → ℝ := fun w => statistic d n f eta (T w) x w.2
  let Z : GaussianCoinSeed × SkeletonSeed d n → E d := fun w =>
    (skeleton d f eta x w.2.2 (T w) (List.ofFn w.2.1)).1
  let u : GaussianCoinSeed × SkeletonSeed d n → E d := fun w =>
    (2 * Real.sqrt (t/eta)) • f (T w) (Z w)
  have hT : Measurable T := measurable_const.mul
    (measurable_const.sub ((measurable_gaussianCoin.comp measurable_fst).pow_const 2))
  have hr := measurable_skeleton_pair f hf eta n T (fun _ => x)
    (fun w => w.2.2) (fun w => w.2.1) hT measurable_const measurable_snd.snd measurable_snd.fst
  have hW : Measurable W := hr.snd
  have hu : Measurable u := by
    exact (hf.comp (hT.prodMk hr.fst)).const_smul (2 * Real.sqrt (t/eta))
  have hub (w) : ‖u w‖ ≤ 2 * Real.sqrt (H/eta) * β := by
    rw [show u w = (2 * Real.sqrt (t/eta)) • f (T w) (Z w) from rfl,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc
      _ ≤ (2 * Real.sqrt (t/eta)) * β := mul_le_mul_of_nonneg_left
        (hbound _ (innerTime_mem ht w.1) _) (by positivity)
      _ ≤ _ := by gcongr; exact ht.2
  have hwlp := innerStatistic_norm_le d n f hf eta H p C hp hC x ih t ht
  have hb := adaptedGaussianStep_memLp_bound p (2 * Real.sqrt (H/eta) * β) C hp
    (by positivity) hC W u hW hu hub hwlp
  have hmp := outerGaussian_preserving d n
  have hscale : 2 * Real.sqrt (t/eta) / Real.sqrt 2 = Real.sqrt (2*t/eta) := by
    have h2 : Real.sqrt 2 ≠ 0 := by positivity
    rw [show 2*t/eta = 2*(t/eta) by ring, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    field_simp
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  have heq : (fun w => statistic d (n+1) f eta t x w - 1) ∘
      (fun q : (GaussianCoinSeed × SkeletonSeed d n) × E d =>
        (Fin.cons (q.1.1,q.2) q.1.2.1,q.1.2.2)) =
      fun q => W q.1 * (⟪u q.1,q.2⟫ / Real.sqrt 2) := by
    funext q
    simp only [Function.comp_apply, statistic, List.ofFn_cons, skeleton,
      real_inner_smul_left, W, u, Z, T]
    rw [← hscale]
    ring
  have hn := eLpNorm_comp_measurePreserving
    ((measurable_statistic d (n+1) f hf eta t x).sub_const 1).aestronglyMeasurable hmp
      (p := ENNReal.ofReal p)
  rw [heq] at hn
  refine ⟨hn.symm.trans_le hb.2, ?_⟩
  have hz := adaptedGaussianStep_integral_eq_zero p (2 * Real.sqrt (H/eta) * β) C hp
    (by positivity) hC W u hW hu hub hwlp
  have hm : AEStronglyMeasurable (fun w => statistic d (n+1) f eta t x w - 1)
      (skeletonLaw d (n+1)) :=
    ((measurable_statistic d (n+1) f hf eta t x).sub_const 1).aestronglyMeasurable
  unfold skeletonLaw at hm
  have hi := integral_map hmp.aemeasurable (hmp.map_eq.symm ▸ hm)
  rw [hmp.map_eq] at hi
  change (∫ w, statistic d (n+1) f eta t x w - 1 ∂skeletonLaw d (n+1)) = _ at hi
  exact hi.trans ((integral_congr_ae (Filter.Eventually.of_forall
    (fun q => congrFun heq q))).trans hz.2)
end SqrtDiffusion.Simulation.OneCoin
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace SqrtDiffusion.Simulation.OneCoin

/-- Uniform actual shared-statistic estimates at every depth, including empty nesting. -/
theorem statistic_small_estimates (d : ℕ) (f : ℝ → E d → E d)
    (hf : Measurable (Function.uncurry f)) (eta H p β : ℝ)
    (heta : 0 < eta) (hp : 2 ≤ p) (hβ : 0 ≤ β)
    (hbound : ∀ t ∈ Icc (0:ℝ) H, ∀ y, ‖f t y‖ ≤ β)
    (hsmall : (2 * Real.sqrt (H/eta) * β) * Real.sqrt (p-1) / Real.sqrt 2 ≤ 1/5)
    (x : E d) (m : ℕ) (t : ℝ) (ht : t ∈ Icc (0:ℝ) H) :
    eLpNorm (statistic d m f eta t x) (ENNReal.ofReal p) (skeletonLaw d m) ≤ ENNReal.ofReal (5/4:ℝ) ∧
    eLpNorm (fun w => statistic d m f eta t x w - 1) (ENNReal.ofReal p) (skeletonLaw d m) ≤ ENNReal.ofReal (1/4:ℝ) ∧
    (∫ w, statistic d m f eta t x w ∂skeletonLaw d m) = 1 := by
  have hp0 : 0 < p := by linarith
  have hpne : ENNReal.ofReal p ≠ 0 := by positivity
  have hp1 : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr (by linarith)
  induction m generalizing t with
  | zero =>
    have he0 : statistic d 0 f eta t x = fun _ => (1:ℝ) := by
      funext w
      simp [statistic,skeleton]
    rw [he0]
    norm_num [eLpNorm_const' _ hpne ENNReal.ofReal_ne_top]
  | succ n ih =>
    have hs := statistic_step_estimate d n f hf eta H p β (5/4) heta hp hβ (by norm_num)
      hbound x (fun u hu => (ih u hu).1) t ht
    have hc : eLpNorm (fun w => statistic d (n+1) f eta t x w - 1)
        (ENNReal.ofReal p) (skeletonLaw d (n+1)) ≤ ENNReal.ofReal (1/4:ℝ) := by
      apply hs.1.trans
      apply ENNReal.ofReal_le_ofReal
      nlinarith
    have hclp : MemLp (fun w => statistic d (n+1) f eta t x w - 1)
        (ENNReal.ofReal p) (skeletonLaw d (n+1)) := hc.trans_lt ENNReal.ofReal_lt_top
    have he : statistic d (n+1) f eta t x =
        (fun w => statistic d (n+1) f eta t x w - 1) + (fun _ => (1:ℝ)) := by
      funext w
      simp
    have hconst : eLpNorm (fun _ : SkeletonSeed d (n+1) => (1:ℝ))
        (ENNReal.ofReal p) (skeletonLaw d (n+1)) = 1 := by
      simp [eLpNorm_const' _ hpne ENNReal.ofReal_ne_top]
    refine ⟨?_,hc,?_⟩
    · rw [he]
      calc
        _ ≤ eLpNorm (fun w => statistic d (n+1) f eta t x w - 1)
            (ENNReal.ofReal p) (skeletonLaw d (n+1)) + 1 := by
          simpa only [hconst] using eLpNorm_add_le (f := fun w => statistic d (n+1) f eta t x w - 1)
            (g := fun _ => (1:ℝ)) (μ := skeletonLaw d (n+1)) hp1
        _ ≤ ENNReal.ofReal (1/4:ℝ) + 1 := by gcongr
        _ = ENNReal.ofReal (5/4:ℝ) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          norm_num
    · rw [he]
      simp only [Pi.add_apply]
      rw [integral_add (hclp.integrable hp1) (integrable_const 1)]
      simp [hs.2]

/-- The manuscript's real-p small-window bound and unbiasedness use the literal shared seed law. -/
theorem statistic_centered_memLp (d : ℕ) (f : ℝ → E d → E d)
    (hf : Measurable (Function.uncurry f)) (eta H p β : ℝ)
    (heta : 0 < eta) (hp : 2 ≤ p) (hβ : 0 ≤ β)
    (hbound : ∀ t ∈ Icc (0:ℝ) H, ∀ y, ‖f t y‖ ≤ β)
    (hsmall : (2 * Real.sqrt (H/eta) * β) * Real.sqrt (p-1) / Real.sqrt 2 ≤ 1/5)
    (x : E d) (m : ℕ) (t : ℝ) (ht : t ∈ Icc (0:ℝ) H) :
    MemLp (fun w => statistic d m f eta t x w - 1) (ENNReal.ofReal p) (skeletonLaw d m) ∧
    eLpNorm (fun w => statistic d m f eta t x w - 1) (ENNReal.ofReal p) (skeletonLaw d m) ≤ ENNReal.ofReal (1/4:ℝ) ∧
    Integrable (statistic d m f eta t x) (skeletonLaw d m) ∧
    (∫ w, statistic d m f eta t x w ∂skeletonLaw d m) = 1 := by
  have hs := statistic_small_estimates d f hf eta H p β heta hp hβ hbound hsmall x m t ht
  have hlp : MemLp (statistic d m f eta t x) (ENNReal.ofReal p) (skeletonLaw d m) :=
    hs.1.trans_lt ENNReal.ofReal_lt_top
  exact ⟨hs.2.1.trans_lt ENNReal.ofReal_lt_top,hs.2.1,
    hlp.integrable (ENNReal.one_le_ofReal.mpr (by linarith)),hs.2.2⟩
end SqrtDiffusion.Simulation.OneCoin
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace SqrtDiffusion.Simulation.OneCoin

/-- Explicit normalized local-window condition in the manuscript's r*p units. -/
theorem gaussianStep_small_of_rp {eta H p β : ℝ}
    (heta : 0 < eta) (hH : 0 ≤ H) (hp : 2 ≤ p) (hβ : 0 ≤ β)
    (hrp : β^2*H/eta*p ≤ 1/50) :
    (2 * Real.sqrt (H/eta) * β) * Real.sqrt (p-1) / Real.sqrt 2 ≤ 1/5 := by
  let c := (2 * Real.sqrt (H/eta) * β) * Real.sqrt (p-1) / Real.sqrt 2
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have hp1 : 0 ≤ p-1 := by linarith
  have ha : 0 ≤ β^2*H/eta := by positivity
  have hsq : c^2 = 2*(β^2*H/eta)*(p-1) := by
    dsimp [c]
    rw [div_pow, mul_pow, mul_pow, mul_pow,
      Real.sq_sqrt (div_nonneg hH heta.le), Real.sq_sqrt hp1,
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  change c ≤ 1/5
  nlinarith

/-- Actual shared statistic: integrable, unbiased and centered Lp norm at most one quarter. -/
theorem statistic_centered_memLp_of_rp (d : ℕ) (f : ℝ → E d → E d)
    (hf : Measurable (Function.uncurry f)) (eta H p β : ℝ)
    (heta : 0 < eta) (hp : 2 ≤ p) (hβ : 0 ≤ β)
    (hbound : ∀ t ∈ Icc (0:ℝ) H, ∀ y, ‖f t y‖ ≤ β)
    (hrp : β^2*H/eta*p ≤ 1/50) (x : E d) (m : ℕ) (t : ℝ) (ht : t ∈ Icc (0:ℝ) H) :
    MemLp (fun w => statistic d m f eta t x w - 1) (ENNReal.ofReal p) (skeletonLaw d m) ∧
    eLpNorm (fun w => statistic d m f eta t x w - 1) (ENNReal.ofReal p) (skeletonLaw d m) ≤ ENNReal.ofReal (1/4:ℝ) ∧
    Integrable (statistic d m f eta t x) (skeletonLaw d m) ∧
    (∫ w, statistic d m f eta t x w ∂skeletonLaw d m) = 1 :=
  statistic_centered_memLp d f hf eta H p β heta hp hβ hbound
    (gaussianStep_small_of_rp heta (ht.1.trans ht.2) hp hβ hrp) x m t ht
end SqrtDiffusion.Simulation.OneCoin
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace SqrtDiffusion.Simulation.OneCoin
open SqrtDiffusion.Algorithm.Execution ScoreProgram

/-- The actual retarded corrector supplier pays the bounded-field premises of the shared moment bound. -/
theorem retardedStatistic_centered_memLp (d : ℕ) {J : ℕ} (hJ : 2 ≤ J)
    (s h eta R H p : ℝ) (heta : 0 < eta) (hR : 0 ≤ R) (hp : 2 ≤ p)
    (score : ℝ → E d → E d) (hscore : Measurable (Function.uncurry score))
    (z mean : E d) (stored : CorrectorStored J (Fin d))
    (hrp : R^2*H/eta*p ≤ 1/50) (x : E d) (m : ℕ) (t : ℝ) (ht : t ∈ Icc (0:ℝ) H) :
    let f := fun u y => (run score (CorrectorV3.driftProgram hJ s h eta R z mean stored u y)).1
    MemLp (fun w => statistic d m f eta t x w - 1) (ENNReal.ofReal p) (skeletonLaw d m) ∧
    eLpNorm (fun w => statistic d m f eta t x w - 1) (ENNReal.ofReal p) (skeletonLaw d m) ≤ ENNReal.ofReal (1/4:ℝ) ∧
    Integrable (statistic d m f eta t x) (skeletonLaw d m) ∧
    (∫ w, statistic d m f eta t x w ∂skeletonLaw d m) = 1 := by
  let f := fun u y => (run score (CorrectorV3.driftProgram hJ s h eta R z mean stored u y)).1
  have hf : Measurable (Function.uncurry f) :=
    CorrectorV3.measurable_driftProgram_result hJ s h eta R
      measurable_const measurable_const measurable_snd measurable_const measurable_fst score hscore
  exact statistic_centered_memLp_of_rp d f hf eta H p R heta hp hR
    (fun u _ y => CorrectorV3.norm_run_driftProgram_le hJ s h eta R heta hR score z mean stored u y)
    hrp x m t ht
end SqrtDiffusion.Simulation.OneCoin
