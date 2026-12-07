import SqrtDiffusion.Simulation.NestedOneCoinMoments
import SqrtDiffusion.Simulation.GaussianBridgeLaw
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SqrtDiffusion.Simulation.OneCoin

/-- The two actual independent Gaussian increments give the exact local Gaussian endpoint. -/
theorem gaussianStep_preserving (d : ℕ) (eta t u : ℝ) (heta : 0 < eta)
    (ht : 0 < t) (hu : u ∈ Icc (0:ℝ) t) (x : E d) :
    MeasurePreserving (fun q : E d × E d =>
      x + Real.sqrt (2*eta*u) • q.1 + Real.sqrt (2*eta*(t-u)) • q.2)
      ((stdGaussian (E d)).prod (stdGaussian (E d))) (fallbackLaw d eta t x) := by
  let a := Real.sqrt (u/t)
  let b := Real.sqrt ((t-u)/t)
  have hab : a^2+b^2=1 := by
    dsimp [a,b]
    rw [Real.sq_sqrt (div_nonneg hu.1 ht.le),
      Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hu.2) ht.le)]
    field_simp
    ring
  have hr := gaussianBridge_rotation_preserving d a b hab
  have hp := (measurePreserving_fst (μ := stdGaussian (E d)) (ν := stdGaussian (E d))).comp hr
  have hm : Measurable (fun g : E d => x + Real.sqrt (2*eta*t) • g) := by fun_prop
  have hf : MeasurePreserving (fun g : E d => x + Real.sqrt (2*eta*t) • g)
      (stdGaussian (E d)) (fallbackLaw d eta t x) := ⟨hm,rfl⟩
  have ha : Real.sqrt (2*eta*t) * a = Real.sqrt (2*eta*u) := by
    dsimp [a]
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  have hb : Real.sqrt (2*eta*t) * b = Real.sqrt (2*eta*(t-u)) := by
    dsimp [b]
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  convert hf.comp hp using 1
  funext q
  change x + Real.sqrt (2*eta*u) • q.1 + Real.sqrt (2*eta*(t-u)) • q.2 =
    x + Real.sqrt (2*eta*t) • (a • q.1+b • q.2)
  rw [smul_add,smul_smul,smul_smul,ha,hb,add_assoc]
end SqrtDiffusion.Simulation.OneCoin
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SqrtDiffusion.Simulation.OneCoin

 theorem fallbackStep_preserving (d : ℕ) (eta t u : ℝ) (heta : 0 < eta)
    (ht : 0 < t) (hu : u ∈ Icc (0:ℝ) t) (x : E d) :
    MeasurePreserving (fun q : E d × E d => q.1 + Real.sqrt (2*eta*(t-u)) • q.2)
      ((fallbackLaw d eta u x).prod (stdGaussian (E d))) (fallbackLaw d eta t x) := by
  have hF : Measurable (fun g : E d => x + Real.sqrt (2*eta*u) • g) := by fun_prop
  have hP : MeasurePreserving (fun g : E d => x + Real.sqrt (2*eta*u) • g)
      (stdGaussian (E d)) (fallbackLaw d eta u x) := ⟨hF,rfl⟩
  have hprod := hP.prod (MeasurePreserving.id (stdGaussian (E d)))
  have hm : Measurable (fun q : E d × E d => q.1 + Real.sqrt (2*eta*(t-u)) • q.2) := by fun_prop
  refine ⟨hm, ?_⟩
  rw [← hprod.map_eq, Measure.map_map hm hprod.measurable]
  exact (gaussianStep_preserving d eta t u heta ht hu x).map_eq
end SqrtDiffusion.Simulation.OneCoin
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace SqrtDiffusion.Simulation.OneCoin

theorem skeleton_endpoint_zero (d : ℕ) (f : ℝ → E d → E d) (eta : ℝ)
    (x leaf : E d) (qs : List (StepSeed d)) : (skeleton d f eta x leaf 0 qs).1 = x := by
  induction qs with
  | nil => simp [skeleton]
  | cons q qs ih => simp [skeleton, ih]

theorem proposal_preserving (d m : ℕ) (f : ℝ → E d → E d)
    (hf : Measurable (Function.uncurry f)) (eta : ℝ) (heta : 0 < eta)
    (t : ℝ) (ht : 0 ≤ t) (x : E d) :
    MeasurePreserving (proposal d m f eta t x) (skeletonLaw d m) (fallbackLaw d eta t x) := by
  have hm (n : ℕ) (u : ℝ) : Measurable (proposal d n f eta u x) :=
    (measurable_skeleton_pair f hf eta n (fun _ : SkeletonSeed d n => u)
      (fun _ => x) Prod.snd Prod.fst measurable_const measurable_const measurable_snd measurable_fst).fst
  induction m generalizing t with
  | zero =>
    have hp := (measurePreserving_snd
      (μ := Measure.pi fun _ : Fin 0 => gaussianCoinLaw.prod (stdGaussian (E d)))
      (ν := stdGaussian (E d)))
    have hF : MeasurePreserving (fun g : E d => x + Real.sqrt (2*eta*t) • g)
        (stdGaussian (E d)) (fallbackLaw d eta t x) := ⟨by fun_prop, rfl⟩
    convert hF.comp hp using 1
    · funext w
      simp [proposal, List.ofFn_zero, skeleton]
    · rfl
  | succ n ih =>
    by_cases ht0 : t = 0
    · subst t
      refine ⟨hm _ _, ?_⟩
      have he : proposal d (n+1) f eta 0 x = fun _ => x := by
        funext w
        exact skeleton_endpoint_zero d f eta x w.2 _
      rw [he]
      simp [fallbackLaw]
    have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    let C := gaussianCoinLaw
    let T := skeletonLaw d n
    let G := stdGaussian (E d)
    let F := fun q : GaussianCoinSeed × (SkeletonSeed d n × E d) =>
      proposal d n f eta (t*(1-(gaussianCoin q.1)^2)) x q.2.1 +
        Real.sqrt (2*eta*(t-t*(1-(gaussianCoin q.1)^2))) • q.2.2
    have hF : Measurable F := by
      exact ((measurable_skeleton_pair f hf eta n
        (fun q : GaussianCoinSeed × (SkeletonSeed d n × E d) => t*(1-(gaussianCoin q.1)^2))
        (fun _ => x) (fun q => q.2.1.2) (fun q => q.2.1.1)
        (measurable_const.mul (measurable_const.sub ((measurable_gaussianCoin.comp measurable_fst).pow_const 2))) measurable_const
        (by fun_prop) (by fun_prop)).fst).add
        (((measurable_const.mul (measurable_const.sub (measurable_const.mul
          (measurable_const.sub ((measurable_gaussianCoin.comp measurable_fst).pow_const 2))))).sqrt).smul (by fun_prop))
    have hsection (c : GaussianCoinSeed) : MeasurePreserving (fun z : SkeletonSeed d n × E d => F (c,z))
        (T.prod G) (fallbackLaw d eta t x) := by
      have hu := innerTime_mem (show t ∈ Icc (0:ℝ) t from ⟨ht,le_rfl⟩) c
      have hi := (ih _ hu.1).prod (MeasurePreserving.id G)
      exact (fallbackStep_preserving d eta t _ heta htp hu x).comp hi
    have hFm : MeasurePreserving F (C.prod (T.prod G)) (fallbackLaw d eta t x) := by
      refine ⟨hF, ?_⟩
      ext s hs
      rw [Measure.map_apply hF hs, Measure.prod_apply (hF hs)]
      have hc : (fun c => (T.prod G) (Prod.mk c ⁻¹' (F ⁻¹' s))) =
          fun _ => fallbackLaw d eta t x s := by
        funext c
        exact ((hsection c).measure_preimage hs.nullMeasurableSet)
      rw [hc]
      simp [C]
    have hperm := (outerGaussian_preserving d n).comp
      (measurePreserving_prodAssoc C T G).symm
    refine ⟨hm _ _, ?_⟩
    unfold skeletonLaw
    rw [← hperm.map_eq, Measure.map_map (hm _ _) hperm.measurable]
    convert hFm.map_eq using 1
    congr 1
    funext q
    simp only [Function.comp_def, proposal, F, List.ofFn_succ, skeleton]
    rfl
end SqrtDiffusion.Simulation.OneCoin
