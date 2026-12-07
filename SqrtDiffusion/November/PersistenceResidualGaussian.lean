import SqrtDiffusion.November.PersistenceResidualTilt

open MeasureTheory ProbabilityTheory Real Set Function Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal Topology
set_option maxHeartbeats 1400000
noncomputable section
namespace SqrtDiffusion.November
variable {ι U : Type*} [Fintype ι] [MeasurableSpace U]
local notation "E" => EuclideanSpace ℝ ι

/-- Uncontrolled integrating-factor increment on the physical Brownian clock.
The normalized dyadic sum has the stated Gaussian law at every resolution. -/
theorem persistence_weighted_noise_law {T η : ℝ} (hT : 0<T) (he : 0<η)
    (μ : Measure U) [IsProbabilityMeasure μ] :
    let P := μ.prod (vectorPathLaw hT.le ι)
    Measurable (fun w : U × VectorPath 0 T ι => sqrt (2*η) • physicalNoiseFunctional η T (forcingIncrement hT.le w.2)) ∧
    P.map (fun w => sqrt (2*η) • physicalNoiseFunctional η T (forcingIncrement hT.le w.2))=
      (stdGaussian E).map (fun g => sqrt (guideClock η T) • g) := by
  intro P
  let B := fun (w : U × VectorPath 0 T ι) => forcingIncrement hT.le w.2
  let σ := sqrt (2*η)
  let u n j : Icc 0 T := ⟨dyadicMeshPoint 0 T n (min j (2^n)),dyadicMeshPoint_mem hT.le _ _ (min_le_right _ _)⟩
  let width := dyadicMeshWidth 0 T
  have wd n : 0<width n := by dsimp [width,dyadicMeshWidth];positivity
  let k n := sqrt ((exp (2*η*width n)-1)/width n)
  have kn n : 0≤k n := sqrt_nonneg _
  have ks n : (k n)^2=(exp (2*η*width n)-1)/width n := sq_sqrt (div_nonneg
    (sub_nonneg.mpr (one_le_exp (mul_nonneg (by positivity) (wd n).le))) (wd n).le)
  have kt : Tendsto k atTop (𝓝 σ) := continuous_sqrt.continuousAt.tendsto.comp (physical_exp_slope (2*η) hT)
  let a n j := guideClock η (u n j).val
  have inc n : Monotone (u n) := fun _ _ hj => monotone_dyadicMeshPoint hT.le n (min_le_min_right _ hj)
  have a0 n : a n 0=0 := by simp [a,u,guideClock]
  have fin n : a n (2^n)=guideClock η T := by simp [a,u]
  have step n j (hj : j<2^n) : (u n (j+1)).val-(u n j).val=width n := by
    simp only [u,min_eq_left hj.le,min_eq_left (Nat.succ_le_of_lt hj),dyadicMeshPoint_succ_sub,width]
  have lt n j (hj : j<2^n) : u n j<u n (j+1) := (show (u n j).val<(u n (j+1)).val from sub_pos.mp ((step n j hj).trans_gt (wd n)))
  have scl n j (hj : j<2^n) : sqrt (a n (j+1)-a n j)=exp (η*(u n j).val)*k n*sqrt (width n) := by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (mul_nonneg (mul_nonneg (exp_pos _).le (kn n)) (sqrt_nonneg _))).mp
    rw [sq_sqrt (sub_nonneg.mpr (guideClock_mono he.le (inc n (Nat.le_succ j)))),mul_pow,mul_pow,ks,sq_sqrt (wd n).le]
    have d : (u n (j+1)).val=(u n j).val+width n := by linarith only [step n j hj]
    dsimp [a,guideClock]
    rw [d,show 2*(η*((u n j).val+width n))=2*(η*(u n j).val)+2*η*width n by ring,exp_add,
      show 2*(η*(u n j).val)=η*(u n j).val+η*(u n j).val by ring,exp_add]
    field_simp [(wd n).ne']
    ring
  let N n (w : U × VectorPath 0 T ι) := ∑ j∈Finset.range (2^n),exp (η*(u n j).val) • (w.2 (u n (j+1))-w.2 (u n j))
  let Y n (w : U × VectorPath 0 T ι) := k n • N n w
  let X (w : U × VectorPath 0 T ι) := σ • physicalNoiseFunctional η T (B w)
  have mY n : Measurable (Y n) := by
    have mw j : Measurable (fun w : U × VectorPath 0 T ι => w.2 (u n j)) := (ContinuousMap.measurable_eval _).comp measurable_snd
    have mN : Measurable (N n) := Finset.measurable_fun_sum _ (fun j _ => ((mw (j+1)).sub (mw j)).const_smul (exp (η*(u n j).val)))
    exact mN.const_smul (k n)
  have conv w : Tendsto (fun n => Y n w) atTop (𝓝 (X w)) := by

    have eqN n : N n w=physicalWeightedNoise η T (B w) n := by
      apply Finset.sum_congr rfl;intro j hj
      have l := Finset.mem_range.mp hj
      have u1 := dyadicMeshPoint_mem hT.le n j l.le
      have u2 := dyadicMeshPoint_mem hT.le n (j+1) (Nat.succ_le_of_lt l)
      simp only [u,min_eq_left l.le,min_eq_left (Nat.succ_le_of_lt l),B,forcingIncrement_apply,forcingExtension_of_mem _ _ u1,forcingExtension_of_mem _ _ u2]
      congr 1
      abel
    simp only [Y,eqN,X,physicalNoiseFunctional]
    exact kt.smul (physicalWeightedNoise_tendsto η hT (B w) (B w).continuous)
  have mX := measurable_of_tendsto_metrizable mY (tendsto_pi_nhds.mpr conv)
  have law n : P.map (Y n)=(stdGaussian E).map (fun g => sqrt (guideClock η T) • g) := by
    let ob := persistenceObserved (persistenceObsCell (U:=U) (ι:=ι) hT.le n)
    have eq (j : ℕ) (hj : j≤2^n) (w : U × VectorPath 0 T ι) :
        windowHistoryNoise (a n) j (ob j w)=k n • ∑ i∈Finset.range j,exp (η*(u n i).val) • (w.2 (u n (i+1))-w.2 (u n i)) := by
      induction j with
      | zero => simp [windowHistoryNoise]
      | succ j ih =>
        simp only [ob,persistenceObserved,windowHistoryNoise]
        rw [Finset.sum_range_succ,smul_add,←ih (Nat.le_of_succ_le hj),scl n j hj]
        congr 1
        change _ • ((sqrt (width n))⁻¹ • _) = _ • (_ • _)
        simp only [smul_smul]
        congr 1
        field_simp [(sqrt_pos.mpr (wd n)).ne']
    have mo j : Measurable (ob j) := by
      induction j with
      | zero => exact measurable_const
      | succ j ih =>
        have mw i : Measurable (fun w : U × VectorPath 0 T ι => w.2 (u n i)) := (ContinuousMap.measurable_eval _).comp measurable_snd
        exact ih.prodMk (((mw (j+1)).sub (mw j)).const_smul ((sqrt (width n))⁻¹))
    have eY : Y n=windowHistoryNoise (a n) (2^n) ∘ ob (2^n) := funext fun w => (eq _ le_rfl w).symm
    rw [eY,←Measure.map_map (measurable_windowHistoryNoise _ _) (mo _),persistenceObserved_law hT μ n _ le_rfl,
      windowHistoryNoise_law _ (a0 n) ((guideClock_mono he.le).comp (inc n)),fin]
  refine ⟨mX,?_⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  change (∫ y,f y ∂P.map X)=_
  rw [integral_map mX.aemeasurable f.continuous.aestronglyMeasurable]
  have c := tendsto_integral_of_dominated_convergence (μ:=P) (fun _ => ‖f‖)
    (fun n => (f.continuous.measurable.comp (mY n)).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun w => f.norm_coe_le_norm (Y n w))
    (ae_of_all _ fun w => f.continuous.continuousAt.tendsto.comp (conv w))
  apply tendsto_nhds_unique c
  apply tendsto_const_nhds.congr'
  filter_upwards with n
  rw [←law n,integral_map (mY n).aemeasurable f.continuous.aestronglyMeasurable]
  rfl

end SqrtDiffusion.November
