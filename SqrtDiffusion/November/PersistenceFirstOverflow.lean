import SqrtDiffusion.November.PersistenceSynchronousLaw

open MeasureTheory ProbabilityTheory Real Set Function
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "Path" T => VectorPath 0 T ι

theorem persistenceExactField (π₀ : Measure E) [IsProbabilityMeasure π₀] {D : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D) (s η T : ℝ) (he : 0≤η) :
    PersistenceField (fun t => reverseDrift π₀ η (s+t)) T := by
  have prior := memLp_prior_of_nn_moment π₀ hm
  refine ⟨(continuous_reverseDrift_joint π₀ prior η).comp
    ((continuous_const.add continuous_fst).prodMk continuous_snd),?_,?_⟩
  · intro M
    obtain ⟨K,k⟩ := exists_reverseDrift_uniform_lipschitz π₀ prior η s (s+T) M
    exact ⟨K,fun t ht => k (s+t) ⟨by linarith [ht.1],by linarith [ht.2]⟩⟩
  · let C := (6+7*η)*(signalGrowthRadius (s+T) D+1)
    have hC : 0≤C := mul_nonneg (by linarith) (by linarith [signalGrowthRadius_pos (s+T) hD])
    refine ⟨C,C,hC,hC,fun t ht x => ?_⟩
    simpa only [C,mul_add,mul_one] using
      reverseDrift_linear_growth π₀ hD hm he (s+T) (show s+t≤s+T by linarith [ht.2]) x

/-- The clipped solution and exact solution coincide on each prefix where the
two drifts agree along the clipped solution. The common input is arbitrary. -/
theorem persistenceSolve_agree_on_prefix {f g : ℝ → E → E} {S T : ℝ}
    (hs : 0≤S) (st : S≤T) (hf : PersistenceField f T) (hg : PersistenceField g T)
    (w : Path T)
    (same : ∀ t : Icc 0 S, let x := persistenceSolve (hs.trans st) hg w ⟨t,t.2.1,t.2.2.trans st⟩
      f t x=g t x) :
    vectorPast st (persistenceSolve (hs.trans st) hf w)=vectorPast st (persistenceSolve (hs.trans st) hg w) := by
  let Y := vectorPast st (persistenceSolve (hs.trans st) hg w)
  have eq : persistenceDriver hs hf.continuous Y=persistenceDriver hs hg.continuous Y := by
    ext t : 1
    change Y t-_=Y t-_
    congr 1
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le t.2.1] at hr
    have rs : r∈Icc 0 S := ⟨hr.1,hr.2.trans t.2.2⟩
    change f r (forcingExtension hs Y r)=g r (forcingExtension hs Y r)
    rw [forcingExtension_of_mem hs Y rs]
    exact same ⟨r,rs⟩
  rw [persistenceSolve_past hs st]
  apply (persistenceSolve hs (hf.restrict st)).symm.injective
  rw [MeasurableEquiv.symm_apply_apply]
  change vectorPast st w=persistenceDriver hs hf.continuous Y
  rw [eq,show persistenceDriver hs hg.continuous Y=vectorPast st w from by
    dsimp only [Y];rw [←persistenceDriver_past]
    exact congrArg (vectorPast st) ((persistenceSolve (hs.trans st) hg).symm_apply_apply w)]

/-- A measurable path event bounding exact excursions by clipped excursions
and the probability of at least one strict overflow on the entire window. -/
theorem persistenceLaw_event_of_agreement {f g : ℝ → E → E} {T : ℝ} (ht : 0≤T)
    (hf : PersistenceField f T) (hg : PersistenceField g T) (z : E) (σ : ℝ)
    (A B : Set (Path T)) (ma : MeasurableSet A) (mb : MeasurableSet B)
    (off : ∀ y : Path T,y∉B → ∀ t : Icc 0 T,f t (y t)=g t (y t)) :
    persistenceWeakLaw ht hf z σ A≤persistenceWeakLaw ht hg z σ A+persistenceWeakLaw ht hg z σ B := by
  let x := persistenceSolve ht hf ∘ persistenceNoisePath ht z σ
  let y := persistenceSolve ht hg ∘ persistenceNoisePath ht z σ
  have mx := (persistenceSolve ht hf).measurable.comp (measurable_persistenceNoisePath ht z σ)
  have my := (persistenceSolve ht hg).measurable.comp (measurable_persistenceNoisePath ht z σ)
  simp only [persistenceWeakLaw,Measure.map_apply mx ma,Measure.map_apply my ma,Measure.map_apply my mb]
  apply (measure_mono (t:=y ⁻¹' A ∪ y ⁻¹' B) ?_).trans (measure_union_le _ _)
  intro w hw
  by_cases bad : y w∈B
  · exact Or.inr bad
  · left
    have eq := persistenceSolve_agree_on_prefix ht le_rfl hf hg (persistenceNoisePath ht z σ w) (off (y w) bad)
    have same : x w=y w := by ext t : 1;exact congrArg (fun q : Path T => q t) eq
    change x w∈A at hw
    change y w∈A
    rwa [←same]

def persistenceOverflowSet {T : ℝ} (g : ℝ → E → E) (R : ℝ) : Set (Path T) :=
  {y | ∃ t : Icc 0 T,R<‖g t (y t)‖}

theorem isOpen_persistenceOverflowSet {T : ℝ} {g : ℝ → E → E} (cg : Continuous (uncurry g)) (R : ℝ) :
    IsOpen (persistenceOverflowSet (T:=T) g R) := by
  rw [show persistenceOverflowSet (T:=T) g R=⋃ t : Icc 0 T,{y : Path T | R<‖g t (y t)‖} by ext; simp [persistenceOverflowSet]]
  exact isOpen_iUnion fun t => isOpen_lt continuous_const
    ((cg.comp (continuous_const.prodMk (show Continuous (fun y : Path T => y t) by fun_prop))).norm)

theorem persistence_exact_clipped_first_overflow (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D H T : ℝ} (hD : 0≤D) (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D)
    (s η R : ℝ) (he : 0≤η) (hH : 0≤H) (hT : 0≤T) (hR : 0≤R) (z : E)
    (A : Set (Path T)) (ma : MeasurableSet A) :
    let F := persistenceForce π₀ hD hm s H η hH z
    let g := fun r x => (1+η) • posteriorMean π₀ (s+r) x-F r
    let P := persistenceWeakLaw hT (persistenceExactField π₀ hD hm s η T he) z (sqrt (2*η))
    let Q := persistencePR π₀ hD hm s H η R T hH hR hT z
    P A≤Q A+Q (persistenceOverflowSet g R) := by
  intro F g P Q
  have cp := (contDiff_posteriorMean_joint π₀).continuous
  have cg : Continuous (uncurry g) := ((cp.comp ((continuous_const.add continuous_fst).prodMk continuous_snd)).const_smul
    (1+η)).sub ((continuous_persistenceForce π₀ hD hm s H η hH z).comp continuous_fst)
  apply persistenceLaw_event_of_agreement hT _ _ _ _ _ _ ma (isOpen_persistenceOverflowSet cg R).measurableSet
  intro y good t
  have low : ‖g t (y t)‖≤R := le_of_not_gt (fun b => good ⟨t,b⟩)
  have eq := windowClip_overflow hR (g t (y t))
  rw [max_eq_right (sub_nonpos.mpr low),norm_eq_zero,sub_eq_zero] at eq
  change (1+η) • posteriorMean π₀ (s+t) (y t)-η • y t=F t-η • y t+windowClip R (g t (y t))
  rw [←eq];dsimp [g];abel

end SqrtDiffusion.November
