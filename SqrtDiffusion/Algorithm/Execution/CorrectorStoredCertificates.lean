import SqrtDiffusion.Algorithm.Execution.CorrectorCoarseNearby

/-! Source AE certificates at literal selected values and the actual integrated correction. -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open Set MeasureTheory Predictor
variable {ι : Type*} [Fintype ι] {J : ℕ}
variable (hJ : 2 ≤ J) (s h : ℝ) (m : EuclideanSpace ℝ ι)
variable (values : CoarseArray J ι) (hh : 0 < h)
include hh

/-- The global AE correction bound holds on each closed polynomial extension. -/
theorem coarseStoredPanelCorrection_norm_bound {M u : ℝ} (i : Fin J)
    (hu : u ∈ directCoarsePanel J s h i)
    (hOmega : ∀ᵐ t ∂volume.restrict (Icc s (s+h)),
      ‖coarseStoredDerivative hJ s h m (some values) t - Real.exp (t-s) • m‖ ≤ M) :
    ‖lobattoInterpolate hJ (directCoarseEndpoint J s h i.castSucc)
      (directCoarseEndpoint J s h i.succ) (values i) u‖ ≤ M := by
  have hlo : s ≤ directCoarseEndpoint J s h i.castSucc := by
    have hb := (directCoarseEndpoint_strictMono J s hh).monotone (Fin.zero_le i.castSucc)
    simp only [directCoarseEndpoint_zero] at hb
    linarith [directCoarseStartup_pos J hh]
  have hhi : directCoarseEndpoint J s h i.succ ≤ s+h := by
    simpa only [directCoarseEndpoint_last] using
      (directCoarseEndpoint_strictMono J s hh).monotone (Fin.le_last i.succ)
  have hsub : directCoarsePanel J s h i ⊆ Icc s (s+h) :=
    fun _ hx => ⟨hlo.trans hx.1,hx.2.trans hhi⟩
  have hl := ae_restrict_of_ae_restrict_of_subset hsub hOmega
  have he := coarseStoredCorrection_ae_eq_panel hJ s h m hh values i
  have hp : ∀ᵐ t ∂volume.restrict (directCoarsePanel J s h i),
      ‖lobattoInterpolate hJ (directCoarseEndpoint J s h i.castSucc)
        (directCoarseEndpoint J s h i.succ) (values i) t‖ ≤ M := by
    filter_upwards [hl,he] with t ht heq
    rwa [heq] at ht
  exact norm_le_on_Icc_of_ae_bound (sub_pos.mp (directCoarsePanel_width_pos J s hh i))
    (continuous_lobattoInterpolate hJ _ _ (values i)).continuousOn hp u hu

/-- The literal selected correction inherits the norm certificate, including startup and final time. -/
theorem coarseStoredCorrection_norm_bound {M u : ℝ} (hu : u ∈ Icc s (s+h))
    (hOmega : ∀ᵐ t ∂volume.restrict (Icc s (s+h)),
      ‖coarseStoredDerivative hJ s h m (some values) t - Real.exp (t-s) • m‖ ≤ M) :
    ‖coarseStoredDerivative hJ s h m (some values) u - Real.exp (u-s) • m‖ ≤ M := by
  let i0 : Fin J := ⟨0,by omega⟩
  have hM : 0 ≤ M := (norm_nonneg _).trans
    (coarseStoredPanelCorrection_norm_bound hJ s h m values hh i0
      ⟨le_rfl,(sub_pos.mp (directCoarsePanel_width_pos J s hh i0)).le⟩ hOmega)
  by_cases hs : u < s+directCoarseStartup J h
  · rw [coarseStoredDerivative_before_startup hJ s hh m values hs,sub_self,norm_zero]
    exact hM
  · obtain ⟨i,hi,heq⟩ := coarseStoredDerivative_exists_panel hJ s hh m values
      ⟨le_of_not_gt hs,hu.2⟩
    rw [heq]
    simpa only [coarseStoredPanelDerivative,add_sub_cancel_left] using
      coarseStoredPanelCorrection_norm_bound hJ s h m values hh i hi hOmega

/-- The actual integrated correction is bounded by Omega times elapsed time, without a nodal loss. -/
theorem coarseStoredCorrection_primitive_bound (z : EuclideanSpace ℝ ι)
    {M u : ℝ} (hu : u ∈ Icc s (s+h))
    (hOmega : ∀ᵐ t ∂volume.restrict (Icc s (s+h)),
      ‖coarseStoredDerivative hJ s h m (some values) t - Real.exp (t-s) • m‖ ≤ M) :
    ‖coarseStoredEval hJ s h z m (some values) u - directEulerCurve s z m u‖ ≤ M*(u-s) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans
    (coarseStoredCorrection_norm_bound hJ s h m values hh hu hOmega)
  simp only [coarseStoredEval,add_sub_cancel_left]
  by_cases hs : u ≤ s+directCoarseStartup J h
  · rw [directCoarseNodalIntegral_of_le_startup hJ s hh values hs,norm_zero]
    exact mul_nonneg hM (sub_nonneg.mpr hu.1)
  · obtain ⟨i,hi,_⟩ := coarseStoredDerivative_exists_panel hJ s hh m values
      ⟨(lt_of_not_ge hs).le,hu.2⟩
    obtain ⟨N,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : J ≠ 0)
    apply norm_directCoarseNodalIntegral_le_of_bound (by omega : 0<N) s hh values i
      (fun k _ t ht => coarseStoredPanelCorrection_norm_bound hJ s h m values hh k ht hOmega) hi

variable (z : EuclideanSpace ℝ ι)
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hprior : MemLp id 2 prior)
include hprior

/-- The continuous Euler residual extends the AE certificate throughout the closed startup interval.
At its right endpoint this is the Euler side, not an assertion about selected derivative continuity. -/
theorem coarseStoredStartup_residual_bound_at {epsilon u : ℝ}
    (hu : u ∈ Icc s (s+directCoarseStartup J h))
    (hres : ∀ᵐ t ∂volume.restrict (Icc s (s+h)),
      ‖coarseStoredDerivative hJ s h m (some values) t -
        Channel.posteriorMean prior t (coarseStoredEval hJ s h z m (some values) t)‖ ≤ epsilon) :
    ‖Real.exp (u-s) • m -
      Channel.posteriorMean prior u (coarseStoredEval hJ s h z m (some values) u)‖ ≤ epsilon := by
  let c := s+directCoarseStartup J h
  have hc : s<c := by dsimp [c]; linarith [directCoarseStartup_pos J hh]
  have hcend : c≤s+h := by dsimp [c]; linarith [directCoarseStartup_le_half hJ hh]
  have hsub : Icc s c ⊆ Icc s (s+h) := fun _ ht => ⟨ht.1,ht.2.trans hcend⟩
  have hl := ae_restrict_of_ae_restrict_of_subset hsub hres
  have hb : ∀ᵐ t ∂volume.restrict (Icc s c),
      ‖Real.exp (t-s) • m -
        Channel.posteriorMean prior t (coarseStoredEval hJ s h z m (some values) t)‖ ≤ epsilon := by
    filter_upwards [hl,ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae (volume.ae_ne c)] with t ht htc hne
    have he := coarseStoredDerivative_before_startup hJ s hh m values
      (show t<s+directCoarseStartup J h from lt_of_le_of_ne htc.2 hne)
    simpa only [he] using ht
  exact norm_le_on_Icc_of_ae_bound hc
    (((Real.continuous_exp.comp (continuous_id.sub continuous_const)).smul continuous_const).sub
      (continuous_coarseStoredPosterior hJ s h z m prior hprior values)).continuousOn hb u hu

/-- The residual bound holds for the actual selected derivative at every physical time. -/
theorem coarseStoredDerivative_residual_bound {epsilon u : ℝ} (hu : u ∈ Icc s (s+h))
    (hres : ∀ᵐ t ∂volume.restrict (Icc s (s+h)),
      ‖coarseStoredDerivative hJ s h m (some values) t -
        Channel.posteriorMean prior t (coarseStoredEval hJ s h z m (some values) t)‖ ≤ epsilon) :
    ‖coarseStoredDerivative hJ s h m (some values) u -
      Channel.posteriorMean prior u (coarseStoredEval hJ s h z m (some values) u)‖ ≤ epsilon := by
  by_cases hs : u<s+directCoarseStartup J h
  · rw [coarseStoredDerivative_before_startup hJ s hh m values hs]
    exact coarseStoredStartup_residual_bound_at hJ s h m values hh z prior hprior ⟨hu.1,hs.le⟩ hres
  · obtain ⟨i,hi,heq⟩ := coarseStoredDerivative_exists_panel hJ s hh m values
      ⟨le_of_not_gt hs,hu.2⟩
    rw [heq]
    exact coarseStoredPanel_residual_bound hJ s h z m prior hprior values hh i hi hres

end SqrtDiffusion.Algorithm.Execution
