import SqrtDiffusion.Algorithm.Execution.CorrectorSelectedPanelBound
import SqrtDiffusion.Diffusion.ReverseDriftRegularity

/-! AE actual residual certificates bound the distinct sides of stored-panel joins. -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open Set MeasureTheory Predictor
variable {ι : Type*} [Fintype ι] {J : ℕ}
variable (hJ : 2 ≤ J) (s h : ℝ) (z m : EuclideanSpace ℝ ι)
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hprior : MemLp id 2 prior) (values : CoarseArray J ι)
include hprior

/-- Genuine prior second moment supplies the posterior continuity used at joins. -/
theorem continuous_coarseStoredPosterior :
    Continuous (fun u => Channel.posteriorMean prior u
      (coarseStoredEval hJ s h z m (some values) u)) := by
  have hc : Continuous (coarseStoredEval hJ s h z m (some values)) := by
    change Continuous (correctorStoredEval hJ s h z m (Sum.inr (some values)))
    exact continuous_correctorStoredEval hJ s h z m (Sum.inr (some values))
  exact (Diffusion.continuous_posteriorMean_joint prior hprior).comp
    (continuous_id.prodMk hc)

/-- Every local polynomial derivative inherits the AE residual bound at both endpoints. -/
theorem coarseStoredPanel_residual_bound (hh : 0 < h) {epsilon u : ℝ}
    (i : Fin J) (hu : u ∈ directCoarsePanel J s h i)
    (hres : ∀ᵐ x ∂volume.restrict (Icc s (s+h)),
      ‖coarseStoredDerivative hJ s h m (some values) x -
        Channel.posteriorMean prior x (coarseStoredEval hJ s h z m (some values) x)‖ ≤ epsilon) :
    ‖coarseStoredPanelDerivative hJ s (h := h) m values i u -
      Channel.posteriorMean prior u (coarseStoredEval hJ s h z m (some values) u)‖ ≤ epsilon := by
  have hlo : s ≤ directCoarseEndpoint J s h i.castSucc := by
    have hb := (directCoarseEndpoint_strictMono J s hh).monotone (Fin.zero_le i.castSucc)
    simp only [directCoarseEndpoint_zero] at hb
    linarith [directCoarseStartup_pos J hh]
  have hhi : directCoarseEndpoint J s h i.succ ≤ s+h := by
    simpa only [directCoarseEndpoint_last] using
      (directCoarseEndpoint_strictMono J s hh).monotone (Fin.le_last i.succ)
  have hsub : directCoarsePanel J s h i ⊆ Icc s (s+h) :=
    fun x hx => ⟨hlo.trans hx.1, hx.2.trans hhi⟩
  have hl := ae_restrict_of_ae_restrict_of_subset hsub hres
  have heq := coarseStoredCorrection_ae_eq_panel hJ s h m hh values i
  have hb : ∀ᵐ x ∂volume.restrict (directCoarsePanel J s h i),
      ‖coarseStoredPanelDerivative hJ s (h := h) m values i x -
        Channel.posteriorMean prior x (coarseStoredEval hJ s h z m (some values) x)‖ ≤ epsilon := by
    filter_upwards [hl, heq] with x hx he
    have hd : coarseStoredDerivative hJ s h m (some values) x =
        coarseStoredPanelDerivative hJ s (h := h) m values i x := by
      have he' := congrArg (fun w => w + Real.exp (x-s) • m) he
      rw [sub_add_cancel] at he'
      simpa only [coarseStoredPanelDerivative, add_comm] using he'
    simpa only [hd] using hx
  have hc : Continuous (fun x => coarseStoredPanelDerivative hJ s (h := h) m values i x) :=
    ((Real.continuous_exp.comp (continuous_id.sub continuous_const)).smul continuous_const).add
      (continuous_lobattoInterpolate hJ _ _ (values i))
  exact norm_le_on_Icc_of_ae_bound (sub_pos.mp (directCoarsePanel_width_pos J s hh i))
    (hc.sub (continuous_coarseStoredPosterior hJ s h z m prior hprior values)).continuousOn hb u hu

/-- The Euler startup derivative inherits the same residual bound at its right endpoint. -/
theorem coarseStoredStartup_residual_bound (hh : 0 < h) {epsilon : ℝ}
    (hres : ∀ᵐ x ∂volume.restrict (Icc s (s+h)),
      ‖coarseStoredDerivative hJ s h m (some values) x -
        Channel.posteriorMean prior x (coarseStoredEval hJ s h z m (some values) x)‖ ≤ epsilon) :
    let t := s + directCoarseStartup J h
    ‖Real.exp (t-s) • m -
      Channel.posteriorMean prior t (coarseStoredEval hJ s h z m (some values) t)‖ ≤ epsilon := by
  let t := s + directCoarseStartup J h
  have ht : s < t := by dsimp [t]; linarith [directCoarseStartup_pos J hh]
  have htend : t ≤ s+h := by dsimp [t]; linarith [directCoarseStartup_le_half hJ hh]
  have hsub : Icc s t ⊆ Icc s (s+h) := fun _ hx => ⟨hx.1, hx.2.trans htend⟩
  have hl := ae_restrict_of_ae_restrict_of_subset hsub hres
  have hb : ∀ᵐ x ∂volume.restrict (Icc s t),
      ‖Real.exp (x-s) • m -
        Channel.posteriorMean prior x (coarseStoredEval hJ s h z m (some values) x)‖ ≤ epsilon := by
    filter_upwards [hl, ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (volume.ae_ne t)] with x hx hxt hne
    have he := coarseStoredDerivative_before_startup hJ s hh m values
      (show x < s + directCoarseStartup J h from lt_of_le_of_ne hxt.2 hne)
    simpa only [he] using hx
  exact norm_le_on_Icc_of_ae_bound ht
    (((Real.continuous_exp.comp (continuous_id.sub continuous_const)).smul continuous_const).sub
      (continuous_coarseStoredPosterior hJ s h z m prior hprior values)).continuousOn hb t ⟨ht.le, le_rfl⟩

/-- Adjacent actual panel derivatives differ by at most twice the residual tolerance. -/
theorem coarseStoredPanel_jump_le (hh : 0 < h) {epsilon : ℝ}
    (i j : Fin J) (hij : j.val = i.val + 1)
    (hres : ∀ᵐ x ∂volume.restrict (Icc s (s+h)),
      ‖coarseStoredDerivative hJ s h m (some values) x -
        Channel.posteriorMean prior x (coarseStoredEval hJ s h z m (some values) x)‖ ≤ epsilon) :
    let t := directCoarseEndpoint J s h i.succ
    ‖coarseStoredPanelDerivative hJ s (h := h) m values i t -
      coarseStoredPanelDerivative hJ s (h := h) m values j t‖ ≤ 2 * epsilon := by
  let t := directCoarseEndpoint J s h i.succ
  have hi : t ∈ directCoarsePanel J s h i :=
    ⟨(sub_pos.mp (directCoarsePanel_width_pos J s hh i)).le, le_rfl⟩
  have hj : t ∈ directCoarsePanel J s h j := by
    rw [show t = directCoarseEndpoint J s h j.castSucc from directCoarsePanel_shared_endpoint J s h hij]
    exact ⟨le_rfl, (sub_pos.mp (directCoarsePanel_width_pos J s hh j)).le⟩
  have bi := coarseStoredPanel_residual_bound hJ s h z m prior hprior values hh i hi hres
  have bj := coarseStoredPanel_residual_bound hJ s h z m prior hprior values hh j hj hres
  let q := Channel.posteriorMean prior t (coarseStoredEval hJ s h z m (some values) t)
  calc
    _ = ‖(coarseStoredPanelDerivative hJ s (h := h) m values i t - q) -
      (coarseStoredPanelDerivative hJ s (h := h) m values j t - q)‖ := by congr 1; abel
    _ ≤ _ := norm_sub_le _ _
    _ ≤ 2 * epsilon := by dsimp [q]; linarith

/-- The startup/first-panel join obeys the same bound, without a fictitious startup polynomial. -/
theorem coarseStoredStartup_jump_le (hh : 0 < h) {epsilon : ℝ}
    (hres : ∀ᵐ x ∂volume.restrict (Icc s (s+h)),
      ‖coarseStoredDerivative hJ s h m (some values) x -
        Channel.posteriorMean prior x (coarseStoredEval hJ s h z m (some values) x)‖ ≤ epsilon) :
    let t := s + directCoarseStartup J h
    ‖Real.exp (t-s) • m -
      coarseStoredPanelDerivative hJ s (h := h) m values ⟨0, by omega⟩ t‖ ≤ 2 * epsilon := by
  let i : Fin J := ⟨0, by omega⟩
  let t := s + directCoarseStartup J h
  have hi : t ∈ directCoarsePanel J s h i := by
    have he : t = directCoarseEndpoint J s h i.castSucc := by simp [t, i]
    rw [he]
    exact ⟨le_rfl, (sub_pos.mp (directCoarsePanel_width_pos J s hh i)).le⟩
  have bl := coarseStoredStartup_residual_bound hJ s h z m prior hprior values hh hres
  have br := coarseStoredPanel_residual_bound hJ s h z m prior hprior values hh i hi hres
  let q := Channel.posteriorMean prior t (coarseStoredEval hJ s h z m (some values) t)
  calc
    _ = ‖(Real.exp (t-s) • m - q) -
      (coarseStoredPanelDerivative hJ s (h := h) m values i t - q)‖ := by congr 1; abel
    _ ≤ _ := norm_sub_le _ _
    _ ≤ 2 * epsilon := by dsimp [q]; linarith

end SqrtDiffusion.Algorithm.Execution
