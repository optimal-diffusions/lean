import SqrtDiffusion.Algorithm.NovemberGridExactScoreBound

/-! Identify the conditional reverse-path MSE on the physical corrector clock `[0,h]`
with the actual interior-time conditional row on `[s,s+h]` that the global tower sums. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Algorithm.V3Sampler
open scoped ENNReal
namespace SqrtDiffusion.NovemberGridPadding.SinglePath
variable {ι : Type*} [Fintype ι]
local notation "V" => EuclideanSpace ℝ ι

/-- Clock translation only: paths are not restarted, rescaled, or spatially recentered. -/
def localScoreClock (s h : ℝ) : C(Icc 0 h,Icc s (s+h)) where
  toFun u := ⟨s + u, by simpa using u.2.1, add_le_add_right u.2.2 s⟩
  continuous_toFun := (continuous_const.add continuous_subtype_val).subtype_mk _

def localScorePath (s h : ℝ) (w : VectorPath s (s+h) ι) : VectorPath 0 h ι :=
  w.comp (localScoreClock s h)

theorem measurable_localScorePath (s h : ℝ) : Measurable (localScorePath (ι := ι) s h) :=
  (ContinuousMap.continuous_precomp (localScoreClock s h)).measurable

theorem reversePathKernel_eval_interior (prior : Measure V) [IsProbabilityMeasure prior]
    {C eta s e t : ℝ} (hC : 0 ≤ C)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal C)
    (heta : 0 ≤ eta) (hst : s ≤ t) (hte : t ≤ e) (z : V) :
    (reversePathKernel prior hC hm heta (hst.trans hte) z).map (fun w => w ⟨t,hst,hte⟩) =
    reverseTransitionKernel prior hC hm heta hst z := by
  let f := fun w : VectorPath s t ι => reverseSolutionPath prior hC hm heta hst (z,w) ⟨t,hst,le_rfl⟩
  have hf : Measurable f := (measurable_reverseSolutionPath_eval prior hC hm heta hst _).comp
    (measurable_const.prodMk measurable_id)
  have hz : Measurable (fun w : VectorPath s e ι => reverseSolutionPath prior hC hm heta (hst.trans hte) (z,w)) :=
    (measurable_reverseSolutionPath prior hC hm heta (hst.trans hte)).comp (measurable_const.prodMk measurable_id)
  rw [reversePathKernel_apply, Measure.map_map (ContinuousMap.measurable_eval _) hz,
    reverseTransitionKernel_apply]
  calc
    _ = ((vectorPathLaw (hst.trans hte) ι).map (vectorPast (a := s) hte)).map f := by
      rw [Measure.map_map hf (measurable_vectorPast hte)]
      congr 1; funext w
      exact reverseSolutionPath_cut_value prior hC hm heta hst hte z w
    _ = _ := by
      change (((vectorPathLaw (hst.trans hte) ι).map (forcingRestriction (a := s) le_rfl hte)).map f) = _
      rw [vectorPathLaw_prefix hte hst]

/-- The canonical exact reverse law presented on the local corrector clock. -/
def localExactScoreLaw (prior : Measure V) [IsProbabilityMeasure prior]
    {C eta s h : ℝ} (hC : 0 ≤ C)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal C)
    (heta : 0 ≤ eta) (hh : 0 ≤ h) (z : V) : Measure (VectorPath 0 h ι) :=
  (reversePathKernel prior hC hm heta (show s ≤ s+h by linarith) z).map (localScorePath s h)

instance (prior : Measure V) [IsProbabilityMeasure prior]
    {C eta s h : ℝ} (hC : 0 ≤ C)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal C)
    (heta : 0 ≤ eta) (hh : 0 ≤ h) (z : V) :
    IsProbabilityMeasure (localExactScoreLaw (s := s) prior hC hm heta hh z) := by
  unfold localExactScoreLaw
  infer_instance

/-- For every relative time **including both endpoints**, the exact local
path evaluates to the physical transition row at `s+u`. -/
theorem localExactScoreLaw_eval (prior : Measure V) [IsProbabilityMeasure prior]
    {C eta s h u b : ℝ} (hC : 0 ≤ C)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal C)
    (heta : 0 ≤ eta) (hh : 0 ≤ h) (hs : s+h ≤ b) (hu : u ∈ Icc 0 h) (z : V) :
    (localExactScoreLaw (s := s) prior hC hm heta hh z).map (fun w => forcingExtension hh w u) =
    panelTrAll prior hC hm heta b s (s+u,z) := by
  have hu₁ : s ≤ s+u := by linarith [hu.1]
  have hu₂ : s+u ≤ s+h := by linarith [hu.2]
  have he : (fun w : VectorPath 0 h ι => forcingExtension hh w u) = fun w => w ⟨u,hu⟩ :=
    funext fun w => forcingExtension_of_mem hh w hu
  rw [he, localExactScoreLaw, Measure.map_map (ContinuousMap.measurable_eval _) (measurable_localScorePath _ _),
    panelTrAll_eq prior hC hm heta hu₁ (hu₂.trans hs)]
  exact reversePathKernel_eval_interior prior hC hm heta hu₁ hu₂ z

/-- In precisely the form of the MSE input in `learnedClipped_implementedEndpoint_of_overflow`,
local exact score charge equals the physical conditional row without a factor of `h`. -/
theorem localExactScoreLaw_mse_eq_rowScore (prior : Measure V) [IsProbabilityMeasure prior]
    {C eta s h b : ℝ} (hC : 0 ≤ C)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal C)
    (heta : 0 ≤ eta) (hh : 0 ≤ h) (hs : s+h ≤ b) (z : V)
    {φ : ℝ × V → ℝ≥0∞} (hφ : Measurable φ) :
    (∫⁻ u in Icc (0:ℝ) h, ∫⁻ y,φ (s+u,y)
      ∂(localExactScoreLaw (s := s) prior hC hm heta hh z).map (fun w => forcingExtension hh w u)) =
    rowScore (panelTrAll prior hC hm heta b) φ s (s+h) z := by
  let Tr := panelTrAll prior hC hm heta b
  let : ∀ s',IsMarkovKernel (Tr s') := panelTrAll_markov_supplier prior hC hm heta
  let F := fun t => ∫⁻ y,φ (t,y) ∂Tr s (t,z)
  have HF : Measurable (fun q : (ℝ × V) × V => φ (q.1.1,q.2)) :=
    hφ.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hF : Measurable F := (HF.lintegral_kernel_prod_right' (κ := Tr s)).comp
    (measurable_id.prodMk measurable_const)
  let sh := fun u : ℝ => s+u
  have hsh : Measurable sh := measurable_const.add measurable_id
  have hpre : sh ⁻¹' Ioc s (s+h) = Ioc 0 h := by ext u; simp [sh]
  have hmap : (volume.restrict (Ioc (0:ℝ) h)).map sh = volume.restrict (Ioc s (s+h)) := by
    rw [← hpre, ← Measure.restrict_map hsh measurableSet_Ioc]
    change (Measure.map (s+·) volume).restrict _ = _
    rw [map_add_left_eq_self]
  calc
    _ = ∫⁻ u in Icc (0:ℝ) h,F (sh u) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      simp only [F,sh,Tr,localExactScoreLaw_eval prior hC hm heta hh hs hu z]
    _ = ∫⁻ u in Ioc (0:ℝ) h,F (sh u) := by rw [Measure.restrict_congr_set (μ := volume) Ioc_ae_eq_Icc]
    _ = ∫⁻ t in Ioc s (s+h),F t := by rw [← hmap,lintegral_map hF hsh]
    _ = _ := rfl

end SqrtDiffusion.NovemberGridPadding.SinglePath
