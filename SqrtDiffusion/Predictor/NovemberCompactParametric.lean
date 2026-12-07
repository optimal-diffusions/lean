import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Order.Compact

/-! A fixed compact integration segment permits local C¹ propagation
for the actual Picard recursion without a global domination hypothesis. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace SqrtDiffusion.Predictor.NovemberCausal
variable {W G : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [ProperSpace W]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

omit [NormedSpace ℝ W] [ProperSpace W] in
private theorem exists_open_tube (w : W) (O : Set (W × ℝ)) (hO : IsOpen O)
    (h : ∀ r ∈ Icc (0:ℝ) 1, (w,r) ∈ O) :
    ∃ U : Set W, IsOpen U ∧ w ∈ U ∧ U ×ˢ Icc (0:ℝ) 1 ⊆ O := by
  have hS : ({w} : Set W) ×ˢ Icc (0:ℝ) 1 ⊆ O := by
    rintro ⟨x,r⟩ ⟨hx,hr⟩
    have hx' : x = w := mem_singleton_iff.mp hx
    subst x
    exact h r hr
  have hN := hO.mem_nhdsSet.mpr hS
  rw [isCompact_singleton.nhdsSet_prod_eq isCompact_Icc,nhdsSet_singleton] at hN
  obtain ⟨V,hV,K,hK,hProd⟩ := Filter.mem_prod_iff.mp hN
  obtain ⟨U,hUV,hU,hUW⟩ := mem_nhds_iff.mp hV
  have hIK : Icc (0:ℝ) 1 ⊆ K := subset_of_mem_nhdsSet hK
  exact ⟨U,hU,hUW,(Set.prod_mono hUV hIK).trans hProd⟩

omit [NormedSpace ℝ W] [CompleteSpace G] in
/-- Continuity of a compact-segment integral from joint continuity on a
product patch, using a local compact majorant. -/
theorem continuousAt_compact_parametricIntegral (g : W × ℝ → G) (w : W)
    (U : Set W) (hU : IsOpen U) (hw : w ∈ U)
    (hg : ContinuousOn g (U ×ˢ Icc (0:ℝ) 1)) :
    ContinuousAt (fun x => ∫ r in (0:ℝ)..1, g (x,r)) w := by
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hw)
  let V := Metric.closedBall w (ε/2)
  have hVU : V ⊆ U := (Metric.closedBall_subset_ball (by linarith)).trans hBall
  have hV : V ∈ 𝓝 w := Metric.closedBall_mem_nhds _ (by positivity)
  have hK : IsCompact (V ×ˢ Icc (0:ℝ) 1) := (isCompact_closedBall _ _).prod isCompact_Icc
  obtain ⟨C,hC⟩ := hK.bddAbove_image (hg.norm.mono (Set.prod_mono hVU le_rfl))
  have hI (x : W) (hx : x ∈ U) : IntervalIntegrable (fun r => g (x,r)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
    exact hg.comp (continuous_const.prodMk continuous_id).continuousOn (fun r hr => ⟨hx,hr⟩)
  apply intervalIntegral.continuousAt_of_dominated_interval (F := fun x r => g (x,r))
    (bound := fun _ => C)
  · filter_upwards [hU.mem_nhds hw] with x hx
    rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)]
    exact (hI x hx).1.aestronglyMeasurable
  · filter_upwards [hV] with x hx
    apply ae_of_all
    intro r hr
    rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hr
    exact hC ⟨(x,r),⟨hx,hr.1.le,hr.2⟩,rfl⟩
  · exact intervalIntegrable_const
  · apply ae_of_all
    intro r hr
    rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hr
    exact ((hg.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun x hx => ⟨hx,hr.1.le,hr.2⟩)) w hw).continuousAt (hU.mem_nhds hw)

def compactParametricPartial (g : W × ℝ → G) (q : W × ℝ) : W →L[ℝ] G :=
  (fderiv ℝ g q).comp (ContinuousLinearMap.inl ℝ W ℝ)

omit [CompleteSpace G] [ProperSpace W] in
/-- C¹ at every point of the fiber gives a common open tube where the
partial derivative is continuous and is the actual derivative. -/
theorem compactParametric_derivative_tube (g : W × ℝ → G) (w : W)
    (h : ∀ r ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 g (w,r)) :
    ∃ U : Set W, IsOpen U ∧ w ∈ U ∧
      ContinuousOn g (U ×ˢ Icc (0:ℝ) 1) ∧
      ContinuousOn (compactParametricPartial g) (U ×ˢ Icc (0:ℝ) 1) ∧
      (∀ x ∈ U, ∀ r ∈ Icc (0:ℝ) 1,
        HasFDerivAt (fun y => g (y,r)) (compactParametricPartial g (x,r)) x) := by
  let O : Set (W × ℝ) := {q | ContDiffAt ℝ 1 g q}
  have hO : IsOpen O := by
    apply isOpen_iff_mem_nhds.mpr
    intro q hq
    change ContDiffAt ℝ 1 g q at hq
    exact hq.eventually (by norm_num)
  obtain ⟨U,hU,hw,hTube⟩ := exists_open_tube w O hO h
  have hSmooth : ContDiffOn ℝ 1 g O := by
    intro q hq
    change ContDiffAt ℝ 1 g q at hq
    exact hq.contDiffWithinAt
  have hD : ContinuousOn (fderiv ℝ g) O :=
    hSmooth.continuousOn_fderiv_of_isOpen hO le_rfl
  let D := ContinuousLinearMap.compL ℝ W (W × ℝ) G
  have hcont : Continuous (fun q : (W × ℝ →L[ℝ] G) =>
        q.comp (ContinuousLinearMap.inl ℝ W ℝ)) := by
    exact D.continuous.clm_apply continuous_const
  refine ⟨U,hU,hw,hSmooth.continuousOn.mono hTube,(hcont.comp_continuousOn hD).mono hTube,?_⟩
  intro x hx r hr
  have hk : ContDiffAt ℝ 1 g (x,r) := hTube ⟨hx,hr⟩
  have hpair : HasFDerivAt (fun y : W => (y,r)) (ContinuousLinearMap.inl ℝ W ℝ) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const r x)
  exact (hk.differentiableAt one_ne_zero).hasFDerivAt.comp x hpair

omit [CompleteSpace G] in
/-- Differentiation under the fixed interval gives joint C¹ in the free
parameters. Its local majorant never enters a quantitative bound. -/
theorem contDiffAt_compact_parametricIntegral (g : W × ℝ → G) (w : W)
    (h : ∀ r ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 g (w,r)) :
    ContDiffAt ℝ 1 (fun x => ∫ r in (0:ℝ)..1, g (x,r)) w := by
  obtain ⟨U,hU,hw,hg,hJ,hD⟩ := compactParametric_derivative_tube g w h
  let J := compactParametricPartial g
  let R := volume.restrict (Ioc (0:ℝ) 1)
  have hInt (x : W) (hx : x ∈ U) :
      IntervalIntegrable (fun r => g (x,r)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
    exact hg.comp (continuous_const.prodMk continuous_id).continuousOn (fun r hr => ⟨hx,hr⟩)
  have hIntJ (x : W) (hx : x ∈ U) :
      IntervalIntegrable (fun r => J (x,r)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
    exact hJ.comp (continuous_const.prodMk continuous_id).continuousOn (fun r hr => ⟨hx,hr⟩)
  have hJC : ContDiffAt ℝ 0 (fun x => ∫ r in (0:ℝ)..1, J (x,r)) w := by
    refine contDiffAt_zero.mpr ⟨U,hU.mem_nhds hw,?_⟩
    intro x hx
    exact (continuousAt_compact_parametricIntegral J x U hU hx hJ).continuousWithinAt
  apply contDiffAt_succ_iff_hasFDerivAt (n := 0) |>.2
  refine ⟨_,⟨U,hU.mem_nhds hw,?_⟩,hJC⟩
  intro x hx
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  let V := Metric.closedBall x (ε/2)
  have hVU : V ⊆ U := (Metric.closedBall_subset_ball (by linarith)).trans hBall
  have hV : V ∈ 𝓝 x := Metric.closedBall_mem_nhds _ (by positivity)
  have hK : IsCompact (V ×ˢ Icc (0:ℝ) 1) := (isCompact_closedBall _ _).prod isCompact_Icc
  obtain ⟨C,hC⟩ := hK.bddAbove_image (hJ.norm.mono (Set.prod_mono hVU le_rfl))
  have hM : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (fun r => g (y,r)) R := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (hInt y hy).1.aestronglyMeasurable
  have hDom : ∀ᵐ r ∂R, ∀ y ∈ V, ‖J (y,r)‖ ≤ C := by
    rw [show R = volume.restrict (Ioc (0:ℝ) 1) from rfl,ae_restrict_iff' measurableSet_Ioc]
    exact ae_of_all _ (fun r hr y hy => hC ⟨(y,r),⟨hy,hr.1.le,hr.2⟩,rfl⟩)
  have hDiff : ∀ᵐ r ∂R, ∀ y ∈ V,
      HasFDerivAt (fun y => g (y,r)) (J (y,r)) y := by
    rw [show R = volume.restrict (Ioc (0:ℝ) 1) from rfl,ae_restrict_iff' measurableSet_Ioc]
    exact ae_of_all _ (fun r hr y hy => hD y (hVU hy) r ⟨hr.1.le,hr.2⟩)
  have hh := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y r => g (y,r)) (F' := fun y r => J (y,r))
    hV hM (hInt x hx).1 (hIntJ x hx).1.aestronglyMeasurable hDom (integrable_const C) hDiff
  simpa only [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)] using hh

end SqrtDiffusion.Predictor.NovemberCausal
