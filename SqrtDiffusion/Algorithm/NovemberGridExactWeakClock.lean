import SqrtDiffusion.Algorithm.NovemberGridLocalScoreClock
import SqrtDiffusion.Diffusion.FilteredCanonicalEndpoint
import SqrtDiffusion.Diffusion.WeakAdditiveSolution

/-! A filtration-aware weak witness for the actual conditional reverse path, on the
relative clock of the physical corrector. Brownianity (including future independence),
adaptedness, the all-time drift equation, and the whole law are separate checks. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Algorithm.V3Sampler
open scoped ENNReal
namespace SqrtDiffusion.NovemberGridPadding.SinglePath
variable {ι : Type*} [Fintype ι]
local notation "V" => EuclideanSpace ℝ ι

/-- Translation between arbitrary physical and relative subintervals, in particular
between the future intervals at a deterministic cutoff. -/
def clockBetween (s : ℝ) {a b c d : ℝ} (hc : c=s+a) (hd : d=s+b) : C(Icc a b,Icc c d) where
  toFun t := ⟨s+t,by rw [hc]; exact add_le_add_right t.2.1 s, by rw [hd]; exact add_le_add_right t.2.2 s⟩
  continuous_toFun := (continuous_const.add continuous_subtype_val).subtype_mk _

def pathBetween {Y : Type*} [TopologicalSpace Y] (s : ℝ) {a b c d : ℝ}
    (hc : c=s+a) (hd : d=s+b) (w : ForcingPath c d Y) : ForcingPath a b Y := w.comp (clockBetween s hc hd)

/-- Spatial Brownian path law is invariant under simultaneous translation of the
interval and coordinate; derived from the normalized scalar Wiener construction. -/
theorem vectorPathLaw_clockBetween (s : ℝ) {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hc : c=s+a) (hd : d=s+b) :
    (vectorPathLaw hcd ι).map (pathBetween (Y := V) s hc hd) = vectorPathLaw hab ι := by
  have hY : Measurable (pathBetween (Y := V) s hc hd) := (ContinuousMap.continuous_precomp _).measurable
  have hR : Measurable (pathBetween (Y := ℝ) s hc hd) := (ContinuousMap.continuous_precomp _).measurable
  have hf : Measurable (fun w : ι → ScalarPath c d => fun i => pathBetween (Y := ℝ) s hc hd (w i)) :=
    Measurable.of_eval fun i => hR.comp (measurable_pi_apply i)
  have hscalar : (scalarPathLaw hcd).map (pathBetween (Y := ℝ) s hc hd) = scalarPathLaw hab := by
    unfold scalarPathLaw; rw [Measure.map_map hR (measurable_timeScaledPath hcd)]
    congr 1; funext w; apply ContinuousMap.ext; intro t
    change Real.sqrt (d-c)* w (normalizeTime hcd (clockBetween s hc hd t)) = Real.sqrt (b-a)*w (normalizeTime hab t)
    have hw : d-c=b-a := by rw [hc,hd]; ring
    have hn : normalizeTime hcd (clockBetween s hc hd t) = normalizeTime hab t := by
      apply Subtype.ext
      change (s+t.val-c)/(d-c)=(t.val-a)/(b-a)
      rw [hw,hc]; ring
    rw [hw,hn]
  unfold vectorPathLaw
  rw [Measure.map_map hY measurable_assemblePath]
  calc
    _ = ((Measure.pi (fun _ : ι => scalarPathLaw hcd)).map
        (fun w i => pathBetween (Y := ℝ) s hc hd (w i))).map assemblePath := by
      rw [Measure.map_map measurable_assemblePath hf]; rfl
    _ = _ := by
      rw [Measure.pi_map_pi (fun _ : ι => hR.aemeasurable)]; simp only [hscalar]

/-- Keep the actual absolute Brownian history at the reindexed local time. -/
def localExactFiltration (s h : ℝ) (hh : 0≤h) :
    Filtration (Icc 0 h) (inferInstance : MeasurableSpace (Unit × VectorPath s (s+h) ι)) where
  seq t := brownianHistoryFiltration (show s ≤ s+h by linarith) (localScoreClock s h t)
  mono' i j hij := (brownianHistoryFiltration _).mono (show (localScoreClock s h i) ≤ localScoreClock s h j from add_le_add_right (show i.val ≤ j.val from hij) s)
  le' t := (brownianHistoryFiltration _).le _

def localExactBase (s h : ℝ) (hh : 0 ≤ h) : Measure (Unit × VectorPath s (s+h) ι) :=
  (Measure.dirac ()).prod (vectorPathLaw (show s ≤ s+h by linarith) ι)

instance (s h : ℝ) (hh : 0 ≤ h) : IsProbabilityMeasure (localExactBase (ι := ι) s h hh) := by
  unfold localExactBase; infer_instance

/-- The translated driver is genuinely Brownian relative to the translated *entire*
past: the restricted independent future-law property is transported at every cut. -/
theorem localExactDriver_brownian (s h : ℝ) (hh : 0 ≤ h) :
    IsFilteredBrownianPath hh (localExactFiltration (ι := ι) s h hh) (localExactBase s h hh)
      (fun p => localScorePath s h p.2) := by
  have hab : s ≤ s+h := by linarith
  have B := isFilteredBrownianPath_canonical (ι := ι) hab (Measure.dirac ())
  refine ⟨inferInstance,(measurable_localScorePath s h).comp measurable_snd,
     fun t => B.adapted (localScoreClock s h t),?_,?_⟩
  · have H : ∀ᵐ p ∂localExactBase (ι := ι) s h hh, p.2 ⟨s,le_rfl,hab⟩ = 0 := B.initial
    filter_upwards [H] with p hp
    change p.2 (localScoreClock s h ⟨0,le_rfl,hh⟩)=0
    have e : localScoreClock s h ⟨0,le_rfl,hh⟩ = ⟨s,le_rfl,hab⟩ := Subtype.ext (add_zero s)
    rw [e,hp]
  · intro t E hE
    let q := localScoreClock s h t
    let f := pathBetween (Y := V) s (show (q:ℝ)=s+t by rfl) (show s+h=s+h by rfl)
    have hf : Measurable f := (ContinuousMap.continuous_precomp _).measurable
    have H := B.future q E hE
    have H' := congrArg (fun μ => Measure.map f μ) H
    rw [Measure.map_map (f := fun p : Unit × VectorPath s (s+h) ι => vectorFuture q.2.1 q.2.2 p.2) hf ((measurable_vectorFuture q.2.1 q.2.2).comp measurable_snd),
      Measure.map_smul _ hf.aemeasurable] at H'
    have ht : (vectorPathLaw q.2.2 ι).map f = vectorPathLaw t.2.2 ι :=
      vectorPathLaw_clockBetween s t.2.2 q.2.2 rfl rfl
    rw [ht] at H'
    exact H'

/-- Actual conditional reverse solution driven by the physical Brownian coordinate,
read with its time origin at the selected site's time `s`. -/
def localExactState (prior : Measure V) [IsProbabilityMeasure prior] {C eta s h : ℝ} (hC : 0 ≤ C)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal C)
    (heta : 0 ≤ eta) (hh : 0 ≤ h) (z : V) (p : Unit × VectorPath s (s+h) ι) : VectorPath 0 h ι :=
  localScorePath s h (reverseSolutionPath prior hC hm heta (le_add_of_nonneg_right hh) (z,p.2))

theorem measurable_localExactState (prior : Measure V) [IsProbabilityMeasure prior] {C eta s h : ℝ} (hC : 0 ≤ C)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal C)
    (heta : 0 ≤ eta) (hh : 0 ≤ h) (z : V) : Measurable (localExactState (s := s) prior hC hm heta hh z) :=
  (measurable_localScorePath _ _).comp ((measurable_reverseSolutionPath prior hC hm heta _).comp
    (measurable_const.prodMk measurable_snd))

theorem localExactState_law (prior : Measure V) [IsProbabilityMeasure prior] {C eta s h : ℝ} (hC : 0 ≤ C)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal C)
    (heta : 0 ≤ eta) (hh : 0 ≤ h) (z : V) :
    (localExactBase (ι := ι) s h hh).map (localExactState prior hC hm heta hh z) =
    localExactScoreLaw (s := s) prior hC hm heta hh z := by
  have hab : s ≤ s+h := by linarith
  let F := fun w : VectorPath s (s+h) ι => reverseSolutionPath prior hC hm heta hab (z,w)
  have hF : Measurable F := (measurable_reverseSolutionPath prior hC hm heta hab).comp
    (measurable_const.prodMk measurable_id)
  have hS : (localExactBase (ι := ι) s h hh).map Prod.snd = vectorPathLaw hab ι := Measure.snd_prod
  unfold localExactScoreLaw; rw [reversePathKernel_apply]
  change (localExactBase s h hh).map ((localScorePath s h ∘ F) ∘ Prod.snd) = _
  rw [← Measure.map_map ((measurable_localScorePath s h).comp hF) measurable_snd, hS,
    Measure.map_map (measurable_localScorePath s h) hF]

theorem localExactState_isWeak (prior : Measure V) [IsProbabilityMeasure prior] {C eta s h : ℝ} (hC : 0 ≤ C)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal C)
    (heta : 0 ≤ eta) (hh : 0 ≤ h) (z : V) :
    IsWeakAdditiveSolution hh eta z (fun u y => reverseDrift prior eta (s+u) y)
      (localExactFiltration s h hh) (localExactBase s h hh) (fun p => localScorePath s h p.2)
      (localExactState prior hC hm heta hh z) := by
  have hab : s ≤ s+h := by linarith
  refine ⟨localExactDriver_brownian s h hh,measurable_localExactState prior hC hm heta hh z,?_,?_,?_⟩
  · intro t
    exact stronglyAdapted_reverseHistoryValue prior hC hm heta hab (fun _ : Unit => z)
      measurable_const (localScoreClock s h t)
  · apply Filter.Eventually.of_forall; intro p
    have hc := continuous_reverseDrift_joint prior (memLp_prior_of_nn_moment prior hm) eta
    exact (hc.comp ((continuous_const.add continuous_id).prodMk
      (forcingExtension hh (localExactState prior hC hm heta hh z p)).continuous)).intervalIntegrable _ _
  · have hzero : ∀ᵐ p ∂localExactBase (ι := ι) s h hh, p.2 ⟨s,le_rfl,hab⟩ = 0 :=
      (isFilteredBrownianPath_canonical (ι := ι) hab (Measure.dirac ())).initial
    filter_upwards [hzero] with p hp
    intro t
    let w := reverseSolutionPath prior hC hm heta hab (z,p.2)
    let f := fun v => reverseDrift prior eta v (forcingExtension hab w v)
    have H := reverseSolutionPath_equation prior hC hm heta hab (z,p.2) (localScoreClock s h t)
    simp only [hp,sub_zero] at H
    have he : (∫ u in (0:ℝ)..(t:ℝ), reverseDrift prior eta (s+u)
        (forcingExtension hh (localExactState prior hC hm heta hh z p) u)) = ∫ v in s..(s+t),f v := by
      calc
        _ = ∫ u in (0:ℝ)..(t:ℝ),f (s+u) := by
          apply intervalIntegral.integral_congr_Ioo_of_le t.2.1
          intro u hu
          have hu' : u ∈ Icc (0:ℝ) h := ⟨hu.1.le,hu.2.le.trans t.2.2⟩
          have hs' : s+u ∈ Icc s (s+h) := (localScoreClock s h ⟨u,hu'⟩).2
          simp only [f,forcingExtension_of_mem hh _ hu',forcingExtension_of_mem hab _ hs']
          rfl
        _ = _ := by simpa only [add_zero] using intervalIntegral.integral_comp_add_left (a := 0) (b := (t:ℝ)) f s
    rw [he]
    exact H

end SqrtDiffusion.NovemberGridPadding.SinglePath
