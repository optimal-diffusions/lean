import SqrtDiffusion.November.DynkinDiagonal
import SqrtDiffusion.November.ReverseCompactDynkin
import Mathlib.Analysis.Calculus.ParametricIntegral

open MeasureTheory ProbabilityTheory Set Filter
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal Topology
noncomputable section
namespace SqrtDiffusion.November
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H]
local notation "E" => EuclideanSpace ℝ ι

def frozenDynkinGenerator (π₀ : Measure E) [IsFiniteMeasure π₀] (η : ℝ) (φ : ℝ × E → ℝ) (r : ℝ) (p : ℝ × E) : ℝ :=
  channelGenerator π₀ η p.1 (fun z ↦ φ (r,z)) p.2

/-- Deterministic differentiability and domination for evolving tests. -/
structure RegularDynkinTest (π₀ : Measure E) [IsProbabilityMeasure π₀] (η : ℝ) (φ d : ℝ × E → ℝ) : Prop where
  continuous_test : Continuous φ
  continuous_time : Continuous d
  time_derivative : ∀ r z, HasDerivAt (fun v ↦ φ (v,z)) (d (r,z)) r
  smooth_slice : ∀ r, ContDiff ℝ 2 (fun z ↦ φ (r,z))
  compact_slice : ∀ r, HasCompactSupport (fun z ↦ φ (r,z))
  continuous_frozen : Continuous (Function.uncurry (frozenDynkinGenerator π₀ η φ))
  test_bound : ∃ K : ℝ, ∀ p, ‖φ p‖ ≤ K
  time_bound : ∃ K : ℝ, ∀ p, ‖d p‖ ≤ K
  generator_bound : ∀ a b : ℝ, a≤b → ∃ K : ℝ, ∀ r u z, u ∈ Icc a b → ‖frozenDynkinGenerator π₀ η φ r (u,z)‖ ≤ K

theorem reverse_spacetime_increment_mean (π₀ : Measure E) [IsProbabilityMeasure π₀] {D η a b : ℝ}
    (hD : 0≤D) (hm : (∫⁻ z, ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D) (hη : 0≤η) (hab : a≤b)
    (x : H → E) (μ : Measure H) [IsProbabilityMeasure μ] (hx : Measurable x) (hx2 : MemLp x 2 μ)
    (φ d : ℝ × E → ℝ) (h : RegularDynkinTest π₀ η φ d) (s t : Icc a b) (hst : s≤t) :
    let L := fun p : ℝ × E ↦ d p+frozenDynkinGenerator π₀ η φ p.1 p
    let X := fun ω ↦ dynkinIncrement φ L hab s t (reverseHistoryPath π₀ hD hm hη hab x ω)
    let P := μ.prod (vectorPathLaw hab ι)
    Integrable X P ∧ (∫ ω, X ω ∂P)=0 := by
  intro L X P
  let Z := reverseHistoryExtendedValue π₀ hD hm hη hab x
  have mZ := measurable_reverseHistoryExtendedValue π₀ hD hm hη hab x hx
  have mt := measurable_reverseHistoryExtendedValue_fixed π₀ hD hm hη hab x hx
  have ct := continuous_reverseHistoryExtendedValue π₀ hD hm hη hab x
  let J := fun r u : ℝ ↦ ∫ ω, φ (r,Z u ω) ∂P
  let A := fun u : ℝ ↦ ∫ ω, d (u,Z u ω) ∂P
  let clip := fun u ↦ (projIcc a b hab u : ℝ)
  let g := frozenDynkinGenerator π₀ η φ
  let B := fun r u : ℝ ↦ ∫ ω, g r (clip u,Z u ω) ∂P
  have cc : Continuous clip := continuous_subtype_val.comp continuous_projIcc
  obtain ⟨K,hK⟩ := h.test_bound
  obtain ⟨N,hN⟩ := h.time_bound
  obtain ⟨Q,hQ⟩ := h.generator_bound a b hab
  have contExp (f : ℝ × E → ℝ) (cf : Continuous f) (C : ℝ) (bd : ∀ p, ‖f p‖≤C) :
      Continuous (fun u ↦ ∫ ω, f (u,Z u ω) ∂P) :=
    continuous_of_dominated (fun u ↦ (cf.measurable.comp (measurable_const.prodMk (mt u))).aestronglyMeasurable)
      (fun u ↦ ae_of_all _ fun ω ↦ bd _) (integrable_const C)
      (ae_of_all _ fun ω ↦ cf.comp (continuous_id.prodMk (ct ω)))
  have cB : Continuous B.uncurry := by
    apply continuous_of_dominated (bound := fun _ ↦ Q)
    · intro p
      exact (h.continuous_frozen.measurable.comp (measurable_const.prodMk (measurable_const.prodMk (mt p.2)))).aestronglyMeasurable
    · intro p; exact ae_of_all _ fun ω ↦ hQ _ _ _ (projIcc a b hab p.2).property
    · exact integrable_const _
    · exact ae_of_all _ fun ω ↦ h.continuous_frozen.comp
        (continuous_fst.prodMk ((cc.comp continuous_snd).prodMk ((ct ω).comp continuous_snd)))
  have part (u : ℝ) : HasDerivAt (fun v ↦ J v u) (A u) u := by
    apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := P) (F := fun v ω ↦ φ (v,Z u ω))
      (F' := fun v ω ↦ d (v,Z u ω)) (bound := fun _ ↦ N) (s := univ) (x₀ := u) univ_mem
      (Eventually.of_forall fun v ↦ (h.continuous_test.measurable.comp (measurable_const.prodMk (mt u))).aestronglyMeasurable)
      ((integrable_const K).mono' (h.continuous_test.measurable.comp (measurable_const.prodMk (mt u))).aestronglyMeasurable
        (ae_of_all _ fun _ ↦ hK _))
      (h.continuous_time.measurable.comp (measurable_const.prodMk (mt u))).aestronglyMeasurable
      (ae_of_all _ fun _ _ _ ↦ hN _) (integrable_const _)
      (ae_of_all _ fun _ v _ ↦ h.time_derivative v _)).2
  have row (r : ℝ) (i j : Icc a b) (hij : i≤j) : J r j-J r i=∫ u in i.val..j.val, B r u := by
    have e (k : Icc a b) : J r k = ∫ ω, φ (r,reverseHistoryValue π₀ hD hm hη hab x k ω) ∂P :=
      integral_congr_ae (ae_of_all _ fun ω ↦ congrArg (fun z ↦ φ (r,z))
        (reverseHistoryExtendedValue_of_mem π₀ hD hm hη hab x k.2 ω))
    rw [e i,e j,reverseHistory_weak_generator π₀ hD hm hη hab x μ (h.smooth_slice r) (h.compact_slice r) hx hx2 i j hij]
    apply intervalIntegral.integral_congr
    intro u hu
    have hu' := uIcc_subset_Icc i.2 j.2 hu
    simp only [B,clip,projIcc_of_mem _ hu',Z,g,frozenDynkinGenerator,P]
  have balance := dynkin_diagonal_integral (a := s.val) (b := t.val) hst J B A
    (contExp φ h.continuous_test K hK) (contExp d h.continuous_time N hN) cB (fun u _ ↦ part u) (by
      intro r u hu v hv
      have hi := Icc_subset_Icc s.2.1 t.2.2 hu
      have hj := Icc_subset_Icc s.2.1 t.2.2 hv
      rcases le_total u v with hh|hh
      · exact row r ⟨u,hi⟩ ⟨v,hj⟩ hh
      · rw [intervalIntegral.integral_symm]; linarith only [row r ⟨v,hj⟩ ⟨u,hi⟩ hh])
  let T := volume.restrict (Ioc s.val t.val)
  let Y := fun p : ℝ × (H × VectorPath a b ι) ↦ L (p.1,Z p.1 p.2)
  have cL : Continuous L := h.continuous_time.add (h.continuous_frozen.comp (continuous_fst.prodMk continuous_id))
  have onT : ∀ᵐ u ∂T, u ∈ Icc a b := (ae_restrict_mem measurableSet_Ioc).mono fun _ h' ↦ Icc_subset_Icc s.2.1 t.2.2 (Ioc_subset_Icc_self h')
  have onP : ∀ᵐ p : ℝ × (H × VectorPath a b ι) ∂T.prod P, p.1 ∈ Icc a b :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage measurable_fst)).mpr (onT.mono fun _ h' ↦ ae_of_all _ fun _ ↦ h')
  have iY : Integrable Y (T.prod P) := (integrable_const (N+Q)).mono'
    (cL.measurable.comp (measurable_fst.prodMk mZ)).aestronglyMeasurable (onP.mono fun p hp ↦
      (norm_add_le _ _).trans (add_le_add (hN _) (hQ _ _ _ hp)))
  have iφ (u : ℝ) : Integrable (fun ω ↦ φ (u,Z u ω)) P :=
    (integrable_const K).mono' (h.continuous_test.measurable.comp (measurable_const.prodMk (mt u))).aestronglyMeasurable
      (ae_of_all _ fun _ ↦ hK _)
  have ex : X = fun ω ↦ φ (t.val,Z t ω)-φ (s.val,Z s ω)-(∫ u, Y (u,ω) ∂T) := by
    funext ω
    simp only [X,dynkinIncrement,Z,reverseHistoryExtendedValue,forcingExtension_of_mem hab _ s.2,
      forcingExtension_of_mem hab _ t.2,intervalIntegral.integral_of_le hst]
    rfl
  rw [ex]
  refine ⟨((iφ t).sub (iφ s)).sub iY.integral_prod_right,?_⟩
  rw [integral_sub (f := fun ω ↦ φ (t.val,Z t ω)-φ (s.val,Z s ω)) (g := fun ω ↦ ∫ u, Y (u,ω) ∂T)
    ((iφ t).sub (iφ s)) iY.integral_prod_right,integral_sub (iφ t) (iφ s),←integral_prod_symm Y iY,integral_prod Y iY,sub_eq_zero]
  change J t t-J s s=_
  rw [balance,intervalIntegral.integral_of_le hst]
  apply integral_congr_ae
  filter_upwards [onT] with u hu
  have id' : Integrable (fun ω ↦ d (u,Z u ω)) P := (integrable_const N).mono'
    (h.continuous_time.measurable.comp (measurable_const.prodMk (mt u))).aestronglyMeasurable (ae_of_all _ fun _ ↦ hN _)
  have ig : Integrable (fun ω ↦ g u (u,Z u ω)) P := (integrable_const Q).mono'
    (h.continuous_frozen.measurable.comp (measurable_const.prodMk (measurable_const.prodMk (mt u)))).aestronglyMeasurable
    (ae_of_all _ fun _ ↦ hQ _ _ _ hu)
  simp only [A,B,clip,projIcc_of_mem _ hu,Y,L,integral_add id' ig,g]

end SqrtDiffusion.November
