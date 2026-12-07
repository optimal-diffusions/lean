import SqrtDiffusion.November.ReverseDynkinProcess
import SqrtDiffusion.Legacy.Diffusion.ReverseWeakGenerator

open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {D η a b : ℝ}
local notation "E" => EuclideanSpace ℝ ι
variable (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀] (hD : 0≤D)
    (hm : (∫⁻ z, ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D) (hη : 0≤η) (hab : a≤b)
    (x : H → EuclideanSpace ℝ ι) (μ : Measure H) [IsProbabilityMeasure μ]
    {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)

include hf hc

theorem reverse_compact_increment_mean (hx : Measurable x) (hx2 : MemLp x 2 μ) (s t : Icc a b) (hst : s≤t) :
    let X := fun ω ↦ dynkinIncrement (fun p ↦ f p.2) (fun p ↦ channelGenerator π₀ η p.1 f p.2) hab s t
      (reverseHistoryPath π₀ hD hm hη hab x ω)
    let P := μ.prod (vectorPathLaw hab ι)
    Integrable X P ∧ (∫ ω, X ω ∂P)=0 := by
  intro X P
  let Q := fun p : ℝ × (H × VectorPath a b ι) ↦ channelGenerator π₀ η p.1 f
    (reverseHistoryExtendedValue π₀ hD hm hη hab x p.1 p.2)
  let T := volume.restrict (Ioc s.val t.val)
  have sub : T.prod P ≤ (volume.restrict (Icc a b)).prod P := Measure.prod_mono
    (Measure.restrict_mono_set volume (Ioc_subset_Icc_self.trans (Icc_subset_Icc s.2.1 t.2.2))) le_rfl
  have iq : Integrable Q (T.prod P) := (integrable_reverseTimeGenerator π₀ hD hm hη hab x μ hf hc hx hx2).mono_measure sub
  let Z := reverseHistoryValue π₀ hD hm hη hab x
  have iz (u : Icc a b) : Integrable (fun ω ↦ f (Z u ω)) P :=
    integrable_compactTest_comp hf hc ((adapted_reverseHistoryValue π₀ hD hm hη hab x hx u).mono
      ((brownianHistoryFiltration hab).le u) le_rfl)
  have eq : X = fun ω ↦ f (Z t ω)-f (Z s ω)-(∫ u, Q (u,ω) ∂T) := by
    funext ω
    unfold X dynkinIncrement
    rw [intervalIntegral.integral_of_le hst]
    rfl
  rw [eq]
  refine ⟨((iz t).sub (iz s)).sub iq.integral_prod_right,?_⟩
  rw [integral_sub (f := fun ω ↦ f (Z t ω)-f (Z s ω)) (g := fun ω ↦ ∫ u, Q (u,ω) ∂T)
       ((iz t).sub (iz s)) iq.integral_prod_right, integral_sub (iz t) (iz s),
    ←integral_prod_symm Q iq, integral_prod Q iq,sub_eq_zero]
  have h := reverseHistory_weak_generator π₀ hD hm hη hab x μ hf hc hx hx2 s t hst
  rw [intervalIntegral.integral_of_le hst] at h
  exact h

theorem reverse_point_compact_increment (z : E) (t : Icc a b) :
    (∫ w, dynkinIncrement (fun p ↦ f p.2) (fun p ↦ channelGenerator π₀ η p.1 f p.2) hab ⟨a,le_rfl,hab⟩ t
      (reverseSolutionPath π₀ hD hm hη hab (z,w)) ∂vectorPathLaw hab ι)=0 := by
  let m := Measure.dirac ()
  have h := (reverse_compact_increment_mean π₀ hD hm hη hab (fun _ : Unit ↦ z) m hf hc measurable_const
    (memLp_const z) ⟨a,le_rfl,hab⟩ t t.2.1).2
  let Y := fun w : VectorPath a b ι ↦ dynkinIncrement (fun p ↦ f p.2) (fun p ↦ channelGenerator π₀ η p.1 f p.2)
    hab ⟨a,le_rfl,hab⟩ t (reverseSolutionPath π₀ hD hm hη hab (z,w))
  change (∫ p, Y p.2 ∂m.prod (vectorPathLaw hab ι))=0 at h
  rw [integral_fun_snd] at h
  simpa [m,Measure.real,Y] using h

/-- A true conditional Dynkin martingale for every static compact C² test of
the actual reverse solution. Initial labels may carry arbitrary measurable history. -/
theorem reverse_compact_dynkin_martingale (hx : Measurable x) (hx2 : MemLp x 2 μ) :
    Martingale (reverseDynkinProcess π₀ hD hm hη hab x (fun p ↦ f p.2) (fun p ↦ channelGenerator π₀ η p.1 f p.2))
      (brownianHistoryFiltration hab) (μ.prod (vectorPathLaw hab ι)) := by
  apply reverseDynkinProcess_martingale_of_restarts π₀ hD hm hη hab x hx μ _ _ (hf.continuous.measurable.comp measurable_snd)
  · exact (((continuous_compactTest_fderiv hf).comp continuous_snd).clm_apply
      (continuous_reverseDrift_joint π₀ (memLp_prior_of_nn_moment π₀ hm) η)).add
      (continuous_const.mul ((continuous_compactTestLaplacian hf).comp continuous_snd))
  · intro t
    exact (reverse_compact_increment_mean π₀ hD hm hη hab x μ hf hc hx hx2 ⟨a,le_rfl,hab⟩ t t.2.1).1
  · intro s t z
    exact reverse_point_compact_increment π₀ hD hm hη s.2.2 hf hc z t

end SqrtDiffusion.November
