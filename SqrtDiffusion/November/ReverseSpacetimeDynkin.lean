import SqrtDiffusion.November.CompactSpacetimeTest

open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H]
local notation "E" => EuclideanSpace ℝ ι

def spacetimeGenerator (π₀ : Measure E) [IsFiniteMeasure π₀] (η : ℝ) (φ : ℝ × E → ℝ) (p : ℝ × E) : ℝ :=
  fderiv ℝ φ p (1,reverseDrift π₀ η p.1 p.2)+η*∑ i,
    fderiv ℝ (fderiv ℝ φ) p (0,EuclideanSpace.basisFun ι ℝ i) (0,EuclideanSpace.basisFun ι ℝ i)

theorem spacetimeGenerator_eq (π₀ : Measure E) [IsProbabilityMeasure π₀] (η : ℝ) (φ : ℝ × E → ℝ)
    (hf : ContDiff ℝ 2 φ) : spacetimeGenerator π₀ η φ = fun p ↦ dynkinTimeDerivative φ p+frozenDynkinGenerator π₀ η φ p.1 p := by
  funext p
  rw [frozenDynkinGenerator_spacetime π₀ η φ hf p.1 p.1 p.2]
  unfold spacetimeGenerator dynkinTimeDerivative
  rw [show ((1:ℝ),reverseDrift π₀ η p.1 p.2) = (1,0)+(0,reverseDrift π₀ η p.1 p.2) by simp, map_add]
  ring

theorem reverse_smooth_compact_martingale (π₀ : Measure E) [IsProbabilityMeasure π₀] {D η a b : ℝ}
    (hD : 0≤D) (hm : (∫⁻ z, ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D) (hη : 0≤η) (hab : a≤b)
    (x : H → E) (μ : Measure H) [IsProbabilityMeasure μ] (hx : Measurable x) (hx2 : MemLp x 2 μ)
    (φ : ℝ × E → ℝ) (hf : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    Martingale (reverseDynkinProcess π₀ hD hm hη hab x φ (spacetimeGenerator π₀ η φ))
      (brownianHistoryFiltration hab) (μ.prod (vectorPathLaw hab ι)) := by
  let d := dynkinTimeDerivative φ
  have h := regularDynkinTest_of_compact π₀ (memLp_prior_of_nn_moment π₀ hm) η φ hf hc
  rw [spacetimeGenerator_eq π₀ η φ hf]
  apply reverseDynkinProcess_martingale_of_restarts π₀ hD hm hη hab x hx μ _ _ hf.continuous.measurable
    (h.continuous_time.add (h.continuous_frozen.comp (continuous_fst.prodMk continuous_id)))
  · intro t
    exact (reverse_spacetime_increment_mean π₀ hD hm hη hab x μ hx hx2 φ d h ⟨a,le_rfl,hab⟩ t t.2.1).1
  · intro s t z
    let m := Measure.dirac ()
    have he := (reverse_spacetime_increment_mean π₀ hD hm hη s.2.2 (fun _ : Unit ↦ z) m measurable_const
      (memLp_const z) φ d h ⟨s.val,le_rfl,s.2.2⟩ t t.2.1).2
    let Y := fun w : VectorPath s.val b ι ↦ dynkinIncrement φ (fun p ↦ d p+frozenDynkinGenerator π₀ η φ p.1 p)
      s.2.2 ⟨s.val,le_rfl,s.2.2⟩ t (reverseSolutionPath π₀ hD hm hη s.2.2 (z,w))
    change (∫ p, Y p.2 ∂m.prod (vectorPathLaw s.2.2 ι))=0 at he
    rw [integral_fun_snd] at he
    change (∫ w, Y w ∂vectorPathLaw s.2.2 ι)=0
    simpa [m,Measure.real] using he

end SqrtDiffusion.November
