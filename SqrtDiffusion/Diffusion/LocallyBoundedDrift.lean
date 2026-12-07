import SqrtDiffusion.Diffusion.ForcingPath
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Genuine relative local boundedness on the source time interval supplies
bounds along every continuous path, hence integrable Borel drift along that
path. The bound may depend on the path. -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory Set
variable {ι : Type*} [Fintype ι]

/-- Ordinary local boundedness on the relative domain [0,h] × E, formulated
using open neighborhoods. No continuity of the drift is required. -/
def IsLocallyBoundedDrift (h : ℝ)
    (f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) : Prop :=
  ∀ p : Icc 0 h × EuclideanSpace ℝ ι,
    ∃ U : Set (Icc 0 h × EuclideanSpace ℝ ι), IsOpen U ∧ p ∈ U ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ U, ‖f q.1 q.2‖ ≤ C

/-- Compactness of a single path graph turns genuine local boundedness into
one path-dependent uniform bound, including a singleton time interval. -/
theorem IsLocallyBoundedDrift.bound_along_path {h : ℝ}
    {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hf : IsLocallyBoundedDrift h f) (w : ForcingPath 0 h (EuclideanSpace ℝ ι)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : Icc 0 h, ‖f t (w t)‖ ≤ C := by
  classical
  let graph : Icc 0 h → Icc 0 h × EuclideanSpace ℝ ι := fun t => (t,w t)
  have hgraph : Continuous graph := continuous_id.prodMk w.continuous
  choose U hU hmem C hC hbound using fun t : Icc 0 h => hf (graph t)
  have hopen (t) : IsOpen (graph ⁻¹' U t) := (hU t).preimage hgraph
  have hcover : (univ : Set (Icc 0 h)) ⊆ ⋃ t, graph ⁻¹' U t := by
    intro t _
    exact mem_iUnion.mpr ⟨t, hmem t⟩
  obtain ⟨N,hN⟩ := isCompact_univ.elim_finite_subcover (fun t => graph ⁻¹' U t) hopen hcover
  refine ⟨∑ i ∈ N, C i, Finset.sum_nonneg (fun i _ => hC i), ?_⟩
  intro t
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hN (mem_univ t))
  obtain ⟨hiN,hit⟩ := mem_iUnion.mp hi
  exact (hbound i (graph t) hit).trans (Finset.single_le_sum (fun j _ => hC j) hiN)

/-- Joint Borel measurability and local boundedness derive actual integrability
along every continuous path; no integrability premise is added. -/
theorem IsLocallyBoundedDrift.intervalIntegrable_along_path {h : ℝ}
    {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hf : IsLocallyBoundedDrift h f) (hh : 0 ≤ h)
    (hfm : Measurable (Function.uncurry f))
    (w : ForcingPath 0 h (EuclideanSpace ℝ ι)) :
    IntervalIntegrable (fun u => f u (forcingExtension hh w u)) volume 0 h := by
  obtain ⟨C,hC,hbound⟩ := hf.bound_along_path w
  have hm : Measurable (fun u : ℝ => f u (forcingExtension hh w u)) :=
    hfm.comp (measurable_id.prodMk (forcingExtension hh w).continuous.measurable)
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hh).mpr
  apply Integrable.of_bound hm.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  rw [forcingExtension_of_mem hh w hu]
  exact hbound ⟨u,hu⟩

end SqrtDiffusion.Diffusion
