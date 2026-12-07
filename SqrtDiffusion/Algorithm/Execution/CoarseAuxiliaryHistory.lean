import SqrtDiffusion.Algorithm.Execution.CoarseAuxiliaryCanonical

/-! # Exact unnormalized history marginals at reached auxiliary base calls

Reaching may depend on all retained earlier information. No conditional law,
independence, density estimate or normalization is supplied by these equalities. -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2 ≤ J) (s h Cstar eps L ell : ℝ)
variable (z : H → EuclideanSpace ℝ ι) (g0 g1 : H → Fin J → EuclideanSpace ℝ ι)
variable (gs : H → Fin J → Posterior.HullIndex J → Fin J → EuclideanSpace ℝ ι)
variable (μ : Measure H)
variable (hz : Measurable z) (h0 : Measurable g0) (h1 : Measurable g1) (hg : Measurable gs)
include hz h0 h1 hg

theorem measurableSet_coarseAuxReachedHistory (k l : ℕ) :
    MeasurableSet {w | coarseAuxReach k l (coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior w)} :=
  (measurable_coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior hz h0 h1 hg)
    (measurableSet_coarseAuxReach k l)

theorem coarseAux_history_point_map (k : Fin J) (l : Fin (2*J^2))
    {R : Set H} (hR : MeasurableSet R)
    (hsupp : ∀ w ∈ R, coarseAuxReach k l (coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior w)) :
    ((μ.restrict R).map (coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior)).map
        (fun r => (coarseAuxBaseEvent k.val l.val r).1.point) =
      ((μ.restrict R).map z).map (fun v => coarsePotentialPoint hJ prior s h Cstar v (k,(coarseAuxOrdinal J).symm l)) := by
  have hm : Measurable (fun v => coarsePotentialPoint hJ prior s h Cstar v (k,(coarseAuxOrdinal J).symm l)) :=
    measurable_coarsePotentialPoint hJ prior s h Cstar measurable_id (k,(coarseAuxOrdinal J).symm l)
  rw [Measure.map_map (measurable_coarseAuxBasePoint k.val l.val)
    (measurable_coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior hz h0 h1 hg),
    Measure.map_map hm hz]
  apply Measure.map_congr
  filter_upwards [ae_restrict_mem hR] with w hw
  exact coarseAuxBaseEvent_point prior hJ s h Cstar eps L ell z g0 g1 gs k l w (hsupp w hw)

theorem coarseAux_history_recover {R : Set H} :
    ((μ.restrict R).map (coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior)).map Prod.fst =
      μ.restrict R := by
  rw [Measure.map_map measurable_fst
    (measurable_coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior hz h0 h1 hg)]
  exact Measure.map_id

theorem coarseAux_history_mass {R : Set H} :
    (μ.restrict R).map (coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior) Set.univ = μ R := by
  rw [Measure.map_apply (measurable_coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior hz h0 h1 hg)
    MeasurableSet.univ, Set.preimage_univ, Measure.restrict_apply_univ]

theorem coarseAux_history_event (k : Fin J) (l : Fin (2*J^2))
    {R : Set H}
    (hsupp : ∀ w ∈ R, coarseAuxReach k l (coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior w))
    {B : Set (EuclideanSpace ℝ ι)} (hB : MeasurableSet B) :
    (μ.restrict R).map (coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior)
      {r | (coarseAuxBaseEvent k.val l.val r).1.point ∈ B} =
      μ (R ∩ {w | coarsePotentialPoint hJ prior s h Cstar (z w) (k,(coarseAuxOrdinal J).symm l) ∈ B}) := by
  have hset : MeasurableSet {r : CoarseEulerRecord H J ι |
      (coarseAuxBaseEvent k.val l.val r).1.point ∈ B} := (measurable_coarseAuxBasePoint k.val l.val) hB
  have hrec := measurable_coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior hz h0 h1 hg
  rw [Measure.map_apply hrec hset, Measure.restrict_apply (hrec hset)]
  congr 1
  ext w
  constructor
  · rintro ⟨hb, hw⟩
    refine ⟨hw, ?_⟩
    simpa only [Set.mem_preimage, Set.mem_ofPred_eq,
      coarseAuxBaseEvent_point prior hJ s h Cstar eps L ell z g0 g1 gs k l w (hsupp w hw)] using hb
  · rintro ⟨hw, hb⟩
    refine ⟨?_, hw⟩
    simpa only [Set.mem_preimage, Set.mem_ofPred_eq,
      coarseAuxBaseEvent_point prior hJ s h Cstar eps L ell z g0 g1 gs k l w (hsupp w hw)] using hb

end SqrtDiffusion.Algorithm.Execution
