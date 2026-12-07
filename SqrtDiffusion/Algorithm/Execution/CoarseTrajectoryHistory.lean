import SqrtDiffusion.Algorithm.Execution.CoarseTrajectoryMeasurable
import SqrtDiffusion.Algorithm.Execution.CoarsePicardHistory

/-! # Exact unnormalized histories restricted by the genuine accepted-prefix event

The complete actual record and raw trace are retained. Further restrictions may
be correlated with every starting point and seed. -/
noncomputable section
open MeasureTheory
namespace SqrtDiffusion.Algorithm.Execution
open Posterior Parameters
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar eps L b D : ℝ)
variable (z : H → EuclideanSpace ℝ ι) (g0 g1 : H → Fin J → EuclideanSpace ℝ ι)
variable (gs : H → Fin J → HullIndex J → Fin J → EuclideanSpace ℝ ι)
variable (m : ℕ) (A : Set H)

def coarseTrajectoryKeep : Set H :=
  A ∩ {w | CoarseTrajectoryGoodPrefix prior s h eps L D (z w) m
    (coarseEulerRecord hJ s h Cstar eps L (1/b) z g0 g1 gs prior w)}

def coarseTrajectoryLaw (μ : Measure H) : Measure (CoarseEulerRecord H J ι) :=
  (μ.restrict (coarseTrajectoryKeep prior hJ s h Cstar eps L b D z g0 g1 gs m A)).map
    (coarseEulerRecord hJ s h Cstar eps L (1/b) z g0 g1 gs prior)

variable (hz : Measurable z) (h0 : Measurable g0) (h1 : Measurable g1) (hgs : Measurable gs)
include hz h0 h1 hgs

theorem measurableSet_coarseTrajectoryKeep (hA : MeasurableSet A) :
    MeasurableSet (coarseTrajectoryKeep prior hJ s h Cstar eps L b D z g0 g1 gs m A) :=
  hA.inter ((hz.prodMk (measurable_coarseEulerRecord hJ s h Cstar eps L (1/b) z g0 g1 gs prior hz h0 h1 hgs))
    (measurableSet_coarseTrajectoryGoodPrefix prior s h eps L D m))

theorem coarseTrajectoryLaw_recover (μ : Measure H) :
    (coarseTrajectoryLaw prior hJ s h Cstar eps L b D z g0 g1 gs m A μ).map Prod.fst =
      μ.restrict (coarseTrajectoryKeep prior hJ s h Cstar eps L b D z g0 g1 gs m A) :=
  coarsePicard_history_recover prior hJ s h Cstar eps L (1/b) z g0 g1 gs μ hz h0 h1 hgs

theorem coarseTrajectoryLaw_mass (μ : Measure H) :
    coarseTrajectoryLaw prior hJ s h Cstar eps L b D z g0 g1 gs m A μ Set.univ =
      μ (coarseTrajectoryKeep prior hJ s h Cstar eps L b D z g0 g1 gs m A) :=
  coarsePicard_history_mass prior hJ s h Cstar eps L (1/b) z g0 g1 gs μ hz h0 h1 hgs

/-- General measurable transfer on the full record, without normalization. -/
theorem coarseTrajectoryLaw_ae (μ : Measure H) (hA : MeasurableSet A)
    (P : CoarseEulerRecord H J ι → Prop) (hP : MeasurableSet {r | P r})
    (hp : ∀ w∈coarseTrajectoryKeep prior hJ s h Cstar eps L b D z g0 g1 gs m A,
      P (coarseEulerRecord hJ s h Cstar eps L (1/b) z g0 g1 gs prior w)) :
    ∀ᵐ r ∂coarseTrajectoryLaw prior hJ s h Cstar eps L b D z g0 g1 gs m A μ, P r := by
  apply (ae_map_iff (measurable_coarseEulerRecord hJ s h Cstar eps L (1/b) z g0 g1 gs prior hz h0 h1 hgs).aemeasurable hP).2
  filter_upwards [ae_restrict_mem (measurableSet_coarseTrajectoryKeep prior hJ s h Cstar eps L b D z g0 g1 gs m A hz h0 h1 hgs hA)] with w hw
  exact hp w hw

theorem coarseTrajectoryLaw_support (μ : Measure H) (hA : MeasurableSet A) :
    ∀ᵐ r ∂coarseTrajectoryLaw prior hJ s h Cstar eps L b D z g0 g1 gs m A μ,
      r.1∈A ∧ CoarseTrajectoryGoodPrefix prior s h eps L D (z r.1) m r :=
  coarseTrajectoryLaw_ae prior hJ s h Cstar eps L b D z g0 g1 gs m A hz h0 h1 hgs μ hA _
    (measurableSet_coarseTrajectoryRecordKeep prior s h eps L D z m A hz hA) (fun _ hw => hw)

/-- The actual reached raw point has exactly the restricted starting-point image. -/
theorem coarseTrajectoryLaw_point_map (μ : Measure H) (hA : MeasurableSet A)
    (hp : MemLp id 2 prior) (hm : m<J) (i j : Fin J) :
    (coarseTrajectoryLaw prior hJ s h Cstar eps L b D z g0 g1 gs m A μ).map
      (fun r => (coarsePicardRawEvent m i j r).1.point) =
    ((μ.restrict (coarseTrajectoryKeep prior hJ s h Cstar eps L b D z g0 g1 gs m A)).map z).map
      (canonicalCoarsePicard prior hJ s h m (coarseNode hJ s h i j)) :=
  coarsePicard_history_point_map prior hJ s h Cstar eps L (1/b) z g0 g1 gs μ hz h0 h1 hgs hp m i j
    (measurableSet_coarseTrajectoryKeep prior hJ s h Cstar eps L b D z g0 g1 gs m A hz h0 h1 hgs hA)
    (fun w hw => coarseTrajectory_prefix_reaches prior hJ s h Cstar eps L b D z g0 g1 gs w m hw.2 hm)

omit hz h0 h1 hgs in
/-- Restricting the original history again is exactly intersection, even at non-unit mass. -/
theorem coarseTrajectoryLaw_restrict (μ : Measure H) {B : Set H} (hB : MeasurableSet B) :
    coarseTrajectoryLaw prior hJ s h Cstar eps L b D z g0 g1 gs m A (μ.restrict B) =
      coarseTrajectoryLaw prior hJ s h Cstar eps L b D z g0 g1 gs m (A∩B) μ := by
  unfold coarseTrajectoryLaw
  rw [Measure.restrict_restrict' hB]
  congr 2
  ext w
  simp only [coarseTrajectoryKeep, Set.mem_inter_iff, Set.mem_ofPred_eq]
  tauto
end SqrtDiffusion.Algorithm.Execution
