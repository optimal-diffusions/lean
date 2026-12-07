import SqrtDiffusion.Algorithm.Execution.PicardRowEdges
import SqrtDiffusion.Algorithm.Execution.CoarseEulerRetention

/-! # Genuine starting certificates retained with later-row execution

The start certificates are preserved; they are not promoted to later-point
certificates or to nominal-law domination. -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2 ≤ J) (s h Cstar eps L ell D : ℝ)
variable (z : H → EuclideanSpace ℝ ι) (g0 g1 : H → Fin J → EuclideanSpace ℝ ι)
variable (gs : H → Fin J → Posterior.HullIndex J → Fin J → EuclideanSpace ℝ ι) (A : Set H)

def coarsePicardRetained (k : ℕ) : Set H :=
  coarseEulerRetained prior hJ s h Cstar eps L ell D z g0 g1 gs A ∩
    {w | coarsePicardReach k (coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior w)}

theorem measurableSet_coarsePicardRetained (hz : Measurable z) (h0 : Measurable g0)
    (h1 : Measurable g1) (hg : Measurable gs) (hA : MeasurableSet A) (k : ℕ) :
    MeasurableSet (coarsePicardRetained prior hJ s h Cstar eps L ell D z g0 g1 gs A k) :=
  (measurableSet_coarseEulerRetained prior hJ s h Cstar eps L ell D z g0 g1 gs A hz h0 h1 hg hA).inter
    (measurableSet_coarsePicardReachedHistory prior hJ s h Cstar eps L ell z g0 g1 gs hz h0 h1 hg k)

omit [MeasurableSpace H] in
theorem coarsePicardRetained_reached (k : ℕ) {w : H}
    (hw : w ∈ coarsePicardRetained prior hJ s h Cstar eps L ell D z g0 g1 gs A k) :
    coarsePicardReach k (coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior w) := hw.2

omit [MeasurableSpace H] in
theorem coarsePicardRetained_startGood (heps : 0<eps) (hepsL : eps≤L) (k : ℕ) :
    coarsePicardRetained prior hJ s h Cstar eps L ell D z g0 g1 gs A k ⊆
      z ⁻¹' eulerStartGood prior s D L :=
  fun _ hw => coarseEulerRetained_startGood prior hJ s h Cstar eps L ell D z g0 g1 gs A heps hepsL hw.1

omit [MeasurableSpace H] in
theorem coarsePicardRetained_certificates (heps : 0<eps) (hepsL : eps≤L) (k : ℕ) {w : H}
    (hw : w ∈ coarsePicardRetained prior hJ s h Cstar eps L ell D z g0 g1 gs A k) :
    Posterior.PosteriorExpMoment prior s (z w) (1/32) D ∧
      Matrix.trace (Posterior.channelCovMat prior s (z w)) ≤ 32*D ∧
      Posterior.frobeniusSq (Posterior.channelCovMat prior s (z w)) ≤ 9*L^2 := by
  have hs := coarsePicardRetained_startGood prior hJ s h Cstar eps L ell D z g0 g1 gs A heps hepsL k hw
  exact ⟨hs.1, posteriorTrace_le_of_nominalMoment prior hs.1, eulerStartGood_frobeniusSq prior hs⟩

variable (μ : Measure H)

theorem coarsePicard_retained_point_map (hp : MemLp id 2 prior)
    (hz : Measurable z) (h0 : Measurable g0) (h1 : Measurable g1) (hg : Measurable gs)
    (hA : MeasurableSet A) (k : ℕ) (i j : Fin J) :
    ((μ.restrict (coarsePicardRetained prior hJ s h Cstar eps L ell D z g0 g1 gs A k)).map
        (coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior)).map
        (fun r => (coarsePicardRawEvent k i j r).1.point) =
      ((μ.restrict (coarsePicardRetained prior hJ s h Cstar eps L ell D z g0 g1 gs A k)).map z).map
        (canonicalCoarsePicard prior hJ s h k (coarseNode hJ s h i j)) :=
  coarsePicard_history_point_map prior hJ s h Cstar eps L ell z g0 g1 gs μ hz h0 h1 hg hp k i j
    (measurableSet_coarsePicardRetained prior hJ s h Cstar eps L ell D z g0 g1 gs A hz h0 h1 hg hA k)
    (fun _ hw => hw.2)

omit Cstar eps L ell g0 g1 gs in
theorem finePicard_kept_point_map (K : ℕ) (hp : MemLp id 2 prior)
    (hz : Measurable z) (hA : MeasurableSet A) (k : Fin K) (j : Fin (J-1)) :
    (fineEulerKeptLaw prior hJ μ s h D K z A).map
        (fun r => (finePicardRawEvent k j r).1.point) =
      ((μ.restrict (fineEulerRetained prior s D z A)).map z).map
        (canonicalFinePicard prior hJ s h k (fineNode hJ s h j)) := by
  rw [fineEulerKeptLaw, Measure.restrict_map (measurable_fineEulerRecord prior hJ s h K z hz)
    (measurableSet_fineEulerRecordKeep prior s D z A hz hA)]
  exact finePicard_history_point_map prior hJ s h K z _ hp hz k j

end SqrtDiffusion.Algorithm.Execution
