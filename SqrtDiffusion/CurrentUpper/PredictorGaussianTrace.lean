import SqrtDiffusion.CurrentUpper.PredictorImplementation
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! Fixed-tape realization and iid law of the literal startup-skipping
Gaussian predictor, including its physical query and rescaling. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open SqrtDiffusion.Predictor SqrtDiffusion.Predictor.NovemberCausal
open MeasureTheory ProbabilityTheory
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def sourceGaussianValue {r : ℕ} (mesh : NodalMesh r) (s a : ℝ) (cache : E)
    (tape : ℕ → E) (score : ℝ → E → E) (i : ℕ) (x : E) : E :=
  (nodeQueryScale a)⁻¹ • score (nodeQueryTime s (mesh.time i) a)
    (nodeQueryPoint (mesh.time i) a x cache (tape (i-mesh.startup)))

/-- Draw from the fixed private tape and record the actual score call;
startup draws and calls are both absent. -/
def sourceGaussianTracedOracle {r : ℕ} (mesh : NodalMesh r) (s a : ℝ) (cache : E)
    (tape : ℕ → E) (score : ℝ → E → E) (i : ℕ) (x : E) : StateM (List ℕ) E :=
  sourceGaussianOracle mesh s a cache (fun j => pure (tape j))
    (fun t q seen => (score t q,seen++[i])) i x

/-- Exact equality of the monadic Gaussian execution with the previously
verified trace oracle, not merely equality of the returned values. -/
theorem sourceGaussianTracedOracle_eq {r : ℕ} (mesh : NodalMesh r) (s a : ℝ) (cache : E)
    (tape : ℕ → E) (score : ℝ → E → E) :
    sourceGaussianTracedOracle mesh s a cache tape score =
      sourceTracedOracle mesh cache (sourceGaussianValue mesh s a cache tape score) := by
  funext i x seen
  by_cases hi : i<mesh.startup
  · simp [sourceGaussianTracedOracle,sourceGaussianOracle,sourceTracedOracle,hi,
      StateT.pure,Pure.pure]
  · simp [sourceGaussianTracedOracle,sourceGaussianOracle,sourceTracedOracle,hi,
      gaussianNodalOracle,sourceGaussianValue,StateT.pure,StateT.bind,Bind.bind,Pure.pure]

/-- Consequently the complete fixed-tape predictor records exactly the
physical nodes m,...,N-1, for every score field and earlier trace. -/
theorem sourceGaussian_paidRun_trace {r : ℕ} (mesh : NodalMesh r) (hm : 0<mesh.startup)
    (s a : ℝ) (z cache : E) (tape : ℕ → E) (score : ℝ → E → E)
    (N : ℕ) (seen : List ℕ) :
    ((paidRun mesh z cache (sourceGaussianTracedOracle mesh s a cache tape score) N).run seen).2=
      seen++sourcePaidIndices mesh.startup N := by
  rw [sourceGaussianTracedOracle_eq]
  exact source_paidRun_trace mesh hm z cache _ N seen

/-- The fixed-tape Gaussian program and the pure causal predictor have
identical positions and stored data, for every raw score field. -/
theorem sourceGaussian_paidRun_represents_history {r : ℕ} (mesh : NodalMesh r)
    (s a : ℝ) (z cache : E) (tape : ℕ → E) (score : ℝ → E → E)
    (N : ℕ) (seen : List ℕ) :
    let oracle := sourceGaussianValue mesh s a cache tape score
    let res := ((paidRun mesh z cache (sourceGaussianTracedOracle mesh s a cache tape score) N).run seen).1
    res.1=position mesh z cache (sourceOracle mesh cache oracle) N ∧
      ∀ k<N,res.2 k=datum mesh cache (sourceOracle mesh cache oracle)
        (history mesh z cache (sourceOracle mesh cache oracle) N) k := by
  rw [sourceGaussianTracedOracle_eq]
  exact source_paidRun_represents_history mesh z cache _ N seen

/-- Reindexing the Jm independent Gaussian tape entries by their physical
queried nodes gives exactly the iid Gaussian product measure on those nodes. -/
theorem sourceGaussian_tape_law {ι : Type} [Fintype ι] (m J : ℕ) :
    (Measure.pi (fun _ : Fin (J*m) => stdGaussian (EuclideanSpace ℝ ι))).map
      (fun tape => fun i : {i : Fin ((J+1)*m) // m ≤ i.val} =>
        tape ((sourcePaidSiteEquiv m J).symm i)) =
      Measure.pi (fun _ : {i : Fin ((J+1)*m) // m ≤ i.val} =>
        stdGaussian (EuclideanSpace ℝ ι)) := by
  classical
  simpa only [MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft,Equiv.piCongrLeft',Equiv.coe_fn_symm_mk,eq_rec_constant] using
    Measure.pi_map_piCongrLeft (sourcePaidSiteEquiv m J)
      (fun _ => stdGaussian (EuclideanSpace ℝ ι))

end SqrtDiffusion.CurrentUpper
