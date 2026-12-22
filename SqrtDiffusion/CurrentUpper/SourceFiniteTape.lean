import SqrtDiffusion.CurrentUpper.PredictorGaussianTrace
import SqrtDiffusion.Predictor.NovemberCausalTapeEvents

/-! Chronological finite tapes for the literal source predictor: tape j is
used at physical node startup+j, and no startup sample is present. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory Set SqrtDiffusion.Predictor SqrtDiffusion.Predictor.NovemberCausal
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def sourceFiniteNoise {N : ℕ} (g : Fin N → E) (j : ℕ) : E :=
  if hj : j<N then g ⟨j,hj⟩ else 0

def sourceFiniteNodalOracle {r : ℕ} (mesh : NodalMesh r) (s a : ℝ) (cache : E)
    (query : ℝ → E → E) {N : ℕ} (g : Fin N → E) : ℕ → E → E :=
  sourceOracle mesh cache (sourceGaussianValue mesh s a cache (sourceFiniteNoise g) query)

/-- Current draw j has no influence on the position at node startup+j.
This is a pointwise fact on every raw field and finite tape. -/
theorem sourceFiniteNodalPosition_prefix {r : ℕ} (mesh : NodalMesh r) (s a : ℝ)
    (z cache : E) (query : ℝ → E → E) {N i : ℕ} (hi : i≤N) (g : Fin N → E) :
    position mesh z cache (sourceFiniteNodalOracle mesh s a cache query g) (mesh.startup+i)=
      position mesh z cache (sourceFiniteNodalOracle mesh s a cache query (tapePrefix hi g)) (mesh.startup+i) := by
  apply position_prefix_congr
  intro k hk x
  by_cases hkm : k<mesh.startup
  · simp only [sourceFiniteNodalOracle,sourceOracle,hkm,ite_true]
  · have hsmall : k-mesh.startup< i := by omega
    have hlarge : k-mesh.startup<N := hsmall.trans_le hi
    simp only [sourceFiniteNodalOracle,sourceOracle,hkm,ite_false,sourceGaussianValue,
      sourceFiniteNoise,hsmall,hlarge,dite_true,tapePrefix]
    rfl

def sourceFiniteTapePosition {X : Type*} {r : ℕ} (mesh : NodalMesh r) (s a : ℝ)
    (z cache : X → E) (query : ℝ → E → E) (j : ℕ) (h : X×(Fin j → E)) : E :=
  position mesh (z h.1) (cache h.1) (sourceFiniteNodalOracle mesh s a (cache h.1) query h.2) (mesh.startup+j)

private theorem source_measurable_scale {Y : Type*} [MeasurableSpace Y]
    {ι : Type} [Fintype ι] (c : ℝ) {f : Y → EuclideanSpace ℝ ι} (hf : Measurable f) :
    Measurable (fun y => c • f y) := hf.const_smul c

/-- The current position depends measurably only on the initial state and
strictly earlier real Gaussian draws. No regular-point event appears. -/
theorem measurable_sourceFiniteTapePosition {X : Type*} [MeasurableSpace X]
    {ι : Type} [Fintype ι] {r : ℕ} (mesh : NodalMesh r) (s a : ℝ)
    (z cache : X → EuclideanSpace ℝ ι) (hz : Measurable z) (hc : Measurable cache)
    (query : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hq : ∀ u,Measurable (query u)) (j : ℕ) :
    Measurable (sourceFiniteTapePosition mesh s a z cache query j) := by
  apply measurable_causal_position mesh _ _ (hz.comp measurable_fst) (hc.comp measurable_fst)
  intro k
  by_cases hkm : k<mesh.startup
  · simp only [sourceFiniteNodalOracle,sourceOracle,hkm,ite_true]
    exact source_measurable_scale (Real.exp (mesh.time k)) (hc.comp (measurable_fst.comp measurable_fst))
  · simp only [sourceFiniteNodalOracle,sourceOracle,hkm,ite_false,sourceGaussianValue]
    apply source_measurable_scale ((nodeQueryScale a)⁻¹)
    apply (hq _).comp
    unfold nodeQueryPoint
    apply source_measurable_scale ((nodeQueryScale a)⁻¹)
    apply Measurable.add
    · exact measurable_snd.add (source_measurable_scale (a*Real.exp (mesh.time k)) (hc.comp (measurable_fst.comp measurable_fst)))
    · apply source_measurable_scale (Real.sqrt a)
      by_cases hk : k-mesh.startup<j
      · simp only [sourceFiniteNoise,hk,dite_true]
        exact (measurable_pi_apply _).comp (measurable_snd.comp measurable_fst)
      · simp only [sourceFiniteNoise,hk,dite_false]
        exact measurable_const

/-- The full finite source execution has exactly this pre-draw position
after chronological tape projection. -/
theorem sourceFiniteTapePosition_eq_actual {X : Type*} {r : ℕ} (mesh : NodalMesh r) (s a : ℝ)
    (z cache : X → E) (query : ℝ → E → E) {N : ℕ} (i : Fin N) (p : X×(Fin N → E)) :
    sourceFiniteTapePosition mesh s a z cache query i.val (tapeNode i p).1=
      position mesh (z p.1) (cache p.1) (sourceFiniteNodalOracle mesh s a (cache p.1) query p.2) (mesh.startup+i.val) :=
  (sourceFiniteNodalPosition_prefix mesh s a (z p.1) (cache p.1) query i.isLt.le p.2).symm

/-- The queried value at an actual source site reads precisely that site's
finite tape coordinate, with the written physical query and inverse scale. -/
theorem sourceFiniteNodalOracle_at_site {r : ℕ} (mesh : NodalMesh r) (s a : ℝ)
    (cache : E) (query : ℝ → E → E) {N : ℕ} (g : Fin N → E) (i : Fin N) (x : E) :
    sourceFiniteNodalOracle mesh s a cache query g (mesh.startup+i.val) x=
      (nodeQueryScale a)⁻¹ • query (nodeQueryTime s (mesh.time (mesh.startup+i.val)) a)
        (nodeQueryPoint (mesh.time (mesh.startup+i.val)) a x cache (g i)) := by
  simp only [sourceFiniteNodalOracle,sourceOracle,Nat.not_lt.mpr (Nat.le_add_right _ _),ite_false,
    sourceGaussianValue,Nat.add_sub_cancel_left,sourceFiniteNoise,i.isLt,dite_true]

end SqrtDiffusion.CurrentUpper
