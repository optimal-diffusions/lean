import SqrtDiffusion.Simulation.NestedOneCoinOracle
import SqrtDiffusion.Algorithm.Execution.CorrectorRetardedConditionalDensity
import Mathlib.Probability.Kernel.Composition.Prod

/-! # Actual parameterized one-coin Markov kernel

The fixed seed law is the literal independent Gaussian allocation. Joint
measurability includes the retained label, translated start, duration, initial
state and every seed coordinate. All validity, coin and fallback branches are
retained pointwise. No density, disintegration or assumed kernel is used.

These measurability and Markov facts hold for all real `eta` and durations
because the existing executor is total. A physical local interval additionally
requires the source's positive-noise and length/domain hypotheses; no accuracy,
query-count or diffusion-identification conclusion is asserted here.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

namespace SqrtDiffusion.Simulation.OneCoin

variable {d : ℕ} {Λ Ω : Type*} [MeasurableSpace Λ] [MeasurableSpace Ω]

/-- Joint measurability of the actual skeleton endpoint and its shared statistic,
with a measurable drift label, absolute starting time, duration, starting state,
leaf and allocated step seeds. The local query at `u` uses absolute time `a + u`.
No positivity or boundedness hypothesis is needed for this deterministic fact. -/
theorem measurable_skeleton_pair_parameterized (f : Λ → ℝ → E d → E d)
    (hf : Measurable (fun p : (Λ × ℝ) × E d => f p.1.1 p.1.2 p.2))
    (eta : ℝ) (m : ℕ) (label : Ω → Λ) (a t : Ω → ℝ)
    (x leaf : Ω → E d) (q : Ω → Fin m → StepSeed d)
    (hlabel : Measurable label) (ha : Measurable a) (ht : Measurable t)
    (hx : Measurable x) (hl : Measurable leaf) (hq : Measurable q) :
    Measurable (fun ω =>
      ((skeleton d (fun s y => f (label ω) (a ω + s) y) eta
          (x ω) (leaf ω) (t ω) (List.ofFn (q ω))).1,
       (skeleton d (fun s y => f (label ω) (a ω + s) y) eta
          (x ω) (leaf ω) (t ω) (List.ofFn (q ω))).2.1)) := by
  induction m generalizing t x leaf with
  | zero =>
    simp only [List.ofFn_zero, skeleton]
    exact (hx.add (((measurable_const.mul ht).sqrt).smul hl)).prodMk measurable_const
  | succ m ih =>
    let v : Ω → ℝ := fun ω => gaussianCoin ((q ω) 0).1
    let u : Ω → ℝ := fun ω => t ω * (1 - (v ω)^2)
    have hv : Measurable v :=
      measurable_gaussianCoin.comp ((measurable_pi_apply 0).comp hq).fst
    have hu : Measurable u := ht.mul (measurable_const.sub (hv.pow_const 2))
    have htail : Measurable (fun ω => fun i : Fin m => (q ω) i.succ) :=
      Measurable.of_eval fun i => (measurable_pi_apply i.succ).comp hq
    have hi := ih u x leaf (fun ω i => (q ω) i.succ) hu hx hl htail
    have hG : Measurable (fun ω => ((q ω) 0).2) :=
      ((measurable_pi_apply 0).comp hq).snd
    have hquery := hf.comp ((hlabel.prodMk (ha.add hu)).prodMk hi.fst)
    have hw : Measurable (fun ω => Real.sqrt (2 * (t ω) / eta) *
        ⟪f (label ω) (a ω + u ω)
          (skeleton d (fun s y => f (label ω) (a ω + s) y) eta
            (x ω) (leaf ω) (u ω)
            (List.ofFn (fun i : Fin m => (q ω) i.succ))).1,
          ((q ω) 0).2⟫) :=
      (((measurable_const.mul ht).div_const eta).sqrt).mul (hquery.inner hG)
    have hinc : Measurable (fun ω =>
        Real.sqrt (2 * eta * (t ω - u ω)) • ((q ω) 0).2) :=
      (((measurable_const.mul (ht.sub hu)).sqrt).smul hG)
    simpa only [List.ofFn_succ, skeleton, v, u, Pi.add_apply, Pi.mul_apply] using
      (hi.fst.add hinc).prodMk
        (measurable_const.add (hw.mul hi.snd))

/-- Joint measurability of the literal one-coin output, including its validity
guards, acceptance decision, and independent fallback. The depth and `eta` are
fixed; all labels, starting times, durations, states and seed coordinates may
vary measurably with the parameter. -/
theorem measurable_execute_output_parameterized (d m : ℕ)
    (f : Λ → ℝ → E d → E d)
    (hf : Measurable (fun p : (Λ × ℝ) × E d => f p.1.1 p.1.2 p.2))
    (eta : ℝ) (label : Ω → Λ) (a h : Ω → ℝ) (x : Ω → E d)
    (q : Ω → Seed d m)
    (hlabel : Measurable label) (ha : Measurable a) (hh : Measurable h)
    (hx : Measurable x) (hq : Measurable q) :
    Measurable (fun ω =>
      (execute d m (fun s y => f (label ω) (a ω + s) y) eta
        (h ω) (x ω) (q ω)).2.1) := by
  classical
  have hr := measurable_skeleton_pair_parameterized f hf eta m label a h x
    (fun ω => (q ω).2.1) (fun ω => (q ω).1)
    hlabel ha hh hx hq.snd.fst hq.fst
  have hg : MeasurableSet {ω |
      valid d (h ω) (List.ofFn (q ω).1) ∧ gaussianCoinValid (q ω).2.2.1} :=
    (measurableSet_valid m h (fun ω => (q ω).1) hh hq.fst).inter
      (measurableSet_gaussianCoinValid.preimage hq.snd.snd.fst)
  have hacc : Measurable (fun ω => acceptance
      (skeleton d (fun s y => f (label ω) (a ω + s) y) eta
        (x ω) (q ω).2.1 (h ω) (List.ofFn (q ω).1)).2.1) :=
    measurable_const.min (measurable_const.max (hr.snd.sub_const (1 / 2)))
  have hcoin : Measurable (fun ω => gaussianCoin (q ω).2.2.1) :=
    measurable_gaussianCoin.comp hq.snd.snd.fst
  have hchoose := hg.inter (measurableSet_le hcoin hacc)
  simp_rw [execute_output_eq]
  exact Measurable.ite hchoose hr.fst
    (hx.add (((measurable_const.mul hh).sqrt).smul hq.snd.snd.snd))

end SqrtDiffusion.Simulation.OneCoin

noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SqrtDiffusion.Simulation.OneCoin

variable {P Λ : Type*} [MeasurableSpace P] [MeasurableSpace Λ]
variable (d m : ℕ) (f : Λ → ℝ → E d → E d) (eta : ℝ)
variable (label : P → Λ) (a h : P → ℝ) (x : P → E d)

/-- Literal output function on the retained parameter and its fresh seed. -/
def parameterizedOutput (p : P × Seed d m) : E d :=
  (execute d m (fun u y => f (label p.1) (a p.1 + u) y)
    eta (h p.1) (x p.1) p.2).2.1

variable (hf : Measurable (fun p : (Λ × ℝ) × E d => f p.1.1 p.1.2 p.2))
variable (hlabel : Measurable label) (ha : Measurable a) (hh : Measurable h)
variable (hx : Measurable x)

include hf hlabel ha hh hx in
/-- The map used to push the actual fresh seed forward is genuinely jointly measurable. -/
theorem measurable_parameterizedOutput :
    Measurable (parameterizedOutput d m f eta label a h x) :=
  measurable_execute_output_parameterized d m f hf eta
    (fun p : P × Seed d m => label p.1) (fun p => a p.1) (fun p => h p.1)
    (fun p => x p.1) Prod.snd (hlabel.comp measurable_fst)
    (ha.comp measurable_fst) (hh.comp measurable_fst) (hx.comp measurable_fst) measurable_snd

/-- Draw the fixed independent seed and run the literal time-translated executor. -/
def parameterizedKernel : Kernel P (E d) :=
  (Kernel.prod Kernel.id (Kernel.const P (seedLaw d m))).map
    (parameterizedOutput d m f eta label a h x)

include hf hlabel ha hh hx in
/-- Probability is supplied by the actual seed law, with no assumed transition oracle. -/
theorem parameterizedKernel_isMarkov :
    IsMarkovKernel (parameterizedKernel d m f eta label a h x) :=
  Kernel.IsMarkovKernel.map _
    (measurable_parameterizedOutput d m f eta label a h x hf hlabel ha hh hx)

include hf hlabel ha hh hx in
/-- Every row is exactly the existing output law, at the translated drift and current state. -/
theorem parameterizedKernel_apply (p : P) :
    parameterizedKernel d m f eta label a h x p =
      outputLaw d m (fun u y => f (label p) (a p + u) y) eta (h p) (x p) := by
  rw [parameterizedKernel,
    Kernel.map_apply _ (measurable_parameterizedOutput d m f eta label a h x hf hlabel ha hh hx),
    Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map (measurable_parameterizedOutput d m f eta label a h x hf hlabel ha hh hx)
      measurable_prodMk_left]
  rfl

/-- The full input parameter is retained literally, including all history labels. -/
def retainedParameterizedKernel : Kernel P (P × E d) :=
  (Kernel.prod Kernel.id (Kernel.const P (seedLaw d m))).map
    (fun q : P × Seed d m => (q.1, parameterizedOutput d m f eta label a h x q))

include hf hlabel ha hh hx in
theorem retainedParameterizedKernel_isMarkov :
    IsMarkovKernel (retainedParameterizedKernel d m f eta label a h x) :=
  Kernel.IsMarkovKernel.map _
    (measurable_fst.prodMk
      (measurable_parameterizedOutput d m f eta label a h x hf hlabel ha hh hx))

include hf hlabel ha hh hx in
/-- Pointwise retained-row formula under the same independent seed law. -/
theorem retainedParameterizedKernel_apply_seed (p : P) :
    retainedParameterizedKernel d m f eta label a h x p =
      (seedLaw d m).map (fun q =>
        (p, (execute d m (fun u y => f (label p) (a p + u) y)
          eta (h p) (x p) q).2.1)) := by
  have hm := measurable_fst.prodMk
    (measurable_parameterizedOutput d m f eta label a h x hf hlabel ha hh hx)
  rw [retainedParameterizedKernel, Kernel.map_apply _ hm,
    Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map hm measurable_prodMk_left]
  rfl

include hf hlabel ha hh hx in
/-- Retaining a parameter changes no local output law and does not average the label. -/
theorem retainedParameterizedKernel_apply (p : P) :
    retainedParameterizedKernel d m f eta label a h x p =
      (outputLaw d m (fun u y => f (label p) (a p + u) y) eta (h p) (x p)).map
        (fun y => (p, y)) := by
  rw [retainedParameterizedKernel_apply_seed d m f eta label a h x hf hlabel ha hh hx]
  have hm : Measurable (fun q : Seed d m =>
      (execute d m (fun u y => f (label p) (a p + u) y) eta (h p) (x p) q).2.1) :=
    (measurable_parameterizedOutput d m f eta label a h x hf hlabel ha hh hx).comp
      (measurable_prodMk_left (x := p))
  rw [outputLaw, Measure.map_map measurable_prodMk_left hm]
  rfl

end SqrtDiffusion.Simulation.OneCoin

noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SqrtDiffusion.Simulation.OneCoin
open SqrtDiffusion.Algorithm.Execution ScoreProgram

variable {P H : Type*} [MeasurableSpace P] [MeasurableSpace H]
variable (d M : ℕ) {J : ℕ} (hJ : 2 ≤ J) (s h eta R : ℝ)
variable (z mean : H → E d) (stored : H → CorrectorStored J (Fin d))
variable (score : ℝ → E d → E d)
variable (label : P → H) (a length : P → ℝ) (x : P → E d)

/-- The exact v3 state field, with its complete retained label, supplies the kernel. -/
def correctorKernel : Kernel P (E d) :=
  parameterizedKernel d M (CorrectorV3.stateDrift hJ s h eta R z mean stored score)
    eta label a length x

/-- The same v3 kernel with the complete parameter retained in the output. -/
def retainedCorrectorKernel : Kernel P (P × E d) :=
  retainedParameterizedKernel d M (CorrectorV3.stateDrift hJ s h eta R z mean stored score)
    eta label a length x

variable (hz : Measurable z) (hmean : Measurable mean) (hstored : Measurable stored)
variable (hscore : Measurable (Function.uncurry score))
variable (hlabel : Measurable label) (ha : Measurable a) (hlength : Measurable length)
variable (hx : Measurable x)

include hz hmean hstored hscore hlabel ha hlength hx in
/-- The actual program's measurability supplier discharges the drift premise. -/
theorem correctorKernel_isMarkov :
    IsMarkovKernel (correctorKernel d M hJ s h eta R z mean stored score label a length x) :=
  parameterizedKernel_isMarkov d M _ eta label a length x
    (CorrectorV3.measurable_stateDrift hJ s h eta R z mean stored score hz hmean hstored hscore)
    hlabel ha hlength hx

include hz hmean hstored hscore hlabel ha hlength hx in
theorem retainedCorrectorKernel_isMarkov :
    IsMarkovKernel (retainedCorrectorKernel d M hJ s h eta R z mean stored score label a length x) :=
  retainedParameterizedKernel_isMarkov d M _ eta label a length x
    (CorrectorV3.measurable_stateDrift hJ s h eta R z mean stored score hz hmean hstored hscore)
    hlabel ha hlength hx

include hz hmean hstored hscore hlabel ha hlength hx in
/-- Exact local law of the actual retained-label v3 state drift, with absolute clock shift. -/
theorem correctorKernel_apply (p : P) :
    correctorKernel d M hJ s h eta R z mean stored score label a length x p =
      outputLaw d M (fun u y =>
        CorrectorV3.stateDrift hJ s h eta R z mean stored score (label p) (a p + u) y)
        eta (length p) (x p) :=
  parameterizedKernel_apply d M _ eta label a length x
    (CorrectorV3.measurable_stateDrift hJ s h eta R z mean stored score hz hmean hstored hscore)
    hlabel ha hlength hx p

include hz hmean hstored hscore hlabel ha hlength hx in
theorem retainedCorrectorKernel_apply_seed (p : P) :
    retainedCorrectorKernel d M hJ s h eta R z mean stored score label a length x p =
      (seedLaw d M).map (fun q =>
        (p, (execute d M (fun u y =>
          CorrectorV3.stateDrift hJ s h eta R z mean stored score (label p) (a p + u) y)
          eta (length p) (x p) q).2.1)) :=
  retainedParameterizedKernel_apply_seed d M _ eta label a length x
    (CorrectorV3.measurable_stateDrift hJ s h eta R z mean stored score hz hmean hstored hscore)
    hlabel ha hlength hx p

include hz hmean hstored hscore hlabel ha hlength hx in
/-- The kernel is also the pushforward of the actual typed, time-translated oracle program. -/
theorem correctorKernel_apply_executeOracle (p : P) :
    correctorKernel d M hJ s h eta R z mean stored score label a length x p =
      (seedLaw d M).map (fun q =>
        (run score (executeOracle d M (fun u y =>
          CorrectorV3.driftProgram hJ s h eta R (z (label p)) (mean (label p))
            (stored (label p)) (a p + u) y) eta (length p) (x p) q)).1.2.1) := by
  rw [correctorKernel_apply d M hJ s h eta R z mean stored score label a length x
    hz hmean hstored hscore hlabel ha hlength hx]
  simp only [outputLaw, run_executeOracle, CorrectorV3.stateDrift]

include hz hmean hstored hscore hlabel ha hlength hx in
/-- At zero translated start this is exactly the existing `correctorExecute` program. -/
theorem correctorKernel_apply_correctorExecute (p : P) (ha0 : a p = 0) :
    correctorKernel d M hJ s h eta R z mean stored score label a length x p =
      (seedLaw d M).map (fun q =>
        (run score (correctorExecute d M hJ s h eta R (z (label p)) (mean (label p))
          (stored (label p)) (length p) (x p) q)).1.2.1) := by
  rw [correctorKernel_apply_executeOracle d M hJ s h eta R z mean stored score label a length x
    hz hmean hstored hscore hlabel ha hlength hx]
  simp only [ha0, zero_add, correctorExecute]

end SqrtDiffusion.Simulation.OneCoin
