import SqrtDiffusion.Simulation.PhysicalBlock.BlockGuide
import SqrtDiffusion.Simulation.PhysicalTimeNestedMeasurable

/-!
# Parameterized measurability of the physical local step

`SqrtDiffusion.Simulation.PhysicalTimeNestedMeasurable` proves joint
measurability of the physical nested skeleton and of the executed output for a
*fixed* guide `gamma`. In the equal-physical-block subdivision
(`PhysicalTimeSubdivisionProgram.subdivision`) block `j` is run with the
re-centred guide `blockGuide d alpha gamma a x`, whose parameters `(a, x)`
contain the random endpoint of the preceding block. This file re-runs the two
inductions with the guide itself a measurable function of a retained parameter.

The results are deterministic measurability facts: no positivity, boundedness,
accuracy or cost claim is made, and the guards, acceptance branch and
independent reference fallback of the local step are retained pointwise.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

namespace SqrtDiffusion.Simulation.PhysicalTime

open OneCoin

variable {d : ℕ} {Λ Ω : Type*} [MeasurableSpace Λ] [MeasurableSpace Ω]

/-- Joint measurability of the physical skeleton endpoint and its shared nested
statistic, with a measurable drift label, measurable guide parameter, absolute
starting time, local horizon, leaf and allocated step seeds. The local query at
`u` uses the absolute time `a + u`; the guide is read in local time. -/
theorem measurable_skeleton_pair_parameterized (f : Λ → ℝ → E d → E d)
    (hf : Measurable (fun p : (Λ × ℝ) × E d => f p.1.1 p.1.2 p.2))
    (eta alpha : ℝ) (G : Λ → ℝ → E d)
    (hG : Measurable (fun p : Λ × ℝ => G p.1 p.2)) (m : ℕ)
    (label : Ω → Λ) (a t : Ω → ℝ) (leaf : Ω → E d) (q : Ω → Fin m → StepSeed d)
    (hlabel : Measurable label) (ha : Measurable a) (ht : Measurable t)
    (hl : Measurable leaf) (hq : Measurable q) :
    Measurable (fun ω =>
      ((skeleton d (fun u y => f (label ω) (a ω + u) y) eta alpha (G (label ω))
          (leaf ω) (t ω) (List.ofFn (q ω))).1,
       (skeleton d (fun u y => f (label ω) (a ω + u) y) eta alpha (G (label ω))
          (leaf ω) (t ω) (List.ofFn (q ω))).2.1)) := by
  have hV : Measurable (variance eta alpha) := measurable_variance eta alpha
  have hD : Measurable (damping alpha) := measurable_damping alpha
  induction m generalizing t leaf with
  | zero =>
    simp only [List.ofFn_zero, skeleton]
    exact ((hG.comp (hlabel.prodMk ht)).add
      (((hV.comp ht).sqrt).smul hl)).prodMk measurable_const
  | succ m ih =>
    let v : Ω → ℝ := fun ω => gaussianCoin ((q ω) 0).1
    let u : Ω → ℝ := fun ω => t ω * (1 - (v ω) ^ 2)
    have hv : Measurable v :=
      measurable_gaussianCoin.comp ((measurable_pi_apply 0).comp hq).fst
    have hu : Measurable u := ht.mul (measurable_const.sub (hv.pow_const 2))
    have htail : Measurable (fun ω => fun i : Fin m => (q ω) i.succ) :=
      Measurable.of_eval fun i => (measurable_pi_apply i.succ).comp hq
    have hi := ih u leaf (fun ω i => (q ω) i.succ) hu hl htail
    have hnoise : Measurable (fun ω => ((q ω) 0).2) :=
      ((measurable_pi_apply 0).comp hq).snd
    have hquery := hf.comp ((hlabel.prodMk (ha.add hu)).prodMk hi.fst)
    have hscale : Measurable (fun ω => weightScale eta alpha (t ω) (u ω)) := by
      unfold weightScale
      exact ((measurable_const.mul ((ht.mul (ht.sub hu)).sqrt)).mul
        (hD.comp (ht.sub hu))).div ((hV.comp (ht.sub hu)).sqrt)
    have hw := hscale.mul (hquery.inner hnoise)
    have hout := ((hG.comp (hlabel.prodMk ht)).add ((hD.comp (ht.sub hu)).smul
      (hi.fst.sub (hG.comp (hlabel.prodMk hu))))).add
      (((hV.comp (ht.sub hu)).sqrt).smul hnoise)
    simpa only [List.ofFn_succ, skeleton, referenceDraw, referenceMean,
      v, u, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, Pi.smul_apply', Pi.sub_apply,
      Function.comp_def] using
      hout.prodMk (measurable_const.add (hw.mul hi.snd))

/-- Joint measurability of the executed physical local output, including its
validity guards, acceptance decision and independent reference fallback. The
nesting depth, diffusion strength and damping are fixed; the label, guide
parameter, absolute starting time, block length and every seed coordinate may
vary measurably with the parameter. -/
theorem measurable_execute_output_parameterized (d m : ℕ) (f : Λ → ℝ → E d → E d)
    (hf : Measurable (fun p : (Λ × ℝ) × E d => f p.1.1 p.1.2 p.2))
    (eta alpha : ℝ) (G : Λ → ℝ → E d)
    (hG : Measurable (fun p : Λ × ℝ => G p.1 p.2))
    (label : Ω → Λ) (a h : Ω → ℝ) (q : Ω → Seed d m)
    (hlabel : Measurable label) (ha : Measurable a) (hh : Measurable h)
    (hq : Measurable q) :
    Measurable (fun ω =>
      (execute d m (fun u y => f (label ω) (a ω + u) y) eta alpha (h ω)
        (G (label ω)) (q ω)).2.1) := by
  classical
  have hr := measurable_skeleton_pair_parameterized f hf eta alpha G hG m label a h
    (fun ω => (q ω).2.1) (fun ω => (q ω).1) hlabel ha hh hq.snd.fst hq.fst
  have hguard : MeasurableSet {ω |
      valid d (h ω) (List.ofFn (q ω).1) ∧ gaussianCoinValid (q ω).2.2.1} :=
    (OneCoin.measurableSet_valid m h (fun ω => (q ω).1) hh hq.fst).inter
      (measurableSet_gaussianCoinValid.preimage hq.snd.snd.fst)
  have hacc : Measurable (fun ω => acceptance
      (skeleton d (fun u y => f (label ω) (a ω + u) y) eta alpha (G (label ω))
        (q ω).2.1 (h ω) (List.ofFn (q ω).1)).2.1) :=
    measurable_const.min (measurable_const.max (hr.snd.sub_const (1 / 2)))
  have hcoin : Measurable (fun ω => gaussianCoin (q ω).2.2.1) :=
    measurable_gaussianCoin.comp hq.snd.snd.fst
  simp_rw [execute_output_eq]
  exact Measurable.ite (hguard.inter (measurableSet_le hcoin hacc)) hr.fst
    ((hG.comp (hlabel.prodMk hh)).add
      ((((measurable_variance eta alpha).comp hh).sqrt).smul hq.snd.snd.snd))

end SqrtDiffusion.Simulation.PhysicalTime

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace SqrtDiffusion.Simulation.PhysicalTime

open OneCoin

variable {d : ℕ} {Λ Ω : Type*} [MeasurableSpace Λ] [MeasurableSpace Ω]

/-- The block parameter actually carried by the subdivision: the retained label,
the block's absolute starting time and its (random) starting state. -/
abbrev BlockParam (d : ℕ) (Λ : Type*) := Λ × ℝ × E d

/-- The re-centred guide, as a measurable function of the block parameter. -/
def blockParamGuide (d : ℕ) (alpha : ℝ) (gamma : ℝ → E d)
    (p : BlockParam d Λ) (u : ℝ) : E d :=
  blockGuide d alpha gamma p.2.1 p.2.2 u

theorem measurable_blockParamGuide (d : ℕ) (alpha : ℝ) {gamma : ℝ → E d}
    (hgamma : Measurable gamma) :
    Measurable (fun p : BlockParam d Λ × ℝ => blockParamGuide d alpha gamma p.1 p.2) :=
  measurable_blockGuide_comp d alpha hgamma measurable_fst.snd.fst
    measurable_fst.snd.snd measurable_snd

/-- Joint measurability of the physical skeleton with the subdivision's own
re-centred guide: the block's absolute starting time and starting state enter
the guide, and both may vary measurably with the parameter. -/
theorem measurable_skeleton_pair_blockGuide (f : Λ → ℝ → E d → E d)
    (hf : Measurable (fun p : (Λ × ℝ) × E d => f p.1.1 p.1.2 p.2))
    (eta alpha : ℝ) {gamma : ℝ → E d} (hgamma : Measurable gamma) (m : ℕ)
    (label : Ω → Λ) (a t : Ω → ℝ) (x leaf : Ω → E d) (q : Ω → Fin m → StepSeed d)
    (hlabel : Measurable label) (ha : Measurable a) (ht : Measurable t)
    (hx : Measurable x) (hl : Measurable leaf) (hq : Measurable q) :
    Measurable (fun ω =>
      ((skeleton d (fun u y => f (label ω) (a ω + u) y) eta alpha
          (blockGuide d alpha gamma (a ω) (x ω))
          (leaf ω) (t ω) (List.ofFn (q ω))).1,
       (skeleton d (fun u y => f (label ω) (a ω + u) y) eta alpha
          (blockGuide d alpha gamma (a ω) (x ω))
          (leaf ω) (t ω) (List.ofFn (q ω))).2.1)) := by
  have hf' : Measurable
      (fun p : (BlockParam d Λ × ℝ) × E d => (fun l : BlockParam d Λ => f l.1) p.1.1 p.1.2 p.2) :=
    hf.comp ((measurable_fst.fst.fst.prodMk measurable_fst.snd).prodMk measurable_snd)
  exact measurable_skeleton_pair_parameterized (fun l : BlockParam d Λ => f l.1) hf'
    eta alpha (blockParamGuide d alpha gamma) (measurable_blockParamGuide d alpha hgamma)
    m (fun ω => (label ω, a ω, x ω)) a t leaf q
    (hlabel.prodMk (ha.prodMk hx)) ha ht hl hq

/-- Joint measurability of the executed physical local output with the
subdivision's own re-centred guide, in the label, the block's absolute starting
time, its starting state and the seed. -/
theorem measurable_execute_output_blockGuide (d m : ℕ) (f : Λ → ℝ → E d → E d)
    (hf : Measurable (fun p : (Λ × ℝ) × E d => f p.1.1 p.1.2 p.2))
    (eta alpha : ℝ) {gamma : ℝ → E d} (hgamma : Measurable gamma)
    (label : Ω → Λ) (a h : Ω → ℝ) (x : Ω → E d) (q : Ω → Seed d m)
    (hlabel : Measurable label) (ha : Measurable a) (hh : Measurable h)
    (hx : Measurable x) (hq : Measurable q) :
    Measurable (fun ω =>
      (execute d m (fun u y => f (label ω) (a ω + u) y) eta alpha (h ω)
        (blockGuide d alpha gamma (a ω) (x ω)) (q ω)).2.1) := by
  have hf' : Measurable
      (fun p : (BlockParam d Λ × ℝ) × E d => (fun l : BlockParam d Λ => f l.1) p.1.1 p.1.2 p.2) :=
    hf.comp ((measurable_fst.fst.fst.prodMk measurable_fst.snd).prodMk measurable_snd)
  exact measurable_execute_output_parameterized d m (fun l : BlockParam d Λ => f l.1) hf'
    eta alpha (blockParamGuide d alpha gamma) (measurable_blockParamGuide d alpha hgamma)
    (fun ω => (label ω, a ω, x ω)) a h q
    (hlabel.prodMk (ha.prodMk hx)) ha hh hq

/-- The subdivision's own form: one block of `subdivision`, with the drift and
guide exactly as `PhysicalTimeSubdivisionProgram.subdivision` supplies them,
is a measurable function of the retained parameter and the fresh seed. -/
theorem measurable_subdivision_head_output (d m : ℕ) (f : Λ → ℝ → E d → E d)
    (hf : Measurable (fun p : (Λ × ℝ) × E d => f p.1.1 p.1.2 p.2))
    (eta alpha delta : ℝ) {gamma : ℝ → E d} (hgamma : Measurable gamma)
    (label : Ω → Λ) (a : Ω → ℝ) (x : Ω → E d) (q : Ω → Seed d m)
    (hlabel : Measurable label) (ha : Measurable a) (hx : Measurable x)
    (hq : Measurable q) :
    Measurable (fun ω =>
      (execute d m (fun u y => f (label ω) (a ω + u) y) eta alpha delta
        (blockGuide d alpha gamma (a ω) (x ω)) (q ω)).2.1) :=
  measurable_execute_output_blockGuide d m f hf eta alpha hgamma label a
    (fun _ => delta) x q hlabel ha measurable_const hx hq

/-- Re-centred guide for a jointly measurable retained-label guide family. -/
def blockParamGuideFamily (d : ℕ) (alpha : ℝ) (gamma : Λ → ℝ → E d)
    (p : BlockParam d Λ) (u : ℝ) : E d :=
  blockGuide d alpha (gamma p.1) p.2.1 p.2.2 u

theorem measurable_blockParamGuideFamily (d : ℕ) (alpha : ℝ)
    {gamma : Λ → ℝ → E d}
    (hgamma : Measurable (fun p : Λ × ℝ => gamma p.1 p.2)) :
    Measurable (fun p : BlockParam d Λ × ℝ =>
      blockParamGuideFamily d alpha gamma p.1 p.2) := by
  unfold blockParamGuideFamily blockGuide
  exact (hgamma.comp (measurable_fst.fst.prodMk
    (measurable_fst.snd.fst.add measurable_snd))).add
    (((measurable_const.mul measurable_snd).exp).smul
      (measurable_fst.snd.snd.sub (hgamma.comp
        (measurable_fst.fst.prodMk measurable_fst.snd.fst))))

/-- Joint measurability with the retained label entering the guide itself. -/
theorem measurable_execute_output_blockGuide_family (d m : ℕ)
    (f : Λ → ℝ → E d → E d)
    (hf : Measurable (fun p : (Λ × ℝ) × E d => f p.1.1 p.1.2 p.2))
    (eta alpha : ℝ) {gamma : Λ → ℝ → E d}
    (hgamma : Measurable (fun p : Λ × ℝ => gamma p.1 p.2))
    (label : Ω → Λ) (a h : Ω → ℝ) (x : Ω → E d) (q : Ω → Seed d m)
    (hlabel : Measurable label) (ha : Measurable a) (hh : Measurable h)
    (hx : Measurable x) (hq : Measurable q) :
    Measurable (fun ω =>
      (execute d m (fun u y => f (label ω) (a ω + u) y) eta alpha (h ω)
        (blockGuide d alpha (gamma (label ω)) (a ω) (x ω)) (q ω)).2.1) := by
  have hf' : Measurable
      (fun p : (BlockParam d Λ × ℝ) × E d =>
        (fun l : BlockParam d Λ => f l.1) p.1.1 p.1.2 p.2) :=
    hf.comp ((measurable_fst.fst.fst.prodMk measurable_fst.snd).prodMk measurable_snd)
  exact measurable_execute_output_parameterized d m (fun l : BlockParam d Λ => f l.1) hf'
    eta alpha (blockParamGuideFamily d alpha gamma)
    (measurable_blockParamGuideFamily d alpha hgamma)
    (fun ω => (label ω, a ω, x ω)) a h q
    (hlabel.prodMk (ha.prodMk hx)) ha hh hq

end SqrtDiffusion.Simulation.PhysicalTime

