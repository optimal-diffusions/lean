import SqrtDiffusion.Simulation.GaussianCoin
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace
namespace SqrtDiffusion.Simulation.OneCoin

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Site (d : ℕ) := ℝ × E d
abbrev StepSeed (d : ℕ) := GaussianCoinSeed × E d
/-- Endpoint, U, outer-to-inner weights, executed count and inner-to-outer query trace. -/
abbrev Record (d : ℕ) := E d × ℝ × List ℝ × ℕ × List (Site d)

/-- Sum of all nonempty initial products. The same weights are reused at every order. -/
def prefixProductsSum : List ℝ → ℝ
  | [] => 0
  | w :: ws => w * (1 + prefixProductsSum ws)

/-- Literal backwards skeleton evaluation. Each drift query is bound once,
after the recursively constructed inner endpoint, exactly as in the v3 source. -/
def skeleton (d : ℕ) (f : ℝ → E d → E d) (eta : ℝ) (x leaf : E d) :
    ℝ → List (StepSeed d) → Record d
  | t, [] => (x + Real.sqrt (2*eta*t) • leaf, 1, [], 0, [])
  | t, q :: qs =>
    let u := t * (1 - (gaussianCoin q.1)^2)
    let inner := skeleton d f eta x leaf u qs
    let query := f u inner.1
    let w := Real.sqrt (2*t/eta) * ⟪query, q.2⟫
    (inner.1 + Real.sqrt (2*eta*(t-u)) • q.2,
      1+w*inner.2.1, w::inner.2.2.1, inner.2.2.2.1+1,
      inner.2.2.2.2 ++ [(u,inner.1)])

/-- The guards are checked before any drift query; repeated/zero times take fallback. -/
def valid (d : ℕ) : ℝ → List (StepSeed d) → Prop
  | _, [] => True
  | t, q :: qs =>
    gaussianCoinValid q.1 ∧
      0 < t*(1-(gaussianCoin q.1)^2) ∧ t*(1-(gaussianCoin q.1)^2) < t ∧
      valid d (t*(1-(gaussianCoin q.1)^2)) qs

def acceptance (u : ℝ) : ℝ := min 1 (max 0 (u-1/2))

/-- Exactly one coin, with a separately supplied Gaussian fallback coordinate. -/
def localStep (d : ℕ) (f : ℝ → E d → E d) (eta h : ℝ) (x leaf : E d)
    (qs : List (StepSeed d)) (coin : GaussianCoinSeed) (fallback : E d) :
    Bool × Record d := by
  classical
  let y := x + Real.sqrt (2*eta*h) • fallback
  exact if valid d h qs ∧ gaussianCoinValid coin then
    let r := skeleton d f eta x leaf h qs
    let accepted := decide (gaussianCoin coin ≤ acceptance r.2.1)
    (accepted, (if accepted then r.1 else y), r.2)
  else (false, y, 1, [], 0, [])

variable (d : ℕ) (f : ℝ → E d → E d) (eta : ℝ) (x leaf : E d)

theorem skeleton_count (t : ℝ) (qs : List (StepSeed d)) :
    (skeleton d f eta x leaf t qs).2.2.2.1 = qs.length := by
  induction qs generalizing t with
  | nil => rfl
  | cons q qs ih => simp only [skeleton, ih, List.length_cons]

theorem skeleton_weights_length (t : ℝ) (qs : List (StepSeed d)) :
    (skeleton d f eta x leaf t qs).2.2.1.length = qs.length := by
  induction qs generalizing t with
  | nil => rfl
  | cons q qs ih => simp only [skeleton, List.length_cons, ih]

theorem skeleton_trace_length (t : ℝ) (qs : List (StepSeed d)) :
    (skeleton d f eta x leaf t qs).2.2.2.2.length = qs.length := by
  induction qs generalizing t with
  | nil => rfl
  | cons q qs ih => simp only [skeleton, List.length_append, List.length_nil, ih, List.length_cons]

theorem skeleton_statistic (t : ℝ) (qs : List (StepSeed d)) :
    (skeleton d f eta x leaf t qs).2.1 =
      1 + prefixProductsSum (skeleton d f eta x leaf t qs).2.2.1 := by
  induction qs generalizing t with
  | nil => simp [skeleton, prefixProductsSum]
  | cons q qs ih => simp only [skeleton, prefixProductsSum, ih]

theorem acceptance_mem (u : ℝ) : acceptance u ∈ Icc (0:ℝ) 1 := by
  exact ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩

theorem localStep_count_le (t : ℝ) (qs : List (StepSeed d))
    (coin : GaussianCoinSeed) (fallback : E d) :
    (localStep d f eta t x leaf qs coin fallback).2.2.2.2.1 ≤ qs.length := by
  classical
  unfold localStep
  split_ifs
  · exact (skeleton_count d f eta x leaf t qs).le
  · exact Nat.zero_le _

/-- The law allocates mutually independent time uniforms, skeleton increments,
initial leaf Gaussian, sole acceptance coin, and fallback Gaussian. -/
abbrev Seed (d m : ℕ) := (Fin m → StepSeed d) × E d × GaussianCoinSeed × E d

def seedLaw (d m : ℕ) : Measure (Seed d m) :=
  (Measure.pi fun _ : Fin m => gaussianCoinLaw.prod (stdGaussian (E d))).prod
    ((stdGaussian (E d)).prod (gaussianCoinLaw.prod (stdGaussian (E d))))

instance (d m : ℕ) : IsProbabilityMeasure (seedLaw d m) := by
  unfold seedLaw
  infer_instance

/-- The exact m-step, one-coin local program. -/
def execute (d m : ℕ) (f : ℝ → E d → E d) (eta h : ℝ) (x : E d)
    (q : Seed d m) : Bool × Record d :=
  localStep d f eta h x q.2.1 (List.ofFn q.1) q.2.2.1 q.2.2.2

theorem execute_count_le (m : ℕ) (t : ℝ) (q : Seed d m) :
    (execute d m f eta t x q).2.2.2.2.1 ≤ m := by
  simpa only [execute,List.length_ofFn] using
    localStep_count_le d f eta x q.2.1 t (List.ofFn q.1) q.2.2.1 q.2.2.2

theorem execute_count_of_valid (m : ℕ) (t : ℝ) (q : Seed d m)
    (hv : valid d t (List.ofFn q.1) ∧ gaussianCoinValid q.2.2.1) :
    (execute d m f eta t x q).2.2.2.2.1 = m := by
  classical
  simp only [execute,localStep,ite_eq_left hv]
  simpa only [List.length_ofFn] using skeleton_count d f eta x q.2.1 t (List.ofFn q.1)

theorem execute_invalid (m : ℕ) (t : ℝ) (q : Seed d m)
    (hv : ¬(valid d t (List.ofFn q.1) ∧ gaussianCoinValid q.2.2.1)) :
    execute d m f eta t x q =
      (false, x + Real.sqrt (2*eta*t) • q.2.2.2, 1, [], 0, []) := by
  classical
  simp only [execute,localStep,ite_eq_right hv]

end SqrtDiffusion.Simulation.OneCoin
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace
namespace SqrtDiffusion.Simulation.OneCoin
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Joint measurability of the actual endpoint and computed shared statistic. -/
theorem measurable_skeleton_pair (f : ℝ → E d → E d)
    (hf : Measurable (Function.uncurry f)) (eta : ℝ) (m : ℕ)
    (t : Ω → ℝ) (x leaf : Ω → E d) (q : Ω → Fin m → StepSeed d)
    (ht : Measurable t) (hx : Measurable x) (hl : Measurable leaf) (hq : Measurable q) :
    Measurable (fun ω =>
      ((skeleton d f eta (x ω) (leaf ω) (t ω) (List.ofFn (q ω))).1,
       (skeleton d f eta (x ω) (leaf ω) (t ω) (List.ofFn (q ω))).2.1)) := by
  induction m generalizing t x leaf with
  | zero =>
    simp only [List.ofFn_zero,skeleton]
    exact (hx.add (((measurable_const.mul ht).sqrt).smul hl)).prodMk measurable_const
  | succ m ih =>
    let v : Ω → ℝ := fun ω => gaussianCoin ((q ω) 0).1
    let u : Ω → ℝ := fun ω => t ω * (1-(v ω)^2)
    have hv : Measurable v := measurable_gaussianCoin.comp ((measurable_pi_apply 0).comp hq).fst
    have hu : Measurable u := ht.mul (measurable_const.sub (hv.pow_const 2))
    have htail : Measurable (fun ω => fun i : Fin m => (q ω) i.succ) :=
      Measurable.of_eval fun i => (measurable_pi_apply i.succ).comp hq
    have hi := ih u x leaf (fun ω i => (q ω) i.succ) hu hx hl htail
    have hG : Measurable (fun ω => ((q ω) 0).2) := ((measurable_pi_apply 0).comp hq).snd
    have hquery := hf.comp (hu.prodMk hi.fst)
    have hw : Measurable (fun ω => Real.sqrt (2*(t ω)/eta) *
        ⟪f (u ω) (skeleton d f eta (x ω) (leaf ω) (u ω) (List.ofFn (fun i : Fin m => (q ω) i.succ))).1,
          ((q ω) 0).2⟫) :=
      (((measurable_const.mul ht).div_const eta).sqrt).mul (hquery.inner hG)
    have hinc : Measurable (fun ω => Real.sqrt (2*eta*(t ω-u ω)) • ((q ω) 0).2) :=
      (((measurable_const.mul (ht.sub hu)).sqrt).smul hG)
    simpa only [List.ofFn_succ,skeleton,v,u,Pi.add_apply,Pi.mul_apply] using
      (hi.fst.add hinc).prodMk
        (measurable_const.add (hw.mul hi.snd))

/-- Every guard is a measurable function of the allocated seed; no drift is queried here. -/
theorem measurableSet_valid (m : ℕ) (t : Ω → ℝ) (q : Ω → Fin m → StepSeed d)
    (ht : Measurable t) (hq : Measurable q) :
    MeasurableSet {ω | valid d (t ω) (List.ofFn (q ω))} := by
  induction m generalizing t with
  | zero => simp only [List.ofFn_zero,valid,ofPred_true]; exact MeasurableSet.univ
  | succ m ih =>
    let v : Ω → ℝ := fun ω => gaussianCoin ((q ω) 0).1
    let u : Ω → ℝ := fun ω => t ω * (1-(v ω)^2)
    have hv : Measurable v := measurable_gaussianCoin.comp ((measurable_pi_apply 0).comp hq).fst
    have hu : Measurable u := ht.mul (measurable_const.sub (hv.pow_const 2))
    have htail : Measurable (fun ω => fun i : Fin m => (q ω) i.succ) :=
      Measurable.of_eval fun i => (measurable_pi_apply i.succ).comp hq
    simpa only [List.ofFn_succ,valid,u,v,Set.ofPred_and,Set.preimage_ofPred_eq,Function.comp_apply] using
      (measurableSet_gaussianCoinValid.preimage ((measurable_pi_apply 0).comp hq).fst).inter
      ((measurableSet_lt (measurable_const (a := (0:ℝ))) hu).inter
        ((measurableSet_lt hu ht).inter (ih u _ hu htail)))

end SqrtDiffusion.Simulation.OneCoin
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
namespace SqrtDiffusion.Simulation.OneCoin

/-- The Gaussian-generated uniform is strictly interior almost surely. -/
theorem gaussianCoin_interior_ae : ∀ᵐ g ∂gaussianCoinLaw, gaussianCoin g ∈ Ioo (0:ℝ) 1 := by
  have hu : ∀ᵐ v ∂uniformCoin, v ∈ Ioo (0:ℝ) 1 := by
    rw [uniformCoin, ← Measure.restrict_congr_set (Ioo_ae_eq_Icc : Ioo (0:ℝ) 1 =ᵐ[volume] Icc 0 1)]
    exact ae_restrict_mem measurableSet_Ioo
  have hm : ∀ᵐ v ∂gaussianCoinLaw.map gaussianCoin, v ∈ Ioo (0:ℝ) 1 := by
    rw [gaussianCoin_law]
    exact hu
  exact ae_of_ae_map measurable_gaussianCoin.aemeasurable hm

/-- Every strictly interior allocated uniform gives strictly descending positive times. -/
theorem valid_of_interior (d : ℕ) (qs : List (StepSeed d))
    (hq : ∀ q ∈ qs, gaussianCoinValid q.1 ∧ gaussianCoin q.1 ∈ Ioo (0:ℝ) 1)
    {t : ℝ} (ht : 0 < t) : valid d t qs := by
  induction qs generalizing t with
  | nil => trivial
  | cons q qs ih =>
    have hv := hq q List.mem_cons_self
    have hsq : 0 < (gaussianCoin q.1)^2 := sq_pos_of_pos hv.2.1
    have hsq1 : (gaussianCoin q.1)^2 < 1 := by nlinarith [hv.2.1,hv.2.2]
    have hu : 0 < t*(1-(gaussianCoin q.1)^2) := mul_pos ht (by linarith)
    refine ⟨hv.1,hu,?_,ih (fun a ha => hq a (List.mem_cons_of_mem _ ha)) hu⟩
    nlinarith [mul_pos ht hsq]

/-- All exceptional denominator/repeated-time guards are null under the actual seed law. -/
theorem execute_valid_ae (d m : ℕ) {h : ℝ} (hh : 0 < h) :
    ∀ᵐ q ∂seedLaw d m, valid d h (List.ofFn q.1) ∧ gaussianCoinValid q.2.2.1 := by
  have hs : ∀ᵐ q : StepSeed d ∂gaussianCoinLaw.prod (stdGaussian (E d)),
      gaussianCoinValid q.1 ∧ gaussianCoin q.1 ∈ Ioo (0:ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae (gaussianCoinValid_ae.and gaussianCoin_interior_ae)
  have ha : ∀ᵐ q ∂(Measure.pi fun _ : Fin m => gaussianCoinLaw.prod (stdGaussian (E d))),
      ∀ i, gaussianCoinValid (q i).1 ∧ gaussianCoin (q i).1 ∈ Ioo (0:ℝ) 1 := by
    apply Filter.eventually_all.mpr
    intro i
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin m => gaussianCoinLaw.prod (stdGaussian (E d))) (i := i)).eventually hs
  have hleft : ∀ᵐ q ∂seedLaw d m,
      ∀ i, gaussianCoinValid (q.1 i).1 ∧ gaussianCoin (q.1 i).1 ∈ Ioo (0:ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae ha
  have hright : ∀ᵐ q ∂seedLaw d m, gaussianCoinValid q.2.2.1 :=
    Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_snd.ae
        (Measure.quasiMeasurePreserving_fst.ae gaussianCoinValid_ae))
  filter_upwards [hleft,hright] with q hq hc
  refine ⟨valid_of_interior d (List.ofFn q.1) ?_ hh,hc⟩
  intro a ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  exact hq i

/-- The literal executed count is m almost surely, not merely an expectation bound. -/
theorem execute_count_ae (d m : ℕ) (f : ℝ → E d → E d) (eta h : ℝ)
    (x : E d) (hh : 0 < h) :
    ∀ᵐ q ∂seedLaw d m, (execute d m f eta h x q).2.2.2.2.1 = m := by
  filter_upwards [execute_valid_ae d m hh] with q hq
  exact execute_count_of_valid d f eta x m h q hq

end SqrtDiffusion.Simulation.OneCoin
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SqrtDiffusion.Simulation.OneCoin
attribute [local instance] Classical.propDecidable

/-- The exceptional guard and the single coin decide between the one skeleton
endpoint and the separately allocated fallback coordinate. -/
theorem execute_output_eq (d m : ℕ) (f : ℝ → E d → E d) (eta h : ℝ)
    (x : E d) (q : Seed d m) :
    (execute d m f eta h x q).2.1 =
      if (valid d h (List.ofFn q.1) ∧ gaussianCoinValid q.2.2.1) ∧
          gaussianCoin q.2.2.1 ≤ acceptance (skeleton d f eta x q.2.1 h (List.ofFn q.1)).2.1
      then (skeleton d f eta x q.2.1 h (List.ofFn q.1)).1
      else x + Real.sqrt (2*eta*h) • q.2.2.2 := by
  classical
  unfold execute localStep
  split_ifs <;> simp_all

/-- Actual local output measurability for a bounded-measurable drift supplier.
The bound is not needed for this deterministic measurability fact. -/
theorem measurable_execute_output (d m : ℕ) (f : ℝ → E d → E d)
    (hf : Measurable (Function.uncurry f)) (eta h : ℝ) (x : E d) :
    Measurable (fun q : Seed d m => (execute d m f eta h x q).2.1) := by
  have hr := measurable_skeleton_pair f hf eta m (fun _ : Seed d m => h)
    (fun _ => x) (fun q => q.2.1) Prod.fst measurable_const measurable_const
      measurable_snd.fst measurable_fst
  have hg : MeasurableSet {q : Seed d m |
      valid d h (List.ofFn q.1) ∧ gaussianCoinValid q.2.2.1} :=
    (measurableSet_valid m (fun _ => h) Prod.fst measurable_const measurable_fst).inter
      (measurableSet_gaussianCoinValid.preimage measurable_snd.snd.fst)
  have ha : Measurable (fun q : Seed d m => acceptance
      (skeleton d f eta x q.2.1 h (List.ofFn q.1)).2.1) :=
    measurable_const.min (measurable_const.max (hr.snd.sub_const (1/2)))
  have hcoin := measurable_gaussianCoin.comp (measurable_snd.snd.fst :
    Measurable (fun q : Seed d m => q.2.2.1))
  have hchoose := hg.inter (measurableSet_le hcoin ha)
  simp_rw [execute_output_eq]
  exact Measurable.ite hchoose hr.fst
    (measurable_const.add (measurable_snd.snd.snd.const_smul (Real.sqrt (2*eta*h))))

/-- Actual one-coin pushforward on its explicitly independent Gaussian seed law. -/
def outputLaw (d m : ℕ) (f : ℝ → E d → E d) (eta h : ℝ) (x : E d) : Measure (E d) :=
  (seedLaw d m).map (fun q => (execute d m f eta h x q).2.1)

theorem isProbabilityMeasure_outputLaw (d m : ℕ) (f : ℝ → E d → E d)
    (hf : Measurable (Function.uncurry f)) (eta h : ℝ) (x : E d) :
    IsProbabilityMeasure (outputLaw d m f eta h x) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_execute_output d m f hf eta h x).aemeasurable).mpr inferInstance

end SqrtDiffusion.Simulation.OneCoin
