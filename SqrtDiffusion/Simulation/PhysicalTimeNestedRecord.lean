import SqrtDiffusion.Simulation.PhysicalTimeReference
import SqrtDiffusion.Simulation.NestedOneCoinRecord

/-! Literal physical-time damped skeleton from frozen top_down_proof, lines 2633–2664.
This additive construction does not change the active transformed-clock corrector.
The drift f is the physical additive correction, with no normalization.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace
namespace SqrtDiffusion.Simulation.PhysicalTime
open OneCoin

/-- Physical parametrix factor; source-facing uses require eta>0, alpha≥0, 0≤u<t. -/
def weightScale (eta alpha t u : ℝ) : ℝ :=
  2 * Real.sqrt (t*(t-u)) * damping alpha (t-u) / Real.sqrt (variance eta alpha (t-u))

/-- Outer-to-inner physical times, inner-to-outer queries, reused nested products. -/
def skeleton (d : ℕ) (f : ℝ → E d → E d) (eta alpha : ℝ)
    (gamma : ℝ → E d) (leaf : E d) : ℝ → List (StepSeed d) → Record d
  | t, [] => (gamma t + Real.sqrt (variance eta alpha t) • leaf, 1, [], 0, [])
  | t, q :: qs =>
    let u := t * (1 - (gaussianCoin q.1)^2)
    let inner := skeleton d f eta alpha gamma leaf u qs
    let query := f u inner.1
    let w := weightScale eta alpha t u * ⟪query, q.2⟫
    (referenceDraw d eta alpha gamma u t inner.1 q.2,
      1+w*inner.2.1, w::inner.2.2.1, inner.2.2.2.1+1,
      inner.2.2.2.2 ++ [(u,inner.1)])

/-- Invalid/repeated-time seeds take the independent reference fallback before any query. -/
def localStep (d : ℕ) (f : ℝ → E d → E d) (eta alpha h : ℝ)
    (gamma : ℝ → E d) (leaf : E d) (qs : List (StepSeed d))
    (coin : GaussianCoinSeed) (fallback : E d) : Bool × Record d := by
  classical
  let y := gamma h + Real.sqrt (variance eta alpha h) • fallback
  exact if valid d h qs ∧ gaussianCoinValid coin then
    let r := skeleton d f eta alpha gamma leaf h qs
    let accepted := decide (gaussianCoin coin ≤ acceptance r.2.1)
    (accepted, (if accepted then r.1 else y), r.2)
  else (false, y, 1, [], 0, [])

variable (d : ℕ) (f : ℝ → E d → E d) (eta alpha : ℝ) (gamma : ℝ → E d) (leaf : E d)

theorem skeleton_count (t : ℝ) (qs : List (StepSeed d)) :
    (skeleton d f eta alpha gamma leaf t qs).2.2.2.1 = qs.length := by
  induction qs generalizing t with
  | nil => rfl
  | cons q qs ih => simp only [skeleton, ih, List.length_cons]

theorem skeleton_weights_length (t : ℝ) (qs : List (StepSeed d)) :
    (skeleton d f eta alpha gamma leaf t qs).2.2.1.length = qs.length := by
  induction qs generalizing t with
  | nil => rfl
  | cons q qs ih => simp only [skeleton, List.length_cons, ih]

theorem skeleton_trace_length (t : ℝ) (qs : List (StepSeed d)) :
    (skeleton d f eta alpha gamma leaf t qs).2.2.2.2.length = qs.length := by
  induction qs generalizing t with
  | nil => rfl
  | cons q qs ih => simp only [skeleton, List.length_append, List.length_nil, ih, List.length_cons]

theorem skeleton_statistic (t : ℝ) (qs : List (StepSeed d)) :
    (skeleton d f eta alpha gamma leaf t qs).2.1 =
      1 + prefixProductsSum (skeleton d f eta alpha gamma leaf t qs).2.2.1 := by
  induction qs generalizing t with
  | nil => simp [skeleton, prefixProductsSum]
  | cons q qs ih => simp only [skeleton, prefixProductsSum, ih]

theorem acceptance_mem (u : ℝ) : acceptance u ∈ Icc (0:ℝ) 1 := by
  exact ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩

theorem localStep_count_le (t : ℝ) (qs : List (StepSeed d))
    (coin : GaussianCoinSeed) (fallback : E d) :
    (localStep d f eta alpha t gamma leaf qs coin fallback).2.2.2.2.1 ≤ qs.length := by
  classical
  unfold localStep
  split_ifs
  · exact (skeleton_count d f eta alpha gamma leaf t qs).le
  · exact Nat.zero_le _

/-- The exact m-step, one-coin local program. -/
def execute (d m : ℕ) (f : ℝ → E d → E d) (eta alpha h : ℝ) (gamma : ℝ → E d)
    (q : Seed d m) : Bool × Record d :=
  localStep d f eta alpha h gamma q.2.1 (List.ofFn q.1) q.2.2.1 q.2.2.2

theorem execute_count_le (m : ℕ) (t : ℝ) (q : Seed d m) :
    (execute d m f eta alpha t gamma q).2.2.2.2.1 ≤ m := by
  simpa only [execute,List.length_ofFn] using
    localStep_count_le d f eta alpha gamma q.2.1 t (List.ofFn q.1) q.2.2.1 q.2.2.2

theorem execute_count_of_valid (m : ℕ) (t : ℝ) (q : Seed d m)
    (hv : valid d t (List.ofFn q.1) ∧ gaussianCoinValid q.2.2.1) :
    (execute d m f eta alpha t gamma q).2.2.2.2.1 = m := by
  classical
  simp only [execute,localStep,ite_eq_left hv]
  simpa only [List.length_ofFn] using skeleton_count d f eta alpha gamma q.2.1 t (List.ofFn q.1)

theorem execute_invalid (m : ℕ) (t : ℝ) (q : Seed d m)
    (hv : ¬(valid d t (List.ofFn q.1) ∧ gaussianCoinValid q.2.2.1)) :
    execute d m f eta alpha t gamma q =
      (false, gamma t + Real.sqrt (variance eta alpha t) • q.2.2.2, 1, [], 0, []) := by
  classical
  simp only [execute,localStep,ite_eq_right hv]


end SqrtDiffusion.Simulation.PhysicalTime

noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SqrtDiffusion.Simulation.PhysicalTime
open OneCoin

/-- The proposal uses reference transitions only; the drift changes weights, never the skeleton. -/
theorem skeleton_endpoint_drift_independent (d : ℕ) (f g : ℝ → E d → E d)
    (eta alpha : ℝ) (gamma : ℝ → E d) (leaf : E d) (t : ℝ) (qs : List (StepSeed d)) :
    (skeleton d f eta alpha gamma leaf t qs).1 =
      (skeleton d g eta alpha gamma leaf t qs).1 := by
  induction qs generalizing t with
  | nil => rfl
  | cons q qs ih => simp only [skeleton, ih]

@[simp] theorem skeleton_endpoint_zero (d : ℕ) (f : ℝ → E d → E d)
    (eta alpha : ℝ) (gamma : ℝ → E d) (leaf : E d) (qs : List (StepSeed d)) :
    (skeleton d f eta alpha gamma leaf 0 qs).1 = gamma 0 := by
  induction qs with
  | nil => simp [skeleton]
  | cons q qs ih => simp [skeleton, ih]

@[simp] theorem execute_endpoint_zero (d m : ℕ) (f : ℝ → E d → E d)
    (eta alpha : ℝ) (gamma : ℝ → E d) (q : Seed d m) :
    (execute d m f eta alpha 0 gamma q).2.1 = gamma 0 := by
  classical
  unfold execute localStep
  split_ifs <;> simp_all

/-- Source-valid increments have a strictly positive variance denominator. -/
theorem weightScale_denominator_pos {eta alpha t u : ℝ}
    (heta : 0 < eta) (halpha : 0 ≤ alpha) (hut : u < t) :
    0 < Real.sqrt (variance eta alpha (t-u)) :=
  Real.sqrt_pos.2 (variance_pos heta halpha (sub_pos.mpr hut))

/-- Each actual queried point is strictly inside the physical outer horizon on a valid array. -/
theorem skeleton_trace_time_mem (d : ℕ) (f : ℝ → E d → E d)
    (eta alpha : ℝ) (gamma : ℝ → E d) (leaf : E d)
    (t : ℝ) (qs : List (StepSeed d)) (hv : valid d t qs) :
    ∀ p ∈ (skeleton d f eta alpha gamma leaf t qs).2.2.2.2, p.1 ∈ Ioo (0:ℝ) t := by
  induction qs generalizing t with
  | nil => simp [skeleton]
  | cons q qs ih =>
    intro p hp
    simp only [skeleton, List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | rfl
    · have hh := ih _ hv.2.2.2 p hp
      exact ⟨hh.1, hh.2.trans hv.2.2.1⟩
    · exact ⟨hv.2.1,hv.2.2.1⟩

end SqrtDiffusion.Simulation.PhysicalTime

noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SqrtDiffusion.Simulation.PhysicalTime
open OneCoin

/-- Under the specified independent seed law, only a null guard exception skips calls. -/
theorem execute_count_ae (d m : ℕ) (f : ℝ → E d → E d) (eta alpha h : ℝ)
    (gamma : ℝ → E d) (hh : 0 < h) :
    ∀ᵐ q ∂seedLaw d m, (execute d m f eta alpha h gamma q).2.2.2.2.1 = m := by
  filter_upwards [OneCoin.execute_valid_ae d m hh] with q hq
  exact execute_count_of_valid d f eta alpha gamma m h q hq

/-- At zero horizon no drift calls occur, including the empty-list case. -/
@[simp] theorem execute_count_zero (d m : ℕ) (f : ℝ → E d → E d)
    (eta alpha : ℝ) (gamma : ℝ → E d) (q : Seed d m) :
    (execute d m f eta alpha 0 gamma q).2.2.2.2.1 = 0 := by
  cases m with
  | zero => exact Nat.eq_zero_of_le_zero (execute_count_le d f eta alpha gamma 0 0 q)
  | succ n => simp [execute, localStep, List.ofFn_succ, valid]

end SqrtDiffusion.Simulation.PhysicalTime
