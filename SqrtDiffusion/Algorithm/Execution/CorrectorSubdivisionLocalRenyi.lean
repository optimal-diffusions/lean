import SqrtDiffusion.Algorithm.Execution.CorrectorFiniteObservationRenyi
import SqrtDiffusion.Simulation.NestedOneCoinBudget
noncomputable section
open Set
namespace SqrtDiffusion.Simulation.OneCoin
/-- The absolute normalized clock used by the literal equal-step executor. -/
def equalStepTime (T : ℝ) (k i : ℕ) : ℝ := (i:ℝ)*(T/(k:ℝ))
theorem equalStepTime_mem {T B : ℝ} {k n : ℕ}
    (hk : 0 < k) (hn : n ≤ k) (hT : 0 ≤ T) (hTB : T ≤ B) :
    equalStepTime T k n ∈ Icc 0 B := by
  have hk0 : (k:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
  have hδ : 0 ≤ T/(k:ℝ) := div_nonneg hT (Nat.cast_nonneg k)
  refine ⟨mul_nonneg (Nat.cast_nonneg n) hδ,?_⟩
  have H := mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ k by exact_mod_cast hn) hδ
  have he : (k:ℝ)*(T/(k:ℝ)) = T := by field_simp
  exact (H.trans_eq he).trans hTB
def equalStepCut (T B : ℝ) (k n : ℕ) (hk : 0 < k) (hn : n ≤ k)
    (hT : 0 ≤ T) (hTB : T ≤ B) : Icc 0 B :=
  ⟨equalStepTime T k n,equalStepTime_mem hk hn hT hTB⟩
def equalStepPastTimes (T B : ℝ) (k n : ℕ) (hk : 0 < k) (hn : n ≤ k)
    (hT : 0 ≤ T) (hTB : T ≤ B) :
    Fin (n+1) → Icc 0 (equalStepCut T B k n hk hn hT hTB).val := fun i =>
  ⟨equalStepTime T k i.val,
    mul_nonneg (Nat.cast_nonneg i.val) (div_nonneg hT (Nat.cast_nonneg k)),
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ i.isLt)
      (div_nonneg hT (Nat.cast_nonneg k))⟩
theorem equalStepPastTimes_last (T B : ℝ) (k n : ℕ) (hk : 0 < k) (hn : n ≤ k)
    (hT : 0 ≤ T) (hTB : T ≤ B) :
    (equalStepPastTimes T B k n hk hn hT hTB (Fin.last n)).val =
      (equalStepCut T B k n hk hn hT hTB).val := rfl
theorem equalStepTime_gap (T : ℝ) (k n : ℕ) :
    equalStepTime T k (n+1)-equalStepTime T k n = T/(k:ℝ) := by
  simp only [equalStepTime,Nat.cast_add,Nat.cast_one]
  ring
def equalStepFuture (T B : ℝ) (k n : ℕ) (hk : 0 < k) (hn : n < k)
    (hT : 0 ≤ T) (hTB : T ≤ B) :
    Icc (equalStepCut T B k n hk hn.le hT hTB).val B :=
  ⟨equalStepTime T k (n+1),
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n)
      (div_nonneg hT (Nat.cast_nonneg k)),
    (equalStepTime_mem hk hn hT hTB).2⟩
theorem equalStepFuture_gap (T B : ℝ) (k n : ℕ) (hk : 0 < k) (hn : n < k)
    (hT : 0 ≤ T) (hTB : T ≤ B) :
    (equalStepFuture T B k n hk hn hT hTB).val -
      (equalStepCut T B k n hk hn.le hT hTB).val = T/(k:ℝ) :=
  equalStepTime_gap T k n
/-- Every prescribed local step meets both distinct actual-law gates. -/
theorem prescribed_equalStep_gates (C R eta T p : ℝ)
    (hC : 128 ≤ C) (heta : 0 < eta) (hT : 0 < T) (hp : 2 ≤ p) (n : ℕ) :
    let k := subdivisionCount C R eta T p
    let gap := equalStepTime T k (n+1)-equalStepTime T k n
    0 < gap ∧ R^2*gap/eta*p ≤ 1/50 ∧ (R/eta)^2*(eta*gap)*2 ≤ 1/128 := by
  dsimp only
  rw [equalStepTime_gap]
  exact subdivision_local_gates C R eta T p hC heta hT hp
end SqrtDiffusion.Simulation.OneCoin
noncomputable section
namespace SqrtDiffusion.Simulation.OneCoin
/-- The literal source choice meets the real-moment lower gate. -/
theorem sourceMomentOrder_two_le (C R eta T ε : ℝ)
    (hC : 512 ≤ C) (heta : 0 < eta) (hT : 0 < T)
    (hε : 0 < ε) (hεhi : ε < 1/4) :
    2 ≤ sourceMomentOrder C R eta T ε := by
  have hr : 0 ≤ R^2*T/eta := by positivity
  have hA : 1 ≤ C*(1+R^2*T/eta)/ε := by
    rw [le_div_iff₀ hε]
    nlinarith
  rw [sourceMomentOrder_literal C R eta T ε heta.ne']
  have := Real.log_nonneg hA
  nlinarith
end SqrtDiffusion.Simulation.OneCoin
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution.CorrectorV3
open MeasureTheory ProbabilityTheory Set ScoreProgram Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Diffusion.ProgressiveAverage
open SqrtDiffusion.Simulation.OneCoin
variable {d : ℕ} {H : Type*} [MeasurableSpace H] [StandardBorelSpace H] [Nonempty H]
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta R : ℝ)
variable (z m : H → EuclideanSpace ℝ (Fin d)) (stored : H → CorrectorStored J (Fin d))
variable (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
variable (heta : 0 < eta) (hh : 0 ≤ h) (hR : 0 ≤ R)
variable (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored)
variable (hscore : Measurable (Function.uncurry score))
variable (μ : Measure H) [IsProbabilityMeasure μ]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "horizon" => correctorClock_nonneg heta hh
local notation "Ω" => H × VectorPath 0 (correctorClock eta h) (Fin d)
local notation "Θ" => brownianCoefficient hJ s h eta R z m stored score
local notation "hprog" => isProgressive_brownianCoefficient hJ s h eta R z m stored score heta hh hz hm hp hscore
local notation "hK" => div_nonneg hR (Real.sqrt_nonneg (2 * eta))
local notation "hbound" => norm_brownianCoefficient_le hJ s h eta R z m stored score heta hR
local notation "Q" => auxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ
local instance : IsProbabilityMeasure Q :=
  isProbabilityMeasure_auxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ
/-- Law-side prescribed-grid instantiation, retaining the full label and all
observed states through the current cut. -/
theorem prescribedGridEndpoint_oneCoin_renyi_bound
    (C T p : ℝ) (hC : 128 ≤ C) (hT : 0 < T)
    (hTB : T ≤ correctorClock eta h) (hporder : 2 ≤ p)
    (n : ℕ) (hn : n < subdivisionCount C R eta T p) :
    let k := subdivisionCount C R eta T p
    let hk : 0 < k := by
      have H := SqrtDiffusion.Simulation.driftSubdivisionCount_pos C (R/eta) (eta*T) p
      exact_mod_cast H
    let cut := equalStepCut T (correctorClock eta h) k n hk hn.le hT.le hTB
    let t := equalStepFuture T (correctorClock eta h) k n hk hn hT.le hTB
    let times := equalStepPastTimes T (correctorClock eta h) k n hk hn.le hT.le hTB
    let obs := scaledPrefixSummary (H := H) (d := d) cut (Real.sqrt (2*eta)) times ∘ prefixObservation cut
    let endpoint := fun v : Ω => Real.sqrt (2*eta) • v.2 (prefixFutureTime cut t)
    let K := correctorKernel d (truncationDepth C p) hJ s h eta R z m stored score
      (Prod.fst : H × (Fin (n+1) → E) → H) (fun _ => cut.val)
      (fun _ => t.val-cut.val) (fun v : H × (Fin (n+1) → E) => v.2 (Fin.last n))
    ∀ᵐ a ∂(Q).map obs,
      (condDistrib endpoint obs Q) a ≪ K a ∧
      Integrable (fun y => ((((condDistrib endpoint obs Q) a).rnDeriv (K a) y).toReal)^2) (K a) ∧
      Real.log (∫ y, ((((condDistrib endpoint obs Q) a).rnDeriv (K a) y).toReal)^2 ∂K a) ≤
        8*((1/2:ℝ)^(truncationDepth C p))^2+8*(2:ℝ)^(-p-2) := by
  let k := subdivisionCount C R eta T p
  have hk : 0 < k := by
    have H := SqrtDiffusion.Simulation.driftSubdivisionCount_pos C (R/eta) (eta*T) p
    exact_mod_cast H
  let cut := equalStepCut T (correctorClock eta h) k n hk hn.le hT.le hTB
  let t := equalStepFuture T (correctorClock eta h) k n hk hn hT.le hTB
  let times := equalStepPastTimes T (correctorClock eta h) k n hk hn.le hT.le hTB
  have hgap : t.val-cut.val = T/(k:ℝ) := equalStepFuture_gap _ _ _ _ _ _ _ _
  have hg := subdivision_local_gates C R eta T p hC heta hT hporder
  have ht : cut.val < t.val := sub_pos.mp (by rw [hgap]; exact hg.1)
  exact finiteObservedEndpoint_oneCoin_renyi_bound hJ s h eta R z m stored score
    heta hh hR hz hm hp hscore μ cut times (Fin.last n) rfl t ht p hporder
    (by rw [hgap]; exact hg.2.1) (by rw [hgap]; exact hg.2.2) (truncationDepth C p)
end SqrtDiffusion.Algorithm.Execution.CorrectorV3
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution.CorrectorV3
open MeasureTheory ProbabilityTheory Set ScoreProgram Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Diffusion.ProgressiveAverage
open SqrtDiffusion.Simulation.OneCoin
variable {d : ℕ} {H : Type*} [MeasurableSpace H] [StandardBorelSpace H] [Nonempty H]
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta R : ℝ)
variable (z m : H → EuclideanSpace ℝ (Fin d)) (stored : H → CorrectorStored J (Fin d))
variable (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
variable (heta : 0 < eta) (hh : 0 ≤ h) (hR : 0 ≤ R)
variable (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored)
variable (hscore : Measurable (Function.uncurry score))
variable (μ : Measure H) [IsProbabilityMeasure μ]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "horizon" => correctorClock_nonneg heta hh
local notation "Ω" => H × VectorPath 0 (correctorClock eta h) (Fin d)
local notation "Θ" => brownianCoefficient hJ s h eta R z m stored score
local notation "hprog" => isProgressive_brownianCoefficient hJ s h eta R z m stored score heta hh hz hm hp hscore
local notation "hK" => div_nonneg hR (Real.sqrt_nonneg (2 * eta))
local notation "hbound" => norm_brownianCoefficient_le hJ s h eta R z m stored score heta hR
local notation "Q" => auxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ
local instance : IsProbabilityMeasure Q :=
  isProbabilityMeasure_auxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ
theorem sourceGridEndpoint_oneCoin_renyi_bound
    (C T ε : ℝ) (hC : 512 ≤ C) (hT : 0 < T)
    (hTB : T ≤ correctorClock eta h) (hε : 0 < ε) (hεhi : ε < 1/4)
    (n : ℕ) (hn : n < subdivisionCount C R eta T (sourceMomentOrder C R eta T ε)) :
    let p := sourceMomentOrder C R eta T ε
    let k := subdivisionCount C R eta T p
    let hk : 0 < k := by
      have H := SqrtDiffusion.Simulation.driftSubdivisionCount_pos C (R/eta) (eta*T) p
      exact_mod_cast H
    let cut := equalStepCut T (correctorClock eta h) k n hk hn.le hT.le hTB
    let t := equalStepFuture T (correctorClock eta h) k n hk hn hT.le hTB
    let times := equalStepPastTimes T (correctorClock eta h) k n hk hn.le hT.le hTB
    let obs := scaledPrefixSummary (H := H) (d := d) cut (Real.sqrt (2*eta)) times ∘ prefixObservation cut
    let endpoint := fun v : Ω => Real.sqrt (2*eta) • v.2 (prefixFutureTime cut t)
    let K := correctorKernel d (truncationDepth C p) hJ s h eta R z m stored score
      (Prod.fst : H × (Fin (n+1) → E) → H) (fun _ => cut.val)
      (fun _ => t.val-cut.val) (fun v : H × (Fin (n+1) → E) => v.2 (Fin.last n))
    ∀ᵐ a ∂(Q).map obs,
      (condDistrib endpoint obs Q) a ≪ K a ∧
      Integrable (fun y => ((((condDistrib endpoint obs Q) a).rnDeriv (K a) y).toReal)^2) (K a) ∧
      Real.log (∫ y, ((((condDistrib endpoint obs Q) a).rnDeriv (K a) y).toReal)^2 ∂K a) ≤
        ε^2/(k:ℝ) := by
  let p := sourceMomentOrder C R eta T ε
  let k := subdivisionCount C R eta T p
  have hporder : 2 ≤ p := sourceMomentOrder_two_le C R eta T ε hC heta hT hε hεhi
  have hk : 0 < (k:ℝ) := SqrtDiffusion.Simulation.driftSubdivisionCount_pos _ _ _ _
  have hbudget := source_accumulated_error C R eta T ε hC heta hT hε hεhi
  have hlocal := prescribedGridEndpoint_oneCoin_renyi_bound hJ s h eta R z m stored score
    heta hh hR hz hm hp hscore μ C T p (by linarith) hT hTB hporder n hn
  filter_upwards [hlocal] with v hv
  refine ⟨hv.1,hv.2.1,hv.2.2.trans ?_⟩
  apply (le_div_iff₀ hk).mpr
  simpa only [mul_comm] using hbudget
end SqrtDiffusion.Algorithm.Execution.CorrectorV3
