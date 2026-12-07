import SqrtDiffusion.Published20261204.UnboundedAttempts
import SqrtDiffusion.Algorithm.NovemberCappedRejectionForwardKLSharpRow

/-! Expected and exponential moment reuse on the countably infinite
Poisson tape. This is the score-independent cost envelope of the exact
uncut row, not the count bound of an altered bounded rejection program. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open SqrtDiffusion.Simulation SqrtDiffusion.Simulation.CCDR
open SqrtDiffusion.Simulation.UnboundedAttempts
open scoped ENNReal NNReal

namespace SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS

def truePoissonPrefix (r : ℕ) (w : ℕ → ℕ) : ℕ :=
  firstZeroCost r (fun i => w i.val)

theorem truePoissonPrefix_measurable (r : ℕ) : Measurable (truePoissonPrefix r) :=
  (firstZeroCost_measurable r).comp (Measurable.of_eval fun i => measurable_pi_apply i.val)

theorem truePoissonPrefix_succ (r : ℕ) (w : ℕ → ℕ) :
    truePoissonPrefix (r+1) w =
      if w 0=0 then 0 else w 0+truePoissonPrefix r (fun j => w (j+1)) := rfl

theorem truePoissonPrefix_succ_le (r : ℕ) (w : ℕ → ℕ) :
    truePoissonPrefix r w ≤ truePoissonPrefix (r+1) w := by
  induction r generalizing w with
  | zero => exact Nat.zero_le _
  | succ r ih =>
    rw [truePoissonPrefix_succ r w,truePoissonPrefix_succ (r+1) w]
    by_cases h : w 0 = 0
    · simp only [ite_eq_left h,le_refl]
    · simp only [ite_eq_right h]
      exact Nat.add_le_add_left (ih (fun j => w (j+1))) _

theorem truePoissonPrefix_mono : Monotone truePoissonPrefix :=
  monotone_nat_of_le_succ (fun n w => truePoissonPrefix_succ_le n w)

def truePoissonEnvelope (w : ℕ → ℕ) : ℝ≥0∞ :=
  ⨆ r, (truePoissonPrefix r w : ℝ≥0∞)

def truePoissonExpEnvelope (w : ℕ → ℕ) : ℝ≥0∞ :=
  ⨆ r, ENNReal.ofReal (Real.exp (poissonPaidRate * (truePoissonPrefix r w : ℝ)))

def poissonStreamLaw : Measure (ℕ → ℕ) := Measure.infinitePi (fun _ : ℕ => poissonMeasure 2)

theorem truePoissonEnvelope_measurable : Measurable truePoissonEnvelope :=
  Measurable.iSup (fun r => by have h := truePoissonPrefix_measurable r; fun_prop)

theorem truePoissonExpEnvelope_measurable : Measurable truePoissonExpEnvelope :=
  Measurable.iSup (fun r => by have h := truePoissonPrefix_measurable r; fun_prop)

theorem poissonPrefix_pack_law (r : ℕ) :
    poissonStreamLaw.map (fun w => packFiniteAttemptArray r (fun i => w i.val)) =
      attemptArrayLaw (poissonMeasure 2) r := by
  change poissonStreamLaw.map ((packFiniteAttemptArray r) ∘ (fun w i => w i.val)) = _
  have ht : Measurable (fun (w : ℕ → ℕ) (i : Fin r) => w i.val) :=
    Measurable.of_eval fun i => measurable_pi_apply i.val
  rw [← Measure.map_map (measurable_packFiniteAttemptArray r) ht,
    poissonStreamLaw,infinitePi_map_take,pi_map_packFiniteAttemptArray]

theorem poissonPrefix_pack_preserving (r : ℕ) :
    MeasurePreserving (fun w : ℕ → ℕ => packFiniteAttemptArray r (fun i => w i.val))
      poissonStreamLaw (attemptArrayLaw (poissonMeasure 2) r) :=
  ⟨(measurable_packFiniteAttemptArray r).comp
    (Measurable.of_eval fun i => measurable_pi_apply i.val), poissonPrefix_pack_law r⟩

theorem truePoissonEnvelope_mean_bound :
    (∫⁻ w, truePoissonEnvelope w ∂poissonStreamLaw) ≤
      ENNReal.ofReal (2/poissonPaidRate) := by
  unfold truePoissonEnvelope
  rw [lintegral_iSup (fun n => by have h := truePoissonPrefix_measurable n; fun_prop)
    (fun _ _ h w => by exact_mod_cast (truePoissonPrefix_mono h w))]
  refine iSup_le fun r => ?_
  let f := fun a : AttemptArray ℕ r => (poissonPaidEnvelope r a : ℝ≥0∞)
  have hf : Measurable f := by have h := measurable_poissonPaidEnvelope r; fun_prop
  calc
    _ = ∫⁻ w, f (packFiniteAttemptArray r (fun i => w i.val)) ∂poissonStreamLaw := by
      simp only [f,truePoissonPrefix,firstZeroCost_eq_poissonEnvelope]
    _ = ∫⁻ a, f a ∂attemptArrayLaw (poissonMeasure 2) r :=
      (poissonPrefix_pack_preserving r).lintegral_comp hf
    _ ≤ _ := poissonPaidEnvelope_mean_bound r

theorem truePoissonExpEnvelope_bound :
    (∫⁻ w, truePoissonExpEnvelope w ∂poissonStreamLaw) ≤ 2 := by
  unfold truePoissonExpEnvelope
  rw [lintegral_iSup (fun n => by have h := truePoissonPrefix_measurable n; fun_prop)]
  · refine iSup_le fun r => ?_
    let f := fun a : AttemptArray ℕ r =>
      ENNReal.ofReal (Real.exp (poissonPaidRate * (poissonPaidEnvelope r a : ℝ)))
    have hf : Measurable f := by have h := measurable_poissonPaidEnvelope r; fun_prop
    calc
      _ = ∫⁻ w, f (packFiniteAttemptArray r (fun i => w i.val)) ∂poissonStreamLaw := by
        simp only [f,truePoissonPrefix,firstZeroCost_eq_poissonEnvelope]
      _ = ∫⁻ a, f a ∂attemptArrayLaw (poissonMeasure 2) r :=
        (poissonPrefix_pack_preserving r).lintegral_comp hf
      _ ≤ _ := poissonPaidEnvelope_exp_bound r
  · intro i j hij w
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (by exact_mod_cast (truePoissonPrefix_mono hij w))
        poissonPaidRate_pos.le))

end SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
