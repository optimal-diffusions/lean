import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Integral.Pi
import SqrtDiffusion.Simulation.CappedRejectionTV
import Mathlib.Tactic

/-! Inner score-query cutoff in CCDR arXiv:2602.01338v2, Algorithm 1,
with B=1. A single candidate carries an independent Poisson(2) count.
Thinning by its product of independent acceptance marks tilts this count
to Poisson(2m), where m is the mean of a mark at this candidate. The
retained mass bound is pointwise in the candidate, not a TV estimate. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace SqrtDiffusion.Simulation.CCDR

def countMass (r : ℝ≥0) (j : ℕ) : ℝ := (poissonMeasure r).real {j}
def acceptWeight (m : ℝ) : ℝ := Real.exp (-2+2*m)
def retainedWeight (n : ℕ) (m : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n+1), countMass 2 j * m^j
def poissonLoss (n : ℕ) : ℝ := Real.exp 2/(2:ℝ)^n

lemma countMass_nonneg (r : ℝ≥0) (j : ℕ) : 0 ≤ countMass r j := measureReal_nonneg
lemma countMass_sum (r : ℝ≥0) : HasSum (countMass r) 1 := by
  change HasSum (fun j => (poissonMeasure r).real {j}) 1
  simpa only [poissonMeasure_real_singleton] using hasSum_one_poissonMeasure r

/-- The conditional expectation of the product gate, at a fixed count. -/
theorem iid_acceptance_marks {E : Type*} [MeasurableSpace E] (μ : Measure E)
    [IsProbabilityMeasure μ] (weight : E → ℝ) (j : ℕ) :
    (∫ tape : Fin j → E, ∏ k, weight (tape k) ∂Measure.pi (fun _ : Fin j => μ)) =
      (∫ e, weight e ∂μ)^j := by
  simpa using (integral_fintype_prod_eq_pow (ι := Fin j) weight (μ := μ))

/-- Joint mass of acceptance and query count j at a candidate. Normalized
by acceptance, it is exactly Poisson(2m). -/
theorem joint_count_at_accept (m : ℝ≥0) (j : ℕ) :
    countMass 2 j * (m:ℝ)^j = acceptWeight m * countMass (2*m) j := by
  simp only [countMass,poissonMeasure_real_singleton,acceptWeight,NNReal.coe_mul,NNReal.coe_ofNat,
    mul_pow]
  have he : Real.exp (-2+2*(m:ℝ))*Real.exp (-(2*(m:ℝ))) = Real.exp (-2) := by
    rw [←Real.exp_add]; congr 1; ring
  rw [← he]
  ring

theorem uncut_sum (m : ℝ≥0) : HasSum (fun j => countMass 2 j*(m:ℝ)^j) (acceptWeight m) := by
  simp_rw [joint_count_at_accept]
  simpa only [mul_one] using (countMass_sum (2*m)).mul_left (acceptWeight m)

lemma countMass_double (r : ℝ≥0) (j : ℕ) :
    (2:ℝ)^j*countMass r j = Real.exp r * countMass (2*r) j := by
  simp only [countMass,poissonMeasure_real_singleton,NNReal.coe_mul,NNReal.coe_ofNat,mul_pow]
  have he : Real.exp (r:ℝ)*Real.exp (-(2*(r:ℝ))) = Real.exp (-(r:ℝ)) := by
    rw [←Real.exp_add]; congr 1; ring
  rw [← he]
  ring

/-- Uniform exponential tail, by exponential tilting of the actual Poisson
mass, not an assumed concentration inequality. -/
theorem retained_counts (r : ℝ≥0) (n : ℕ) :
    1-Real.exp (r:ℝ)/(2:ℝ)^n ≤ ∑ j ∈ Finset.range (n+1), countMass r j := by
  let c := Real.exp (r:ℝ)/(2:ℝ)^n
  have hs := (countMass_sum r).summable
  have hs' := (summable_nat_add_iff (n+1)).2 hs
  have ht := (countMass_sum (2*r)).mul_left c
  have hsmall (i : ℕ) : countMass r (i+(n+1)) ≤ c*countMass (2*r) (i+(n+1)) := by
    have hx : (2:ℝ)^n ≤ (2:ℝ)^(i+(n+1)) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h := mul_le_mul_of_nonneg_right hx (countMass_nonneg r (i+(n+1)))
    rw [countMass_double] at h
    dsimp [c]
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    simpa only [mul_comm (countMass r _) ((2:ℝ)^n)] using h
  have htail := Summable.tsum_le_tsum_of_inj (fun i : ℕ => i+(n+1)) (fun _ _ h => Nat.add_right_cancel h)
    (fun j _ => mul_nonneg (by dsimp [c]; positivity) (countMass_nonneg _ j))
    hsmall hs' ht.summable
  rw [ht.tsum_eq,mul_one] at htail
  have hsplit := hs.sum_add_tsum_nat_add (n+1)
  rw [(countMass_sum r).tsum_eq] at hsplit
  dsimp only [c] at htail
  linarith only [hsplit,htail]

theorem retained_between (n : ℕ) (m : ℝ≥0) (hm : m ≤ 1) :
    (1-poissonLoss n)*acceptWeight m ≤ retainedWeight n m ∧
      retainedWeight n m ≤ acceptWeight m := by
  have hc : (2*(m:ℝ)) ≤ (2:ℝ) := by exact_mod_cast (show 2*m ≤ (2:ℝ≥0) by simpa using mul_le_mul_right hm 2)
  have h := retained_counts (2*m) n
  have hcr : Real.exp ((2*m:ℝ≥0):ℝ)/(2:ℝ)^n ≤ poissonLoss n :=
    div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by simpa using hc)) (by positivity)
  have hsum : (∑ j ∈ Finset.range (n+1), countMass (2*m) j) ≤ 1 := by
    simpa only [(countMass_sum _).tsum_eq] using (countMass_sum (2*m)).summable.sum_le_tsum
      (Finset.range (n+1)) (fun j _ => countMass_nonneg _ j)
  have hp : 0 ≤ acceptWeight m := (Real.exp_pos _).le
  rw [retainedWeight]
  simp_rw [joint_count_at_accept]
  rw [←Finset.mul_sum]
  constructor
  · rw [mul_comm (1-poissonLoss n)]
    exact mul_le_mul_of_nonneg_left (by linarith only [h,hcr]) hp
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left hsum hp

/-- Raw accepted submeasure of the original one-attempt inner sampler,
with proposal q and clipped mark mean m. -/
def poissonAccepted {E : Type*} [MeasurableSpace E] (q : Measure E) (m : E → ℝ≥0) : Measure E :=
  q.withDensity (fun x => ENNReal.ofReal (acceptWeight (m x)))

/-- Raw accepted submeasure after rejecting J>n without querying any mark. -/
def poissonCutAccepted {E : Type*} [MeasurableSpace E] (q : Measure E) (m : E → ℝ≥0) (n : ℕ) :
    Measure E := q.withDensity (fun x => ENNReal.ofReal (retainedWeight n (m x)))

theorem poissonCutAccepted_sandwich {E : Type*} [MeasurableSpace E]
    (q : Measure E) (m : E → ℝ≥0) (hm : Measurable m) (hm1 : ∀ x, m x ≤ 1) (n : ℕ) :
    ENNReal.ofReal (1-poissonLoss n) • poissonAccepted q m ≤ poissonCutAccepted q m n ∧
      poissonCutAccepted q m n ≤ poissonAccepted q m := by
  have hW : Measurable (fun x => ENNReal.ofReal (acceptWeight (m x))) := by
    unfold acceptWeight; fun_prop
  constructor
  · rw [poissonAccepted,← withDensity_smul _ hW]
    refine Measure.le_iff.2 (fun s hs => ?_)
    rw [poissonCutAccepted,withDensity_apply _ hs,withDensity_apply _ hs]
    apply lintegral_mono
    intro x
    change ENNReal.ofReal _ * ENNReal.ofReal _ ≤ ENNReal.ofReal _
    rw [← ENNReal.ofReal_mul' (show 0 ≤ acceptWeight (m x) from (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal (retained_between n (m x) (hm1 x)).1
  · refine Measure.le_iff.2 (fun s hs => ?_)
    rw [poissonCutAccepted,poissonAccepted,withDensity_apply _ hs,withDensity_apply _ hs]
    exact lintegral_mono fun x => ENNReal.ofReal_le_ofReal (retained_between n (m x) (hm1 x)).2


/-- A deterministic cap on the number of oracle-scored Poisson marks
per attempt. At most n, never merely an expected cap. -/
def innerQueryCutoff (τ : ℝ) : ℕ := Nat.ceil ((2+Real.log (1/τ))/Real.log 2)

theorem innerQueryCutoff_loss_le {τ : ℝ} (hτ : 0 < τ) :
    poissonLoss (innerQueryCutoff τ) ≤ τ := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn : (2+Real.log (1/τ))/Real.log 2 ≤ (innerQueryCutoff τ:ℝ) := Nat.le_ceil _
  have he := (div_le_iff₀ hlog).1 hn
  rw [one_div,Real.log_inv] at he
  have hpow : (2:ℝ)^(innerQueryCutoff τ) = Real.exp ((innerQueryCutoff τ:ℝ)*Real.log 2) := by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
  rw [poissonLoss,hpow,←Real.exp_sub]
  exact (Real.exp_le_exp.mpr (by linarith only [he])).trans_eq (Real.exp_log hτ)

theorem cutWeight_positive (n : ℕ) (m : ℝ≥0) :
    Real.exp (-2) ≤ retainedWeight n m := by
  have h0 : 0 ∈ Finset.range (n+1) := by simp
  have h := Finset.single_le_sum (f := fun j : ℕ => countMass 2 j*(m:ℝ)^j)
    (fun j _ => mul_nonneg (countMass_nonneg _ _) (pow_nonneg m.property _)) h0
  simpa only [countMass,poissonMeasure_real_singleton,NNReal.coe_ofNat,pow_zero,mul_one,
    Nat.factorial_zero, Nat.cast_one,div_one,retainedWeight] using h

end SqrtDiffusion.Simulation.CCDR
