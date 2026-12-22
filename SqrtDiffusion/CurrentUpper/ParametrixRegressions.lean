import SqrtDiffusion.CurrentUpper.ParametrixAccess

/-! Boundary checks for the source corrector: one call, zero horizon, and zero
perturbation with the exact Gaussian reference output law. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set Filter
open SqrtDiffusion.Simulation SqrtDiffusion.Simulation.PhysicalTime SqrtDiffusion.Simulation.OneCoin
open scoped ENNReal RealInnerProductSpace

theorem parametrix_one_call_trace (d : ℕ) (eta alpha H : ℝ) (gamma : ℝ → E d)
    (q : Seed d 1) (g : ℝ → E d → E d) :
    (DriftProgram.run g (parametrixProgram d 1 eta alpha H gamma q)).2.length=1 :=
  parametrixProgram_query_count d 1 eta alpha H gamma q g

theorem parametrix_zero_horizon_trace (d n : ℕ) (eta alpha : ℝ) (gamma : ℝ → E d)
    (q : Seed d n) (g : ℝ → E d → E d) :
    (DriftProgram.run g (parametrixProgram d n eta alpha 0 gamma q)).1=gamma 0 ∧
      (DriftProgram.run g (parametrixProgram d n eta alpha 0 gamma q)).2.length=n :=
  ⟨parametrixProgram_zero_value d n eta alpha gamma q g,parametrixProgram_query_count d n eta alpha 0 gamma q g⟩

theorem parametrix_zero_skeleton_statistic (d : ℕ) (eta alpha : ℝ) (gamma : ℝ → E d)
    (leaf : E d) (t : ℝ) (qs : List (StepSeed d)) :
    (PhysicalTime.skeleton d (fun _ _ => 0) eta alpha gamma leaf t qs).2.1=1 := by
  cases qs with
  | nil => rfl
  | cons q qs => simp only [PhysicalTime.skeleton,inner_zero_left,mul_zero,zero_mul,add_zero]

theorem parametrix_zero_acceptance (d n : ℕ) (eta alpha H : ℝ) (gamma : ℝ → E d) (q : Seed d n) :
    seedAcceptWeight d n (fun _ _ => 0) eta alpha H gamma q=(1/2:ℝ) := by
  unfold seedAcceptWeight seedStatistic
  rw [parametrix_zero_skeleton_statistic]
  norm_num [acceptance]

theorem parametrix_zero_density (d n : ℕ) (eta alpha H : ℝ) (gamma : ℝ → E d) (y : E d) :
    PhysicalTime.realOutputDensity d n (fun _ _ => 0) eta alpha H gamma y=1 := by
  have hc : conditionalSeedAcceptance d n (fun _ _ => 0) eta alpha H gamma y=ENNReal.ofReal (1/2:ℝ) := by
    unfold conditionalSeedAcceptance
    simp_rw [parametrix_zero_acceptance]
    simp
  unfold PhysicalTime.realOutputDensity
  rw [hc]
  simp_rw [parametrix_zero_acceptance]
  norm_num

/-- R=0 returns exactly the Gaussian reference law at every depth. -/
theorem parametrix_zero_output_law (d n : ℕ) {eta alpha H : ℝ}
    (heta : 0<eta) (halpha : 0≤alpha) (hH : 0<H) (gamma : ℝ → E d) (hg : Measurable gamma) :
    outputLaw d n (fun _ _ => 0) eta alpha H gamma=referenceLaw d eta alpha gamma 0 H (gamma 0) := by
  rw [outputLaw_real_density d n (fun _ _ => 0) measurable_const eta alpha H heta halpha hH gamma hg]
  simp_rw [parametrix_zero_density]
  simp

end SqrtDiffusion.CurrentUpper
