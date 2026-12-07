import SqrtDiffusion.Algorithm.NovemberCappedRejectionForwardKLSchedule

/-! A single logarithmic cap for each step of a nonhomogeneous
rejection sampler on an arbitrary finite number of steps. The total
forward KL charge is at most the selected accuracy `ε`. -/
open MeasureTheory InformationTheory Set
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.Simulation

def rejectionRowTolerance (n : ℕ) (ε : ℝ) : ℝ := ε/(2*((n:ℝ)+1))

def finiteRejectionAttemptCap (n : ℕ) (ε decay : ℝ) : ℕ :=
  Nat.ceil (Real.log (1/rejectionRowTolerance n ε)/decay)

theorem rejectionRowTolerance_pos (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    0 < rejectionRowTolerance n ε := by unfold rejectionRowTolerance; positivity

theorem rejectionRowTolerance_half (n : ℕ) {ε : ℝ} (hε : ε ≤ 1) :
    rejectionRowTolerance n ε ≤ 1/2 := by
  unfold rejectionRowTolerance
  rw [div_le_iff₀ (by positivity)]
  linarith only [hε,Nat.cast_nonneg (α:=ℝ) n]

theorem rejection_attempt_cap_geometric {decay ε : ℝ}
    (hd : 0 < decay) (hε : 0 < ε) (n : ℕ) :
    (Real.exp (-decay)) ^ finiteRejectionAttemptCap n ε decay ≤ rejectionRowTolerance n ε := by
  let e := rejectionRowTolerance n ε
  let R := finiteRejectionAttemptCap n ε decay
  have he : 0 < e := rejectionRowTolerance_pos n hε
  have hR : Real.log (1/e)/decay ≤ R := Nat.le_ceil _
  have hR' := (div_le_iff₀ hd).mp hR
  rw [one_div,Real.log_inv] at hR'
  change Real.exp (-decay)^R ≤ e
  rw [← Real.exp_nat_mul]
  calc
    Real.exp ((R:ℝ)*(-decay)) ≤ Real.exp (Real.log e) := by
      apply Real.exp_le_exp.mpr
      linarith only [hR']
    _ = _ := Real.exp_log he

theorem neg_log_one_sub_rejection_tolerance_le {e : ℝ} (he : 0 ≤ e) (heh : e ≤ 1/2) :
    -Real.log (1-e) ≤ 2*e := by
  have hd : 0 < 1-e := by linarith only [heh]
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hd)
  rw [Real.log_inv] at h
  calc
    _ ≤ (1-e)⁻¹-1 := h
    _ = e/(1-e) := by field_simp; ring
    _ ≤ _ := by rw [div_le_iff₀ hd]; nlinarith only [mul_nonneg he (sub_nonneg.mpr heh)]

theorem rejection_budget_total (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    (n:ℝ)*(2*rejectionRowTolerance n ε) ≤ ε := by
  unfold rejectionRowTolerance
  have hn : 0 < (n:ℝ)+1 := by positivity
  field_simp
  nlinarith only [hε]

variable {E : Type*} [MeasurableSpace E]

/-- Exact endpoint guarantee with an explicit per-step cap. Both
state-dependent branches use the same acceptance predicate and proposal.
A rejected final attempt can return any measurable fallback value. -/
theorem cappedRejection_schedule_forwardKL_add_epsilon
    {Seed : ℕ → Type*} [∀ i, MeasurableSpace (Seed i)]
    (P start : Measure E) [IsProbabilityMeasure P] [IsProbabilityMeasure start]
    (μ : ∀ i, Measure (Seed i)) [∀ i, IsProbabilityMeasure (μ i)]
    (accept : ∀ i, E → Seed i → Bool) (proposal : ∀ i, E → Seed i → E)
    (fallback : ℕ → E → E) (n : ℕ) (ε decay : ℝ)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hd : 0 < decay)
    (hA : ∀ i x, Measurable (accept i x)) (hP : ∀ i x, Measurable (proposal i x))
    (ha : ∀ i x, μ i (acceptanceEvent (accept i x)) ≠ 0)
    (hq : ∀ i x, μ i (rejectionEvent (accept i x)) ≤ ENNReal.ofReal (Real.exp (-decay))) :
    let R := finiteRejectionAttemptCap n ε decay
    let I := fun i x => normalizedAccepted (μ i) (accept i x) (proposal i x)
    let C := fun i x => outputLaw (μ i) (accept i x) (proposal i x) (fallback i x) R
    (∀ i, Measurable (I i)) → (∀ i, Measurable (C i)) →
    klDiv P (rejectionEndpointLaw start I n) ≠ ∞ →
    klDiv P (rejectionEndpointLaw start C n) ≠ ∞ ∧
    (klDiv P (rejectionEndpointLaw start C n)).toReal ≤
      (klDiv P (rejectionEndpointLaw start I n)).toReal + ε := by
  intro R I C hmI hmC hK
  let e := rejectionRowTolerance n ε
  have he : 0 < e := rejectionRowTolerance_pos n hε
  have heh : e ≤ 1/2 := rejectionRowTolerance_half n hε1
  have he1 : e < 1 := heh.trans_lt (by norm_num)
  have hrow (i : ℕ) (x : E) : ENNReal.ofReal (1-e) • I i x ≤ C i x := by
    apply cappedRejection_row_survival_le (μ i) (accept i x) (proposal i x) (fallback i x) R
      (hA i x) (hP i x) (ha i x) e he.le he1.le
    calc
      _ ≤ (ENNReal.ofReal (Real.exp (-decay)))^R := pow_le_pow_left' (hq i x) _
      _ = ENNReal.ofReal ((Real.exp (-decay))^R) := (ENNReal.ofReal_pow (Real.exp_pos _).le _).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (rejection_attempt_cap_geometric hd hε n)
  have hmain := rejectionSchedule_forwardKL P start I C hmI hmC
    (fun i x => normalizedAccepted_isProbabilityMeasure (μ i) (accept i x) (proposal i x)
      (hP i x) (ha i x))
    (fun i x => isProbabilityMeasure_outputLaw (μ i) (accept i x) (proposal i x) (fallback i x) R)
    (fun _ => 1-e) (fun _ => sub_pos.mpr he1) hrow n hK
  refine ⟨hmain.1,hmain.2.trans ?_⟩
  simp only [Finset.sum_const, Finset.card_range,nsmul_eq_mul]
  have hh := mul_le_mul_of_nonneg_left (neg_log_one_sub_rejection_tolerance_le he.le heh)
    (Nat.cast_nonneg (α:=ℝ) n)
  have hsum : (n:ℝ)*(2*e) ≤ ε := rejection_budget_total n hε.le
  linarith only [hh,hsum]

end SqrtDiffusion.Simulation
