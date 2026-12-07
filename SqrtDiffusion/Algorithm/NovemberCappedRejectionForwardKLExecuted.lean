import SqrtDiffusion.Algorithm.NovemberCappedRejectionForwardKLDoubleCap

/-! State-dependent accept/screen/proposal/fallback maps give measurable
ideal and genuinely finite kernels. The two cap losses total at most the
requested additive KL budget over the entire chain. -/
open MeasureTheory InformationTheory Set
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.Simulation
variable {Ω E X : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace X]

theorem measurable_acceptance_mass (μ : Measure Ω) [IsProbabilityMeasure μ]
    (acc : X → Ω → Bool) (hm : Measurable (Function.uncurry acc)) :
    Measurable (fun x => μ (acceptanceEvent (acc x))) :=
  measurable_measure_prodMk_left (hm (measurableSet_singleton true))

theorem measurable_normalizedAccepted_state (μ : Measure Ω) [IsProbabilityMeasure μ]
    (acc : X → Ω → Bool) (out : X → Ω → E)
    (ha : Measurable (Function.uncurry acc)) (hp : Measurable (Function.uncurry out)) :
    Measurable (fun x => normalizedAccepted μ (acc x) (out x)) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp only [normalizedAccepted,Measure.smul_apply,smul_eq_mul]
  apply (measurable_acceptance_mass μ acc ha).inv.mul
  let A := ((Function.uncurry out) ⁻¹' s) ∩ ((Function.uncurry acc) ⁻¹' {true})
  have hA : MeasurableSet A := (hp hs).inter (ha (measurableSet_singleton true))
  have hx (x : X) : singleAccepted μ (acc x) (out x) s = μ (Prod.mk x ⁻¹' A) := by
    have hpx : Measurable (out x) := hp.comp measurable_prodMk_left
    rw [singleAccepted,Measure.map_apply hpx hs,Measure.restrict_apply (hpx hs)]
    rfl
  simp_rw [hx]
  exact measurable_measure_prodMk_left hA

theorem measurable_cappedRejection_state (μ : Measure Ω) [IsProbabilityMeasure μ]
    (acc : X → Ω → Bool) (out : X → Ω → E) (fb : X → E) (R : ℕ)
    (ha : Measurable (Function.uncurry acc)) (hp : Measurable (Function.uncurry out))
    (hf : Measurable fb) (h₀ : ∀ x, μ (acceptanceEvent (acc x)) ≠ 0) :
    Measurable (fun x => outputLaw μ (acc x) (out x) (fb x) R) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  let q := fun x => μ (rejectionEvent (acc x))^R
  have hq : Measurable q := (measurable_measure_prodMk_left
      (ν:=μ) (ha (measurableSet_singleton false))).pow_const R
  have hi : Measurable (fun x => normalizedAccepted μ (acc x) (out x) s) :=
    (Measure.measurable_coe hs).comp (measurable_normalizedAccepted_state μ acc out ha hp)
  have hf' : Measurable (fun x => Measure.dirac (fb x) s) :=
    (Measure.measurable_coe hs).comp (Measure.measurable_dirac.comp hf)
  have hm : Measurable (fun x => (1-q x)*(normalizedAccepted μ (acc x) (out x) s) +
      q x * Measure.dirac (fb x) s) := ((measurable_const.sub hq).mul hi).add (hq.mul hf')
  have he (x : X) := outputLaw_eq_mixture μ (acc x) (out x) (fb x)
    (ha.comp measurable_prodMk_left) (hp.comp measurable_prodMk_left) (h₀ x) R
  simp only [he,Measure.add_apply,Measure.smul_apply,smul_eq_mul]
  exact hm

/-- Given an independently justified pointwise relative loss for the inner
work cutoff, no uncapped rejection loop, conditional distribution, or KL
bound on an altered kernel is taken as an additional input. The endpoint
on the right is the ideal base accepted-law chain; the one on the left is
the actual finite, screened, fall-back-on-exhaustion chain. -/
theorem doublyCappedRejection_schedule_forwardKL
    {Seed : ℕ → Type*} [∀ i, MeasurableSpace (Seed i)]
    (P start : Measure E) [IsProbabilityMeasure P] [IsProbabilityMeasure start]
    (μ : ∀ i, Measure (Seed i)) [∀ i, IsProbabilityMeasure (μ i)]
    (base screen : ∀ i, E → Seed i → Bool) (proposal : ∀ i, E → Seed i → E)
    (fallback : ℕ → E → E) (n : ℕ) (ε p : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hp₀ : 0 < p)
    (hAb : ∀ i, Measurable (Function.uncurry (base i)))
    (hAs : ∀ i, Measurable (Function.uncurry (screen i)))
    (hP : ∀ i, Measurable (Function.uncurry (proposal i)))
    (hFb : ∀ i, Measurable (fallback i))
    (hsub : ∀ i x ω, screen i x ω = true → base i x ω = true)
    (hbase : ∀ i x, ENNReal.ofReal p ≤ μ i (acceptanceEvent (base i x))) :
    let e := rejectionRowTolerance n (ε/2)
    let R := finiteRejectionAttemptCap n (ε/2) (p/2)
    let I := fun i x => normalizedAccepted (μ i) (base i x) (proposal i x)
    let C := fun i x => outputLaw (μ i) (screen i x) (proposal i x) (fallback i x) R
    (∀ i x, ENNReal.ofReal (1-e) • singleAccepted (μ i) (base i x) (proposal i x) ≤
      singleAccepted (μ i) (screen i x) (proposal i x)) →
    klDiv P (rejectionEndpointLaw start I n) ≠ ∞ →
    klDiv P (rejectionEndpointLaw start C n) ≠ ∞ ∧
    (klDiv P (rejectionEndpointLaw start C n)).toReal ≤
      (klDiv P (rejectionEndpointLaw start I n)).toReal + ε := by
  intro e R I C hr hK
  have hε₂ := half_pos hε
  have hε₂' : ε/2 ≤ 1 := by linarith only [hε1]
  have he : 0 < e := rejectionRowTolerance_pos n hε₂
  have heh : e ≤ 1/2 := rejectionRowTolerance_half n hε₂'
  have he₁ : e < 1 := heh.trans_lt (by norm_num)
  have hs (i : ℕ) (x : E) := paid_screened_acceptance_lower (μ i) (base i x) (screen i x)
    (proposal i x) ((hAs i).comp measurable_prodMk_left) ((hP i).comp measurable_prodMk_left)
    heh hp₀ (hbase i x) (hr i x)
  have houter (i : ℕ) (x : E) :
      μ i (rejectionEvent (screen i x))^R ≤ ENNReal.ofReal e := by
    calc
      _ ≤ (ENNReal.ofReal (Real.exp (-(p/2))))^R := pow_le_pow_left' (hs i x).2 _
      _ = ENNReal.ofReal ((Real.exp (-(p/2)))^R) := (ENNReal.ofReal_pow (Real.exp_pos _).le _).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (rejection_attempt_cap_geometric (half_pos hp₀) hε₂ n)
  have hrow (i : ℕ) (x : E) : ENNReal.ofReal ((1-e)*(1-e)) • I i x ≤ C i x :=
    paid_two_loss_rejection_row (μ i) (base i x) (screen i x) (proposal i x) (fallback i x) R
      ((hAs i).comp measurable_prodMk_left) ((hP i).comp measurable_prodMk_left)
      (hs i x).1 he.le he₁.le (hsub i x) (hr i x) (houter i x)
  have hmain := rejectionSchedule_forwardKL P start I C
    (fun i => measurable_normalizedAccepted_state (μ i) (base i) (proposal i) (hAb i) (hP i))
    (fun i => measurable_cappedRejection_state (μ i) (screen i) (proposal i) (fallback i) R
      (hAs i) (hP i) (hFb i) (fun x => (hs i x).1))
    (fun i x => normalizedAccepted_isProbabilityMeasure (μ i) (base i x) (proposal i x)
      ((hP i).comp measurable_prodMk_left) ((ENNReal.ofReal_pos.mpr hp₀).trans_le (hbase i x)).ne')
    (fun i x => isProbabilityMeasure_outputLaw (μ i) (screen i x) (proposal i x) (fallback i x) R)
    (fun _ => (1-e)*(1-e)) (fun _ => mul_pos (sub_pos.mpr he₁) (sub_pos.mpr he₁)) hrow n hK
  refine ⟨hmain.1, hmain.2.trans ?_⟩
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Real.log_mul (sub_pos.mpr he₁).ne' (sub_pos.mpr he₁).ne']
  have hL := mul_le_mul_of_nonneg_left (neg_log_one_sub_rejection_tolerance_le he.le heh) (Nat.cast_nonneg (α:=ℝ) n)
  have hN : (n:ℝ)*(2*e) ≤ ε/2 := rejection_budget_total n hε₂.le
  linarith only [hL,hN]
end SqrtDiffusion.Simulation
