import SqrtDiffusion.Probability.KernelHellinger
import SqrtDiffusion.Probability.EntropyDistance
import Mathlib.Probability.Kernel.Composition.RadonNikodym
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Exact average conditional Hellinger and the private event obstruction

Appendix B.1, with the common book as the first coordinate. Both conditional
laws may have singular mass. No absolute continuity between them, finite KL,
or conditional risk conclusion is assumed. Contract C1 independently reviewed
and released by the coordinator.
-/
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal
namespace DiffusionLower.ConditionalHellinger
open SqrtDiffusion SqrtDiffusion.Probability

section Event
variable {Y : Type*} [MeasurableSpace Y]

/-- Restricted Cauchy--Schwarz retains the exact root-mass coefficient. -/
theorem event_root_gap_le_integral (P Q : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (E : Set Y) :
    (Real.sqrt (P.real E) - Real.sqrt (Q.real E)) ^ 2 ≤
      ∫ y in E, (sqrtDensity P (P + Q) y - sqrtDensity Q (P + Q) y) ^ 2 ∂(P + Q) := by
  let rho := P + Q
  let p := sqrtDensity P rho
  let q := sqrtDensity Q rho
  have hp : MemLp p 2 (rho.restrict E) := (memLp_sqrtDensity P rho).mono_measure Measure.restrict_le_self
  have hq : MemLp q 2 (rho.restrict E) := (memLp_sqrtDensity Q rho).mono_measure Measure.restrict_le_self
  have hP : P ≪ rho := Measure.AbsolutelyContinuous.rfl.add_right Q
  have hQ : Q ≪ rho := Measure.AbsolutelyContinuous.rfl.add_right' P
  have hp2 : (∫ y in E, p y ^ 2 ∂rho) = P.real E := by
    simp only [p, sqrtDensity_sq]
    exact Measure.setIntegral_toReal_rnDeriv hP E
  have hq2 : (∫ y in E, q y ^ 2 ∂rho) = Q.real E := by
    simp only [q, sqrtDensity_sq]
    exact Measure.setIntegral_toReal_rnDeriv hQ E
  have hcs : (∫ y in E, p y * q y ∂rho) ≤ Real.sqrt (P.real E) * Real.sqrt (Q.real E) := by
    have hh := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := rho.restrict E) (p := 2) (q := 2)
      Real.HolderConjugate.two_two
      (Filter.Eventually.of_forall (sqrtDensity_nonneg P rho))
      (Filter.Eventually.of_forall (sqrtDensity_nonneg Q rho)) (by simpa using hp) (by simpa using hq)
    change (∫ y in E, p y * q y ∂rho) ≤
      (∫ y in E, p y ^ (2 : ℝ) ∂rho) ^ (1 / (2 : ℝ)) *
      (∫ y in E, q y ^ (2 : ℝ) ∂rho) ^ (1 / (2 : ℝ)) at hh
    simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow, hp2, hq2] using hh
  have hexpand : (∫ y in E, (p y - q y) ^ 2 ∂rho) =
      P.real E + Q.real E - 2 * ∫ y in E, p y * q y ∂rho := by
    calc
      _ = ∫ y in E, (p y ^ 2 + q y ^ 2) - 2 * (p y * q y) ∂rho := by
        apply integral_congr_ae
        filter_upwards with y
        ring
      _ = _ := by
        have ha : Integrable (fun y => p y ^ 2 + q y ^ 2) (rho.restrict E) := hp.integrable_sq.add hq.integrable_sq
        have hb : Integrable (fun y => 2 * (p y * q y)) (rho.restrict E) := (hp.integrable_mul hq).const_mul 2
        rw [integral_sub ha hb, integral_add hp.integrable_sq hq.integrable_sq, integral_const_mul, hp2, hq2]
  change _ ≤ ∫ y in E, (p y - q y) ^ 2 ∂rho
  rw [hexpand]
  nlinarith [Real.sq_sqrt (measureReal_nonneg (μ := P) (s := E)),
    Real.sq_sqrt (measureReal_nonneg (μ := Q) (s := E))]

/-- The full two-part partition inequality, including singular laws. -/
theorem event_partition_le (P Q : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {E : Set Y} (hE : MeasurableSet E) :
    (Real.sqrt (P.real E) - Real.sqrt (Q.real E)) ^ 2 +
      (Real.sqrt (P.real Eᶜ) - Real.sqrt (Q.real Eᶜ)) ^ 2 ≤ squaredHellinger P Q := by
  have hh := add_le_add (event_root_gap_le_integral P Q E) (event_root_gap_le_integral P Q Eᶜ)
  rwa [integral_add_compl hE (integrable_sq_sub_sqrtDensity P Q (P + Q))] at hh

theorem event_root_gap_le (P Q : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {E : Set Y} (hE : MeasurableSet E) :
    (Real.sqrt (P.real E) - Real.sqrt (Q.real E)) ^ 2 ≤ squaredHellinger P Q := by
  have hh := event_partition_le P Q hE
  nlinarith [sq_nonneg (Real.sqrt (P.real Eᶜ) - Real.sqrt (Q.real Eᶜ))]
end Event

/-- The exact absolute coefficient displayed in Appendix B.1. -/
def rareEventCoefficient : ℝ := (1 / Real.sqrt 2 - 1 / 2) ^ 2

theorem rareEventCoefficient_pos : 0 < rareEventCoefficient := by
  have hs : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hs2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hlt : Real.sqrt (2 : ℝ) < 2 := by nlinarith
  have hh : (1 : ℝ) / 2 < 1 / Real.sqrt 2 :=
    (div_lt_div_iff₀ (by norm_num) hs).mpr (by linarith)
  exact sq_pos_of_pos (sub_pos.mpr hh)

/-- The literal half-mass versus quarter-mass calculation, including beta=0. -/
theorem rare_mass_root_gap {beta p r : ℝ} (hbeta : 0 ≤ beta)
    (hp : beta / 2 ≤ p) (hr : r ≤ beta / 4) :
    rareEventCoefficient * beta ≤ (Real.sqrt p - Real.sqrt r) ^ 2 := by
  have hp' := Real.sqrt_le_sqrt hp
  have hr' := Real.sqrt_le_sqrt hr
  rw [Real.sqrt_div hbeta] at hp' hr'
  have hfour : Real.sqrt (4 : ℝ) = 2 := by exact (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr (by norm_num)
  rw [hfour] at hr'
  have hk : 0 ≤ 1 / Real.sqrt (2 : ℝ) - 1 / 2 := by
    have hs := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)
    apply sub_nonneg.mpr
    apply (div_le_div_iff₀ (by norm_num) hs).mpr
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hg : (1 / Real.sqrt 2 - 1 / 2) * Real.sqrt beta ≤ Real.sqrt p - Real.sqrt r := by
    convert sub_le_sub hp' hr' using 1
    ring
  have hn := mul_nonneg hk (Real.sqrt_nonneg beta)
  have hh := (sq_le_sq₀ hn (hn.trans hg)).mpr hg
  rw [mul_pow, Real.sq_sqrt hbeta] at hh
  exact hh

section LogAffinity
variable {Y : Type*} [MeasurableSpace Y]

/-- Actual Hellinger affinity, including singular laws. -/
def affinity (P Q : Measure Y) : ℝ := ∫ y, sqrtDensity Q P y ∂P

theorem affinity_nonneg (P Q : Measure Y) : 0 ≤ affinity P Q :=
  integral_nonneg (sqrtDensity_nonneg Q P)

theorem affinity_comm (P Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    affinity P Q = affinity Q P := by
  have h := squaredHellinger_eq_two_sub_integral_sqrtDensity P Q
  have h' := squaredHellinger_eq_two_sub_integral_sqrtDensity Q P
  rw [squaredHellinger_comm P Q] at h
  unfold affinity
  linarith

theorem affinity_le_one (P Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    affinity P Q ≤ 1 := by
  have h := squaredHellinger_eq_two_sub_integral_sqrtDensity P Q
  have hn := squaredHellinger_nonneg P Q
  unfold affinity
  linarith

/-- The logarithmic affinity bound is infinite at zero affinity. -/
def halfRenyi (P Q : Measure Y) : ℝ≥0∞ :=
  if affinity P Q = 0 then ∞ else ENNReal.ofReal (-2 * Real.log (affinity P Q))

theorem halfRenyi_comm (P Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    halfRenyi P Q = halfRenyi Q P := by rw [halfRenyi, halfRenyi, affinity_comm P Q]

theorem affinity_pos_of_kl_ne_top (P Q : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hKL : klDiv P Q ≠ ∞) :
    0 < affinity P Q := by
  obtain ⟨hPQ, _⟩ := klDiv_ne_top_iff.mp hKL
  by_contra hn
  have hz : affinity P Q = 0 := le_antisymm (le_of_not_gt hn) (affinity_nonneg P Q)
  have hi : Integrable (sqrtDensity Q P) P := (memLp_sqrtDensity Q P).integrable one_le_two
  have hzero : sqrtDensity Q P =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg (sqrtDensity_nonneg Q P) hi).mp hz
  have hfalse : ∀ᵐ y ∂P, False := by
    filter_upwards [hzero, Measure.rnDeriv_pos' hPQ, Measure.rnDeriv_lt_top Q P] with y hy hp ht
    have hs : 0 < sqrtDensity Q P y :=
      Real.sqrt_pos.mpr (ENNReal.toReal_pos hp.ne' ht.ne)
    exact (ne_of_gt hs) hy
  have hh : (1 : ℝ≥0∞) = 0 := by simpa using (ae_iff.mp hfalse)
  exact one_ne_zero hh

/-- Jensen's logarithmic-affinity inequality, proved by the actual tangent
inequality and exact affinity mean. A finite-KL gate is local to this proof. -/
theorem neg_two_log_affinity_le_kl_toReal (P Q : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hKL : klDiv P Q ≠ ∞) :
    -2 * Real.log (affinity P Q) ≤ (klDiv P Q).toReal := by
  obtain ⟨hPQ, hllr⟩ := klDiv_ne_top_iff.mp hKL
  have ha := affinity_pos_of_kl_ne_top P Q hKL
  have hi : Integrable (sqrtDensity Q P) P := (memLp_sqrtDensity Q P).integrable one_le_two
  let f : Y → ℝ := fun y => -2 * Real.log (affinity P Q) - 2 * (sqrtDensity Q P y / affinity P Q - 1)
  have hf : Integrable f P :=
    (integrable_const _).sub (((hi.div_const _).sub (integrable_const 1)).const_mul 2)
  have hpoint : f ≤ᵐ[P] llr P Q := by
    filter_upwards [llr_eq_neg_log_rnDeriv P Q hPQ, Measure.rnDeriv_pos' hPQ,
      Measure.rnDeriv_lt_top Q P] with y hy hp ht
    have hn := ENNReal.toReal_pos hp.ne' ht.ne
    have hs : 0 < sqrtDensity Q P y := Real.sqrt_pos.mpr hn
    have hh := Real.log_le_sub_one_of_pos (div_pos hs ha)
    rw [Real.log_div hs.ne' ha.ne'] at hh
    unfold sqrtDensity at hh
    rw [Real.log_sqrt hn.le] at hh
    rw [hy]
    dsimp [f, sqrtDensity]
    linarith
  have hmean : (∫ y, f y ∂P) = -2 * Real.log (affinity P Q) := by
    have hb : Integrable (fun y => 2 * (sqrtDensity Q P y / affinity P Q - 1)) P :=
      ((hi.div_const _).sub (integrable_const 1)).const_mul 2
    have hd : Integrable (fun y => sqrtDensity Q P y / affinity P Q) P := hi.div_const _
    change (∫ y, -2 * Real.log (affinity P Q) - 2 * (sqrtDensity Q P y / affinity P Q - 1) ∂P) = _
    rw [integral_sub (integrable_const _) hb]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [integral_const_mul, integral_sub hd (integrable_const 1), integral_div]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    change _ - 2 * (affinity P Q / affinity P Q - 1) = _
    rw [div_self ha.ne']
    ring
  calc
    _ = ∫ y, f y ∂P := hmean.symm
    _ ≤ ∫ y, llr P Q y ∂P := integral_mono_ae hf hllr hpoint
    _ = (klDiv P Q).toReal := by simp only [toReal_klDiv hPQ hllr, probReal_univ, add_sub_cancel_right]

/-- Both inequalities remain meaningful for singular laws and infinite KL. -/
theorem halfRenyi_bounds (P Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ENNReal.ofReal (squaredHellinger P Q) ≤ halfRenyi P Q ∧ halfRenyi P Q ≤ klDiv P Q := by
  constructor
  · by_cases ha : affinity P Q = 0
    · simp [halfRenyi, ha]
    · rw [halfRenyi, ite_eq_right ha]
      apply ENNReal.ofReal_le_ofReal
      have hp : 0 < affinity P Q := lt_of_le_of_ne (affinity_nonneg P Q) (Ne.symm ha)
      have hh := Real.log_le_sub_one_of_pos hp
      rw [squaredHellinger_eq_two_sub_integral_sqrtDensity]
      change 2 - 2 * affinity P Q ≤ -2 * Real.log (affinity P Q)
      linarith
  · by_cases hKL : klDiv P Q = ∞
    · simp [hKL]
    · have ha := affinity_pos_of_kl_ne_top P Q hKL
      rw [halfRenyi, ite_eq_right ha.ne', ← ENNReal.ofReal_toReal hKL]
      exact ENNReal.ofReal_le_ofReal (neg_two_log_affinity_le_kl_toReal P Q hKL)
end LogAffinity

section Conditional
variable {C Y : Type*} [MeasurableSpace C] [MeasurableSpace Y]
    [MeasurableSpace.CountableOrCountablyGenerated C Y]
variable (mu : Measure C) [IsProbabilityMeasure mu]
    (P Q : Kernel C Y) [IsMarkovKernel P] [IsMarkovKernel Q]

omit [MeasurableSpace.CountableOrCountablyGenerated C Y] in
/-- Both actual joint laws have the same book marginal. -/
theorem common_book_marginal : (mu ⊗ₘ P).fst = mu ∧ (mu ⊗ₘ Q).fst = mu :=
  ⟨Measure.fst_compProd mu P, Measure.fst_compProd mu Q⟩

/-- The exact different-kernel identity with a common book law. -/
theorem squaredHellinger_compProd : squaredHellinger (mu ⊗ₘ P) (mu ⊗ₘ Q) =
    ∫ c, squaredHellinger (P c) (Q c) ∂mu := by
  let f : C × Y → ℝ := fun z =>
    (Real.sqrt ((Kernel.rnDeriv P (P + Q) z.1 z.2).toReal) -
      Real.sqrt ((Kernel.rnDeriv Q (P + Q) z.1 z.2).toReal)) ^ 2
  have heq : (fun z => (sqrtDensity (mu ⊗ₘ P) (mu ⊗ₘ (P + Q)) z -
      sqrtDensity (mu ⊗ₘ Q) (mu ⊗ₘ (P + Q)) z) ^ 2) =ᵐ[mu ⊗ₘ (P + Q)] f := by
    filter_upwards [rnDeriv_measure_compProd_right mu P (P + Q),
      rnDeriv_measure_compProd_right mu Q (P + Q)] with z hp hq
    simp only [sqrtDensity, hp, hq, f]
  have hi : Integrable f (mu ⊗ₘ (P + Q)) :=
    (integrable_sq_sub_sqrtDensity (mu ⊗ₘ P) (mu ⊗ₘ Q) (mu ⊗ₘ (P + Q))).congr heq
  calc
    _ = ∫ z, (sqrtDensity (mu ⊗ₘ P) (mu ⊗ₘ (P + Q)) z -
        sqrtDensity (mu ⊗ₘ Q) (mu ⊗ₘ (P + Q)) z) ^ 2 ∂(mu ⊗ₘ (P + Q)) := by
      unfold squaredHellinger
      rw [Measure.compProd_add_right]
    _ = ∫ z, f z ∂(mu ⊗ₘ (P + Q)) := integral_congr_ae heq
    _ = ∫ c, ∫ y, f (c, y) ∂((P + Q) c) ∂mu := Measure.integral_compProd hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with c
      unfold squaredHellinger
      rw [add_apply]
      apply integral_congr_ae
      filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := P) (η := P + Q) (a := c),
        Kernel.rnDeriv_eq_rnDeriv_measure (κ := Q) (η := P + Q) (a := c)] with y hp hq
      simp only [f, sqrtDensity, hp, hq, add_apply]

omit [MeasurableSpace.CountableOrCountablyGenerated C Y] in
/-- Joint event masses are exactly the average conditional event masses. -/
theorem event_mass_integral (K : Kernel C Y) [IsMarkovKernel K]
    {E : Set (C × Y)} (hE : MeasurableSet E) :
    (mu ⊗ₘ K).real E = ∫ c, (K c).real ((Prod.mk c) ⁻¹' E) ∂mu := by
  have hi : Integrable (E.indicator (fun _ : C × Y => (1 : ℝ))) (mu ⊗ₘ K) :=
    (integrable_const 1).indicator hE
  have hh := Measure.integral_compProd hi
  rw [integral_indicator hE, setIntegral_const] at hh
  simp only [smul_eq_mul, mul_one] at hh
  rw [hh]
  apply integral_congr_ae
  filter_upwards with c
  have hi : (fun y => E.indicator (fun _ : C × Y => (1 : ℝ)) (c, y)) =
      ((Prod.mk c) ⁻¹' E).indicator (fun _ : Y => (1 : ℝ)) := by
    funext y
    rfl
  rw [hi, integral_indicator (hE.preimage measurable_prodMk_left), setIntegral_const]
  simp


/-- The source square-root gap uses the average masses, not their average
conditional square-root gaps. -/
theorem average_event_root_gap {E : Set (C × Y)} (hE : MeasurableSet E) :
    (Real.sqrt ((mu ⊗ₘ P).real E) - Real.sqrt ((mu ⊗ₘ Q).real E)) ^ 2 ≤
      ∫ c, squaredHellinger (P c) (Q c) ∂mu := by
  rw [← squaredHellinger_compProd]
  exact event_root_gap_le _ _ hE

/-- The literal Appendix B.1 obstruction for a varying private event. -/
theorem rare_event_average {E : Set (C × Y)} (hE : MeasurableSet E)
    {beta : ℝ} (hbeta : 0 ≤ beta)
    (hp : beta / 2 ≤ (mu ⊗ₘ P).real E) (hr : (mu ⊗ₘ Q).real E ≤ beta / 4) :
    rareEventCoefficient * beta ≤ ∫ c, squaredHellinger (P c) (Q c) ∂mu :=
  (rare_mass_root_gap hbeta hp hr).trans (average_event_root_gap mu P Q hE)

/-- Extended joint KL in both orientations dominates the exact average. -/
theorem average_le_joint_kl :
    ENNReal.ofReal (∫ c, squaredHellinger (P c) (Q c) ∂mu) ≤ klDiv (mu ⊗ₘ P) (mu ⊗ₘ Q) ∧
    ENNReal.ofReal (∫ c, squaredHellinger (P c) (Q c) ∂mu) ≤ klDiv (mu ⊗ₘ Q) (mu ⊗ₘ P) := by
  rw [← squaredHellinger_compProd]
  refine ⟨ofReal_squaredHellinger_le_klDiv _ _, ?_⟩
  rw [squaredHellinger_comm]
  exact ofReal_squaredHellinger_le_klDiv _ _

/-- The same exact average is dominated by both conditional extended KL
averages, without assuming a KL chain identity or finite KL. -/
theorem average_le_conditional_kl :
    ENNReal.ofReal (∫ c, squaredHellinger (P c) (Q c) ∂mu) ≤ ∫⁻ c, klDiv (P c) (Q c) ∂mu ∧
    ENNReal.ofReal (∫ c, squaredHellinger (P c) (Q c) ∂mu) ≤ ∫⁻ c, klDiv (Q c) (P c) ∂mu := by
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_squaredHellinger_kernel mu P Q)
    (Filter.Eventually.of_forall fun c => squaredHellinger_nonneg (P c) (Q c))]
  constructor
  · exact lintegral_mono fun c => ofReal_squaredHellinger_le_klDiv (P c) (Q c)
  · apply lintegral_mono
    intro c
    change ENNReal.ofReal (squaredHellinger (P c) (Q c)) ≤ klDiv (Q c) (P c)
    rw [squaredHellinger_comm]
    exact ofReal_squaredHellinger_le_klDiv (Q c) (P c)

/-- The literal coefficient is valid for each joint and conditional KL
orientation, retaining infinity in every comparison. -/
theorem rare_event_kl {E : Set (C × Y)} (hE : MeasurableSet E)
    {beta : ℝ} (hbeta : 0 ≤ beta)
    (hp : beta / 2 ≤ (mu ⊗ₘ P).real E) (hr : (mu ⊗ₘ Q).real E ≤ beta / 4) :
    ENNReal.ofReal (rareEventCoefficient * beta) ≤ klDiv (mu ⊗ₘ P) (mu ⊗ₘ Q) ∧
    ENNReal.ofReal (rareEventCoefficient * beta) ≤ klDiv (mu ⊗ₘ Q) (mu ⊗ₘ P) ∧
    ENNReal.ofReal (rareEventCoefficient * beta) ≤ ∫⁻ c, klDiv (P c) (Q c) ∂mu ∧
    ENNReal.ofReal (rareEventCoefficient * beta) ≤ ∫⁻ c, klDiv (Q c) (P c) ∂mu := by
  have hh := ENNReal.ofReal_le_ofReal (rare_event_average mu P Q hE hbeta hp hr)
  exact ⟨hh.trans (average_le_joint_kl mu P Q).1, hh.trans (average_le_joint_kl mu P Q).2,
    hh.trans (average_le_conditional_kl mu P Q).1, hh.trans (average_le_conditional_kl mu P Q).2⟩

/-- The manuscript's explicit logarithmic-affinity intermediate for the
common-book joint laws, in both KL orientations. -/
theorem average_log_affinity_bounds :
    ENNReal.ofReal (∫ c, squaredHellinger (P c) (Q c) ∂mu) ≤ halfRenyi (mu ⊗ₘ P) (mu ⊗ₘ Q) ∧
    halfRenyi (mu ⊗ₘ P) (mu ⊗ₘ Q) ≤ klDiv (mu ⊗ₘ P) (mu ⊗ₘ Q) ∧
    halfRenyi (mu ⊗ₘ P) (mu ⊗ₘ Q) ≤ klDiv (mu ⊗ₘ Q) (mu ⊗ₘ P) := by
  rw [← squaredHellinger_compProd]
  refine ⟨(halfRenyi_bounds _ _).1, (halfRenyi_bounds _ _).2, ?_⟩
  rw [halfRenyi_comm]
  exact (halfRenyi_bounds _ _).2

end Conditional
end DiffusionLower.ConditionalHellinger
