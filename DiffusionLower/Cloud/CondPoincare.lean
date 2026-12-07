import DiffusionLower.Cloud.GaussianPotential
import DiffusionLower.External.KLS.Spectral.RegularPoincare
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.ConditionalProbability
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# The Poincaré inequality on a convex domain

Source: `main_lower.tex`, Lemma `lem:reference-posterior`, `eq:posterior-poincare`:
"The Brascamp--Lieb variance inequality on a convex domain gives
`Var_μ f ≤ σ_t² E_μ |∇f|²`; the convex-domain form follows also by
approximating the indicator with smooth convex barriers."

Here the approximation is carried out.  `potentialMeasure (V₀ + k · ballBarrier R)`
is strongly log-concave with curvature `σ^{-2}` for every `k`, so the ported
`IsRegularPotential.poincare` applies to each; letting `k → ∞` sends these
measures to the Gaussian conditioned to the closed ball, by dominated
convergence, and the inequality survives because a test function and its
gradient are bounded.
-/

open MeasureTheory Filter Metric
open OAI.LeanBlast.KLS
open scoped ENNReal Topology RealInnerProductSpace ContDiff

namespace DiffusionLower.Cloud

variable {m : ℕ}

/-- The Gaussian `N(c, σ² I)` conditioned to the closed ball of radius `R`. -/
noncomputable def ballCond (c : Euc m) (σ R : ℝ) : Measure (Euc m) :=
  ProbabilityTheory.cond (potentialMeasure (gaussPotential c σ)) (closedBall 0 R)

theorem ballCond_eq (c : Euc m) (σ R : ℝ) :
    ballCond c σ R
      = ((potentialMeasure (gaussPotential c σ)) (closedBall 0 R))⁻¹
        • (potentialMeasure (gaussPotential c σ)).restrict (closedBall 0 R) := rfl

/-- The unnormalized mass of the ball under the Gaussian weight. -/
noncomputable def ballWeight (c : Euc m) (σ R : ℝ) : ℝ :=
  ∫ x in closedBall (0 : Euc m) R, Real.exp (-gaussPotential c σ x)

theorem ballWeight_pos {σ R : ℝ} (hσ : 0 < σ) (hR : 0 < R) (c : Euc m) :
    0 < ballWeight c σ R := by
  have hint : IntegrableOn (fun x : Euc m => Real.exp (-gaussPotential c σ x))
      (closedBall 0 R) :=
    (integrable_exp_neg_gaussPotential hσ c).integrableOn
  rw [ballWeight]
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hint).2 ?_
  · filter_upwards with x using (Real.exp_pos _).le
  · have hsupp : Function.support (fun x : Euc m => Real.exp (-gaussPotential c σ x))
        = Set.univ := by
      ext x; simp [Function.mem_support, (Real.exp_pos _).ne']
    rw [hsupp, Set.univ_inter]
    exact measure_closedBall_pos _ _ hR

/-! ### Integrals against a potential measure, restricted to the ball -/

private theorem integral_exp_mul_indicator (V g : Euc m → ℝ) (A : Set (Euc m))
    (hA : MeasurableSet A) :
    (∫ x, Real.exp (-V x) * Set.indicator A g x)
      = ∫ x in A, Real.exp (-V x) * g x := by
  rw [← integral_indicator hA]
  congr 1
  funext x
  by_cases hx : x ∈ A <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx]

theorem measure_ball_ne_zero {σ R : ℝ} (hσ : 0 < σ) (hR : 0 < R) (c : Euc m) :
    (potentialMeasure (gaussPotential c σ)) (closedBall (0 : Euc m) R) ≠ 0 := by
  have hZ : 0 < potentialPartition (gaussPotential c σ) :=
    potentialPartition_pos (integrable_exp_neg_gaussPotential hσ c)
  have hmeasA : MeasurableSet (closedBall (0 : Euc m) R) := measurableSet_closedBall
  have hprob : IsProbabilityMeasure (potentialMeasure (gaussPotential c σ)) :=
    isProbabilityMeasure_potentialMeasure (integrable_exp_neg_gaussPotential hσ c)
  have hmass : (potentialMeasure (gaussPotential c σ)).real (closedBall (0 : Euc m) R)
      = ballWeight c σ R / potentialPartition (gaussPotential c σ) := by
    rw [← integral_indicator_one hmeasA, integral_potentialMeasure,
      integral_exp_mul_indicator _ _ _ hmeasA, ballWeight]
    simp
  intro h
  rw [Measure.real, h] at hmass
  have := div_pos (ballWeight_pos hσ hR c) hZ
  rw [← hmass] at this
  simp at this

theorem isProbabilityMeasure_ballCond {σ R : ℝ} (hσ : 0 < σ) (hR : 0 < R) (c : Euc m) :
    IsProbabilityMeasure (ballCond c σ R) := by
  have hprob : IsProbabilityMeasure (potentialMeasure (gaussPotential c σ)) :=
    isProbabilityMeasure_potentialMeasure (integrable_exp_neg_gaussPotential hσ c)
  exact ProbabilityTheory.cond_isProbabilityMeasure (measure_ball_ne_zero hσ hR c)

/-- The conditioned measure's integrals are ratios of weighted ball integrals. -/
theorem integral_ballCond {σ R : ℝ} (hσ : 0 < σ) (hR : 0 < R) (c : Euc m)
    (g : Euc m → ℝ) :
    (∫ x, g x ∂(ballCond c σ R))
      = (∫ x in closedBall (0 : Euc m) R, Real.exp (-gaussPotential c σ x) * g x)
        / ballWeight c σ R := by
  have hZ : 0 < potentialPartition (gaussPotential c σ) :=
    potentialPartition_pos (integrable_exp_neg_gaussPotential hσ c)
  have hmeasA : MeasurableSet (closedBall (0 : Euc m) R) := measurableSet_closedBall
  have hprob : IsProbabilityMeasure (potentialMeasure (gaussPotential c σ)) :=
    isProbabilityMeasure_potentialMeasure (integrable_exp_neg_gaussPotential hσ c)
  -- the mass of the ball
  have hmass : (potentialMeasure (gaussPotential c σ)).real (closedBall (0 : Euc m) R)
      = ballWeight c σ R / potentialPartition (gaussPotential c σ) := by
    rw [← integral_indicator_one hmeasA, integral_potentialMeasure,
      integral_exp_mul_indicator _ _ _ hmeasA, ballWeight]
    simp
  have hmasspos : 0 < (potentialMeasure (gaussPotential c σ)).real
      (closedBall (0 : Euc m) R) := by
    rw [hmass]
    exact div_pos (ballWeight_pos hσ hR c) hZ
  -- the conditioned integral
  rw [ballCond_eq, integral_smul_measure, ← integral_indicator hmeasA,
    integral_potentialMeasure, integral_exp_mul_indicator _ _ _ hmeasA]
  have hne : (potentialMeasure (gaussPotential c σ)) (closedBall (0 : Euc m) R) ≠ 0 := by
    intro h
    rw [Measure.real, h] at hmasspos
    simp at hmasspos
  rw [ENNReal.toReal_inv, smul_eq_mul]
  rw [show ((potentialMeasure (gaussPotential c σ)) (closedBall (0 : Euc m) R)).toReal
      = ballWeight c σ R / potentialPartition (gaussPotential c σ) from hmass]
  field_simp

/-! ### The barrier measures converge to the conditioned Gaussian -/

theorem integrable_exp_neg_barrierPotential {σ R : ℝ} (hσ : 0 < σ) (c : Euc m)
    {k : ℝ} (hk : 0 ≤ k) :
    Integrable (fun x : Euc m => Real.exp (-(barrierPotential c σ R k x))) := by
  refine (integrable_exp_neg_gaussPotential hσ c).mono' ?_ ?_
  · exact (Real.continuous_exp.comp
      ((contDiff_barrierPotential c σ R k).continuous.neg)).aestronglyMeasurable
  · filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.2 ?_
    have : 0 ≤ k * ballBarrier R x := mul_nonneg hk (ballBarrier_nonneg R x)
    simp only [barrierPotential]
    linarith

/-- Dominated convergence: the barrier weights converge to the Gaussian weight
restricted to the ball. -/
theorem tendsto_integral_exp_neg_barrier {σ R : ℝ} (hσ : 0 < σ) (hR : 0 < R) (c : Euc m)
    {g : Euc m → ℝ} (hgc : Continuous g) {B : ℝ} (hgB : ∀ x, ‖g x‖ ≤ B) :
    Tendsto (fun k : ℕ =>
        ∫ x, Real.exp (-(barrierPotential c σ R (k : ℝ) x)) * g x) atTop
      (𝓝 (∫ x in closedBall (0 : Euc m) R, Real.exp (-gaussPotential c σ x) * g x)) := by
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hgB 0)
  have hmeasA : MeasurableSet (closedBall (0 : Euc m) R) := measurableSet_closedBall
  rw [← integral_indicator hmeasA]
  refine tendsto_integral_of_dominated_convergence
    (fun x => Real.exp (-gaussPotential c σ x) * B) ?_ ?_ ?_ ?_
  · intro k
    exact ((Real.continuous_exp.comp
      ((contDiff_barrierPotential c σ R (k : ℝ)).continuous.neg)).mul hgc).aestronglyMeasurable
  · exact (integrable_exp_neg_gaussPotential hσ c).mul_const B
  · intro k
    filter_upwards with x
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hbar : 0 ≤ (k : ℝ) * ballBarrier R x := mul_nonneg hk (ballBarrier_nonneg R x)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul ?_ (by simpa [Real.norm_eq_abs] using hgB x)
      (abs_nonneg (g x)) (Real.exp_pos _).le
    refine Real.exp_le_exp.2 ?_
    simp only [barrierPotential]
    linarith
  · filter_upwards with x
    by_cases hx : x ∈ closedBall (0 : Euc m) R
    · have hb : ballBarrier R x = 0 := by
        refine ballBarrier_eq_zero ?_
        simpa [dist_zero_right] using hx
      rw [Set.indicator_of_mem hx]
      refine tendsto_const_nhds.congr fun k => ?_
      simp [barrierPotential, hb]
    · have hb : 0 < ballBarrier R x := by
        refine ballBarrier_pos (le_of_lt hR) ?_
        simpa [dist_zero_right, not_le] using hx
      rw [Set.indicator_of_notMem hx]
      have hmul : Tendsto (fun k : ℕ => (k : ℝ) * ballBarrier R x) atTop atTop :=
        Filter.Tendsto.atTop_mul_const hb tendsto_natCast_atTop_atTop
      have hexp : Tendsto (fun k : ℕ => Real.exp (-((k : ℝ) * ballBarrier R x))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.2 hmul)
      have : Tendsto (fun k : ℕ =>
          Real.exp (-gaussPotential c σ x) * Real.exp (-((k : ℝ) * ballBarrier R x)) * g x)
          atTop (𝓝 (Real.exp (-gaussPotential c σ x) * 0 * g x)) :=
        ((tendsto_const_nhds.mul hexp).mul tendsto_const_nhds)
      simpa [barrierPotential, Real.exp_add, ← Real.exp_neg, mul_comm, mul_assoc,
        mul_left_comm] using this

/-- The barrier measures' integrals converge to the conditioned Gaussian's. -/
theorem tendsto_integral_ballCond {σ R : ℝ} (hσ : 0 < σ) (hR : 0 < R) (c : Euc m)
    {g : Euc m → ℝ} (hgc : Continuous g) {B : ℝ} (hgB : ∀ x, ‖g x‖ ≤ B) :
    Tendsto (fun k : ℕ =>
        ∫ x, g x ∂(potentialMeasure (barrierPotential c σ R (k : ℝ)))) atTop
      (𝓝 (∫ x, g x ∂(ballCond c σ R))) := by
  have hden : Tendsto (fun k : ℕ => potentialPartition (barrierPotential c σ R (k : ℝ)))
      atTop (𝓝 (ballWeight c σ R)) := by
    have h := tendsto_integral_exp_neg_barrier (g := fun _ : Euc m => (1 : ℝ)) (B := 1)
      hσ hR c continuous_const (fun x => by simp)
    simpa [potentialPartition, ballWeight] using h
  have hnum := tendsto_integral_exp_neg_barrier hσ hR c hgc hgB
  rw [integral_ballCond hσ hR]
  simp_rw [integral_potentialMeasure]
  exact hnum.div hden (ballWeight_pos hσ hR c).ne'

/-! ### The convex-domain Poincaré inequality -/

/-- **`eq:posterior-poincare`, convex-domain form.**  The Gaussian `N(c, σ² I)`
conditioned to a closed ball satisfies the same Poincaré inequality as the
unconditioned Gaussian. -/
theorem poincare_ballCond {σ R : ℝ} (hσ : 0 < σ) (hR : 0 < R) (c : Euc m)
    {f : Euc m → ℝ} (hf : IsTestFunction f) :
    (σ ^ 2)⁻¹ * variance (ballCond c σ R) f ≤ dirichletEnergy (ballCond c σ R) f := by
  classical
  -- the three bounded continuous integrands
  obtain ⟨Bf, hBf⟩ := hf.2.exists_bound_of_continuous hf.continuous
  have hf2CS : HasCompactSupport (fun x : Euc m => (f x) ^ 2) :=
    hf.2.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  obtain ⟨B2, hB2⟩ := hf2CS.exists_bound_of_continuous (hf.continuous.pow 2)
  have hgradCS : HasCompactSupport (fun x : Euc m => ‖gradient f x‖ ^ 2) :=
    hf.hasCompactSupport_gradient.comp_left (g := fun v : Euc m => ‖v‖ ^ 2) (by simp)
  obtain ⟨Bg, hBg⟩ := hgradCS.exists_bound_of_continuous (hf.continuous_gradient.norm.pow 2)
  -- the inequality along the barrier family
  have key : ∀ k : ℕ,
      (σ ^ 2)⁻¹ * ((∫ x, (f x) ^ 2 ∂(potentialMeasure (barrierPotential c σ R (k : ℝ))))
          - (∫ x, f x ∂(potentialMeasure (barrierPotential c σ R (k : ℝ)))) ^ 2)
        ≤ ∫ x, ‖gradient f x‖ ^ 2 ∂(potentialMeasure (barrierPotential c σ R (k : ℝ))) := by
    intro k
    obtain ⟨t', hreg⟩ := isRegularPotential_barrierPotential hσ c R (Nat.cast_nonneg k)
    have hint := integrable_exp_neg_barrierPotential (R := R) hσ c (Nat.cast_nonneg k)
    have hprob : IsProbabilityMeasure
        (potentialMeasure (barrierPotential c σ R (k : ℝ))) :=
      isProbabilityMeasure_potentialMeasure hint
    have hpo := hreg.poincare hint hf
    rwa [variance_eq_integral_sq_sub_sq _ (hf.integrable _) (hf.integrable_sq _),
      dirichletEnergy] at hpo
  -- pass to the limit
  have h1 := tendsto_integral_ballCond hσ hR c hf.continuous hBf
  have h2 := tendsto_integral_ballCond hσ hR c (hf.continuous.pow 2) hB2
  have h3 := tendsto_integral_ballCond hσ hR c (hf.continuous_gradient.norm.pow 2) hBg
  have hprobC : IsProbabilityMeasure (ballCond c σ R) :=
    isProbabilityMeasure_ballCond hσ hR c
  have hlhs : Tendsto (fun k : ℕ =>
      (σ ^ 2)⁻¹ * ((∫ x, (f x) ^ 2 ∂(potentialMeasure (barrierPotential c σ R (k : ℝ))))
        - (∫ x, f x ∂(potentialMeasure (barrierPotential c σ R (k : ℝ)))) ^ 2)) atTop
      (𝓝 ((σ ^ 2)⁻¹ * ((∫ x, (f x) ^ 2 ∂(ballCond c σ R))
        - (∫ x, f x ∂(ballCond c σ R)) ^ 2))) :=
    (tendsto_const_nhds.mul (h2.sub (h1.pow 2)))
  have hle := le_of_tendsto_of_tendsto hlhs h3 (Filter.Eventually.of_forall key)
  rwa [variance_eq_integral_sq_sub_sq _ (hf.integrable _) (hf.integrable_sq _),
    dirichletEnergy]

/-! ### The covariance bound -/

/-- `eq:posterior-poincare`, rearranged: the conditioned Gaussian's Poincaré
constant is `σ²`. -/
theorem variance_le_ballCond {σ R : ℝ} (hσ : 0 < σ) (hR : 0 < R) (c : Euc m)
    {f : Euc m → ℝ} (hf : IsTestFunction f) :
    variance (ballCond c σ R) f ≤ σ ^ 2 * dirichletEnergy (ballCond c σ R) f := by
  have h := poincare_ballCond hσ hR c hf
  have hpos : (0 : ℝ) < σ ^ 2 := by positivity
  have h2 := mul_le_mul_of_nonneg_left h hpos.le
  rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at h2

/-- A smooth cutoff equal to one on the closed ball. -/
private noncomputable def ballCutoff (R : ℝ) (hR : 0 < R) : ContDiffBump (0 : Euc m) :=
  { rIn := R + 1, rOut := R + 2, rIn_pos := by linarith, rIn_lt_rOut := by linarith }

/-- **`eq:posterior-poincare`, covariance form:** `Cov(Y) ⪯ σ² I` under the
Gaussian conditioned to the closed ball.  The source obtains this by applying
the variance inequality to linear functions; since the measure lives on the
ball, a smooth cutoff makes them test functions without changing either side. -/
theorem covariance_le_ballCond {σ R : ℝ} (hσ : 0 < σ) (hR : 0 < R) (c : Euc m)
    (v : Euc m) :
    variance (ballCond c σ R) (fun y => ⟪v, y⟫) ≤ σ ^ 2 * ‖v‖ ^ 2 := by
  classical
  set χ := ballCutoff (m := m) R hR with hχ
  set f : Euc m → ℝ := fun y => ⟪v, y⟫ * χ y with hfdef
  have hprob : IsProbabilityMeasure (ballCond c σ R) := isProbabilityMeasure_ballCond hσ hR c
  -- `f` is a test function
  have hsmooth : ContDiff ℝ ∞ f := by
    refine ContDiff.mul ?_ χ.contDiff
    exact (innerCLM m v).contDiff
  have hcs : HasCompactSupport f :=
    HasCompactSupport.mul_left χ.hasCompactSupport
  have hf : IsTestFunction f := ⟨hsmooth, hcs⟩
  -- on the ball, `f` is the linear function and its gradient is `v`
  have hball : ∀ y : Euc m, y ∈ closedBall (0 : Euc m) R → f y = ⟪v, y⟫ := by
    intro y hy
    have : y ∈ closedBall (0 : Euc m) χ.rIn := by
      simp only [mem_closedBall, dist_zero_right] at hy ⊢
      simp only [hχ, ballCutoff]
      linarith
    rw [hfdef]
    simp [χ.one_of_mem_closedBall this]
  have hgrad : ∀ y : Euc m, y ∈ closedBall (0 : Euc m) R → gradient f y = v := by
    intro y hy
    have hmem : y ∈ ball (0 : Euc m) χ.rIn := by
      simp only [mem_closedBall, dist_zero_right] at hy
      simp only [mem_ball, dist_zero_right, hχ, ballCutoff]
      linarith
    have heq : f =ᶠ[nhds y] fun z => ⟪v, z⟫ := by
      filter_upwards [χ.eventuallyEq_one_of_mem_ball hmem] with z hz
      rw [hfdef]
      simp [hz]
    have hfd : HasFDerivAt f (innerCLM m v) y :=
      (ContinuousLinearMap.hasFDerivAt (innerCLM m v)).congr_of_eventuallyEq heq
    have hgr : HasGradientAt f v y := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine hfd.congr_fderiv ?_
      ext w
      show ⟪v, w⟫ = ⟪v, w⟫
      rfl
    exact hgr.gradient
  -- the two sides agree with those of the linear function
  have hae : ∀ᵐ y ∂(ballCond c σ R), y ∈ closedBall (0 : Euc m) R :=
    ProbabilityTheory.ae_cond_mem measurableSet_closedBall
  have hvar : variance (ballCond c σ R) f
      = variance (ballCond c σ R) (fun y => ⟪v, y⟫) := by
    have hmean : (∫ y, f y ∂(ballCond c σ R)) = ∫ y, ⟪v, y⟫ ∂(ballCond c σ R) :=
      integral_congr_ae (by filter_upwards [hae] with y hy using hball y hy)
    unfold variance expectation
    rw [hmean]
    exact integral_congr_ae (by filter_upwards [hae] with y hy using by rw [hball y hy])
  have hdir : dirichletEnergy (ballCond c σ R) f = ‖v‖ ^ 2 := by
    unfold dirichletEnergy
    rw [integral_congr_ae
      (g := fun _ : Euc m => ‖v‖ ^ 2)
      (by filter_upwards [hae] with y hy using by rw [hgrad y hy])]
    simp
  have h := variance_le_ballCond hσ hR c hf
  rwa [hvar, hdir] at h

end DiffusionLower.Cloud
