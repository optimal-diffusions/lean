import SqrtDiffusion.Simulation.PhysicalTimeEstimatorIdentity
import SqrtDiffusion.Simulation.PhysicalTimeForwardTransport

/-!
# Weak/strong pairing for the physical-time parametrix, and the infinite order limit

The finite-order estimator identity `seedCoefficient_test_eq_finiteParametrix`
evaluates the actual sampler against the *tested* recursion
`PhysicalTime.finiteParametrix`, which recurses on test functions. The target of
the equal-physical-block step is a *density*: the transported prefix-conditional
density of `V3GeneralPhysicalForward`, which satisfies the literal physical
forward equation

  `p t = referenceDensity .. 0 t (gamma 0) + physicalForwardOperator .. p 0 t`

after the affine/clock transport (`driftForwardOperator_transport`,
`referenceDensity_eq_transported_heat`).

This file connects the two sides. `tested_physicalForwardOperator_pairing` is the
weak/strong pairing: testing the physical forward operator against a bounded
measurable `phi` is the same as integrating the tested source sections
`testedSection` over the source time. `tested_target_step` is the tested form of
the forward equation, and `tested_parametrix_remainder` iterates it, bounding the
difference between the tested target and the partial parametrix sum by a
geometric factor. `tendsto_finiteParametrix_sum` is the infinite-order limit.

The transport is **not** performed term by term. The density side is already
transported once and for all by
`V3General.prefixStateDensity_physical_forward_equation`, whose integrability
premise is discharged by the old no-smallness triple theorem. Everything here
happens in physical coordinates, where the only input needed at each order is the
uniform `L¹` bound of `integrable_physicalForwardOperator_bound`.

No positivity of the parametrix, no sampler accuracy claim, and no identification
of the target with a series is assumed: the forward equation of the target is a
hypothesis, supplied by the transported density.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal RealInnerProductSpace
namespace SqrtDiffusion.Simulation.PhysicalTime
open OneCoin

/-- The tested source section of a density family: the inner space integral of a
density against the exact physical forward test at the source time `u`. -/
def testedSection (d : ℕ) (eta alpha : ℝ) (gamma : ℝ → E d) (f : ℝ → E d → E d)
    (p : ℝ → E d → ℝ) (t : ℝ) (phi : E d → ℝ) (u : ℝ) : ℝ :=
  ∫ z, p u z * forwardTest d f eta alpha gamma u t phi z

/-- The physical one-gap time weight integrates to the same value over the closed
source interval as over the whole line. -/
lemma setIntegral_physicalForwardTimeWeight {eta t : ℝ} (heta : 0 < eta) (ht : 0 < t) :
    (∫ u in Icc (0:ℝ) t, physicalForwardTimeWeight eta 0 t u) = Real.sqrt (2*t/eta) := by
  have he : (Icc (0:ℝ) t).indicator (physicalForwardTimeWeight eta 0 t) =
      physicalForwardTimeWeight eta 0 t := by
    funext u
    by_cases hu : u ∈ Icc (0:ℝ) t
    · rw [indicator_of_mem hu]
    · rw [indicator_of_notMem hu, physicalForwardTimeWeight, indicator_of_notMem]
      intro h
      exact hu ⟨h.1.le, h.2.le⟩
  rw [← integral_indicator measurableSet_Icc, he,
    (integrable_physicalForwardTimeWeight heta ht).2]
  norm_num

/-- Weak/strong pairing. Testing the literal physical forward operator against a
bounded measurable function is the source-time integral of the tested sections.
Only the uniform `L¹` bound on the source sections of `p` is used. -/
theorem tested_physicalForwardOperator_pairing (d : ℕ) {eta alpha beta M t : ℝ}
    (heta : 0 < eta) (halpha : 0 ≤ alpha) (ht : 0 < t) (hbeta : 0 ≤ beta) (hM : 0 ≤ M)
    (gamma : ℝ → E d) (hgamma : Measurable gamma)
    (f : ℝ → E d → E d) (hf : Measurable (Function.uncurry f))
    (hfb : ∀ u ∈ Ioo (0:ℝ) t, ∀ z, ‖f u z‖ ≤ beta)
    (p : ℝ → E d → ℝ) (hp : Measurable (Function.uncurry p))
    (hpI : ∀ u ∈ Ioo (0:ℝ) t, Integrable (p u) volume)
    (hpM : ∀ u ∈ Ioo (0:ℝ) t, (∫ z, |p u z|) ≤ M)
    (phi : E d → ℝ) (hphi : Measurable phi) (L : ℝ) (hb : ∀ y, |phi y| ≤ L) :
    Integrable (testedSection d eta alpha gamma f p t phi) (volume.restrict (Icc (0:ℝ) t)) ∧
    (∫ y, phi y * physicalForwardOperator d eta alpha gamma f p 0 t y) =
      ∫ u in Icc (0:ℝ) t, testedSection d eta alpha gamma f p t phi u := by
  have htriple := integrable_physicalForward_triple_bound d heta halpha ht hbeta hM
    gamma f hgamma hf hfb p hp hpI hpM
  have hassoc := measurePreserving_prodAssoc (volume : Measure ℝ)
    (volume : Measure (E d)) (volume : Measure (E d))
  have hG : Integrable (fun q : (ℝ × E d) × E d => p q.1.1 q.1.2 *
      physicalForwardKernel d eta alpha gamma f 0 t q.1.1 q.1.2 q.2)
      ((volume.prod volume).prod volume) := hassoc.integrable_comp_of_integrable htriple.1
  have hiF : Integrable (fun q : (ℝ × E d) × E d => phi q.2 * (p q.1.1 q.1.2 *
      physicalForwardKernel d eta alpha gamma f 0 t q.1.1 q.1.2 q.2))
      ((volume.prod volume).prod volume) := by
    refine (hG.norm.const_mul L).mono'
      ((hphi.comp measurable_snd).aestronglyMeasurable.mul hG.aestronglyMeasurable)
      (Eventually.of_forall fun q => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (by simpa only [Real.norm_eq_abs] using hb q.2) (norm_nonneg _)
  have hinner (q : ℝ × E d) : (∫ y, phi y * (p q.1 q.2 *
      physicalForwardKernel d eta alpha gamma f 0 t q.1 q.2 y)) =
      p q.1 q.2 * ∫ y, phi y * physicalForwardKernel d eta alpha gamma f 0 t q.1 q.2 y := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y => by ring)
  have hiq : Integrable (fun q : ℝ × E d => p q.1 q.2 *
      ∫ y, phi y * physicalForwardKernel d eta alpha gamma f 0 t q.1 q.2 y)
      (volume.prod volume) := by
    simpa only [hinner] using hiF.integral_prod_left
  have hitime : Integrable (fun u => ∫ z, p u z *
      ∫ y, phi y * physicalForwardKernel d eta alpha gamma f 0 t u z y) volume :=
    hiq.integral_prod_left
  have heqIoo (u : ℝ) (hu : u ∈ Ioo (0:ℝ) t) :
      (∫ z, p u z * ∫ y, phi y * physicalForwardKernel d eta alpha gamma f 0 t u z y) =
        testedSection d eta alpha gamma f p t phi u := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [physicalForwardKernel, hu, ite_true, forwardTest]
  have hzero (u : ℝ) (hu : u ∉ Ioo (0:ℝ) t) :
      (∫ z, p u z * ∫ y, phi y * physicalForwardKernel d eta alpha gamma f 0 t u z y) = 0 := by
    simp only [physicalForwardKernel, hu, ite_false, mul_zero, integral_zero]
  have hres : (volume : Measure ℝ).restrict (Icc (0:ℝ) t) = volume.restrict (Ioo (0:ℝ) t) :=
    (Measure.restrict_congr_set Ioo_ae_eq_Icc).symm
  have hint : Integrable (testedSection d eta alpha gamma f p t phi)
      (volume.restrict (Icc (0:ℝ) t)) := by
    rw [hres]
    refine (hitime.restrict).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact heqIoo u hu
  refine ⟨hint, ?_⟩
  have hop : (fun y => phi y * physicalForwardOperator d eta alpha gamma f p 0 t y) =ᵐ[volume]
      fun y => ∫ q : ℝ × E d, phi y * (p q.1 q.2 *
        physicalForwardKernel d eta alpha gamma f 0 t q.1 q.2 y) ∂(volume.prod volume) := by
    filter_upwards [hG.prod_left_ae] with y hy
    rw [physicalForwardOperator_eq_product d eta alpha gamma f p 0 t y hy, integral_const_mul]
  calc
    (∫ y, phi y * physicalForwardOperator d eta alpha gamma f p 0 t y)
        = ∫ y, ∫ q : ℝ × E d, phi y * (p q.1 q.2 *
            physicalForwardKernel d eta alpha gamma f 0 t q.1 q.2 y) ∂(volume.prod volume) :=
          integral_congr_ae hop
    _ = ∫ q : ℝ × E d, (∫ y, phi y * (p q.1 q.2 *
            physicalForwardKernel d eta alpha gamma f 0 t q.1 q.2 y)) ∂(volume.prod volume) :=
          (integral_integral_swap hiF).symm
    _ = ∫ q : ℝ × E d, p q.1 q.2 *
            (∫ y, phi y * physicalForwardKernel d eta alpha gamma f 0 t q.1 q.2 y)
            ∂(volume.prod volume) := by simp only [hinner]
    _ = ∫ u, ∫ z, p u z *
            (∫ y, phi y * physicalForwardKernel d eta alpha gamma f 0 t u z y) :=
          integral_prod _ hiq
    _ = ∫ u in Ioo (0:ℝ) t, ∫ z, p u z *
            (∫ y, phi y * physicalForwardKernel d eta alpha gamma f 0 t u z y) := by
          rw [← integral_indicator measurableSet_Ioo]
          refine integral_congr_ae (Eventually.of_forall fun u => ?_)
          by_cases hu : u ∈ Ioo (0:ℝ) t
          · rw [indicator_of_mem hu]
          · rw [indicator_of_notMem hu]
            exact hzero u hu
    _ = ∫ u in Ioo (0:ℝ) t, testedSection d eta alpha gamma f p t phi u :=
          setIntegral_congr_fun measurableSet_Ioo (fun u hu => heqIoo u hu)
    _ = ∫ u in Icc (0:ℝ) t, testedSection d eta alpha gamma f p t phi u := by rw [hres]

/-- Tested form of the physical forward equation of the target density. The order
zero term is exactly the order zero tested functional `finiteParametrix .. 0`. -/
theorem tested_target_step (d : ℕ) {eta alpha beta t : ℝ}
    (heta : 0 < eta) (halpha : 0 ≤ alpha) (ht : 0 < t) (hbeta : 0 ≤ beta)
    (gamma : ℝ → E d) (hgamma : Measurable gamma)
    (f : ℝ → E d → E d) (hf : Measurable (Function.uncurry f))
    (hfb : ∀ u ∈ Ioo (0:ℝ) t, ∀ z, ‖f u z‖ ≤ beta)
    (p : ℝ → E d → ℝ) (hp : Measurable (Function.uncurry p))
    (hpI : ∀ u ∈ Ioo (0:ℝ) t, Integrable (p u) volume)
    (hpM : ∀ u ∈ Ioo (0:ℝ) t, (∫ z, |p u z|) ≤ 1)
    (hfwd : ∀ᵐ y ∂(volume : Measure (E d)), p t y =
      referenceDensity d eta alpha gamma 0 t (gamma 0) y +
        physicalForwardOperator d eta alpha gamma f p 0 t y)
    (phi : E d → ℝ) (hphi : Measurable phi) (L : ℝ) (hb : ∀ y, |phi y| ≤ L) :
    (∫ y, phi y * p t y) = finiteParametrix d f eta alpha gamma 0 t phi +
      ∫ u in Icc (0:ℝ) t, testedSection d eta alpha gamma f p t phi u := by
  have hbnd : ∀ᵐ y ∂(volume : Measure (E d)), ‖phi y‖ ≤ L :=
    Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using hb y
  have hpair := tested_physicalForwardOperator_pairing d heta halpha ht hbeta zero_le_one
    gamma hgamma f hf hfb p hp hpI hpM phi hphi L hb
  have hrefI := referenceDensity_integrable_mass_one d heta halpha ht gamma (gamma 0)
  have hopI := (integrable_physicalForwardOperator_bound d heta halpha ht hbeta zero_le_one
    gamma f hgamma hf hfb p hp hpI hpM).2.1
  have h1 : Integrable
      (fun y => phi y * referenceDensity d eta alpha gamma 0 t (gamma 0) y) volume :=
    (hrefI.1.mul_bdd hphi.aestronglyMeasurable hbnd).congr
      (Eventually.of_forall fun y => mul_comm _ _)
  have h2 : Integrable
      (fun y => phi y * physicalForwardOperator d eta alpha gamma f p 0 t y) volume :=
    (hopI.mul_bdd hphi.aestronglyMeasurable hbnd).congr
      (Eventually.of_forall fun y => mul_comm _ _)
  calc
    (∫ y, phi y * p t y)
        = ∫ y, (phi y * referenceDensity d eta alpha gamma 0 t (gamma 0) y +
            phi y * physicalForwardOperator d eta alpha gamma f p 0 t y) := by
          refine integral_congr_ae ?_
          filter_upwards [hfwd] with y hy
          rw [hy]
          ring
    _ = (∫ y, phi y * referenceDensity d eta alpha gamma 0 t (gamma 0) y) +
          ∫ y, phi y * physicalForwardOperator d eta alpha gamma f p 0 t y :=
          integral_add h1 h2
    _ = _ := by
          rw [hpair.2]
          congr 1
          simp only [finiteParametrix]
          exact (referenceLaw_integral d heta halpha ht gamma (gamma 0) phi).symm

/-- Geometric remainder bound for the tested parametrix expansion of a target
density satisfying the physical forward equation. The hypothesis `hfwd` is the
tested-side input supplied by the transported prefix-conditional density. -/
theorem tested_parametrix_remainder (d : ℕ) {eta alpha beta T : ℝ}
    (heta : 0 < eta) (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta)
    (gamma : ℝ → E d) (hgamma : Measurable gamma)
    (f : ℝ → E d → E d) (hf : Measurable (Function.uncurry f))
    (hfb : ∀ u z, ‖f u z‖ ≤ beta)
    (p : ℝ → E d → ℝ) (hp : Measurable (Function.uncurry p))
    (hpI : ∀ u ∈ Ioc (0:ℝ) T, Integrable (p u) volume)
    (hpM : ∀ u ∈ Ioc (0:ℝ) T, (∫ z, |p u z|) ≤ 1)
    (hfwd : ∀ u ∈ Ioc (0:ℝ) T, ∀ᵐ y ∂(volume : Measure (E d)), p u y =
      referenceDensity d eta alpha gamma 0 u (gamma 0) y +
        physicalForwardOperator d eta alpha gamma f p 0 u y)
    (N : ℕ) :
    ∀ t ∈ Ioc (0:ℝ) T, ∀ phi : E d → ℝ, Measurable phi → ∀ L : ℝ, (∀ y, |phi y| ≤ L) →
      |(∫ y, phi y * p t y) -
        ∑ n ∈ Finset.range N, finiteParametrix d f eta alpha gamma n t phi| ≤
        L * (beta * Real.sqrt (2*T/eta))^N := by
  have hq0 : (0:ℝ) ≤ beta * Real.sqrt (2*T/eta) := mul_nonneg hbeta (Real.sqrt_nonneg _)
  induction N with
  | zero =>
    intro t ht phi hphi L hb
    have hL : (0:ℝ) ≤ L := (abs_nonneg _).trans (hb 0)
    have hbnd : ∀ᵐ y ∂(volume : Measure (E d)), ‖phi y‖ ≤ L :=
      Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using hb y
    have hip : Integrable (fun y => phi y * p t y) volume :=
      ((hpI t ht).mul_bdd hphi.aestronglyMeasurable hbnd).congr
        (Eventually.of_forall fun y => mul_comm _ _)
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, mul_one]
    calc |∫ y, phi y * p t y| ≤ ∫ y, |phi y * p t y| := abs_integral_le_integral_abs
      _ ≤ ∫ y, L * |p t y| := by
          refine integral_mono hip.abs ((hpI t ht).abs.const_mul L) (fun y => ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hb y) (abs_nonneg _)
      _ = L * ∫ y, |p t y| := integral_const_mul _ _
      _ ≤ L * 1 := mul_le_mul_of_nonneg_left (hpM t ht) hL
      _ = L := mul_one L
  | succ N ih =>
    intro t ht phi hphi L hb
    have hL : (0:ℝ) ≤ L := (abs_nonneg _).trans (hb 0)
    have ht0 : 0 < t := ht.1
    have htT : t ≤ T := ht.2
    have hfbt : ∀ u ∈ Ioo (0:ℝ) t, ∀ z, ‖f u z‖ ≤ beta := fun u _ z => hfb u z
    have hpIt : ∀ u ∈ Ioo (0:ℝ) t, Integrable (p u) volume :=
      fun u hu => hpI u ⟨hu.1, hu.2.le.trans htT⟩
    have hpMt : ∀ u ∈ Ioo (0:ℝ) t, (∫ z, |p u z|) ≤ 1 :=
      fun u hu => hpM u ⟨hu.1, hu.2.le.trans htT⟩
    have hstep := tested_target_step d heta halpha ht0 hbeta gamma hgamma f hf hfbt p hp
      hpIt hpMt (hfwd t ht) phi hphi L hb
    have hpair := tested_physicalForwardOperator_pairing d heta halpha ht0 hbeta zero_le_one
      gamma hgamma f hf hfbt p hp hpIt hpMt phi hphi L hb
    -- the per-order time sections are integrable
    have hterm (n : ℕ) : Integrable
        (fun u => finiteParametrix d f eta alpha gamma n u
          (forwardTest d f eta alpha gamma u t phi)) (volume.restrict (Icc (0:ℝ) t)) :=
      finiteParametrix_time_integrable d n f hf beta L hbeta hL hfb heta halpha t ht0
        gamma hgamma phi hphi hb
    have hsum : Integrable (fun u => ∑ n ∈ Finset.range N,
        finiteParametrix d f eta alpha gamma n u (forwardTest d f eta alpha gamma u t phi))
        (volume.restrict (Icc (0:ℝ) t)) :=
      integrable_finsetSum _ (fun n _ => hterm n)
    -- the remainder is the time integral of the lower-order remainders
    have hsplit : (∫ y, phi y * p t y) -
        ∑ n ∈ Finset.range (N+1), finiteParametrix d f eta alpha gamma n t phi =
        ∫ u in Icc (0:ℝ) t, (testedSection d eta alpha gamma f p t phi u -
          ∑ n ∈ Finset.range N, finiteParametrix d f eta alpha gamma n u
            (forwardTest d f eta alpha gamma u t phi)) := by
      rw [integral_sub hpair.1 hsum, Finset.sum_range_succ' _ N, hstep]
      have hswap : (∫ u in Icc (0:ℝ) t, ∑ n ∈ Finset.range N,
          finiteParametrix d f eta alpha gamma n u
            (forwardTest d f eta alpha gamma u t phi)) =
          ∑ n ∈ Finset.range N, finiteParametrix d f eta alpha gamma (n+1) t phi := by
        rw [integral_finsetSum _ (fun n _ => hterm n)]
        rfl
      rw [hswap]
      ring
    -- pointwise geometric bound on the lower-order remainders
    have hbound (u : ℝ) (hu : u ∈ Ioo (0:ℝ) t) :
        |testedSection d eta alpha gamma f p t phi u -
          ∑ n ∈ Finset.range N, finiteParametrix d f eta alpha gamma n u
            (forwardTest d f eta alpha gamma u t phi)| ≤
          (L * beta * (beta * Real.sqrt (2*T/eta))^N) * physicalForwardTimeWeight eta 0 t u := by
      have huT : u ∈ Ioc (0:ℝ) T := ⟨hu.1, hu.2.le.trans htT⟩
      have hKb := abs_forwardTest_le d f heta halpha hu.2 gamma phi hphi beta L hL hfb hb
      have hih := ih u huT (forwardTest d f eta alpha gamma u t phi)
        (measurable_forwardTest d f hf eta alpha gamma hgamma u t phi hphi)
        (damping alpha (t-u) / Real.sqrt (variance eta alpha (t-u)) * (L*beta)) hKb
      have hts : testedSection d eta alpha gamma f p t phi u =
          ∫ y, forwardTest d f eta alpha gamma u t phi y * p u y :=
        integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)
      rw [hts]
      refine hih.trans ?_
      have hle : damping alpha (t-u) / Real.sqrt (variance eta alpha (t-u)) ≤
          physicalForwardTimeWeight eta 0 t u := by
        simpa only [physicalForwardTimeWeight, indicator_of_mem hu, one_div] using
          damping_div_sqrt_variance_le heta halpha (sub_pos.mpr hu.2)
      calc
        damping alpha (t-u) / Real.sqrt (variance eta alpha (t-u)) * (L*beta) *
            (beta * Real.sqrt (2*T/eta))^N
            ≤ physicalForwardTimeWeight eta 0 t u * (L*beta) *
              (beta * Real.sqrt (2*T/eta))^N := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hle (mul_nonneg hL hbeta)) (pow_nonneg hq0 N)
        _ = _ := by ring
    -- integrate the bound
    have hwI : Integrable (fun u => (L * beta * (beta * Real.sqrt (2*T/eta))^N) *
        physicalForwardTimeWeight eta 0 t u) (volume.restrict (Icc (0:ℝ) t)) :=
      ((integrable_physicalForwardTimeWeight heta ht0).1.const_mul _).restrict
    have hgI : Integrable (fun u => testedSection d eta alpha gamma f p t phi u -
        ∑ n ∈ Finset.range N, finiteParametrix d f eta alpha gamma n u
          (forwardTest d f eta alpha gamma u t phi)) (volume.restrict (Icc (0:ℝ) t)) :=
      hpair.1.sub hsum
    have hae : ∀ᵐ u ∂(volume.restrict (Icc (0:ℝ) t)),
        |testedSection d eta alpha gamma f p t phi u -
          ∑ n ∈ Finset.range N, finiteParametrix d f eta alpha gamma n u
            (forwardTest d f eta alpha gamma u t phi)| ≤
          (L * beta * (beta * Real.sqrt (2*T/eta))^N) *
            physicalForwardTimeWeight eta 0 t u := by
      rw [(Measure.restrict_congr_set (Ioo_ae_eq_Icc (a := (0:ℝ)) (b := t))).symm]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      exact hbound u hu
    rw [hsplit]
    calc
      |∫ u in Icc (0:ℝ) t, (testedSection d eta alpha gamma f p t phi u -
          ∑ n ∈ Finset.range N, finiteParametrix d f eta alpha gamma n u
            (forwardTest d f eta alpha gamma u t phi))|
          ≤ ∫ u in Icc (0:ℝ) t, |testedSection d eta alpha gamma f p t phi u -
              ∑ n ∈ Finset.range N, finiteParametrix d f eta alpha gamma n u
                (forwardTest d f eta alpha gamma u t phi)| := abs_integral_le_integral_abs
      _ ≤ ∫ u in Icc (0:ℝ) t, (L * beta * (beta * Real.sqrt (2*T/eta))^N) *
              physicalForwardTimeWeight eta 0 t u := integral_mono_ae hgI.abs hwI hae
      _ = (L * beta * (beta * Real.sqrt (2*T/eta))^N) * Real.sqrt (2*t/eta) := by
            rw [integral_const_mul, setIntegral_physicalForwardTimeWeight heta ht0]
      _ ≤ (L * (beta * Real.sqrt (2*T/eta))^N) * (beta * Real.sqrt (2*T/eta)) := by
            have hdiv : 2*t/eta ≤ 2*T/eta := by
              rw [div_eq_mul_inv, div_eq_mul_inv]
              exact mul_le_mul_of_nonneg_right (by linarith) (inv_pos.mpr heta).le
            have hsq : Real.sqrt (2*t/eta) ≤ Real.sqrt (2*T/eta) := Real.sqrt_le_sqrt hdiv
            have hmain : beta * Real.sqrt (2*t/eta) ≤ beta * Real.sqrt (2*T/eta) :=
              mul_le_mul_of_nonneg_left hsq hbeta
            have hc : (0:ℝ) ≤ L * (beta * Real.sqrt (2*T/eta))^N :=
              mul_nonneg hL (pow_nonneg hq0 N)
            calc
              (L * beta * (beta * Real.sqrt (2*T/eta))^N) * Real.sqrt (2*t/eta)
                  = (L * (beta * Real.sqrt (2*T/eta))^N) * (beta * Real.sqrt (2*t/eta)) := by
                    ring
              _ ≤ _ := mul_le_mul_of_nonneg_left hmain hc
      _ = L * (beta * Real.sqrt (2*T/eta))^(N+1) := by ring

/-- Infinite-order limit: under the physical smallness condition the partial sums
of the tested parametrix converge to the tested target. -/
theorem tendsto_finiteParametrix_sum (d : ℕ) {eta alpha beta T : ℝ}
    (heta : 0 < eta) (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta)
    (hsmall : beta * Real.sqrt (2*T/eta) < 1)
    (gamma : ℝ → E d) (hgamma : Measurable gamma)
    (f : ℝ → E d → E d) (hf : Measurable (Function.uncurry f))
    (hfb : ∀ u z, ‖f u z‖ ≤ beta)
    (p : ℝ → E d → ℝ) (hp : Measurable (Function.uncurry p))
    (hpI : ∀ u ∈ Ioc (0:ℝ) T, Integrable (p u) volume)
    (hpM : ∀ u ∈ Ioc (0:ℝ) T, (∫ z, |p u z|) ≤ 1)
    (hfwd : ∀ u ∈ Ioc (0:ℝ) T, ∀ᵐ y ∂(volume : Measure (E d)), p u y =
      referenceDensity d eta alpha gamma 0 u (gamma 0) y +
        physicalForwardOperator d eta alpha gamma f p 0 u y)
    (t : ℝ) (ht : t ∈ Ioc (0:ℝ) T)
    (phi : E d → ℝ) (hphi : Measurable phi) (L : ℝ) (hb : ∀ y, |phi y| ≤ L) :
    Tendsto (fun N => ∑ n ∈ Finset.range N, finiteParametrix d f eta alpha gamma n t phi)
      atTop (nhds (∫ y, phi y * p t y)) := by
  have hq0 : (0:ℝ) ≤ beta * Real.sqrt (2*T/eta) := mul_nonneg hbeta (Real.sqrt_nonneg _)
  have hpow : Tendsto (fun N : ℕ => L * (beta * Real.sqrt (2*T/eta))^N) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hsmall).const_mul L
  refine tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm (fun N => ?_) hpow)
  rw [Real.norm_eq_abs, abs_sub_comm]
  exact tested_parametrix_remainder d heta halpha hbeta gamma hgamma f hf hfb p hp hpI hpM
    hfwd N t ht phi hphi L hb

/-- The sampler's own finite-order estimator, summed over the orders carried by a
skeleton of depth `m`, has the order-`≤ m` partial parametrix sum as its
expectation under the literal full seed law. -/
theorem seedCoefficient_sum_eq_partial_parametrix (d m : ℕ)
    (f : ℝ → E d → E d) (hf : Measurable (Function.uncurry f))
    (beta L : ℝ) (hbeta : 0 ≤ beta) (hL : 0 ≤ L) (hfb : ∀ u z, ‖f u z‖ ≤ beta)
    {eta alpha : ℝ} (heta : 0 < eta) (halpha : 0 ≤ alpha)
    (t : ℝ) (ht : 0 ≤ t) (gamma : ℝ → E d) (hgamma : Measurable gamma)
    (phi : E d → ℝ) (hphi : Measurable phi) (hb : ∀ z, |phi z| ≤ L) :
    (∑ n ∈ Finset.range (m+1), ∫ q, seedCoefficient d m n f eta alpha t gamma q *
      phi (proposalEndpoint d m f eta alpha t gamma q) ∂seedLaw d m) =
      ∑ n ∈ Finset.range (m+1), finiteParametrix d f eta alpha gamma n t phi :=
  Finset.sum_congr rfl fun n hn =>
    (seedCoefficient_test_eq_finiteParametrix d m n
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)) f hf beta L hbeta hL hfb heta halpha
      t ht gamma hgamma phi hphi hb).2

/-- Infinite-order limit for the actual sampler: as the skeleton depth grows, the
expectation of the summed signed estimator converges to the tested target. -/
theorem tendsto_seedCoefficient_sum (d : ℕ) {eta alpha beta T : ℝ}
    (heta : 0 < eta) (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta)
    (hsmall : beta * Real.sqrt (2*T/eta) < 1)
    (gamma : ℝ → E d) (hgamma : Measurable gamma)
    (f : ℝ → E d → E d) (hf : Measurable (Function.uncurry f))
    (hfb : ∀ u z, ‖f u z‖ ≤ beta)
    (p : ℝ → E d → ℝ) (hp : Measurable (Function.uncurry p))
    (hpI : ∀ u ∈ Ioc (0:ℝ) T, Integrable (p u) volume)
    (hpM : ∀ u ∈ Ioc (0:ℝ) T, (∫ z, |p u z|) ≤ 1)
    (hfwd : ∀ u ∈ Ioc (0:ℝ) T, ∀ᵐ y ∂(volume : Measure (E d)), p u y =
      referenceDensity d eta alpha gamma 0 u (gamma 0) y +
        physicalForwardOperator d eta alpha gamma f p 0 u y)
    (t : ℝ) (ht : t ∈ Ioc (0:ℝ) T)
    (phi : E d → ℝ) (hphi : Measurable phi) (L : ℝ) (hb : ∀ y, |phi y| ≤ L) :
    Tendsto (fun m : ℕ => ∑ n ∈ Finset.range (m+1), ∫ q,
        seedCoefficient d m n f eta alpha t gamma q *
          phi (proposalEndpoint d m f eta alpha t gamma q) ∂seedLaw d m)
      atTop (nhds (∫ y, phi y * p t y)) := by
  have hL : (0:ℝ) ≤ L := (abs_nonneg _).trans (hb 0)
  have hmain := tendsto_finiteParametrix_sum d heta halpha hbeta hsmall gamma hgamma f hf hfb
    p hp hpI hpM hfwd t ht phi hphi L hb
  have hshift : Tendsto (fun m : ℕ =>
      ∑ n ∈ Finset.range (m+1), finiteParametrix d f eta alpha gamma n t phi) atTop
      (nhds (∫ y, phi y * p t y)) := hmain.comp (tendsto_add_atTop_nat 1)
  refine Tendsto.congr (fun m => ?_) hshift
  exact (seedCoefficient_sum_eq_partial_parametrix d m f hf beta L hbeta hL hfb heta halpha
    t ht.1.le gamma hgamma phi hphi hb).symm

end SqrtDiffusion.Simulation.PhysicalTime
