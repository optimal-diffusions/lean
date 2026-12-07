import SqrtDiffusion.Diffusion.BrownianClockCovarianceIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import SqrtDiffusion.Diffusion.DyadicRiemann
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Moments.Covariance
import SqrtDiffusion.Diffusion.BrownianSpatialGaussian
import SqrtDiffusion.Algorithm.Execution.CorrectorClock
import SqrtDiffusion.Diffusion.BrownianSpatialLaw


noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators
namespace SqrtDiffusion.Diffusion

/-- Uniform scalar row quadrature on a compact parameter interval. -/
theorem eventually_uniform_dyadic_row_error {F : ℝ → ℝ → ℝ}
    (hF : Continuous F.uncurry) {s t a b ε : ℝ}
    (_hst : s ≤ t) (hab : a ≤ b) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ Icc s t,
      ‖dyadicLeftRiemannSum (F x) a b n - ∫ y in a..b, F x y‖ ≤ ε := by
  have hden : 0 < b-a+1 := by linarith
  have he : 0 < ε/(b-a+1) := div_pos hε hden
  obtain ⟨δ,hδ,hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (((isCompact_Icc (a := s) (b := t)).prod (isCompact_Icc (a := a) (b := b))).uniformContinuousOn_of_continuous
      hF.continuousOn) _ he
  filter_upwards [(tendsto_dyadicMeshWidth a b).eventually (gt_mem_nhds hδ)] with n hn
  intro x hx
  have hosc : ∀ k < 2^n, ∀ y ∈ Icc (dyadicMeshPoint a b n k)
      (dyadicMeshPoint a b n (k+1)),
      ‖F x (dyadicMeshPoint a b n k) - F x y‖ ≤ ε/(b-a+1) := by
    intro k hk y hy
    have hl := dyadicMeshPoint_mem hab n k hk.le
    have hr := dyadicMeshPoint_mem hab n (k+1) (by omega)
    have hy' : y ∈ Icc a b := ⟨hl.1.trans hy.1, hy.2.trans hr.2⟩
    have hd : dist (x,dyadicMeshPoint a b n k) (x,y) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_right (dist_nonneg)]
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hy.1)]
      have hcell := dyadicMeshPoint_succ_sub a b n k
      linarith [hy.2]
    exact (hmod _ ⟨hx,hl⟩ _ ⟨hx,hy'⟩ hd).le
  refine (dyadicLeftRiemannSum_error_le (hF.comp (continuous_const.prodMk continuous_id)) hab n hosc).trans ?_
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hden).mpr
  nlinarith

/-- Same-level double quadrature, retaining zero-length intervals. -/
def dyadicDoubleRiemannSum (F : ℝ → ℝ → ℝ) (s t a b : ℝ) (n : ℕ) : ℝ :=
  dyadicLeftRiemannSum (fun x => dyadicLeftRiemannSum (F x) a b n) s t n

private theorem riemann_difference_bound {f g : ℝ → ℝ} {s t ε : ℝ}
    (hst : s ≤ t) (n : ℕ)
    (hb : ∀ x ∈ Icc s t, ‖f x - g x‖ ≤ ε) :
    ‖dyadicLeftRiemannSum f s t n - dyadicLeftRiemannSum g s t n‖ ≤ ε*(t-s) := by
  rw [dyadicLeftRiemannSum, dyadicLeftRiemannSum, ← mul_sub, ← Finset.sum_sub_distrib,
    norm_mul, Real.norm_of_nonneg (dyadicMeshWidth_nonneg hst n)]
  calc
    _ ≤ dyadicMeshWidth s t n * ∑ k ∈ Finset.range (2^n), ‖f (dyadicMeshPoint s t n k)-g (dyadicMeshPoint s t n k)‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (dyadicMeshWidth_nonneg hst n)
    _ ≤ dyadicMeshWidth s t n * ∑ _k ∈ Finset.range (2^n), ε := by
      apply mul_le_mul_of_nonneg_left _ (dyadicMeshWidth_nonneg hst n)
      exact Finset.sum_le_sum fun k hk => hb _ (dyadicMeshPoint_mem hst n k (Finset.mem_range.mp hk).le)
    _ = ε*(t-s) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, dyadicMeshWidth]
      push_cast
      field_simp

theorem tendsto_dyadicDoubleRiemannSum {F : ℝ → ℝ → ℝ}
    (hF : Continuous F.uncurry) {s t a b : ℝ} (hst : s ≤ t) (hab : a ≤ b) :
    Tendsto (dyadicDoubleRiemannSum F s t a b) atTop
      (𝓝 (∫ x in s..t, ∫ y in a..b, F x y)) := by
  have hI : Continuous (fun x => ∫ y in a..b, F x y) := by
    simpa only [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]
      using (continuous_parametric_integral_of_continuous (μ := volume) hF (isCompact_Icc (a := a) (b := b)))
  have hbase := tendsto_dyadicLeftRiemannSum hI hst
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hden : 0 < 2*(t-s+1) := by linarith
  have hsmall : 0 < ε/(2*(t-s+1)) := div_pos hε hden
  filter_upwards [eventually_uniform_dyadic_row_error hF hst hab hsmall,
    (Metric.tendsto_nhds.mp hbase) (ε/2) (by positivity)] with n hn hb
  rw [Real.dist_eq, ← Real.norm_eq_abs] at hb ⊢
  have he := riemann_difference_bound hst n hn
  calc
    _ ≤ ‖dyadicDoubleRiemannSum F s t a b n -
        dyadicLeftRiemannSum (fun x => ∫ y in a..b, F x y) s t n‖ +
        ‖dyadicLeftRiemannSum (fun x => ∫ y in a..b, F x y) s t n -
          ∫ x in s..t, ∫ y in a..b, F x y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε/(2*(t-s+1))*(t-s) +
        ‖dyadicLeftRiemannSum (fun x => ∫ y in a..b, F x y) s t n -
          ∫ x in s..t, ∫ y in a..b, F x y‖ := add_le_add he le_rfl
    _ < ε := by
      have hh : ε/(2*(t-s+1))*(t-s) ≤ ε/2 := by
        rw [div_mul_eq_mul_div]
        apply (div_le_iff₀ hden).mpr
        nlinarith
      linarith

/-- Covariance quadrature for X(t) + lambda ∫₀ᵗ X(u) du. -/
def linearIntegralCovarianceSum (R : ℝ → ℝ → ℝ) (lambda s t : ℝ) (n : ℕ) : ℝ :=
  R s t + lambda * dyadicLeftRiemannSum (R s) 0 t n +
    lambda * dyadicLeftRiemannSum (fun u => R u t) 0 s n +
    lambda^2 * dyadicDoubleRiemannSum R 0 s 0 t n

/-- Entrywise finite-dimensional covariance limit; no Gaussian-law conclusion is asserted. -/
theorem tendsto_linearIntegralCovarianceSum {R : ℝ → ℝ → ℝ}
    (hR : Continuous R.uncurry) (lambda : ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Tendsto (linearIntegralCovarianceSum R lambda s t) atTop
      (𝓝 (R s t + lambda * (∫ v in 0..t, R s v) +
        lambda * (∫ u in 0..s, R u t) + lambda^2 * (∫ u in 0..s, ∫ v in 0..t, R u v))) := by
  exact ((tendsto_const_nhds.add
    ((tendsto_dyadicLeftRiemannSum (hR.comp (continuous_const.prodMk continuous_id)) ht).const_mul lambda)).add
    ((tendsto_dyadicLeftRiemannSum (hR.comp (continuous_id.prodMk continuous_const)) hs).const_mul lambda)).add
    ((tendsto_dyadicDoubleRiemannSum hR hs ht).const_mul (lambda^2))

open ProbabilityTheory
section ActualCovariance
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ℝ → Ω → ℝ}

omit [IsFiniteMeasure μ] in
private theorem memLp_dyadicRandomSum (hX : ∀ u, MemLp (X u) 2 μ) (s t : ℝ) (n : ℕ) :
    MemLp (fun ω => dyadicLeftRiemannSum (fun u => X u ω) s t n) 2 μ := by
  exact (memLp_finsetSum (Finset.range (2^n)) (fun k _ => hX (dyadicMeshPoint s t n k))).const_mul _

private theorem covariance_dyadicRandomSum_right (hX : ∀ u, MemLp (X u) 2 μ)
    (r s t : ℝ) (n : ℕ) :
    cov[X r, fun ω => dyadicLeftRiemannSum (fun u => X u ω) s t n; μ] =
      dyadicLeftRiemannSum (fun u => cov[X r, X u; μ]) s t n := by
  simp only [dyadicLeftRiemannSum, covariance_const_mul_right,
    covariance_fun_sum_right' (fun k _ => hX (dyadicMeshPoint s t n k)) (hX r)]

private theorem covariance_dyadicRandomSum_left (hX : ∀ u, MemLp (X u) 2 μ)
    (r s t : ℝ) (n : ℕ) :
    cov[fun ω => dyadicLeftRiemannSum (fun u => X u ω) s t n, X r; μ] =
      dyadicLeftRiemannSum (fun u => cov[X u, X r; μ]) s t n := by
  rw [covariance_comm, covariance_dyadicRandomSum_right hX]
  simp only [covariance_comm]

/-- The quadrature expression is the covariance of the actual finite linear sums. -/
theorem covariance_linearIntegralSum (hX : ∀ u, MemLp (X u) 2 μ)
    (lambda s t : ℝ) (n : ℕ) :
    cov[(fun ω => X s ω + lambda * dyadicLeftRiemannSum (fun u => X u ω) 0 s n),
        (fun ω => X t ω + lambda * dyadicLeftRiemannSum (fun u => X u ω) 0 t n); μ] =
      linearIntegralCovarianceSum (fun u v => cov[X u, X v; μ]) lambda s t n := by
  have hs := memLp_dyadicRandomSum hX 0 s n
  have ht := memLp_dyadicRandomSum hX 0 t n
  have hdouble : cov[(fun ω => dyadicLeftRiemannSum (fun u => X u ω) 0 s n),
      (fun ω => dyadicLeftRiemannSum (fun u => X u ω) 0 t n); μ] =
      dyadicDoubleRiemannSum (fun u v => cov[X u, X v; μ]) 0 s 0 t n := by
    simp only [dyadicLeftRiemannSum, covariance_const_mul_left, covariance_const_mul_right,
      covariance_fun_sum_fun_sum' (fun k _ => hX (dyadicMeshPoint 0 s n k))
        (fun k _ => hX (dyadicMeshPoint 0 t n k)), dyadicDoubleRiemannSum]
    simp only [Finset.mul_sum]
    ring
  change cov[X s + lambda • (fun ω => dyadicLeftRiemannSum (fun u => X u ω) 0 s n),
      X t + lambda • (fun ω => dyadicLeftRiemannSum (fun u => X u ω) 0 t n); μ] = _
  rw [covariance_add_left (hX s) (hs.const_smul lambda) ((hX t).add (ht.const_smul lambda)),
    covariance_add_right (hX s) (hX t) (ht.const_smul lambda),
    covariance_add_right (hs.const_smul lambda) (hX t) (ht.const_smul lambda)]
  simp only [covariance_smul_left, covariance_smul_right,
    covariance_dyadicRandomSum_left hX, covariance_dyadicRandomSum_right hX, hdouble,
    linearIntegralCovarianceSum]
  ring

/-- Actual finite-sum covariances converge, without an assumed stochastic-integral limit. -/
theorem tendsto_covariance_linearIntegralSum (hX : ∀ u, MemLp (X u) 2 μ)
    (hR : Continuous (fun z : ℝ × ℝ => cov[X z.1, X z.2; μ]))
    (lambda : ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Tendsto (fun n =>
      cov[(fun ω => X s ω + lambda * dyadicLeftRiemannSum (fun u => X u ω) 0 s n),
        (fun ω => X t ω + lambda * dyadicLeftRiemannSum (fun u => X u ω) 0 t n); μ]) atTop
      (𝓝 (cov[X s, X t; μ] + lambda * (∫ v in 0..t, cov[X s, X v; μ]) +
        lambda * (∫ u in 0..s, cov[X u, X t; μ]) +
        lambda^2 * (∫ u in 0..s, ∫ v in 0..t, cov[X u, X v; μ]))) := by
  simp_rw [covariance_linearIntegralSum hX]
  exact tendsto_linearIntegralCovarianceSum (R := fun u v => cov[X u, X v; μ]) hR lambda hs ht

/-- Every covariance matrix entry converges for any finite list of observation times.
Repeated times, time zero and the empty list require no exclusions. -/
theorem tendsto_finite_covariance_linearIntegralSum (hX : ∀ u, MemLp (X u) 2 μ)
    (hR : Continuous (fun z : ℝ × ℝ => cov[X z.1, X z.2; μ]))
    (lambda : ℝ) {N : ℕ} (times : Fin N → ℝ) (htimes : ∀ i, 0 ≤ times i) :
    Tendsto (fun n i j =>
      cov[(fun ω => X (times i) ω + lambda * dyadicLeftRiemannSum (fun u => X u ω) 0 (times i) n),
        (fun ω => X (times j) ω + lambda * dyadicLeftRiemannSum (fun u => X u ω) 0 (times j) n); μ]) atTop
      (𝓝 (fun i j => cov[X (times i), X (times j); μ] +
        lambda * (∫ v in 0..times j, cov[X (times i), X v; μ]) +
        lambda * (∫ u in 0..times i, cov[X u, X (times j); μ]) +
        lambda^2 * (∫ u in 0..times i, ∫ v in 0..times j, cov[X u, X v; μ]))) := by
  exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
    tendsto_covariance_linearIntegralSum hX hR lambda (htimes i) (htimes j)
end ActualCovariance
end SqrtDiffusion.Diffusion

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Algorithm.Execution
variable {eta h : ℝ} (heta : 0 < eta) (hh : 0 ≤ h)

def physicalClockNode (u : ℝ) : Icc 0 (correctorClock eta h) :=
  ⟨correctorClock eta (projIcc 0 h hh u),
    correctorClock_nonneg heta (projIcc 0 h hh u).property.1,
    (correctorClock_strictMono heta).monotone (projIcc 0 h hh u).property.2⟩

def dampedClockValue {ι : Type*} [Fintype ι] (i : ι) (u : ℝ)
    (w : VectorPath 0 (correctorClock eta h) ι) : ℝ :=
  Real.exp (-eta * (projIcc 0 h hh u : ℝ)) * w (physicalClockNode heta hh u) i

variable {ι : Type*} [Fintype ι]

theorem memLp_dampedClockValue (i : ι) (u : ℝ) :
    MemLp (dampedClockValue heta hh i u) 2 (vectorPathLaw (correctorClock_nonneg heta hh) ι) :=
  (spatial_eval_hasGaussianLaw (correctorClock_nonneg heta hh)
    (physicalClockNode heta hh u) i).memLp_two.const_mul _

theorem covariance_dampedClockValue [DecidableEq ι] (i j : ι) (u v : ℝ) :
    cov[dampedClockValue heta hh i u, dampedClockValue heta hh j v;
      vectorPathLaw (correctorClock_nonneg heta hh) ι] =
      Real.exp (-eta * (projIcc 0 h hh u : ℝ)) *
        (Real.exp (-eta * (projIcc 0 h hh v : ℝ)) *
          (if i=j then min (correctorClock eta (projIcc 0 h hh u))
            (correctorClock eta (projIcc 0 h hh v)) else 0)) := by
  unfold dampedClockValue
  rw [covariance_const_mul_left, covariance_const_mul_right, spatial_eval_covariance]
  simp only [physicalClockNode, sub_zero]

theorem continuous_covariance_dampedClockValue (i j : ι) :
    Continuous (fun p : ℝ × ℝ =>
      cov[dampedClockValue heta hh i p.1, dampedClockValue heta hh j p.2;
        vectorPathLaw (correctorClock_nonneg heta hh) ι]) := by
  classical
  simp only [covariance_dampedClockValue]
  have hc : Continuous (fun u : ℝ => (projIcc 0 h hh u : ℝ)) :=
    continuous_subtype_val.comp continuous_projIcc
  by_cases hij : i=j
  · simp only [hij, ↓reduceIte]
    exact ((Real.continuous_exp.comp (continuous_const.mul (hc.comp continuous_fst))).mul
      ((Real.continuous_exp.comp (continuous_const.mul (hc.comp continuous_snd))).mul
        (((continuous_correctorClock eta).comp (hc.comp continuous_fst)).min
          ((continuous_correctorClock eta).comp (hc.comp continuous_snd)))))
  · simp only [hij, ↓reduceIte, mul_zero]
    exact continuous_const

/-- Finite-dimensional covariance convergence under the actual Brownian path law.
The total process uses a continuous clipped-time extension; observations are on [0,h]. -/
theorem tendsto_dampedClock_finite_covariances (i : ι) {N : ℕ}
    (times : Fin N → Icc 0 h) :
    let X := dampedClockValue heta hh i
    let P := vectorPathLaw (correctorClock_nonneg heta hh) ι
    Tendsto (fun n j k =>
      cov[(fun w => X (times j) w + eta * dyadicLeftRiemannSum (fun u => X u w) 0 (times j) n),
        (fun w => X (times k) w + eta * dyadicLeftRiemannSum (fun u => X u w) 0 (times k) n); P]) atTop
      (𝓝 (fun j k => cov[X (times j), X (times k); P] +
        eta * (∫ v in 0..(times k : ℝ), cov[X (times j), X v; P]) +
        eta * (∫ u in 0..(times j : ℝ), cov[X u, X (times k); P]) +
        eta^2 * (∫ u in 0..(times j : ℝ), ∫ v in 0..(times k : ℝ), cov[X u, X v; P]))) := by
  exact tendsto_finite_covariance_linearIntegralSum (memLp_dampedClockValue heta hh i)
    (continuous_covariance_dampedClockValue heta hh i i) eta (fun j => (times j : ℝ))
    (fun j => (times j).property.1)
end SqrtDiffusion.Diffusion.Brownian
/- Source-only continuation of the exact frozen covariance sources. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology BigOperators
namespace SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Algorithm.Execution
variable {eta h : ℝ} (heta : 0 < eta) (hh : 0 ≤ h)
variable {ι : Type*} [Fintype ι]

/-- The actual weighted finite evaluation tuple is Gaussian, including repeated times and
coordinates. No independence between its overlapping finite sums is assumed. -/
theorem dampedClock_linearIntegralTuple_hasGaussianLaw {N : ℕ}
    (times : Fin N → Icc 0 h) (coords : Fin N → ι) (lambda : ℝ) (n : ℕ) :
    HasGaussianLaw (fun w : VectorPath 0 (correctorClock eta h) ι => fun j =>
      dampedClockValue heta hh (coords j) (times j) w +
        lambda * dyadicLeftRiemannSum
          (fun u => dampedClockValue heta hh (coords j) u w) 0 (times j) n)
      (vectorPathLaw (correctorClock_nonneg heta hh) ι) := by
  classical
  let idx := Fin N × Option (Fin (2^n))
  let timeAt : idx → ℝ := fun z => match z.2 with
    | none => times z.1
    | some k => dyadicMeshPoint 0 (times z.1) n k
  let node : idx → Icc 0 (correctorClock eta h) := fun z => physicalClockNode heta hh (timeAt z)
  let coord : idx → ι := fun z => coords z.1
  let weight : idx → ℝ := fun z => Real.exp (-eta * (projIcc 0 h hh (timeAt z) : ℝ))
  let L : (idx → ℝ) →L[ℝ] (Fin N → ℝ) :=
    ContinuousLinearMap.pi fun j =>
      weight (j,none) • (ContinuousLinearMap.proj (j,none) : (idx → ℝ) →L[ℝ] ℝ) +
      (lambda * dyadicMeshWidth 0 (times j) n) •
        ∑ k : Fin (2^n), weight (j,some k) •
          (ContinuousLinearMap.proj (j,some k) : (idx → ℝ) →L[ℝ] ℝ)
  have hg := (spatialValues_hasGaussianLaw (correctorClock_nonneg heta hh) node coord).map_fun L
  convert hg using 1
  funext w j
  simp only [L, ContinuousLinearMap.pi_apply, add_apply,
    smul_apply, ContinuousLinearMap.proj_apply,
    sum_apply, smul_eq_mul, node, coord, weight, timeAt,
    dampedClockValue, dyadicLeftRiemannSum]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ =>
    Real.exp (-eta * (projIcc 0 h hh (dyadicMeshPoint 0 (times j) n k) : ℝ)) *
      w (physicalClockNode heta hh (dyadicMeshPoint 0 (times j) n k)) (coords j)) (2^n)]
  ring
end SqrtDiffusion.Diffusion.Brownian
/- Source-only continuation of the frozen actual covariance and Gaussian tuple packets. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter WithLp
open scoped Topology BigOperators RealInnerProductSpace
namespace SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Algorithm.Execution
variable {eta h : ℝ} (heta : 0 < eta) (hh : 0 ≤ h)
variable {ι : Type*} [Fintype ι]

theorem continuous_dampedClockValue (i : ι)
    (w : VectorPath 0 (correctorClock eta h) ι) :
    Continuous (fun u => dampedClockValue heta hh i u w) := by
  have hc : Continuous (fun u : ℝ => (projIcc 0 h hh u : ℝ)) :=
    continuous_subtype_val.comp continuous_projIcc
  have hn : Continuous (physicalClockNode heta hh) :=
    ((continuous_correctorClock eta).comp hc).subtype_mk _
  exact (Real.continuous_exp.comp (continuous_const.mul hc)).mul
    ((coordinatePath w i).continuous.comp hn)

/-- Literal continuous-path integral transform, using the frozen clipped extension off [0,h]. -/
def dampedClockIntegralValue (i : ι) (lambda t : ℝ)
    (w : VectorPath 0 (correctorClock eta h) ι) : ℝ :=
  dampedClockValue heta hh i t w + lambda * ∫ u in 0..t, dampedClockValue heta hh i u w

theorem tendsto_dampedClockIntegralValue (i : ι) (lambda : ℝ) (t : Icc 0 h)
    (w : VectorPath 0 (correctorClock eta h) ι) :
    Tendsto (fun n => dampedClockValue heta hh i t w + lambda *
      dyadicLeftRiemannSum (fun u => dampedClockValue heta hh i u w) 0 t n) atTop
      (𝓝 (dampedClockIntegralValue heta hh i lambda t w)) :=
  tendsto_const_nhds.add
    ((tendsto_dyadicLeftRiemannSum (continuous_dampedClockValue heta hh i w) t.property.1).const_mul lambda)

def dampedClockApproxTuple {N : ℕ} (times : Fin N → Icc 0 h)
    (coords : Fin N → ι) (lambda : ℝ) (n : ℕ)
    (w : VectorPath 0 (correctorClock eta h) ι) : EuclideanSpace ℝ (Fin N) :=
  toLp 2 (fun j => dampedClockValue heta hh (coords j) (times j) w + lambda *
    dyadicLeftRiemannSum (fun u => dampedClockValue heta hh (coords j) u w) 0 (times j) n)

def dampedClockLimitTuple {N : ℕ} (times : Fin N → Icc 0 h)
    (coords : Fin N → ι) (lambda : ℝ)
    (w : VectorPath 0 (correctorClock eta h) ι) : EuclideanSpace ℝ (Fin N) :=
  toLp 2 (fun j => dampedClockIntegralValue heta hh (coords j) lambda (times j) w)

theorem tendsto_dampedClockApproxTuple {N : ℕ} (times : Fin N → Icc 0 h)
    (coords : Fin N → ι) (lambda : ℝ)
    (w : VectorPath 0 (correctorClock eta h) ι) :
    Tendsto (fun n => dampedClockApproxTuple heta hh times coords lambda n w) atTop
      (𝓝 (dampedClockLimitTuple heta hh times coords lambda w)) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin N => ℝ)).continuousAt.tendsto.comp
  exact tendsto_pi_nhds.mpr fun j =>
    tendsto_dampedClockIntegralValue heta hh (coords j) lambda (times j) w

theorem aemeasurable_dampedClockApproxTuple {N : ℕ} (times : Fin N → Icc 0 h)
    (coords : Fin N → ι) (lambda : ℝ) (n : ℕ) :
    AEMeasurable (dampedClockApproxTuple heta hh times coords lambda n)
      (vectorPathLaw (correctorClock_nonneg heta hh) ι) :=
  ((dampedClock_linearIntegralTuple_hasGaussianLaw heta hh times coords lambda n).toLp_pi 2).aemeasurable

theorem aemeasurable_dampedClockLimitTuple {N : ℕ} (times : Fin N → Icc 0 h)
    (coords : Fin N → ι) (lambda : ℝ) :
    AEMeasurable (dampedClockLimitTuple heta hh times coords lambda)
      (vectorPathLaw (correctorClock_nonneg heta hh) ι) :=
  aemeasurable_of_tendsto_metrizable_ae atTop
    (aemeasurable_dampedClockApproxTuple heta hh times coords lambda)
    (ae_of_all _ (tendsto_dampedClockApproxTuple heta hh times coords lambda))

/-- Bounded characteristic-function convergence of actual finite tuples to the literal
pathwise integral transform. It does not yet identify the limiting law as Gaussian. -/
theorem tendsto_charFun_dampedClockApproxTuple {N : ℕ} (times : Fin N → Icc 0 h)
    (coords : Fin N → ι) (lambda : ℝ) (v : EuclideanSpace ℝ (Fin N)) :
    Tendsto (fun n => charFun ((vectorPathLaw (correctorClock_nonneg heta hh) ι).map
      (dampedClockApproxTuple heta hh times coords lambda n)) v) atTop
      (𝓝 (charFun ((vectorPathLaw (correctorClock_nonneg heta hh) ι).map
        (dampedClockLimitTuple heta hh times coords lambda)) v)) := by
  let P := vectorPathLaw (correctorClock_nonneg heta hh) ι
  have hf (n : ℕ) := aemeasurable_dampedClockApproxTuple heta hh times coords lambda n
  have hg := aemeasurable_dampedClockLimitTuple heta hh times coords lambda
  simp_rw [charFun_apply, integral_map (hf _)
    (show AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin N) =>
      Complex.exp ((inner ℝ x v : ℂ)*Complex.I)) _ from by fun_prop),
    integral_map hg
    (show AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin N) =>
      Complex.exp ((inner ℝ x v : ℂ)*Complex.I)) _ from by fun_prop)]
  apply tendsto_integral_of_dominated_convergence
    (fun _ : VectorPath 0 (correctorClock eta h) ι => (1 : ℝ))
  · intro n
    exact ((Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
        continuous_const)).measurable.comp_aemeasurable (hf n)).aestronglyMeasurable
  · exact integrable_const 1
  · intro n
    exact ae_of_all P (fun _ => le_of_eq (Complex.norm_exp_ofReal_mul_I _))
  · exact ae_of_all P (fun w => Complex.continuous_exp.continuousAt.tendsto.comp
      (((tendsto_dampedClockApproxTuple heta hh times coords lambda w).inner
        tendsto_const_nhds).ofReal.mul tendsto_const_nhds))
end SqrtDiffusion.Diffusion.Brownian

/-! Finite Gaussian identification from genuine finite laws and characteristic-function limits. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter WithLp
open scoped Topology BigOperators RealInnerProductSpace Matrix
namespace SqrtDiffusion.Diffusion.Brownian
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Covariance convergence identifies a finite-measure characteristic-function limit.
The limiting positive-semidefinite matrix is explicit; no Gaussian limit is assumed. -/
theorem gaussian_law_of_charFun_covariance_limit
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → ι → Ω → ℝ) (ν : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure ν]
    (S : Matrix ι ι ℝ) (hS : S.PosSemidef)
    (hG : ∀ n, HasGaussianLaw (fun ω i => X n i ω) μ)
    (hm : ∀ n i, ∫ ω, X n i ω ∂μ = 0)
    (hc : Tendsto (fun n => fun i j => cov[X n i, X n j; μ]) atTop (𝓝 S))
    (hchar : ∀ v, Tendsto (fun n => charFun
      (μ.map (fun ω => toLp 2 (fun i => X n i ω))) v) atTop (𝓝 (charFun ν v))) :
    ν = multivariateGaussian 0 S := by
  apply Measure.ext_of_charFun
  funext v
  have hn (n : ℕ) : μ.map (fun ω => toLp 2 (fun i => X n i ω)) =
      multivariateGaussian 0 (fun i j => cov[X n i, X n j; μ]) := by
    apply gaussian_vector_law (hG n)
      (covarianceMatrix_posSemidef (X n) (fun i => (hG n).eval i |>.memLp_two))
    · exact hm n
    · intros; rfl
  have hform (A : Matrix ι ι ℝ) (hA : A.PosSemidef) :
      charFun (multivariateGaussian 0 A) v =
      Complex.exp (-(v ⬝ᵥ A *ᵥ v : ℝ) / 2) := by
    rw [charFun_multivariateGaussian hA]
    simp [neg_div]
  have hcont : Continuous (fun A : Matrix ι ι ℝ =>
      Complex.exp (-(v ⬝ᵥ A *ᵥ v : ℝ) / 2)) := by
    unfold Matrix.mulVec dotProduct
    fun_prop
  have he (n : ℕ) : charFun (μ.map (fun ω => toLp 2 (fun i => X n i ω))) v =
      Complex.exp (-(v ⬝ᵥ (fun i j => cov[X n i, X n j; μ]) *ᵥ v : ℝ) / 2) := by
    rw [hn n]
    exact hform _ (covarianceMatrix_posSemidef (X n)
      (fun i => (hG n).eval i |>.memLp_two))
  have h := hchar v
  simp_rw [he] at h
  rw [hform S hS]
  exact tendsto_nhds_unique h (hcont.continuousAt.tendsto.comp hc)
end SqrtDiffusion.Diffusion.Brownian
noncomputable section
open MeasureTheory ProbabilityTheory Filter WithLp Set
open scoped Topology BigOperators
namespace SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Algorithm.Execution
variable {eta h : ℝ} (heta : 0 < eta) (hh : 0 ≤ h)
variable {ι : Type*} [Fintype ι]

theorem integral_dampedClockValue (i : ι) (t : ℝ) :
    (∫ w, dampedClockValue heta hh i t w ∂vectorPathLaw (correctorClock_nonneg heta hh) ι) = 0 := by
  simp only [dampedClockValue, integral_const_mul, spatial_eval_mean, mul_zero]

theorem integral_dampedClockApprox (i : ι) (t : Icc 0 h) (lambda : ℝ) (n : ℕ) :
    (∫ w, dampedClockValue heta hh i t w + lambda *
      dyadicLeftRiemannSum (fun u => dampedClockValue heta hh i u w) 0 t n
      ∂vectorPathLaw (correctorClock_nonneg heta hh) ι) = 0 := by
  have hi (u : ℝ) := (memLp_dampedClockValue heta hh i u).integrable (by norm_num)
  have hs := integrable_finsetSum (Finset.range (2^n))
    (fun k _ => hi (dyadicMeshPoint 0 t n k))
  unfold dyadicLeftRiemannSum
  rw [integral_add (hi t) ((hs.const_mul _).const_mul lambda)]
  simp only [integral_const_mul]
  rw [integral_finsetSum _ (fun k _ => hi (dyadicMeshPoint 0 t n k))]
  simp only [integral_dampedClockValue, Finset.sum_const_zero, mul_zero, add_zero]

/-- Actual finite-dimensional law of the literal path transform, conditional only on the
explicit deterministic limiting covariance matrix; Gaussianity is proved by approximation. -/
theorem dampedClockLimitTuple_law_of_covariance_limit {N : ℕ}
    (times : Fin N → Icc 0 h) (coords : Fin N → ι) (lambda : ℝ)
    (S : Matrix (Fin N) (Fin N) ℝ) (hS : S.PosSemidef)
    (hc : Tendsto (fun n => fun i j =>
      cov[(fun w => dampedClockApproxTuple heta hh times coords lambda n w i),
          (fun w => dampedClockApproxTuple heta hh times coords lambda n w j);
          vectorPathLaw (correctorClock_nonneg heta hh) ι]) atTop (𝓝 S)) :
    (vectorPathLaw (correctorClock_nonneg heta hh) ι).map
      (dampedClockLimitTuple heta hh times coords lambda) = multivariateGaussian 0 S := by
  apply gaussian_law_of_charFun_covariance_limit
    (vectorPathLaw (correctorClock_nonneg heta hh) ι)
    (fun n i w => dampedClockValue heta hh (coords i) (times i) w + lambda *
      dyadicLeftRiemannSum (fun u => dampedClockValue heta hh (coords i) u w) 0 (times i) n)
    _ S hS
  · exact dampedClock_linearIntegralTuple_hasGaussianLaw heta hh times coords lambda
  · intro n i
    exact integral_dampedClockApprox heta hh (coords i) (times i) lambda n
  · exact hc
  · exact tendsto_charFun_dampedClockApproxTuple heta hh times coords lambda
end SqrtDiffusion.Diffusion.Brownian
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set WithLp
open scoped Topology BigOperators
namespace SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Algorithm.Execution
variable {eta h : ℝ} (heta : 0 < eta) (hh : 0 ≤ h)
variable {ι : Type*} [Fintype ι]

/-- Distinct coordinate sums are functions of genuinely independent complete coordinate
paths, even when all their time nodes overlap. -/
theorem covariance_dampedClockApprox_distinct (i j : ι) (hij : i ≠ j)
    (s t : Icc 0 h) (lambda : ℝ) (n : ℕ) :
    cov[(fun w => dampedClockValue heta hh i s w + lambda *
      dyadicLeftRiemannSum (fun u => dampedClockValue heta hh i u w) 0 s n),
      (fun w => dampedClockValue heta hh j t w + lambda *
      dyadicLeftRiemannSum (fun u => dampedClockValue heta hh j u w) 0 t n);
      vectorPathLaw (correctorClock_nonneg heta hh) ι] = 0 := by
  let F (t : ℝ) (w : ScalarPath 0 (correctorClock eta h)) :=
    Real.exp (-eta * (projIcc 0 h hh t : ℝ)) * w (physicalClockNode heta hh t) +
    lambda * dyadicLeftRiemannSum (fun u =>
      Real.exp (-eta * (projIcc 0 h hh u : ℝ)) * w (physicalClockNode heta hh u)) 0 t n
  have hF (t : ℝ) : Measurable (F t) := by
    unfold F dyadicLeftRiemannSum
    exact ((ContinuousMap.measurable_eval _).const_mul _).add
      ((Finset.measurable_sum _ (fun k _ =>
        (ContinuousMap.measurable_eval _).const_mul _)).const_mul _ |>.const_mul lambda)
  have hG (i : ι) (t : Icc 0 h) :=
    ((dampedClock_linearIntegralTuple_hasGaussianLaw heta hh
      (fun _ : Fin 1 => t) (fun _ => i) lambda n).eval 0).memLp_two
  exact (((coordinatePaths_independent (correctorClock_nonneg heta hh)).indepFun hij).comp
    (hF s) (hF t)).covariance_eq_zero (hG i s) (hG j t)

/-- Joint space-time covariance convergence. The diagonal-coordinate branch is a literal
integral of the actual covariance kernel; the other branch vanishes by genuine independence. -/
theorem tendsto_dampedClock_joint_covariances [DecidableEq ι] {N : ℕ}
    (times : Fin N → Icc 0 h) (coords : Fin N → ι) (lambda : ℝ) :
    Tendsto (fun n i j =>
      cov[(fun w => dampedClockApproxTuple heta hh times coords lambda n w i),
          (fun w => dampedClockApproxTuple heta hh times coords lambda n w j);
          vectorPathLaw (correctorClock_nonneg heta hh) ι]) atTop
      (𝓝 (fun i j => if coords i = coords j then
        let X := dampedClockValue heta hh (coords i)
        let P := vectorPathLaw (correctorClock_nonneg heta hh) ι
        cov[X (times i), X (times j); P] +
          lambda * (∫ v in 0..(times j : ℝ), cov[X (times i), X v; P]) +
          lambda * (∫ u in 0..(times i : ℝ), cov[X u, X (times j); P]) +
          lambda^2 * (∫ u in 0..(times i : ℝ), ∫ v in 0..(times j : ℝ), cov[X u, X v; P])
        else 0)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  by_cases hij : coords i = coords j
  · simp only [hij, ↓reduceIte, dampedClockApproxTuple]
    exact tendsto_covariance_linearIntegralSum
      (memLp_dampedClockValue heta hh (coords j))
      (continuous_covariance_dampedClockValue heta hh (coords j) (coords j))
      lambda (times i).property.1 (times j).property.1
  · simp only [hij, ↓reduceIte, dampedClockApproxTuple,
      covariance_dampedClockApprox_distinct heta hh _ _ hij]
    exact tendsto_const_nhds
end SqrtDiffusion.Diffusion.Brownian
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set WithLp
open scoped Topology BigOperators
namespace SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Algorithm.Execution
variable {eta h : ℝ} (heta : 0 < eta) (hh : 0 ≤ h)
variable {ι : Type*} [Fintype ι]

theorem covariance_dampedClockValue_on_interval (i : ι) (s t : ℝ)
    (hs : s ∈ Icc 0 h) (ht : t ∈ Icc 0 h) :
    cov[dampedClockValue heta hh i s, dampedClockValue heta hh i t;
      vectorPathLaw (correctorClock_nonneg heta hh) ι] = dampedClockCovariance eta s t := by
  classical
  rw [covariance_dampedClockValue]
  simp only [projIcc_of_mem hh hs, projIcc_of_mem hh ht, ↓reduceIte, dampedClockCovariance]

theorem dampedClock_covariance_integral_identity (i : ι) (s t : Icc 0 h) :
    let X := dampedClockValue heta hh i
    let P := vectorPathLaw (correctorClock_nonneg heta hh) ι
    cov[X s, X t; P] + eta * (∫ v in 0..(t:ℝ), cov[X s, X v; P]) +
      eta * (∫ u in 0..(s:ℝ), cov[X u, X t; P]) +
      eta^2 * (∫ u in 0..(s:ℝ), ∫ v in 0..(t:ℝ), cov[X u, X v; P]) = min (s:ℝ) t := by
  dsimp only
  have hc := covariance_dampedClockValue_on_interval heta hh i
  have hm {t : Icc 0 h} {u : ℝ} (hu : u ∈ uIcc 0 (t:ℝ)) : u ∈ Icc 0 h := by
    rw [uIcc_of_le t.property.1] at hu
    exact ⟨hu.1, hu.2.trans t.property.2⟩
  have hr : (∫ v in 0..(t:ℝ), cov[dampedClockValue heta hh i s,
      dampedClockValue heta hh i v; vectorPathLaw (correctorClock_nonneg heta hh) ι]) =
      ∫ v in 0..(t:ℝ), dampedClockCovariance eta s v :=
    intervalIntegral.integral_congr (fun v hv => hc s v s.property (hm hv))
  have hl : (∫ u in 0..(s:ℝ), cov[dampedClockValue heta hh i u,
      dampedClockValue heta hh i t; vectorPathLaw (correctorClock_nonneg heta hh) ι]) =
      ∫ u in 0..(s:ℝ), dampedClockCovariance eta u t :=
    intervalIntegral.integral_congr (fun u hu => hc u t (hm hu) t.property)
  have hd : (∫ u in 0..(s:ℝ), ∫ v in 0..(t:ℝ), cov[dampedClockValue heta hh i u,
      dampedClockValue heta hh i v; vectorPathLaw (correctorClock_nonneg heta hh) ι]) =
      ∫ u in 0..(s:ℝ), ∫ v in 0..(t:ℝ), dampedClockCovariance eta u v := by
    apply intervalIntegral.integral_congr
    intro u hu
    exact intervalIntegral.integral_congr (fun v hv => hc u v (hm hu) (hm hv))
  rw [hc s t s.property t.property, hr, hl, hd]
  exact dampedClockCovariance_integral_identity eta s t heta s.property.1 t.property.1

/-- All finite space-time laws of the literal transformed path. Repeated observations and
zero horizon are included. This does not yet assert a path-space law equality. -/
theorem dampedClockLimitTuple_law [DecidableEq ι] {N : ℕ} (times : Fin N → Icc 0 h)
    (coords : Fin N → ι) :
    (vectorPathLaw (correctorClock_nonneg heta hh) ι).map
      (dampedClockLimitTuple heta hh times coords eta) =
      multivariateGaussian 0 (spatialTimeMatrix times coords) := by
  classical
  apply dampedClockLimitTuple_law_of_covariance_limit heta hh times coords eta _
    (spatialTimeMatrix_posSemidef hh times coords)
  have hc := tendsto_dampedClock_joint_covariances heta hh times coords eta
  convert hc using 1
  congr 1
  funext i j
  simp only [spatialTimeMatrix, sub_zero]
  by_cases hij : coords i = coords j
  · simp only [hij, ↓reduceIte]
    exact (dampedClock_covariance_integral_identity heta hh (coords j) (times i) (times j)).symm
  · simp only [hij, ↓reduceIte]

/-- Exact finite-dimensional agreement with the physical-interval Brownian path law. -/
theorem dampedClockLimitTuple_eq_physical_finite_values [DecidableEq ι] {N : ℕ}
    (times : Fin N → Icc 0 h) (coords : Fin N → ι) :
    (vectorPathLaw (correctorClock_nonneg heta hh) ι).map
      (dampedClockLimitTuple heta hh times coords eta) =
      (vectorPathLaw hh ι).map (fun w => toLp 2 (fun j => w (times j) (coords j))) := by
  rw [dampedClockLimitTuple_law heta hh times coords,
    vectorPathLaw_finite_values hh times coords]
end SqrtDiffusion.Diffusion.Brownian
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set WithLp
open scoped Topology BigOperators
namespace SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Algorithm.Execution
variable {eta h : ℝ} (heta : 0 < eta) (hh : 0 ≤ h)
variable {ι : Type*} [Fintype ι]

theorem continuous_dampedClockIntegralValue (i : ι) (lambda : ℝ)
    (w : VectorPath 0 (correctorClock eta h) ι) :
    Continuous (fun t : Icc 0 h => dampedClockIntegralValue heta hh i lambda t w) := by
  have hc := continuous_dampedClockValue heta hh i w
  have hp := intervalIntegral.continuousOn_primitive_interval' (hc.intervalIntegrable (μ := volume) 0 h)
    (show (0:ℝ) ∈ uIcc 0 h from left_mem_uIcc)
  rw [uIcc_of_le hh] at hp
  exact (hc.comp continuous_subtype_val).add
    ((continuousOn_iff_continuous_domRestrict.mp hp).const_mul lambda)

/-- Literal transform on every continuous input, without an initial-zero restriction. -/
def dampedClockPathTransform (w : VectorPath 0 (correctorClock eta h) ι) : VectorPath 0 h ι :=
  ⟨fun t => toLp 2 (fun i => dampedClockIntegralValue heta hh i eta t w),
    (PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).comp
      (continuous_pi (fun i => continuous_dampedClockIntegralValue heta hh i eta w))⟩

theorem measurable_dampedClockIntegralValue (i : ι) (lambda : ℝ) (t : Icc 0 h) :
    Measurable (dampedClockIntegralValue heta hh i lambda t) := by
  apply measurable_of_tendsto_metrizable (f := fun n w =>
    dampedClockValue heta hh i t w + lambda *
      dyadicLeftRiemannSum (fun u => dampedClockValue heta hh i u w) 0 t n)
  · intro n
    have hm (u : ℝ) : Measurable (dampedClockValue heta hh i u) := by
      unfold dampedClockValue
      exact ((measurable_pi_apply i).comp
        ((MeasurableEquiv.toLp 2 (ι → ℝ)).symm.measurable.comp
          (ContinuousMap.measurable_eval _))).const_mul _
    unfold dyadicLeftRiemannSum
    exact (hm t).add ((Finset.measurable_sum _ (fun k _ => hm _)).const_mul _ |>.const_mul lambda)
  · exact tendsto_pi_nhds.mpr (fun w => tendsto_dampedClockIntegralValue heta hh i lambda t w)

theorem measurable_dampedClockPathTransform : Measurable (dampedClockPathTransform (ι := ι) heta hh) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (MeasurableEquiv.toLp 2 (ι → ℝ)).measurable.comp
    (Measurable.of_eval (fun i => measurable_dampedClockIntegralValue heta hh i eta t))

theorem dampedClockPathTransform_initial (w : VectorPath 0 (correctorClock eta h) ι) :
    dampedClockPathTransform heta hh w ⟨0, le_rfl, hh⟩ =
      w ⟨0, le_rfl, correctorClock_nonneg heta hh⟩ := by
  apply PiLp.ext
  intro i
  simp [dampedClockPathTransform, dampedClockIntegralValue, dampedClockValue,
    physicalClockNode, correctorClock_zero]
end SqrtDiffusion.Diffusion.Brownian
noncomputable section
open MeasureTheory ProbabilityTheory Set WithLp
namespace SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Algorithm.Execution
variable {eta h : ℝ} (heta : 0 < eta) (hh : 0 ≤ h)
variable {ι : Type*} [Fintype ι]

/-- Equality of the full Borel continuous-path laws for the literal exponential-clock
transform. This is a marginal law statement, without a filtration assertion. -/
theorem dampedClockPathTransform_law :
    (vectorPathLaw (correctorClock_nonneg heta hh) ι).map
      (dampedClockPathTransform heta hh) = vectorPathLaw hh ι := by
  classical
  apply continuousPathLaw_ext
  intro I
  let J := I × ι
  let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  let times (k : Fin (Fintype.card J)) : Icc 0 h := (e k).1.val
  let coords (k : Fin (Fintype.card J)) : ι := (e k).2
  let L (v : EuclideanSpace ℝ (Fin (Fintype.card J))) : I → EuclideanSpace ℝ ι :=
    fun i => toLp 2 (fun j => v (e.symm (i,j)))
  have hL : Measurable L := by
    apply Measurable.of_eval
    intro i
    apply (MeasurableEquiv.toLp 2 (ι → ℝ)).measurable.comp
    apply Measurable.of_eval
    intro j
    exact (measurable_pi_apply _).comp (MeasurableEquiv.toLp 2 _).symm.measurable
  have hd := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin (Fintype.card J))) => μ.map L)
    (dampedClockLimitTuple_eq_physical_finite_values heta hh times coords)
  have hm : Measurable (dampedClockLimitTuple heta hh times coords eta) :=
    (MeasurableEquiv.toLp 2 _).measurable.comp
      (Measurable.of_eval fun k => measurable_dampedClockIntegralValue heta hh (coords k) eta (times k))
  rw [Measure.map_map hL hm,
    Measure.map_map hL (by
      exact (MeasurableEquiv.toLp 2 _).measurable.comp
        (Measurable.of_eval fun k => (measurable_pi_apply _).comp
          ((MeasurableEquiv.toLp 2 _).symm.measurable.comp
            (ContinuousMap.measurable_eval (times k)))))] at hd
  have hI : Measurable (fun w : VectorPath 0 h ι => I.restrict (w : Icc 0 h → EuclideanSpace ℝ ι)) :=
    Measurable.of_eval (fun i : I => ContinuousMap.measurable_eval i.val)
  rw [Measure.map_map hI (measurable_dampedClockPathTransform heta hh)]
  convert hd using 1 <;> congr 1 <;> funext w i <;> apply PiLp.ext <;> intro j <;>
    simp [L, times, coords, dampedClockLimitTuple,
      dampedClockPathTransform]
end SqrtDiffusion.Diffusion.Brownian
