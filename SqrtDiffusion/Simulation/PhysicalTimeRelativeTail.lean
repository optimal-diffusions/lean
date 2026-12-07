import SqrtDiffusion.Simulation.PhysicalTimeForwardResidual
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Relative L2 tails identified from the physical L1 residual

The target is identified through convergence in measure in the same reference
law. It is not assumed to equal an infinite coefficient series.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace
namespace SqrtDiffusion.Simulation.PhysicalTime
open OneCoin

/-- A geometric L2 coefficient bound and an independently proved L1 limit
identify the L2 sum and give its explicit tail. -/
theorem geometric_relative_tail_of_l1_limit
    {A : Type*} [MeasurableSpace A] (G : Measure A)
    (a : ℕ → A → ℝ) (r : A → ℝ) {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (ha : ∀ n, eLpNorm (a n) 2 G ≤ ENNReal.ofReal (q^n))
    (hlim : Tendsto (fun m => eLpNorm
      (fun y => (∑ n ∈ Finset.range (m+1), a n y) - r y) 1 G) atTop (𝓝 0))
    (m : ℕ) :
    eLpNorm (fun y => r y - ∑ n ∈ Finset.range (m+1), a n y) 2 G ≤
      ENNReal.ofReal (q^(m+1)/(1-q)) := by
  have hmem (n : ℕ) : MemLp (a n) 2 G := (ha n).trans_lt ENNReal.ofReal_lt_top
  let F : ℕ → Lp ℝ 2 G := fun n => (hmem n).toLp (a n)
  have hnorm (n : ℕ) : ‖F n‖ ≤ q^n := by
    rw [Lp.norm_toLp]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (ha n)).trans_eq
      (ENNReal.toReal_ofReal (pow_nonneg hq n))
  have hqabs : |q| < 1 := by rwa [abs_of_nonneg hq]
  have hn : Summable (fun n => ‖F n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm
      (summable_geometric_of_abs_lt_one hqabs)
  have hsum : Summable F := hn.of_norm
  let S := ∑' n, F n
  let P := fun k => ∑ n ∈ Finset.range (k+1), F n
  have htail : ‖S-P m‖ ≤ q^(m+1)/(1-q) := by
    have ht : Summable (fun n => ‖F (n+(m+1))‖) := (summable_nat_add_iff (m+1)).mpr hn
    have hg := (summable_geometric_of_abs_lt_one hqabs).mul_right (q^(m+1))
    change ‖(∑' n, F n) - ∑ n ∈ Finset.range (m+1), F n‖ ≤ _
    rw [← hsum.sum_add_tsum_nat_add (m+1),add_sub_cancel_left]
    calc
      _ ≤ ∑' n, ‖F (n+(m+1))‖ := norm_tsum_le_tsum_norm ht
      _ ≤ ∑' n, q^n*q^(m+1) := ht.tsum_le_tsum
        (fun n => by simpa only [pow_add] using hnorm (n+(m+1))) hg
      _ = _ := by rw [tsum_mul_right,tsum_geometric_of_abs_lt_one hqabs]; ring
  have hae := ae_all_iff.mpr (fun n => MemLp.coeFn_toLp (hmem n))
  have hP (k : ℕ) : (P k : A → ℝ) =ᵐ[G]
      (fun y => ∑ n ∈ Finset.range (k+1), a n y) := by
    filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range (k+1)) F,hae] with y hy hay
    rw [show P k y = ∑ n ∈ Finset.range (k+1), F n y from hy]
    exact Finset.sum_congr rfl (fun n _ => hay n)
  have hPS : TendstoInMeasure G (fun k => (P k : A → ℝ)) atTop S :=
    tendstoInMeasure_of_tendsto_Lp (hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
  have hPr : TendstoInMeasure G
      (fun k y => ∑ n ∈ Finset.range (k+1), a n y) atTop r :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (1:ℝ≥0∞) ≠ 0) hlim
  have hSr : (S : A → ℝ) =ᵐ[G] r :=
    tendstoInMeasure_ae_unique (hPS.congr_left hP) hPr
  have he : (S-P m : Lp ℝ 2 G) =ᵐ[G]
      (fun y => r y - ∑ n ∈ Finset.range (m+1), a n y) := by
    filter_upwards [Lp.coeFn_sub S (P m),hSr,hP m] with y hy hsy hpy
    simpa only [Pi.sub_apply,hsy,hpy] using hy
  rw [← eLpNorm_congr_ae he,← Lp.enorm_def,← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal htail

/-- Exact L1 transfer from Lebesgue density error to its Gaussian-relative error. -/
theorem reference_ratio_l1 (d : ℕ) {eta alpha s t : ℝ}
    (heta : 0 < eta) (halpha : 0 ≤ alpha) (hst : s < t)
    (gamma : ℝ → E d) (z : E d) (v : E d → ℝ) (hv : Integrable v volume) :
    Integrable (fun y => v y / referenceDensity d eta alpha gamma s t z y)
      (referenceLaw d eta alpha gamma s t z) ∧
    eLpNorm (fun y => v y / referenceDensity d eta alpha gamma s t z y) 1
      (referenceLaw d eta alpha gamma s t z) = ENNReal.ofReal (∫ y, |v y|) := by
  have hg (y : E d) := referenceDensity_pos d heta halpha hst gamma z y
  have he : (fun y => v y / referenceDensity d eta alpha gamma s t z y *
      referenceDensity d eta alpha gamma s t z y) = v := by
    funext y
    exact div_mul_cancel₀ _ (hg y).ne'
  have hi := (referenceLaw_integrable_iff d heta halpha hst gamma z
    (fun y => v y / referenceDensity d eta alpha gamma s t z y)).2 (by rw [he]; exact hv)
  refine ⟨hi,?_⟩
  rw [eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_enorm hi,
    referenceLaw_integral d heta halpha hst gamma z]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    dsimp only
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (hg y),div_mul_cancel₀ _ (hg y).ne']

/-- The independently constructed physical target inherits the coefficient L2
bound through the proved finite L1 residual. The coefficient estimate is the
separate conditional-Jensen interface, not a target-identification premise. -/
theorem physicalForwardPartial_relative_tail (d : ℕ) {eta alpha H beta : ℝ}
    (heta : 0 < eta) (halpha : 0 ≤ alpha) (hb : 0 ≤ beta)
    (gamma : ℝ → E d) (f : ℝ → E d → E d)
    (hg : Measurable gamma) (hf : Measurable (Function.uncurry f))
    (hfb : ∀ u ∈ Icc (0:ℝ) H, ∀ z, ‖f u z‖ ≤ beta)
    (r : ℝ → E d → ℝ) (hr : Measurable (Function.uncurry r))
    (hri : ∀ t ∈ Ioc (0:ℝ) H, Integrable (r t) volume)
    (hrb : ∀ t ∈ Ioc (0:ℝ) H, (∫ z, |r t z|) ≤ 1)
    (heq : ∀ t ∈ Ioc (0:ℝ) H, ∀ᵐ y ∂volume,
      r t y = referenceDensity d eta alpha gamma 0 t (gamma 0) y +
        physicalForwardOperator d eta alpha gamma f r 0 t y)
    (hq : physicalForwardRatio eta H beta < 1)
    {t : ℝ} (ht : t ∈ Ioc (0:ℝ) H)
    (hcoef : ∀ n, eLpNorm
      (fun y => physicalForwardCoefficient d eta alpha gamma f n t y /
        referenceDensity d eta alpha gamma 0 t (gamma 0) y) 2
      (referenceLaw d eta alpha gamma 0 t (gamma 0)) ≤
        ENNReal.ofReal (physicalForwardRatio eta H beta ^ n)) (m : ℕ) :
    eLpNorm (fun y =>
      (r t y - physicalForwardPartial d eta alpha gamma f m t y) /
        referenceDensity d eta alpha gamma 0 t (gamma 0) y) 2
      (referenceLaw d eta alpha gamma 0 t (gamma 0)) ≤
      ENNReal.ofReal (physicalForwardRatio eta H beta ^ (m+1) /
        (1-physicalForwardRatio eta H beta)) := by
  let G := referenceLaw d eta alpha gamma 0 t (gamma 0)
  let g := referenceDensity d eta alpha gamma 0 t (gamma 0)
  let a := fun n y => physicalForwardCoefficient d eta alpha gamma f n t y / g y
  let R := fun y => r t y / g y
  have hq0 := physicalForwardRatio_nonneg eta H hb
  have hres (k : ℕ) := physicalForwardPartial_residual_bound d heta halpha hb
    gamma f hg hf hfb r hr hri hrb heq k t ht
  have hbound (k : ℕ) : eLpNorm
      (fun y => (∑ n ∈ Finset.range (k+1), a n y) - R y) 1 G ≤
      ENNReal.ofReal (physicalForwardRatio eta H beta ^ (k+1)) := by
    have hi := reference_ratio_l1 d heta halpha ht.1 gamma (gamma 0)
      (fun y => r t y - physicalForwardPartial d eta alpha gamma f k t y) (hres k).1
    have he : (fun y => (∑ n ∈ Finset.range (k+1), a n y) - R y) =
        -(fun y => (r t y - physicalForwardPartial d eta alpha gamma f k t y)/g y) := by
      funext y
      simp only [a,R,physicalForwardPartial,← Finset.sum_div,Pi.neg_apply]
      ring
    rw [he,eLpNorm_neg]
    exact hi.2.trans_le (ENNReal.ofReal_le_ofReal (hres k).2)
  have hlim : Tendsto (fun k => eLpNorm
      (fun y => (∑ n ∈ Finset.range (k+1), a n y) - R y) 1 G) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun k => ENNReal.ofReal (physicalForwardRatio eta H beta ^ (k+1)))
        atTop (𝓝 0) from ?_) (fun _ => zero_le) hbound
    simpa only [ENNReal.ofReal_zero,Function.comp_def] using ENNReal.tendsto_ofReal
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq).comp (tendsto_add_atTop_nat 1))
  have hh := geometric_relative_tail_of_l1_limit G a R hq0 hq hcoef hlim m
  simpa only [a,R,g,G,physicalForwardPartial,← Finset.sum_div,← sub_div] using hh

/-- The physical smallness gate controls the same dimension-free ratio. -/
theorem physicalForwardRatio_le_eighth {eta H beta : ℝ} (heta : 0 < eta)
    (hH : 0 ≤ H) (hb : 0 ≤ beta) (hs : 2*beta^2*H/eta ≤ 1/128) :
    physicalForwardRatio eta H beta ≤ 1/8 := by
  have he : (physicalForwardRatio eta H beta)^2 = 2*beta^2*H/eta := by
    unfold physicalForwardRatio
    rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ 2*H/eta)]
    ring
  have hq := physicalForwardRatio_nonneg eta H hb
  nlinarith

/-- The explicit geometric remainder is bounded by the manuscript's dyadic tail. -/
theorem geometric_remainder_le_half {q : ℝ} (hq : 0 ≤ q) (hqe : q ≤ 1/8) (m : ℕ) :
    q^(m+1)/(1-q) ≤ (1/2:ℝ)^m := by
  apply (div_le_iff₀ (by linarith : 0 < 1-q)).mpr
  calc
    q^(m+1) = q^m*q := pow_succ _ _
    _ ≤ (1/2:ℝ)^m*q := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hq (by linarith : q ≤ 1/2) m) hq
    _ ≤ (1/2:ℝ)^m*(1-q) := mul_le_mul_of_nonneg_left
      (by linarith : q ≤ 1-q) (by positivity)

/-- Public physical-route form of the elementary squared-L2 conversion used in
`NestedOneCoinRenyi`. It proves square integrability before the integral bound. -/
theorem integral_sq_le_of_relative_norm_two_le {A : Type*} [MeasurableSpace A]
    (G : Measure A) (v : A → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hv : eLpNorm v 2 G ≤ ENNReal.ofReal C) :
    Integrable (fun y => (v y)^2) G ∧ (∫ y, (v y)^2 ∂G) ≤ C^2 := by
  have hm : MemLp v 2 G := hv.trans_lt ENNReal.ofReal_lt_top
  let F := hm.toLp v
  have hn : ‖F‖ ≤ C := by
    rw [Lp.norm_toLp]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hv).trans_eq (ENNReal.toReal_ofReal hC)
  refine ⟨hm.integrable_sq,?_⟩
  calc
    _ = ∫ y, (F y)*(F y) ∂G := by
      apply integral_congr_ae
      filter_upwards [MemLp.coeFn_toLp hm] with y hy
      rw [hy]
      ring
    _ = ⟪F,F⟫ := rfl
    _ = ‖F‖^2 := real_inner_self_eq_norm_sq F
    _ ≤ C^2 := pow_le_pow_left₀ (norm_nonneg _) hn 2

end SqrtDiffusion.Simulation.PhysicalTime
