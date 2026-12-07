import SqrtDiffusion.Simulation.PhysicalTimeTimeJacobian
import SqrtDiffusion.Simulation.PhysicalTimeReferenceDensity

/-! Bounded tested Gaussian transitions integrated under the actual time coin.
Frozen source SHA256 491b4e56d0f62094942dc4a07a10b4c915a9d2d5e3ca0523de46ac04bc41248f.
The left state may depend measurably on physical time; no target SDE is assumed. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace
namespace SqrtDiffusion.Simulation.PhysicalTime
open OneCoin

def testedGaussianFactor (d : ℕ) (f : ℝ → E d → E d) (eta alpha t : ℝ)
    (gamma z : ℝ → E d) (phi : E d → ℝ) (u : ℝ) : ℝ :=
  ∫ g : E d, ⟪f u (z u),g⟫ * phi (referenceDraw d eta alpha gamma u t (z u) g)
    ∂stdGaussian (E d)

lemma measurable_testedGaussianFactor (d : ℕ) (f : ℝ → E d → E d)
    (hf : Measurable (Function.uncurry f)) (eta alpha t : ℝ)
    (gamma z : ℝ → E d) (hg : Measurable gamma) (hz : Measurable z)
    (phi : E d → ℝ) (hphi : Measurable phi) :
    Measurable (testedGaussianFactor d f eta alpha t gamma z phi) := by
  have hq : Measurable (fun q : ℝ × E d => f q.1 (z q.1)) :=
    hf.comp (measurable_fst.prodMk (hz.comp measurable_fst))
  have hr : Measurable (fun q : ℝ × E d =>
      referenceDraw d eta alpha gamma q.1 t (z q.1) q.2) :=
    measurable_referenceDraw d eta alpha hg measurable_fst measurable_const
      (hz.comp measurable_fst) measurable_snd
  exact ((hq.inner measurable_snd).mul (hphi.comp hr)).stronglyMeasurable.integral_prod_right'.measurable

lemma testedGaussianFactor_integrable_bound (d : ℕ) (f : ℝ → E d → E d)
    (eta alpha t u : ℝ) (gamma z : ℝ → E d)
    (phi : E d → ℝ) (hphi : Measurable phi)
    (beta L : ℝ) (hbeta : 0 ≤ beta) (_hL : 0 ≤ L)
    (hfb : ‖f u (z u)‖ ≤ beta) (hphib : ∀ y, |phi y| ≤ L) :
    Integrable (fun g : E d => ⟪f u (z u),g⟫ *
      phi (referenceDraw d eta alpha gamma u t (z u) g)) (stdGaussian (E d)) ∧
    |testedGaussianFactor d f eta alpha t gamma z phi u| ≤
      beta*L*(∫ g : E d, ‖g‖ ∂stdGaussian (E d)) := by
  have hG : Integrable (fun g : E d => ‖g‖) (stdGaussian (E d)) :=
    (IsGaussian.memLp_two_id (μ := stdGaussian (E d))).integrable (by norm_num) |>.norm
  have hm : Measurable (fun g : E d => ⟪f u (z u),g⟫ *
      phi (referenceDraw d eta alpha gamma u t (z u) g)) := by
    apply Measurable.mul
    · fun_prop
    · apply hphi.comp
      unfold referenceDraw
      fun_prop
  have hb (g : E d) : ‖⟪f u (z u),g⟫ *
      phi (referenceDraw d eta alpha gamma u t (z u) g)‖ ≤ (beta*L)*‖g‖ := by
    rw [norm_mul]
    have hi : ‖⟪f u (z u),g⟫‖ ≤ beta*‖g‖ := (norm_inner_le_norm (f u (z u)) g).trans
      (mul_le_mul_of_nonneg_right hfb (norm_nonneg g))
    calc
      _ ≤ (beta*‖g‖)*L := mul_le_mul hi (hphib _) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hdom := hG.const_mul (beta*L)
  refine ⟨hdom.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall hb), ?_⟩
  exact (norm_integral_le_of_norm_le hdom (Filter.Eventually.of_forall hb)).trans_eq
    (integral_const_mul _ _)


/-- The actual physical time coin and Gaussian weight reproduce one tested
forward reference derivative. Both outer integrals are finite. The left state
may be any measurable time-dependent path; no diffusion target is assumed. -/
theorem actualCoin_weighted_transition_integral (d : ℕ)
    (f : ℝ → E d → E d) (hf : Measurable (Function.uncurry f))
    {eta alpha t : ℝ} (heta : 0 < eta) (halpha : 0 ≤ alpha) (ht : 0 < t)
    (gamma z : ℝ → E d) (hg : Measurable gamma) (hz : Measurable z)
    (phi : E d → ℝ) (hphi : Measurable phi)
    (beta L : ℝ) (hbeta : 0 ≤ beta) (hL : 0 ≤ L)
    (hfb : ∀ u, ‖f u (z u)‖ ≤ beta) (hphib : ∀ y, |phi y| ≤ L) :
    IntegrableOn (fun u => ∫ y, phi y *
      referenceForwardFactor d eta alpha gamma u t (f u (z u)) (z u) y)
      (Icc (0:ℝ) t) ∧
    Integrable (fun c => weightScale eta alpha t (t*(1-(gaussianCoin c)^2)) *
      testedGaussianFactor d f eta alpha t gamma z phi (t*(1-(gaussianCoin c)^2)))
      gaussianCoinLaw ∧
    (∫ c, weightScale eta alpha t (t*(1-(gaussianCoin c)^2)) *
      testedGaussianFactor d f eta alpha t gamma z phi (t*(1-(gaussianCoin c)^2))
      ∂gaussianCoinLaw) =
      ∫ u in Icc (0:ℝ) t, ∫ y, phi y *
        referenceForwardFactor d eta alpha gamma u t (f u (z u)) (z u) y := by
  let F := testedGaussianFactor d f eta alpha t gamma z phi
  have hF : Measurable F := measurable_testedGaussianFactor d f hf eta alpha t gamma z hg hz phi hphi
  have hb (u : ℝ) : |F u| ≤ L*beta :=
    (abs_integral_referenceDraw_tested_projection_le d eta alpha gamma u t
      (f u (z u)) (z u) phi hphi L hL hphib).trans
      (mul_le_mul_of_nonneg_left (hfb u) hL)
  have hs := weightScale_actualCoin_integral_bounded heta halpha ht F hF (L*beta)
    (mul_nonneg hL hbeta) hb
  have he : (fun u => damping alpha (t-u) / Real.sqrt (variance eta alpha (t-u)) * F u)
      =ᵐ[volume.restrict (Icc (0:ℝ) t)]
      (fun u => ∫ y, phi y * referenceForwardFactor d eta alpha gamma u t
        (f u (z u)) (z u) y) := by
    have hne : ∀ᵐ u : ℝ ∂volume, u ≠ t := by simp [ae_iff]
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae hne] with u hu hne
    exact (referenceForwardFactor_integral d heta halpha
      (lt_of_le_of_ne hu.2 hne) gamma (f u (z u)) (z u) phi hphi L hphib).2.2.symm
  exact ⟨hs.1.congr he, hs.2.1, hs.2.2.trans (integral_congr_ae he)⟩


/-- The literal one-transition weight on an actual independent coin/Gaussian pair. -/
def weightedTransitionTest (d : ℕ) (f : ℝ → E d → E d) (eta alpha t : ℝ)
    (gamma z : ℝ → E d) (phi : E d → ℝ) (q : GaussianCoinSeed × E d) : ℝ :=
  let u := t*(1-(gaussianCoin q.1)^2)
  weightScale eta alpha t u * ⟪f u (z u),q.2⟫ *
    phi (referenceDraw d eta alpha gamma u t (z u) q.2)

/-- One actual independent time-coin/Gaussian expectation equals the physical
forward-kernel tested integral. Product integrability is established before Fubini. -/
theorem weightedTransitionTest_integral (d : ℕ)
    (f : ℝ → E d → E d) (hf : Measurable (Function.uncurry f))
    {eta alpha t : ℝ} (heta : 0 < eta) (halpha : 0 ≤ alpha) (ht : 0 < t)
    (gamma z : ℝ → E d) (hg : Measurable gamma) (hz : Measurable z)
    (phi : E d → ℝ) (hphi : Measurable phi)
    (beta L : ℝ) (hbeta : 0 ≤ beta) (hL : 0 ≤ L)
    (hfb : ∀ u, ‖f u (z u)‖ ≤ beta) (hphib : ∀ y, |phi y| ≤ L) :
    Integrable (weightedTransitionTest d f eta alpha t gamma z phi)
      (gaussianCoinLaw.prod (stdGaussian (E d))) ∧
    IntegrableOn (fun u => ∫ y, phi y *
      referenceForwardFactor d eta alpha gamma u t (f u (z u)) (z u) y)
      (Icc (0:ℝ) t) ∧
    (∫ q, weightedTransitionTest d f eta alpha t gamma z phi q
      ∂gaussianCoinLaw.prod (stdGaussian (E d))) =
      ∫ u in Icc (0:ℝ) t, ∫ y, phi y *
        referenceForwardFactor d eta alpha gamma u t (f u (z u)) (z u) y := by
  let u : GaussianCoinSeed → ℝ := fun c => t*(1-(gaussianCoin c)^2)
  have hu : Measurable u := measurable_const.mul
    (measurable_const.sub (measurable_gaussianCoin.pow_const 2))
  have hW : Measurable (fun c => weightScale eta alpha t (u c)) := by
    unfold weightScale
    exact ((measurable_const.mul ((measurable_const.mul
      (measurable_const.sub hu)).sqrt)).mul
      ((measurable_damping alpha).comp (measurable_const.sub hu))).div
      (((measurable_variance eta alpha).comp (measurable_const.sub hu)).sqrt)
  have hq : Measurable (fun q : GaussianCoinSeed × E d => f (u q.1) (z (u q.1))) :=
    hf.comp ((hu.comp measurable_fst).prodMk (hz.comp (hu.comp measurable_fst)))
  have hr : Measurable (fun q : GaussianCoinSeed × E d =>
      referenceDraw d eta alpha gamma (u q.1) t (z (u q.1)) q.2) :=
    measurable_referenceDraw d eta alpha hg (hu.comp measurable_fst) measurable_const
      (hz.comp (hu.comp measurable_fst)) measurable_snd
  have hm : Measurable (weightedTransitionTest d f eta alpha t gamma z phi) :=
    ((hW.comp measurable_fst).mul (hq.inner measurable_snd)).mul (hphi.comp hr)
  have hscale (c : GaussianCoinSeed) : weightScale eta alpha t (u c) ≤ Real.sqrt (2*t/eta) := by
    have hut : u c ≤ t := by
      dsimp [u]
      nlinarith [mul_nonneg ht.le (sq_nonneg (gaussianCoin c))]
    rcases eq_or_lt_of_le hut with he | he
    · rw [he]; simp [weightScale]
    · exact weightScale_le_sqrt heta halpha ht.le he
  have hG : Integrable (fun g : E d => ‖g‖) (stdGaussian (E d)) :=
    (IsGaussian.memLp_two_id (μ := stdGaussian (E d))).integrable (by norm_num) |>.norm
  have hGprod : Integrable (fun q : GaussianCoinSeed × E d => ‖q.2‖)
      (gaussianCoinLaw.prod (stdGaussian (E d))) :=
    (measurePreserving_snd (μ := gaussianCoinLaw) (ν := stdGaussian (E d))).integrable_comp_of_integrable hG
  have hi : Integrable (weightedTransitionTest d f eta alpha t gamma z phi)
      (gaussianCoinLaw.prod (stdGaussian (E d))) := by
    apply (hGprod.const_mul (Real.sqrt (2*t/eta)*beta*L)).mono' hm.aestronglyMeasurable
    refine Filter.Eventually.of_forall fun q => ?_
    change ‖weightScale eta alpha t (u q.1) * ⟪f (u q.1) (z (u q.1)),q.2⟫ *
      phi (referenceDraw d eta alpha gamma (u q.1) t (z (u q.1)) q.2)‖ ≤ _
    rw [norm_mul, norm_mul, Real.norm_eq_abs,
      abs_of_nonneg (weightScale_nonneg _ _ _ _)]
    have hip : ‖⟪f (u q.1) (z (u q.1)),q.2⟫‖ ≤ beta*‖q.2‖ :=
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hfb _) (norm_nonneg _))
    calc
      _ ≤ (Real.sqrt (2*t/eta)*(beta*‖q.2‖))*L :=
        mul_le_mul (mul_le_mul (hscale _) hip (norm_nonneg _) (Real.sqrt_nonneg _))
          (hphib _) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hs := actualCoin_weighted_transition_integral d f hf heta halpha ht
    gamma z hg hz phi hphi beta L hbeta hL hfb hphib
  refine ⟨hi, hs.1, ?_⟩
  rw [integral_prod _ hi]
  simpa only [weightedTransitionTest, testedGaussianFactor, mul_assoc,
    integral_const_mul] using hs.2.2

end SqrtDiffusion.Simulation.PhysicalTime
