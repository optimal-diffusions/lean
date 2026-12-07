import SqrtDiffusion.Simulation.PhysicalTimeWeightedConsistency
import SqrtDiffusion.Simulation.PhysicalTimeReferenceDensity

/-!
# Tested finite physical-time parametrix coefficients

The forward test is the starting-point derivative of the physical reference
kernel, paired with the unnormalised physical drift. The recursive functional
is finite order only; it does not assume or identify an SDE target law.
Frozen source SHA256 491b4e56d0f62094942dc4a07a10b4c915a9d2d5e3ca0523de46ac04bc41248f,
`eq:parametrix-forward` and `eq:parametrix-estimator`.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace SqrtDiffusion.Simulation.PhysicalTime
open OneCoin

/-- The exact forward-kernel test, with terminal location held fixed in the derivative. -/
def forwardTest (d : ℕ) (f : ℝ → E d → E d) (eta alpha : ℝ)
    (gamma : ℝ → E d) (u t : ℝ) (phi : E d → ℝ) (z : E d) : ℝ :=
  ∫ y, phi y * referenceForwardFactor d eta alpha gamma u t (f u z) z y

lemma measurable_forwardTest (d : ℕ) (f : ℝ → E d → E d)
    (hf : Measurable (Function.uncurry f)) (eta alpha : ℝ)
    (gamma : ℝ → E d) (hg : Measurable gamma) (u t : ℝ)
    (phi : E d → ℝ) (hp : Measurable phi) :
    Measurable (forwardTest d f eta alpha gamma u t phi) := by
  have hm : Measurable (fun q : E d × E d => phi q.2 *
      referenceForwardFactor d eta alpha gamma u t (f u q.1) q.1 q.2) :=
    (hp.comp measurable_snd).mul (measurable_referenceForwardFactor d eta alpha hg
      measurable_const measurable_const (hf.comp (measurable_const.prodMk measurable_fst))
      measurable_fst measurable_snd)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

lemma abs_forwardTest_le (d : ℕ) (f : ℝ → E d → E d)
    {eta alpha u t : ℝ} (heta : 0 < eta) (halpha : 0 ≤ alpha) (hut : u < t)
    (gamma : ℝ → E d) (phi : E d → ℝ) (hp : Measurable phi)
    (beta L : ℝ) (hL : 0 ≤ L) (hfb : ∀ s z, ‖f s z‖ ≤ beta)
    (hb : ∀ y, |phi y| ≤ L) (z : E d) :
    |forwardTest d f eta alpha gamma u t phi z| ≤
      damping alpha (t-u) / Real.sqrt (variance eta alpha (t-u)) * (L*beta) := by
  rw [forwardTest, (referenceForwardFactor_integral d heta halpha hut gamma
    (f u z) z phi hp L hb).2.2, abs_mul]
  have hq : 0 ≤ damping alpha (t-u) / Real.sqrt (variance eta alpha (t-u)) := by
    exact div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
  rw [abs_of_nonneg hq]
  apply mul_le_mul_of_nonneg_left _ hq
  exact (abs_integral_referenceDraw_tested_projection_le d eta alpha gamma u t
    (f u z) z phi hp L hL hb).trans (mul_le_mul_of_nonneg_left (hfb u z) hL)

/-- Finite forward parametrix functional. Order zero is the reference measure;
positive orders use the physical time integral and the exact forward derivative.
No infinite series, positivity, target law, or accuracy is built into this definition. -/
def finiteParametrix (d : ℕ) (f : ℝ → E d → E d) (eta alpha : ℝ)
    (gamma : ℝ → E d) : ℕ → ℝ → (E d → ℝ) → ℝ
  | 0, t, phi => ∫ y, phi y ∂referenceLaw d eta alpha gamma 0 t (gamma 0)
  | n+1, t, phi => ∫ u in Icc (0:ℝ) t,
      finiteParametrix d f eta alpha gamma n u (forwardTest d f eta alpha gamma u t phi)

/-- Literal tested coefficient on the actual separated seed coordinates. -/
def jointTestedCoefficient (d m n : ℕ) (f : ℝ → E d → E d) (eta alpha t : ℝ)
    (gamma : ℝ → E d) (phi : E d → ℝ) (q : JointProposalSeed d m) : ℝ :=
  jointCoefficient d m n f eta alpha t gamma q * phi (jointProposal d m f eta alpha t gamma q)

lemma jointTestedCoefficient_integrable (d m n : ℕ) (hn : n ≤ m)
    (f : ℝ → E d → E d) (hf : Measurable (Function.uncurry f))
    (beta L : ℝ) (hb : 0 ≤ beta) (hfb : ∀ u z, ‖f u z‖ ≤ beta)
    {eta alpha : ℝ} (heta : 0 < eta) (halpha : 0 ≤ alpha)
    (t : ℝ) (ht : 0 ≤ t) (gamma : ℝ → E d) (hg : Measurable gamma)
    (phi : E d → ℝ) (hp : Measurable phi) (hphi : ∀ z, |phi z| ≤ L) :
    Integrable (jointTestedCoefficient d m n f eta alpha t gamma phi) (jointProposalLaw d m) := by
  have hi := (jointCoefficient_memLp_bound d m n hn f hf beta 2 hb (by norm_num)
    hfb heta halpha t ht le_rfl gamma hg).1.integrable (by norm_num)
  exact hi.mul_bdd (hp.comp (measurable_jointProposal d m f hf eta alpha t gamma hg)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun q => by simpa only [Real.norm_eq_abs] using hphi _)

lemma jointTestedCoefficient_zero_order (d m : ℕ) (f : ℝ → E d → E d)
    (hf : Measurable (Function.uncurry f)) {eta alpha : ℝ}
    (heta : 0 < eta) (halpha : 0 ≤ alpha) (t : ℝ) (ht : 0 ≤ t)
    (gamma : ℝ → E d) (hg : Measurable gamma) (phi : E d → ℝ) (hp : Measurable phi) :
    (∫ q, jointTestedCoefficient d m 0 f eta alpha t gamma phi q ∂jointProposalLaw d m) =
      finiteParametrix d f eta alpha gamma 0 t phi := by
  have hpres := jointProposal_preserving d m f hf heta halpha t ht gamma hg
  have he := integral_map hpres.aemeasurable hp.aestronglyMeasurable
  rw [hpres.map_eq] at he
  simpa only [jointTestedCoefficient, jointCoefficient, fixedCoinCoefficient_zero, one_mul,
    finiteParametrix] using he.symm

/-- Joint measurability retains the literal random inner history as time varies. -/
lemma measurable_jointProposal_time (d m : ℕ) (f : ℝ → E d → E d)
    (hf : Measurable (Function.uncurry f)) (eta alpha : ℝ)
    (gamma : ℝ → E d) (hg : Measurable gamma) :
    Measurable (fun q : ℝ × JointProposalSeed d m =>
      jointProposal d m f eta alpha q.1 gamma q.2) := by
  exact (measurable_skeleton_pair f hf eta alpha gamma hg m
    Prod.fst (fun q : ℝ × JointProposalSeed d m => q.2.2.2)
    (fun q i => (q.2.1 i,q.2.2.1 i)) measurable_fst measurable_snd.snd.snd
    (Measurable.of_eval fun i =>
      ((measurable_pi_apply i).comp measurable_snd.fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd.snd.fst))).fst

lemma measurable_jointCoefficient_time (d m n : ℕ) (f : ℝ → E d → E d)
    (hf : Measurable (Function.uncurry f)) (eta alpha : ℝ)
    (gamma : ℝ → E d) (hg : Measurable gamma) :
    Measurable (fun q : ℝ × JointProposalSeed d m =>
      jointCoefficient d m n f eta alpha q.1 gamma q.2) :=
  measurable_skeleton_prefixCoefficient f hf eta alpha gamma hg m n
    Prod.fst (fun q : ℝ × JointProposalSeed d m => q.2.2.2)
    (fun q i => (q.2.1 i,q.2.2.1 i)) measurable_fst measurable_snd.snd.snd
    (Measurable.of_eval fun i =>
      ((measurable_pi_apply i).comp measurable_snd.fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd.snd.fst))

@[simp] lemma jointCoefficient_zero_horizon (d m n : ℕ) (f : ℝ → E d → E d)
    (eta alpha : ℝ) (gamma : ℝ → E d) (q : JointProposalSeed d (m+1)) :
    jointCoefficient d (m+1) (n+1) f eta alpha 0 gamma q = 0 := by
  simp [jointCoefficient, fixedCoinCoefficient, List.ofFn_succ, skeleton, weightScale]

@[simp] lemma finiteParametrix_zero_horizon (d n : ℕ) (f : ℝ → E d → E d)
    (eta alpha : ℝ) (gamma : ℝ → E d) (phi : E d → ℝ) :
    finiteParametrix d f eta alpha gamma (n+1) 0 phi = 0 := by
  simp [finiteParametrix]

end SqrtDiffusion.Simulation.PhysicalTime
