import SqrtDiffusion.Simulation.PhysicalTimeFiniteParametrix
import SqrtDiffusion.Simulation.PhysicalTimeRandomHistory
import SqrtDiffusion.Simulation.PhysicalTimeJointWeightedConsistency

/-!
# Literal shared-seed finite-order forward estimator identity

This proves the tested finite forward recursion using the actual nested skeleton,
including its signed reused coefficient and random inner history. It does not
identify the infinite expansion with an SDE law or establish positivity or a tail.
Frozen source 491b4e56d0f62094942dc4a07a10b4c915a9d2d5e3ca0523de46ac04bc41248f,
`eq:parametrix-estimator`.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace SqrtDiffusion.Simulation.PhysicalTime
open OneCoin

lemma jointTestedCoefficient_cons (d m n : ℕ) (f : ℝ → E d → E d)
    (eta alpha t : ℝ) (gamma : ℝ → E d) (phi : E d → ℝ)
    (q : (GaussianCoinSeed × JointProposalSeed d m) × E d) :
    jointTestedCoefficient d (m+1) (n+1) f eta alpha t gamma phi (jointProposalConsLeft d m q) =
      randomHistoryTransitionTest d f eta alpha t gamma
        (fun u => jointProposal d m f eta alpha u gamma)
        (fun u => jointCoefficient d m n f eta alpha u gamma) phi q := by
  simp only [jointTestedCoefficient, jointProposalConsLeft, jointCoefficient,
    jointProposal, fixedCoinCoefficient, fixedCoinProposal, List.ofFn_succ,
    skeleton, Fin.cons_zero, Fin.cons_succ, List.take_succ_cons, List.prod_cons,
    randomHistoryTransitionTest]
  ring

/-- The actual outer step integrates the signed RANDOM inner history.
The time/history integrability is part of the conclusion, before recursion. -/
theorem jointTestedCoefficient_recurrence (d m n : ℕ) (hn : n ≤ m)
    (f : ℝ → E d → E d) (hf : Measurable (Function.uncurry f))
    (beta L : ℝ) (hb : 0 ≤ beta) (hL : 0 ≤ L) (hfb : ∀ u z, ‖f u z‖ ≤ beta)
    {eta alpha : ℝ} (heta : 0 < eta) (halpha : 0 ≤ alpha)
    (t : ℝ) (ht : 0 < t) (gamma : ℝ → E d) (hg : Measurable gamma)
    (phi : E d → ℝ) (hp : Measurable phi) (hphi : ∀ z, |phi z| ≤ L) :
    Integrable (fun q : ℝ × JointProposalSeed d m =>
      jointTestedCoefficient d m n f eta alpha q.1 gamma
        (forwardTest d f eta alpha gamma q.1 t phi) q.2)
      ((volume.restrict (Icc (0:ℝ) t)).prod (jointProposalLaw d m)) ∧
    (∫ q, jointTestedCoefficient d (m+1) (n+1) f eta alpha t gamma phi q
      ∂jointProposalLaw d (m+1)) =
      ∫ u in Icc (0:ℝ) t, ∫ q,
        jointTestedCoefficient d m n f eta alpha u gamma
          (forwardTest d f eta alpha gamma u t phi) q ∂jointProposalLaw d m := by
  have hmoment (u : ℝ) (hu : u ∈ Icc (0:ℝ) t) :=
    jointCoefficient_memLp_bound d m n hn f hf beta 2 hb (by norm_num)
      hfb heta halpha u hu.1 hu.2 gamma hg
  have hbridge := randomHistoryTransitionTest_integral (jointProposalLaw d m) d f hf
    heta halpha ht (pow_nonneg (momentFactor_nonneg hb) n) gamma hg
    (fun u => jointProposal d m f eta alpha u gamma)
    (measurable_jointProposal_time d m f hf eta alpha gamma hg)
    (fun u => jointCoefficient d m n f eta alpha u gamma)
    (measurable_jointCoefficient_time d m n f hf eta alpha gamma hg)
    (fun u hu => by simpa using (hmoment u hu).1)
    (fun u hu => by simpa using (hmoment u hu).2)
    phi hp beta L hb hL hfb hphi
  refine ⟨hbridge.2.1, ?_⟩
  have hpres := jointProposalConsLeft_preserving d m
  have hm : Measurable (jointTestedCoefficient d (m+1) (n+1) f eta alpha t gamma phi) :=
    (measurable_jointCoefficient d (m+1) (n+1) f hf eta alpha t gamma hg).mul
      (hp.comp (measurable_jointProposal d (m+1) f hf eta alpha t gamma hg))
  have he := integral_map hpres.aemeasurable hm.aestronglyMeasurable
  rw [hpres.map_eq] at he
  rw [he]
  simp_rw [jointTestedCoefficient_cons]
  exact hbridge.2.2

/-- Every actual reused prefix coefficient has the finite forward-parametrix
functional as its tested expectation, at every skeleton depth `m ≥ n`.
No independence between coefficient and endpoint, or between prefix products,
is asserted. -/
theorem jointTestedCoefficient_eq_finiteParametrix (d m n : ℕ) (hn : n ≤ m)
    (f : ℝ → E d → E d) (hf : Measurable (Function.uncurry f))
    (beta L : ℝ) (hb : 0 ≤ beta) (hL : 0 ≤ L) (hfb : ∀ u z, ‖f u z‖ ≤ beta)
    {eta alpha : ℝ} (heta : 0 < eta) (halpha : 0 ≤ alpha)
    (t : ℝ) (ht : 0 ≤ t) (gamma : ℝ → E d) (hg : Measurable gamma)
    (phi : E d → ℝ) (hp : Measurable phi) (hphi : ∀ z, |phi z| ≤ L) :
    (∫ q, jointTestedCoefficient d m n f eta alpha t gamma phi q ∂jointProposalLaw d m) =
      finiteParametrix d f eta alpha gamma n t phi := by
  induction n generalizing m t phi L with
  | zero => exact jointTestedCoefficient_zero_order d m f hf heta halpha t ht gamma hg phi hp
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rcases eq_or_lt_of_le ht with he | htpos
      · subst t
        simp [jointTestedCoefficient]
      · rw [(jointTestedCoefficient_recurrence d m n (by omega) f hf beta L hb hL hfb
          heta halpha t htpos gamma hg phi hp hphi).2, finiteParametrix]
        apply integral_congr_ae
        have hne : ∀ᵐ u : ℝ ∂volume, u ≠ t := by simp [ae_iff]
        filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hne] with u hu hne
        have hut : u < t := lt_of_le_of_ne hu.2 hne
        let K := damping alpha (t-u) / Real.sqrt (variance eta alpha (t-u)) * (L*beta)
        have hK : 0 ≤ K := by
          exact mul_nonneg (div_nonneg (damping_pos _ _).le (Real.sqrt_nonneg _))
            (mul_nonneg hL hb)
        exact ih m (by omega) K hK u hu.1
          (forwardTest d f eta alpha gamma u t phi)
          (measurable_forwardTest d f hf eta alpha gamma hg u t phi hp)
          (abs_forwardTest_le d f heta halpha hut gamma phi hp beta L hL hfb hphi)

/-- The same finite-order identity on the literal full sampler seed, including
its independent acceptance/fallback coordinates. This is before acceptance. -/
theorem seedCoefficient_test_eq_finiteParametrix (d m n : ℕ) (hn : n ≤ m)
    (f : ℝ → E d → E d) (hf : Measurable (Function.uncurry f))
    (beta L : ℝ) (hb : 0 ≤ beta) (hL : 0 ≤ L) (hfb : ∀ u z, ‖f u z‖ ≤ beta)
    {eta alpha : ℝ} (heta : 0 < eta) (halpha : 0 ≤ alpha)
    (t : ℝ) (ht : 0 ≤ t) (gamma : ℝ → E d) (hg : Measurable gamma)
    (phi : E d → ℝ) (hp : Measurable phi) (hphi : ∀ z, |phi z| ≤ L) :
    Integrable (fun q => seedCoefficient d m n f eta alpha t gamma q *
      phi (proposalEndpoint d m f eta alpha t gamma q)) (seedLaw d m) ∧
    (∫ q, seedCoefficient d m n f eta alpha t gamma q *
      phi (proposalEndpoint d m f eta alpha t gamma q) ∂seedLaw d m) =
        finiteParametrix d f eta alpha gamma n t phi := by
  have hpres := seedToJointProposal_preserving d m
  have hi := jointTestedCoefficient_integrable d m n hn f hf beta L hb hfb
    heta halpha t ht gamma hg phi hp hphi
  refine ⟨hpres.integrable_comp_of_integrable hi, ?_⟩
  have he := integral_map hpres.aemeasurable (hpres.map_eq.symm ▸ hi.aestronglyMeasurable)
  rw [hpres.map_eq] at he
  exact he.symm.trans (jointTestedCoefficient_eq_finiteParametrix d m n hn f hf
    beta L hb hL hfb heta halpha t ht gamma hg phi hp hphi)

/-- The recursive time integral is genuinely integrable for every finite order;
its value is not relying on the convention for nonintegrable Bochner integrals. -/
theorem finiteParametrix_time_integrable (d n : ℕ)
    (f : ℝ → E d → E d) (hf : Measurable (Function.uncurry f))
    (beta L : ℝ) (hb : 0 ≤ beta) (hL : 0 ≤ L) (hfb : ∀ u z, ‖f u z‖ ≤ beta)
    {eta alpha : ℝ} (heta : 0 < eta) (halpha : 0 ≤ alpha)
    (t : ℝ) (ht : 0 < t) (gamma : ℝ → E d) (hg : Measurable gamma)
    (phi : E d → ℝ) (hp : Measurable phi) (hphi : ∀ z, |phi z| ≤ L) :
    Integrable (fun u => finiteParametrix d f eta alpha gamma n u
      (forwardTest d f eta alpha gamma u t phi)) (volume.restrict (Icc (0:ℝ) t)) := by
  have hi := (jointTestedCoefficient_recurrence d n n le_rfl f hf beta L hb hL hfb
    heta halpha t ht gamma hg phi hp hphi).1.integral_prod_left
  apply hi.congr
  have hne : ∀ᵐ u : ℝ ∂volume, u ≠ t := by simp [ae_iff]
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hne] with u hu hne
  have hut : u < t := lt_of_le_of_ne hu.2 hne
  exact jointTestedCoefficient_eq_finiteParametrix d n n le_rfl f hf beta
    (damping alpha (t-u) / Real.sqrt (variance eta alpha (t-u)) * (L*beta)) hb
    (mul_nonneg (div_nonneg (damping_pos _ _).le (Real.sqrt_nonneg _)) (mul_nonneg hL hb))
    hfb heta halpha u hu.1 gamma hg (forwardTest d f eta alpha gamma u t phi)
    (measurable_forwardTest d f hf eta alpha gamma hg u t phi hp)
    (abs_forwardTest_le d f heta halpha hut gamma phi hp beta L hL hfb hphi)

end SqrtDiffusion.Simulation.PhysicalTime
