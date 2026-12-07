import SqrtDiffusion.Simulation.PhysicalTimeCoefficientMoments
import SqrtDiffusion.Simulation.PhysicalTimeJointLaw

/-!
# Physical-time moments under actual random coins and sampler seeds

This additive bridge integrates the literal fixed-coin coefficients and shared
statistic against the actual independent coin law, then transports them to the
literal sampler seed law. It makes no parametrix/SDE identification or accuracy
claim. The immutable source pin is
491b4e56d0f62094942dc4a07a10b4c915a9d2d5e3ca0523de46ac04bc41248f.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace SqrtDiffusion.Simulation.PhysicalTime
open OneCoin

/-- Tonelli integration of a uniform section bound over a probability measure.
Finite moments, hence integrability when `p ≥ 1`, are proved rather than assumed. -/
theorem memLp_prod_of_uniform_section_bound
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {mu : Measure A} {nu : Measure B} [IsProbabilityMeasure mu] [SFinite nu]
    (F : A × B → ℝ) (hF : Measurable F) (p C : ℝ) (hp : 0 < p)
    (hsection : ∀ a, eLpNorm (fun b => F (a,b)) (ENNReal.ofReal p) nu ≤ ENNReal.ofReal C) :
    MemLp F (ENNReal.ofReal p) (mu.prod nu) ∧
    eLpNorm F (ENNReal.ofReal p) (mu.prod nu) ≤ ENNReal.ofReal C := by
  have hp0 : ENNReal.ofReal p ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hp)
  have hbound (a : A) : (∫⁻ b, ‖F (a,b)‖ₑ ^ p ∂nu) ≤ ENNReal.ofReal C ^ p := by
    have he := eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 ENNReal.ofReal_ne_top
      ((hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable :
        AEStronglyMeasurable (fun b => F (a,b)) nu)
    simp only [Function.comp_def, id_eq, ENNReal.toReal_ofReal hp.le] at he
    have hh := ENNReal.rpow_le_rpow (hsection a) hp.le
    rw [he, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one] at hh
    exact hh
  have hmoment : (∫⁻ z, ‖F z‖ₑ ^ p ∂mu.prod nu) ≤ ENNReal.ofReal C ^ p := by
    rw [lintegral_prod _ (by fun_prop)]
    calc
      _ ≤ ∫⁻ _a, ENNReal.ofReal C ^ p ∂mu := lintegral_mono hbound
      _ = _ := by simp
  have hb : eLpNorm F (ENNReal.ofReal p) (mu.prod nu) ≤ ENNReal.ofReal C := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 ENNReal.ofReal_ne_top
      hF.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
    calc
      _ ≤ (ENNReal.ofReal C ^ p) ^ (1/p) :=
        ENNReal.rpow_le_rpow hmoment (by positivity)
      _ = _ := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]
  exact ⟨hb.trans_lt ENNReal.ofReal_lt_top, hb⟩

/-- Joint measurability of any prefix coefficient of the literal record, with
arbitrary measurable inputs and variable time coins. -/
theorem measurable_skeleton_prefixCoefficient {Omega : Type*} [MeasurableSpace Omega]
    {d : ℕ} (f : ℝ → E d → E d) (hf : Measurable (Function.uncurry f))
    (eta alpha : ℝ) (gamma : ℝ → E d) (hg : Measurable gamma) (m n : ℕ)
    (t : Omega → ℝ) (leaf : Omega → E d) (q : Omega → Fin m → StepSeed d)
    (ht : Measurable t) (hl : Measurable leaf) (hq : Measurable q) :
    Measurable (fun omega =>
      ((skeleton d f eta alpha gamma (leaf omega) (t omega)
        (List.ofFn (q omega))).2.2.1.take n).prod) := by
  induction m generalizing n t leaf with
  | zero =>
    simpa only [List.ofFn_zero, skeleton, List.take_nil, List.prod_nil] using
      (measurable_const : Measurable (fun _ : Omega => (1:ℝ)))
  | succ m ih =>
    cases n with
    | zero => simp only [List.take_zero, List.prod_nil]; exact measurable_const
    | succ n =>
      let v : Omega → ℝ := fun omega => gaussianCoin ((q omega) 0).1
      let u : Omega → ℝ := fun omega => t omega * (1-(v omega)^2)
      let tail := fun (omega : Omega) (i : Fin m) => q omega i.succ
      have hv : Measurable v := measurable_gaussianCoin.comp ((measurable_pi_apply 0).comp hq).fst
      have hu : Measurable u := ht.mul (measurable_const.sub (hv.pow_const 2))
      have htail : Measurable tail :=
        Measurable.of_eval fun i => (measurable_pi_apply i.succ).comp hq
      have hi := measurable_skeleton_pair f hf eta alpha gamma hg m u leaf tail hu hl htail
      have hcoef := ih n u leaf tail hu hl htail
      have hG : Measurable (fun omega => ((q omega) 0).2) :=
        ((measurable_pi_apply 0).comp hq).snd
      have hquery := hf.comp (hu.prodMk hi.fst)
      have hscale : Measurable (fun omega => weightScale eta alpha (t omega) (u omega)) := by
        unfold weightScale
        exact ((measurable_const.mul ((ht.mul (ht.sub hu)).sqrt)).mul
          ((measurable_damping alpha).comp (ht.sub hu))).div
          (((measurable_variance eta alpha).comp (ht.sub hu)).sqrt)
      simp only [List.ofFn_succ, skeleton, List.take_succ_cons, List.prod_cons]
      convert (hscale.mul (hquery.inner hG)).mul hcoef using 1
      funext omega
      rfl

/-- The literal prefix coefficient on separated time-coin and Gaussian coordinates. -/
def jointCoefficient (d m n : ℕ) (f : ℝ → E d → E d) (eta alpha t : ℝ)
    (gamma : ℝ → E d) (q : JointProposalSeed d m) : ℝ :=
  fixedCoinCoefficient d m n f eta alpha t gamma q.1 q.2

/-- The literal shared statistic on separated time-coin and Gaussian coordinates. -/
def jointStatistic (d m : ℕ) (f : ℝ → E d → E d) (eta alpha t : ℝ)
    (gamma : ℝ → E d) (q : JointProposalSeed d m) : ℝ :=
  fixedCoinStatistic d m f eta alpha t gamma q.1 q.2

lemma measurable_jointCoefficient (d m n : ℕ) (f : ℝ → E d → E d)
    (hf : Measurable (Function.uncurry f)) (eta alpha t : ℝ)
    (gamma : ℝ → E d) (hg : Measurable gamma) :
    Measurable (jointCoefficient d m n f eta alpha t gamma) :=
  measurable_skeleton_prefixCoefficient f hf eta alpha gamma hg m n
    (fun _ : JointProposalSeed d m => t) (fun q => q.2.2)
    (fun q i => (q.1 i,q.2.1 i)) measurable_const measurable_snd.snd
    (Measurable.of_eval fun i =>
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd.fst))

lemma measurable_jointStatistic (d m : ℕ) (f : ℝ → E d → E d)
    (hf : Measurable (Function.uncurry f)) (eta alpha t : ℝ)
    (gamma : ℝ → E d) (hg : Measurable gamma) :
    Measurable (jointStatistic d m f eta alpha t gamma) :=
  (measurable_skeleton_pair f hf eta alpha gamma hg m
    (fun _ : JointProposalSeed d m => t) (fun q => q.2.2)
    (fun q i => (q.1 i,q.2.1 i)) measurable_const measurable_snd.snd
    (Measurable.of_eval fun i =>
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd.fst))).snd


/-- Integrating over the actual independent time coins preserves the same coefficient bound. -/
theorem jointCoefficient_memLp_bound (d m n : ℕ) (hn : n ≤ m)
    (f : ℝ → E d → E d) (hf : Measurable (Function.uncurry f))
    (beta p : ℝ) (hbeta : 0 ≤ beta) (hp : 2 ≤ p)
    (hfb : ∀ s x, ‖f s x‖ ≤ beta)
    {eta alpha H : ℝ} (heta : 0 < eta) (halpha : 0 ≤ alpha)
    (t : ℝ) (ht : 0 ≤ t) (htH : t ≤ H)
    (gamma : ℝ → E d) (hg : Measurable gamma) :
    MemLp (jointCoefficient d m n f eta alpha t gamma)
      (ENNReal.ofReal p) (jointProposalLaw d m) ∧
    eLpNorm (jointCoefficient d m n f eta alpha t gamma)
      (ENNReal.ofReal p) (jointProposalLaw d m) ≤
      ENNReal.ofReal (momentFactor eta H beta p ^ n) :=
  memLp_prod_of_uniform_section_bound _
    (measurable_jointCoefficient d m n f hf eta alpha t gamma hg)
    p _ (by linarith) (fun c =>
      (fixedCoinCoefficient_memLp_bound d m n hn f hf beta p hbeta hp hfb
        heta halpha t ht htH gamma hg c).2)

/-- The actual independent coin law preserves the shared statistic's uniform moment bound. -/
theorem jointStatistic_memLp_bound (d m : ℕ)
    (f : ℝ → E d → E d) (hf : Measurable (Function.uncurry f))
    (beta p : ℝ) (hbeta : 0 ≤ beta) (hp : 2 ≤ p)
    (hfb : ∀ s x, ‖f s x‖ ≤ beta)
    {eta alpha H : ℝ} (heta : 0 < eta) (halpha : 0 ≤ alpha)
    (t : ℝ) (ht : 0 ≤ t) (htH : t ≤ H)
    (gamma : ℝ → E d) (hg : Measurable gamma) :
    MemLp (jointStatistic d m f eta alpha t gamma)
      (ENNReal.ofReal p) (jointProposalLaw d m) ∧
    eLpNorm (jointStatistic d m f eta alpha t gamma)
      (ENNReal.ofReal p) (jointProposalLaw d m) ≤
      ENNReal.ofReal (statisticMomentBound (momentFactor eta H beta p) m) :=
  memLp_prod_of_uniform_section_bound _
    (measurable_jointStatistic d m f hf eta alpha t gamma hg)
    p _ (by linarith) (fun c =>
      (fixedCoinStatistic_memLp_bound d m f hf beta p hbeta hp hfb
        heta halpha t ht htH gamma hg c).2)

/-- Positive coefficient orders are centered after integrating the actual time coins.
Fubini is used only after the joint `L²` bound has established integrability. -/
theorem jointCoefficient_integral_eq_zero (d m n : ℕ) (hn : n ≤ m) (hnpos : 0 < n)
    (f : ℝ → E d → E d) (hf : Measurable (Function.uncurry f))
    (beta : ℝ) (hbeta : 0 ≤ beta) (hfb : ∀ s x, ‖f s x‖ ≤ beta)
    {eta alpha : ℝ} (heta : 0 < eta) (halpha : 0 ≤ alpha)
    (t : ℝ) (ht : 0 ≤ t) (gamma : ℝ → E d) (hg : Measurable gamma) :
    Integrable (jointCoefficient d m n f eta alpha t gamma) (jointProposalLaw d m) ∧
    (∫ q, jointCoefficient d m n f eta alpha t gamma q ∂jointProposalLaw d m) = 0 := by
  have hall := jointCoefficient_memLp_bound d m n hn f hf beta 2 hbeta (by norm_num)
    hfb heta halpha t ht le_rfl gamma hg
  have hi := hall.1.integrable (by norm_num)
  refine ⟨hi, ?_⟩
  rw [jointProposalLaw, integral_prod _ hi]
  have hz (c : CoinArray m) :
      (∫ g, jointCoefficient d m n f eta alpha t gamma (c,g) ∂fixedGaussianLaw d m) = 0 :=
    (fixedCoinCoefficient_integral_eq_zero d m n hn hnpos f hf beta hbeta hfb
      heta halpha t ht gamma hg c).2
  simp only [hz, integral_zero]

/-- The mass identity for the shared statistic with actual random time coins. -/
theorem jointStatistic_integral_eq_one (d m : ℕ)
    (f : ℝ → E d → E d) (hf : Measurable (Function.uncurry f))
    (beta : ℝ) (hbeta : 0 ≤ beta) (hfb : ∀ s x, ‖f s x‖ ≤ beta)
    {eta alpha : ℝ} (heta : 0 < eta) (halpha : 0 ≤ alpha)
    (t : ℝ) (ht : 0 ≤ t) (gamma : ℝ → E d) (hg : Measurable gamma) :
    Integrable (jointStatistic d m f eta alpha t gamma) (jointProposalLaw d m) ∧
    (∫ q, jointStatistic d m f eta alpha t gamma q ∂jointProposalLaw d m) = 1 := by
  have hall := jointStatistic_memLp_bound d m f hf beta 2 hbeta (by norm_num)
    hfb heta halpha t ht le_rfl gamma hg
  have hi := hall.1.integrable (by norm_num)
  refine ⟨hi, ?_⟩
  rw [jointProposalLaw, integral_prod _ hi]
  have hz (c : CoinArray m) :
      (∫ g, jointStatistic d m f eta alpha t gamma (c,g) ∂fixedGaussianLaw d m) = 1 :=
    (fixedCoinStatistic_integral_eq_one d m f hf beta hbeta hfb
      heta halpha t ht gamma hg c).2
  simp only [hz]
  simp

/-- The actual prefix product read directly from the full sampler seed. -/
def seedCoefficient (d m n : ℕ) (f : ℝ → E d → E d) (eta alpha t : ℝ)
    (gamma : ℝ → E d) (q : Seed d m) : ℝ :=
  ((skeleton d f eta alpha gamma q.2.1 t (List.ofFn q.1)).2.2.1.take n).prod

/-- The actual pre-acceptance shared statistic read directly from the full sampler seed. -/
def seedStatistic (d m : ℕ) (f : ℝ → E d → E d) (eta alpha t : ℝ)
    (gamma : ℝ → E d) (q : Seed d m) : ℝ :=
  (skeleton d f eta alpha gamma q.2.1 t (List.ofFn q.1)).2.1

lemma seedCoefficient_eq_jointCoefficient (d m n : ℕ) (f : ℝ → E d → E d)
    (eta alpha t : ℝ) (gamma : ℝ → E d) (q : Seed d m) :
    seedCoefficient d m n f eta alpha t gamma q =
      jointCoefficient d m n f eta alpha t gamma (seedToJointProposal d m q) := by
  rfl

lemma seedStatistic_eq_jointStatistic (d m : ℕ) (f : ℝ → E d → E d)
    (eta alpha t : ℝ) (gamma : ℝ → E d) (q : Seed d m) :
    seedStatistic d m f eta alpha t gamma q =
      jointStatistic d m f eta alpha t gamma (seedToJointProposal d m q) := by
  rfl

/-- Actual sampler-seed coefficient moment bound, including all unused independent
acceptance/fallback coordinates, without replacing the literal coefficient. -/
theorem seedCoefficient_memLp_bound (d m n : ℕ) (hn : n ≤ m)
    (f : ℝ → E d → E d) (hf : Measurable (Function.uncurry f))
    (beta p : ℝ) (hbeta : 0 ≤ beta) (hp : 2 ≤ p)
    (hfb : ∀ s x, ‖f s x‖ ≤ beta)
    {eta alpha H : ℝ} (heta : 0 < eta) (halpha : 0 ≤ alpha)
    (t : ℝ) (ht : 0 ≤ t) (htH : t ≤ H)
    (gamma : ℝ → E d) (hg : Measurable gamma) :
    MemLp (seedCoefficient d m n f eta alpha t gamma)
      (ENNReal.ofReal p) (seedLaw d m) ∧
    eLpNorm (seedCoefficient d m n f eta alpha t gamma)
      (ENNReal.ofReal p) (seedLaw d m) ≤
      ENNReal.ofReal (momentFactor eta H beta p ^ n) := by
  have hs := jointCoefficient_memLp_bound d m n hn f hf beta p hbeta hp hfb
    heta halpha t ht htH gamma hg
  have hm := seedToJointProposal_preserving d m
  have hfun : seedCoefficient d m n f eta alpha t gamma =
      jointCoefficient d m n f eta alpha t gamma ∘ seedToJointProposal d m := by
    funext q
    exact seedCoefficient_eq_jointCoefficient d m n f eta alpha t gamma q
  rw [hfun]
  refine ⟨hs.1.comp_measurePreserving hm, ?_⟩
  exact (eLpNorm_comp_measurePreserving hs.1.aestronglyMeasurable hm).trans_le hs.2

/-- Actual sampler-seed shared-statistic moment bound. -/
theorem seedStatistic_memLp_bound (d m : ℕ)
    (f : ℝ → E d → E d) (hf : Measurable (Function.uncurry f))
    (beta p : ℝ) (hbeta : 0 ≤ beta) (hp : 2 ≤ p)
    (hfb : ∀ s x, ‖f s x‖ ≤ beta)
    {eta alpha H : ℝ} (heta : 0 < eta) (halpha : 0 ≤ alpha)
    (t : ℝ) (ht : 0 ≤ t) (htH : t ≤ H)
    (gamma : ℝ → E d) (hg : Measurable gamma) :
    MemLp (seedStatistic d m f eta alpha t gamma)
      (ENNReal.ofReal p) (seedLaw d m) ∧
    eLpNorm (seedStatistic d m f eta alpha t gamma)
      (ENNReal.ofReal p) (seedLaw d m) ≤
      ENNReal.ofReal (statisticMomentBound (momentFactor eta H beta p) m) := by
  have hs := jointStatistic_memLp_bound d m f hf beta p hbeta hp hfb
    heta halpha t ht htH gamma hg
  have hm := seedToJointProposal_preserving d m
  have hfun : seedStatistic d m f eta alpha t gamma =
      jointStatistic d m f eta alpha t gamma ∘ seedToJointProposal d m := by
    funext q
    exact seedStatistic_eq_jointStatistic d m f eta alpha t gamma q
  rw [hfun]
  refine ⟨hs.1.comp_measurePreserving hm, ?_⟩
  exact (eLpNorm_comp_measurePreserving hs.1.aestronglyMeasurable hm).trans_le hs.2

/-- Positive literal coefficients are centered under the actual full sampler seed law. -/
theorem seedCoefficient_integral_eq_zero (d m n : ℕ) (hn : n ≤ m) (hnpos : 0 < n)
    (f : ℝ → E d → E d) (hf : Measurable (Function.uncurry f))
    (beta : ℝ) (hbeta : 0 ≤ beta) (hfb : ∀ s x, ‖f s x‖ ≤ beta)
    {eta alpha : ℝ} (heta : 0 < eta) (halpha : 0 ≤ alpha)
    (t : ℝ) (ht : 0 ≤ t) (gamma : ℝ → E d) (hg : Measurable gamma) :
    Integrable (seedCoefficient d m n f eta alpha t gamma) (seedLaw d m) ∧
    (∫ q, seedCoefficient d m n f eta alpha t gamma q ∂seedLaw d m) = 0 := by
  have hs := jointCoefficient_integral_eq_zero d m n hn hnpos f hf beta hbeta hfb
    heta halpha t ht gamma hg
  have hm := seedToJointProposal_preserving d m
  have hfun : seedCoefficient d m n f eta alpha t gamma =
      jointCoefficient d m n f eta alpha t gamma ∘ seedToJointProposal d m := by
    funext q
    exact seedCoefficient_eq_jointCoefficient d m n f eta alpha t gamma q
  rw [hfun]
  refine ⟨hm.integrable_comp_of_integrable hs.1, ?_⟩
  have he := integral_map hm.aemeasurable (hm.map_eq.symm ▸ hs.1.aestronglyMeasurable)
  rw [hm.map_eq] at he
  exact he.symm.trans hs.2

/-- The literal physical-time shared statistic has mean one under `OneCoin.seedLaw`.
This does not identify an accepted-output law or a target-density ratio. -/
theorem seedStatistic_integral_eq_one (d m : ℕ)
    (f : ℝ → E d → E d) (hf : Measurable (Function.uncurry f))
    (beta : ℝ) (hbeta : 0 ≤ beta) (hfb : ∀ s x, ‖f s x‖ ≤ beta)
    {eta alpha : ℝ} (heta : 0 < eta) (halpha : 0 ≤ alpha)
    (t : ℝ) (ht : 0 ≤ t) (gamma : ℝ → E d) (hg : Measurable gamma) :
    Integrable (seedStatistic d m f eta alpha t gamma) (seedLaw d m) ∧
    (∫ q, seedStatistic d m f eta alpha t gamma q ∂seedLaw d m) = 1 := by
  have hs := jointStatistic_integral_eq_one d m f hf beta hbeta hfb
    heta halpha t ht gamma hg
  have hm := seedToJointProposal_preserving d m
  have hfun : seedStatistic d m f eta alpha t gamma =
      jointStatistic d m f eta alpha t gamma ∘ seedToJointProposal d m := by
    funext q
    exact seedStatistic_eq_jointStatistic d m f eta alpha t gamma q
  rw [hfun]
  refine ⟨hm.integrable_comp_of_integrable hs.1, ?_⟩
  have he := integral_map hm.aemeasurable (hm.map_eq.symm ▸ hs.1.aestronglyMeasurable)
  rw [hm.map_eq] at he
  exact he.symm.trans hs.2

end SqrtDiffusion.Simulation.PhysicalTime
