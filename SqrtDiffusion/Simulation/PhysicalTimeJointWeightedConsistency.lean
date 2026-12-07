import SqrtDiffusion.Simulation.PhysicalTimeWeightedConsistency

/-!
# Actual random-coin joint weighted consistency

The endpoint and the literal reused prefix coefficient have the same joint law
at every depth at least the coefficient order. The outer-step split retains the
same leaf and uses the same fresh Gaussian in the endpoint and weight. This is a
finite reference-skeleton statement, not an SDE or approximation-accuracy claim.
Frozen manuscript SHA256 491b4e56d0f62094942dc4a07a10b4c915a9d2d5e3ca0523de46ac04bc41248f.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace SqrtDiffusion.Simulation.PhysicalTime
open OneCoin

/-- Prepend the actual independent outer coin and Gaussian, preserving the leaf. -/
def jointProposalConsLeft (d m : ℕ)
    (q : (GaussianCoinSeed × JointProposalSeed d m) × E d) : JointProposalSeed d (m+1) :=
  (Fin.cons q.1.1 q.1.2.1, (Fin.cons q.2 q.1.2.2.1, q.1.2.2.2))

/-- Exact product-law preservation for the outer split used by random-history integration. -/
theorem jointProposalConsLeft_preserving (d m : ℕ) :
    MeasurePreserving (jointProposalConsLeft d m)
      ((gaussianCoinLaw.prod (jointProposalLaw d m)).prod (stdGaussian (E d)))
      (jointProposalLaw d (m+1)) := by
  have hc : MeasurePreserving
      (fun z : GaussianCoinSeed × CoinArray m => Fin.cons z.1 z.2)
      (gaussianCoinLaw.prod (coinArrayLaw m)) (coinArrayLaw (m+1)) := by
    simpa only [coinArrayLaw, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero,
      Fin.consEquiv, Equiv.coe_fn_mk] using
      (measurePreserving_piFinSuccAbove
        (fun _ : Fin (m+1) => gaussianCoinLaw) 0).symm
  have h1 := ((measurePreserving_prodAssoc gaussianCoinLaw
    (coinArrayLaw m) (fixedGaussianLaw d m)).symm).prod
      (MeasurePreserving.id (stdGaussian (E d)))
  have h2 := measurePreserving_prodAssoc (gaussianCoinLaw.prod (coinArrayLaw m))
    (fixedGaussianLaw d m) (stdGaussian (E d))
  have h3 := hc.prod (fixedGaussian_cons_preserving d m)
  convert h3.comp (h2.comp h1) using 1
  all_goals rfl

/-- Right-associated version of the same literal outer split. -/
def jointProposalCons (d m : ℕ)
    (q : GaussianCoinSeed × (JointProposalSeed d m × E d)) : JointProposalSeed d (m+1) :=
  jointProposalConsLeft d m ((q.1,q.2.1),q.2.2)

theorem jointProposalCons_preserving (d m : ℕ) :
    MeasurePreserving (jointProposalCons d m)
      (gaussianCoinLaw.prod ((jointProposalLaw d m).prod (stdGaussian (E d))))
      (jointProposalLaw d (m+1)) := by
  exact (jointProposalConsLeft_preserving d m).comp
    (measurePreserving_prodAssoc gaussianCoinLaw (jointProposalLaw d m)
      (stdGaussian (E d))).symm

/-- The actual endpoint and prefix coefficient are kept together. -/
def jointCoefficientState (d m n : ℕ) (f : ℝ → E d → E d) (eta alpha t : ℝ)
    (gamma : ℝ → E d) (q : JointProposalSeed d m) : E d × ℝ :=
  (jointProposal d m f eta alpha t gamma q,
   jointCoefficient d m n f eta alpha t gamma q)

lemma measurable_jointCoefficientState (d m n : ℕ) (f : ℝ → E d → E d)
    (hf : Measurable (Function.uncurry f)) (eta alpha t : ℝ)
    (gamma : ℝ → E d) (hg : Measurable gamma) :
    Measurable (jointCoefficientState d m n f eta alpha t gamma) :=
  (measurable_jointProposal d m f hf eta alpha t gamma hg).prodMk
    (measurable_jointCoefficient d m n f hf eta alpha t gamma hg)

/-- Pointwise recurrence, with the same outer Gaussian in both components. -/
lemma jointCoefficientState_cons (d m n : ℕ) (f : ℝ → E d → E d)
    (eta alpha t : ℝ) (gamma : ℝ → E d)
    (c : GaussianCoinSeed) (q : JointProposalSeed d m) (G : E d) :
    jointCoefficientState d (m+1) (n+1) f eta alpha t gamma
        (jointProposalCons d m (c,(q,G))) =
      coefficientStateStep d f eta alpha t (t*(1-(gaussianCoin c)^2)) gamma
        (jointCoefficientState d m n f eta alpha (t*(1-(gaussianCoin c)^2)) gamma q,G) := by
  simp only [jointCoefficientState, jointProposalCons, jointProposalConsLeft,
    jointProposal, jointCoefficient, fixedCoinProposal, fixedCoinCoefficient,
    List.ofFn_succ, skeleton, Fin.cons_zero, Fin.cons_succ,
    List.take_succ_cons, List.prod_cons, coefficientStateStep]

lemma jointProposal_consLeft (d m : ℕ) (f : ℝ → E d → E d)
    (eta alpha t : ℝ) (gamma : ℝ → E d)
    (q : (GaussianCoinSeed × JointProposalSeed d m) × E d) :
    jointProposal d (m+1) f eta alpha t gamma (jointProposalConsLeft d m q) =
      referenceDraw d eta alpha gamma (t*(1-(gaussianCoin q.1.1)^2)) t
        (jointProposal d m f eta alpha (t*(1-(gaussianCoin q.1.1)^2)) gamma q.1.2) q.2 := by
  exact congrArg Prod.fst (jointCoefficientState_cons d m 0 f eta alpha t gamma
    q.1.1 q.1.2 q.2)

lemma jointCoefficient_consLeft (d m n : ℕ) (f : ℝ → E d → E d)
    (eta alpha t : ℝ) (gamma : ℝ → E d)
    (q : (GaussianCoinSeed × JointProposalSeed d m) × E d) :
    jointCoefficient d (m+1) (n+1) f eta alpha t gamma (jointProposalConsLeft d m q) =
      weightScale eta alpha t (t*(1-(gaussianCoin q.1.1)^2)) *
        ⟪f (t*(1-(gaussianCoin q.1.1)^2))
          (jointProposal d m f eta alpha (t*(1-(gaussianCoin q.1.1)^2)) gamma q.1.2),q.2⟫ *
        jointCoefficient d m n f eta alpha (t*(1-(gaussianCoin q.1.1)^2)) gamma q.1.2 := by
  exact congrArg Prod.snd (jointCoefficientState_cons d m n f eta alpha t gamma
    q.1.1 q.1.2 q.2)

/-- Equality of conditional pushforwards integrates to equality of joint mixtures.
The section spaces can differ; no independence between output components is assumed. -/
lemma map_prod_eq_of_map_sections_eq {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (rho : Measure A) (mu : Measure B) (nu : Measure C) [SFinite mu] [SFinite nu]
    (F : A × B → D) (G : A × C → D) (hF : Measurable F) (hG : Measurable G)
    (h : ∀ a, mu.map (fun b => F (a,b)) = nu.map (fun c => G (a,c))) :
    (rho.prod mu).map F = (rho.prod nu).map G := by
  ext s hs
  rw [Measure.map_apply hF hs, Measure.map_apply hG hs,
    Measure.prod_apply (hF hs), Measure.prod_apply (hG hs)]
  apply lintegral_congr_ae
  exact Filter.Eventually.of_forall fun a => by
    have hh := congrArg (fun v : Measure D => v s) (h a)
    have hFa : Measurable (fun b : B => F (a,b)) :=
      hF.comp (measurable_const.prodMk measurable_id)
    have hGa : Measurable (fun c : C => G (a,c)) :=
      hG.comp (measurable_const.prodMk measurable_id)
    rw [Measure.map_apply hFa hs, Measure.map_apply hGa hs] at hh
    exact hh

/-- Fixed outer coin: push the inner endpoint and coefficient jointly before the step. -/
lemma map_jointCoefficientState_cons_section (d m n : ℕ)
    (f : ℝ → E d → E d) (hf : Measurable (Function.uncurry f))
    (eta alpha t : ℝ) (gamma : ℝ → E d) (hg : Measurable gamma) (c : GaussianCoinSeed) :
    ((jointProposalLaw d m).prod (stdGaussian (E d))).map
      (fun q => jointCoefficientState d (m+1) (n+1) f eta alpha t gamma
        (jointProposalCons d m (c,q))) =
    (((jointProposalLaw d m).map (jointCoefficientState d m n f eta alpha
      (t*(1-(gaussianCoin c)^2)) gamma)).prod (stdGaussian (E d))).map
        (coefficientStateStep d f eta alpha t (t*(1-(gaussianCoin c)^2)) gamma) := by
  have hs := measurable_jointCoefficientState d m n f hf eta alpha
    (t*(1-(gaussianCoin c)^2)) gamma hg
  have hstep := measurable_coefficientStateStep d f hf eta alpha t
    (t*(1-(gaussianCoin c)^2)) gamma
  conv_rhs => rw [← (Measure.map_id (μ := stdGaussian (E d)))]
  rw [Measure.map_prod_map _ _ hs measurable_id,
    Measure.map_map hstep (hs.prodMap measurable_id)]
  congr 1
  funext q
  exact jointCoefficientState_cons d m n f eta alpha t gamma c q.1 q.2

/-- Actual random-coin weighted deeper consistency: the entire endpoint/coefficient
pair has the same law at every skeleton depth at least the coefficient order. -/
theorem map_jointCoefficientState_depth (d m n : ℕ) (hn : n ≤ m)
    (f : ℝ → E d → E d) (hf : Measurable (Function.uncurry f))
    {eta alpha : ℝ} (heta : 0 < eta) (halpha : 0 ≤ alpha)
    (t : ℝ) (ht : 0 ≤ t) (gamma : ℝ → E d) (hg : Measurable gamma) :
    (jointProposalLaw d m).map (jointCoefficientState d m n f eta alpha t gamma) =
    (jointProposalLaw d n).map (jointCoefficientState d n n f eta alpha t gamma) := by
  induction n generalizing m t with
  | zero =>
    have he (k : ℕ) : (jointProposalLaw d k).map
        (jointCoefficientState d k 0 f eta alpha t gamma) =
        (referenceLaw d eta alpha gamma 0 t (gamma 0)).map (fun x => (x,(1:ℝ))) := by
      rw [← (jointProposal_preserving d k f hf heta halpha t ht gamma hg).map_eq,
        Measure.map_map (by fun_prop) (measurable_jointProposal d k f hf eta alpha t gamma hg)]
      rfl
    rw [he m, he 0]
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      have hm := (measurable_jointCoefficientState d (m+1) (n+1) f hf eta alpha t gamma hg)
      have hn' := (measurable_jointCoefficientState d (n+1) (n+1) f hf eta alpha t gamma hg)
      have hpm := jointProposalCons_preserving d m
      have hpn := jointProposalCons_preserving d n
      rw [← hpm.map_eq, ← hpn.map_eq, Measure.map_map hm hpm.measurable,
        Measure.map_map hn' hpn.measurable]
      apply map_prod_eq_of_map_sections_eq _ _ _ _ _
        (hm.comp hpm.measurable) (hn'.comp hpn.measurable)
      intro c
      simp only [Function.comp_def]
      rw [map_jointCoefficientState_cons_section d m n f hf eta alpha t gamma hg c,
        map_jointCoefficientState_cons_section d n n f hf eta alpha t gamma hg c]
      rw [ih m (by omega) _ (innerTime_mem ht c).1]

/-- Literal full sampler seed, including its unchanged unused acceptance/fallback coordinates. -/
def seedCoefficientState (d m n : ℕ) (f : ℝ → E d → E d) (eta alpha t : ℝ)
    (gamma : ℝ → E d) (q : Seed d m) : E d × ℝ :=
  (proposalEndpoint d m f eta alpha t gamma q, seedCoefficient d m n f eta alpha t gamma q)

lemma seedCoefficientState_eq_comp (d m n : ℕ) (f : ℝ → E d → E d)
    (eta alpha t : ℝ) (gamma : ℝ → E d) :
    seedCoefficientState d m n f eta alpha t gamma =
      jointCoefficientState d m n f eta alpha t gamma ∘ seedToJointProposal d m := rfl

/-- Transfer the entire literal seed pair to separated actual coin/Gaussian coordinates. -/
theorem map_seedCoefficientState_eq_joint (d m n : ℕ) (f : ℝ → E d → E d)
    (hf : Measurable (Function.uncurry f)) (eta alpha t : ℝ)
    (gamma : ℝ → E d) (hg : Measurable gamma) :
    (seedLaw d m).map (seedCoefficientState d m n f eta alpha t gamma) =
      (jointProposalLaw d m).map (jointCoefficientState d m n f eta alpha t gamma) := by
  rw [seedCoefficientState_eq_comp, ← Measure.map_map
    (measurable_jointCoefficientState d m n f hf eta alpha t gamma hg)
    (seedToJointProposal_preserving d m).measurable,
    (seedToJointProposal_preserving d m).map_eq]

/-- Weighted deeper consistency under the actual full sampler seed law. -/
theorem map_seedCoefficientState_depth (d m n : ℕ) (hn : n ≤ m)
    (f : ℝ → E d → E d) (hf : Measurable (Function.uncurry f))
    {eta alpha : ℝ} (heta : 0 < eta) (halpha : 0 ≤ alpha)
    (t : ℝ) (ht : 0 ≤ t) (gamma : ℝ → E d) (hg : Measurable gamma) :
    (seedLaw d m).map (seedCoefficientState d m n f eta alpha t gamma) =
      (seedLaw d n).map (seedCoefficientState d n n f eta alpha t gamma) := by
  rw [map_seedCoefficientState_eq_joint d m n f hf eta alpha t gamma hg,
    map_seedCoefficientState_eq_joint d n n f hf eta alpha t gamma hg]
  exact map_jointCoefficientState_depth d m n hn f hf heta halpha t ht gamma hg

/-- Expanded pair statement under the actual random-coin law. -/
theorem map_jointProposal_jointCoefficient_depth (d m n : ℕ) (hn : n ≤ m)
    (f : ℝ → E d → E d) (hf : Measurable (Function.uncurry f))
    {eta alpha : ℝ} (heta : 0 < eta) (halpha : 0 ≤ alpha)
    (t : ℝ) (ht : 0 ≤ t) (gamma : ℝ → E d) (hg : Measurable gamma) :
    (jointProposalLaw d m).map (fun q => (jointProposal d m f eta alpha t gamma q,
      jointCoefficient d m n f eta alpha t gamma q)) =
    (jointProposalLaw d n).map (fun q => (jointProposal d n f eta alpha t gamma q,
      jointCoefficient d n n f eta alpha t gamma q)) :=
  map_jointCoefficientState_depth d m n hn f hf heta halpha t ht gamma hg

/-- Fully expanded actual full-seed statement. The coefficient is literally the
product of the first `n` weights in the reused physical-time skeleton record. -/
theorem map_seedLaw_endpoint_coefficient_depth (d m n : ℕ) (hn : n ≤ m)
    (f : ℝ → E d → E d) (hf : Measurable (Function.uncurry f))
    {eta alpha : ℝ} (heta : 0 < eta) (halpha : 0 ≤ alpha)
    (t : ℝ) (ht : 0 ≤ t) (gamma : ℝ → E d) (hg : Measurable gamma) :
    (seedLaw d m).map (fun q =>
      ((skeleton d f eta alpha gamma q.2.1 t (List.ofFn q.1)).1,
       ((skeleton d f eta alpha gamma q.2.1 t (List.ofFn q.1)).2.2.1.take n).prod)) =
    (seedLaw d n).map (fun q =>
      ((skeleton d f eta alpha gamma q.2.1 t (List.ofFn q.1)).1,
       ((skeleton d f eta alpha gamma q.2.1 t (List.ofFn q.1)).2.2.1.take n).prod)) :=
  map_seedCoefficientState_depth d m n hn f hf heta halpha t ht gamma hg

/-- Every measurable real-valued test of the pair has the same Bochner integral.
This pushforward corollary does not by itself assert integrability. -/
theorem integral_jointCoefficientState_depth (d m n : ℕ) (hn : n ≤ m)
    (f : ℝ → E d → E d) (hf : Measurable (Function.uncurry f))
    {eta alpha : ℝ} (heta : 0 < eta) (halpha : 0 ≤ alpha)
    (t : ℝ) (ht : 0 ≤ t) (gamma : ℝ → E d) (hg : Measurable gamma)
    (Phi : E d × ℝ → ℝ) (hPhi : Measurable Phi) :
    (∫ q, Phi (jointCoefficientState d m n f eta alpha t gamma q) ∂jointProposalLaw d m) =
    (∫ q, Phi (jointCoefficientState d n n f eta alpha t gamma q) ∂jointProposalLaw d n) := by
  rw [← integral_map
    (measurable_jointCoefficientState d m n f hf eta alpha t gamma hg).aemeasurable
    hPhi.aestronglyMeasurable,
    map_jointCoefficientState_depth d m n hn f hf heta halpha t ht gamma hg,
    integral_map
      (measurable_jointCoefficientState d n n f hf eta alpha t gamma hg).aemeasurable
      hPhi.aestronglyMeasurable]

/-- In particular, measurable endpoint tests retain their literal prefix weights. -/
theorem integral_jointCoefficient_mul_test_depth (d m n : ℕ) (hn : n ≤ m)
    (f : ℝ → E d → E d) (hf : Measurable (Function.uncurry f))
    {eta alpha : ℝ} (heta : 0 < eta) (halpha : 0 ≤ alpha)
    (t : ℝ) (ht : 0 ≤ t) (gamma : ℝ → E d) (hg : Measurable gamma)
    (phi : E d → ℝ) (hphi : Measurable phi) :
    (∫ q, jointCoefficient d m n f eta alpha t gamma q *
      phi (jointProposal d m f eta alpha t gamma q) ∂jointProposalLaw d m) =
    (∫ q, jointCoefficient d n n f eta alpha t gamma q *
      phi (jointProposal d n f eta alpha t gamma q) ∂jointProposalLaw d n) := by
  exact integral_jointCoefficientState_depth d m n hn f hf heta halpha t ht gamma hg
    (fun p => p.2 * phi p.1) (measurable_snd.mul (hphi.comp measurable_fst))

end SqrtDiffusion.Simulation.PhysicalTime
