import SqrtDiffusion.Simulation.PhysicalTimeNestedGaussian

/-!
# Actual joint-seed law of the physical-time reference proposal

The endpoint is the literal physical-time skeleton evaluated using `OneCoin.Seed`
under `OneCoin.seedLaw`. We integrate the previously proved fixed-coin Gaussian
law over the actual independent Gaussian-derived time coins, then identify this
product with the sampler seed by measure-preserving coordinate rearrangement.

The explicit measurability hypotheses are retained. Nonnegative damping and
horizon include `alpha = 0` and the zero horizon. This concerns only the reference
proposal endpoint, before the acceptance test. It makes no accepted-output,
parametrix, SDE, or approximation-accuracy assertion.

Frozen manuscript: SHA256
491b4e56d0f62094942dc4a07a10b4c915a9d2d5e3ca0523de46ac04bc41248f.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
namespace SqrtDiffusion.Simulation.PhysicalTime
open OneCoin

abbrev CoinArray (m : ℕ) := Fin m → GaussianCoinSeed
abbrev JointProposalSeed (d m : ℕ) := CoinArray m × FixedGaussianSeed d m

/-- Actual independent Gaussian-derived time-coin coordinates. -/
def coinArrayLaw (m : ℕ) : Measure (CoinArray m) :=
  Measure.pi fun _ : Fin m => gaussianCoinLaw

instance (m : ℕ) : IsProbabilityMeasure (coinArrayLaw m) := by
  unfold coinArrayLaw
  infer_instance

/-- The time coins are independent of all reference Gaussian coordinates. -/
def jointProposalLaw (d m : ℕ) : Measure (JointProposalSeed d m) :=
  (coinArrayLaw m).prod (fixedGaussianLaw d m)

instance (d m : ℕ) : IsProbabilityMeasure (jointProposalLaw d m) := by
  unfold jointProposalLaw
  infer_instance

/-- Literal proposal on separated coin and Gaussian coordinates. -/
def jointProposal (d m : ℕ) (f : ℝ → E d → E d) (eta alpha t : ℝ)
    (gamma : ℝ → E d) (q : JointProposalSeed d m) : E d :=
  fixedCoinProposal d m f eta alpha t gamma q.1 q.2

lemma measurable_jointProposal (d m : ℕ) (f : ℝ → E d → E d)
    (hf : Measurable (Function.uncurry f)) (eta alpha t : ℝ)
    (gamma : ℝ → E d) (hg : Measurable gamma) :
    Measurable (jointProposal d m f eta alpha t gamma) := by
  exact (measurable_skeleton_pair f hf eta alpha gamma hg m
    (fun _ : JointProposalSeed d m => t) (fun q => q.2.2)
    (fun q i => (q.1 i, q.2.1 i)) measurable_const measurable_snd.snd
    (Measurable.of_eval fun i =>
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd.fst))).fst

/-- Integrating the fixed-coin law over the actual independent time coins.
The stronger joint statement also proves independence of the endpoint and coins. -/
theorem jointCoinProposal_preserving (d m : ℕ) (f : ℝ → E d → E d)
    (hf : Measurable (Function.uncurry f)) {eta alpha : ℝ}
    (heta : 0 < eta) (halpha : 0 ≤ alpha) (t : ℝ) (ht : 0 ≤ t)
    (gamma : ℝ → E d) (hg : Measurable gamma) :
    MeasurePreserving
      (fun q : JointProposalSeed d m => (q.1, jointProposal d m f eta alpha t gamma q))
      (jointProposalLaw d m)
      ((coinArrayLaw m).prod (referenceLaw d eta alpha gamma 0 t (gamma 0))) := by
  exact (MeasurePreserving.id (coinArrayLaw m)).skew_product
    (measurable_jointProposal d m f hf eta alpha t gamma hg)
    (Filter.Eventually.of_forall fun c =>
      (fixedCoinProposal_preserving d m f hf heta halpha t ht gamma hg c).map_eq)

/-- Unconditional reference endpoint law in separated joint-seed coordinates. -/
theorem jointProposal_preserving (d m : ℕ) (f : ℝ → E d → E d)
    (hf : Measurable (Function.uncurry f)) {eta alpha : ℝ}
    (heta : 0 < eta) (halpha : 0 ≤ alpha) (t : ℝ) (ht : 0 ≤ t)
    (gamma : ℝ → E d) (hg : Measurable gamma) :
    MeasurePreserving (jointProposal d m f eta alpha t gamma)
      (jointProposalLaw d m) (referenceLaw d eta alpha gamma 0 t (gamma 0)) := by
  exact (measurePreserving_snd
    (μ := coinArrayLaw m) (ν := referenceLaw d eta alpha gamma 0 t (gamma 0))).comp
      (jointCoinProposal_preserving d m f hf heta halpha t ht gamma hg)

/-- Drop the unused acceptance/fallback coordinates and separate each time coin
from its independent skeleton Gaussian. No random coordinates are replaced. -/
def seedToJointProposal (d m : ℕ) (q : Seed d m) : JointProposalSeed d m :=
  ((fun i => (q.1 i).1), ((fun i => (q.1 i).2), q.2.1))

/-- The literal sampler seed maps to the separated independent product law. -/
theorem seedToJointProposal_preserving (d m : ℕ) :
    MeasurePreserving (seedToJointProposal d m) (seedLaw d m) (jointProposalLaw d m) := by
  let G := stdGaussian (E d)
  let C := coinArrayLaw m
  let A := Measure.pi fun _ : Fin m => G
  let R := gaussianCoinLaw.prod G
  let S := Measure.pi fun _ : Fin m => gaussianCoinLaw.prod G
  have hdrop := (MeasurePreserving.id S).prod
    (measurePreserving_fst (μ := G) (ν := R))
  have hsep := (measurePreserving_arrowProdEquivProdArrow GaussianCoinSeed (E d) (Fin m)
    (fun _ => gaussianCoinLaw) (fun _ => G)).prod (MeasurePreserving.id G)
  have hassoc := measurePreserving_prodAssoc C A G
  convert hassoc.comp (hsep.comp hdrop) using 1
  all_goals rfl

/-- Reference proposal read directly from the actual full `OneCoin.Seed`. -/
def proposalEndpoint (d m : ℕ) (f : ℝ → E d → E d) (eta alpha t : ℝ)
    (gamma : ℝ → E d) (q : Seed d m) : E d :=
  (skeleton d f eta alpha gamma q.2.1 t (List.ofFn q.1)).1

lemma proposalEndpoint_eq_jointProposal (d m : ℕ) (f : ℝ → E d → E d)
    (eta alpha t : ℝ) (gamma : ℝ → E d) (q : Seed d m) :
    proposalEndpoint d m f eta alpha t gamma q =
      jointProposal d m f eta alpha t gamma (seedToJointProposal d m q) := by
  rfl

/-- Actual joint-seed physical proposal endpoint law. This is the unconditional
law under `OneCoin.seedLaw`, including the unused independent acceptance and
fallback coordinates. It is not the accepted-output law. -/
theorem proposalEndpoint_preserving (d m : ℕ) (f : ℝ → E d → E d)
    (hf : Measurable (Function.uncurry f)) {eta alpha : ℝ}
    (heta : 0 < eta) (halpha : 0 ≤ alpha) (t : ℝ) (ht : 0 ≤ t)
    (gamma : ℝ → E d) (hg : Measurable gamma) :
    MeasurePreserving (proposalEndpoint d m f eta alpha t gamma)
      (seedLaw d m) (referenceLaw d eta alpha gamma 0 t (gamma 0)) := by
  exact (jointProposal_preserving d m f hf heta halpha t ht gamma hg).comp
    (seedToJointProposal_preserving d m)

/-- Pushforward equality for the literal physical-time skeleton endpoint. -/
theorem map_seedLaw_proposalEndpoint (d m : ℕ) (f : ℝ → E d → E d)
    (hf : Measurable (Function.uncurry f)) {eta alpha : ℝ}
    (heta : 0 < eta) (halpha : 0 ≤ alpha) (t : ℝ) (ht : 0 ≤ t)
    (gamma : ℝ → E d) (hg : Measurable gamma) :
    (seedLaw d m).map (fun q =>
      (skeleton d f eta alpha gamma q.2.1 t (List.ofFn q.1)).1) =
        referenceLaw d eta alpha gamma 0 t (gamma 0) :=
  (proposalEndpoint_preserving d m f hf heta halpha t ht gamma hg).map_eq

end SqrtDiffusion.Simulation.PhysicalTime
