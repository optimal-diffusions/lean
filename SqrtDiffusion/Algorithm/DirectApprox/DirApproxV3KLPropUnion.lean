import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLPropKL

/-!
# `main_upper_v3` with the forward KL program: the total false acceptance probability and the good-set transfer

Combines the slice-wise union bound over the second moment slots (`dirKL_union_flag_le_slots`) with the global bound of the forward
KL test (`dirKL_klFlag_measure_le`):

* `dirKL_union_total_le`: `(μ ⊗ ν)((⋃_σ reach σ ∩ flag σ) ∪ klFlag) ≤ μ(univ) · (∑_σ δ_σ + exp(−9J_cov/32))`;
* `dirKL_positiveTested_of_notMem_union`: outside the two events, at a history at which the tests of round `k` accepted with their side
  conditions, `PositiveTrajectoryTestedExp` holds at the executed auxiliary points.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory Set InformationTheory
open scoped RealInnerProductSpace ENNReal BigOperators

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Algorithm.Execution
universe u

section Total

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (k : DirKLConsts) (Ec k0 : ℝ)
variable {prior P k}

include hJ in
/-- **Total false acceptance probability** of the coarse step with the forward KL stage: the second moment slots and the forward KL
test. -/
theorem dirKL_union_total_le (hGs : DirKLMomGuards P k k.cs k.Ks) (hGf : DirKLMomGuards P k k.cf k.Kf)
    (hscore : Measurable (Function.uncurry score)) (hh : 0 ≤ h) (h3 : 3 * h ≤ Real.log 2)
    (c0 C0 rate D L η δ : ℝ)
    (hah : 0 < P.a) (hc0 : 0 < c0) (hD : 1 ≤ D) (hrate : 0 ≤ rate) (hK0 : 1 ≤ C0 * D) (hL : 1 ≤ L)
    (hLD : L ≤ D) (hδ : 0 < δ)
    (hB : 8 * (Tests.approxKLReplicaBudget (Real.exp (3 * h)) P.a P.J c0 C0 rate D 2 L) ^ 2 ≤ δ ^ 2)
    (hdy : ∀ z, dirKLKLLoc prior P s h score c0 C0 rate D L z →
      Tests.approxKLTarget prior s (Real.exp (3 * h)) P.J z (dirApproxV3Cache score s z) ≤
        P.κmix * P.ℓmix + η + δ → dirKLKLConclusion prior s h score k0 z)
    (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ] :
    (μ.prod (dirApproxV3KLSeedLaw P ι))
        ((⋃ σ, dirApproxV3KLReach P hJ s h score σ ∩
          dirKLFlag prior P hJ s h score Ec (dirKLSide prior P hJ s h score k Ec) σ) ∪
          dirKLKLFlag prior P s h score k0 (dirKLKLSide prior P s h score c0 C0 rate D L η)) ≤
      μ univ * (∑ σ, dirKLStageBudget P k σ + ENNReal.ofReal (Real.exp (-(9 * (P.Jcov : ℝ) / 32)))) := by
  refine (measure_union_le _ _).trans ?_
  rw [mul_add]
  exact add_le_add (dirKL_union_flag_le_slots hJ s h score Ec hGs hGf hscore hh h3 μ)
    (dirKL_klFlag_measure_le s h score hscore hh h3 c0 C0 rate D L η δ k0 hah hc0 hD hrate hK0 hL hLD hδ hB hdy μ)

/-- **The transfer outside the false acceptance events.**  At `q = (z, f)` outside the union of the second moment flags and outside the
forward KL flag, with all tests of round `k` (cache side condition, starting, every Euler point, auxiliary) reached and accepted, the forward
KL test accepted, and the side conditions holding: `PositiveTrajectoryTestedExp` at the executed auxiliary points. -/
theorem dirKL_positiveTested_of_notMem_union (θ : ℝ) (q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι) (kk : Fin P.K)
    (side : DirApproxV3KLSlot P → Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι))
    (klSide : Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι))
    (hq : q ∉ ⋃ σ, dirApproxV3KLReach P hJ s h score σ ∩ dirKLFlag prior P hJ s h score Ec side σ)
    (hqKL : q ∉ dirKLKLFlag prior P s h score k0 klSide)
    (hreach : ∀ σ, DirKLSlots P kk σ → q ∈ dirApproxV3KLReach P hJ s h score σ)
    (hacc : ∀ σ, DirKLSlots P kk σ → q ∈ dirApproxV3KLDecisionSet P hJ s h score σ)
    (hside : ∀ σ, DirKLSlots P kk σ → q ∈ side σ)
    (hKLacc : dirApproxV3KLVKLDecision P s h score q.1 (dirApproxV3KLToSeeds q.2) = true) (hKLside : q ∈ klSide)
    (hh : 0 ≤ h) (h3 : 3 * h ≤ Real.log 2)
    (r Lc D Q δ rate : ℝ)
    (hexp_start : PosteriorExpMoment prior s q.1 θ D)
    (hexp_tested : ∀ p : HullIndex P.J, PosteriorExpMoment prior (s + 3 * h)
      (dirApproxV3VAuxPoint P hJ s h score q.1 (dirApproxV3KLToSeeds q.2).toV3 kk p) θ D)
    (hshift : ∀ p : HullIndex P.J, ‖dirCertAuxShift P.J h P.Cstar P.ρ
      (coarseCoefficient hJ (dirApproxV3VRoundData P hJ s h score q.1 (dirApproxV3KLToSeeds q.2).toV3 kk)) p‖ ≤ r)
    (hr : 0 ≤ r)
    (hLc : 0 < Lc) (hcov : 44 * (P.κmom * P.L) ≤ Lc) (hD : 1 ≤ D)
    (hQ0 : 0 ≤ Q) (hQ : Q ≤ trajKLThreshold) (hδ : (Real.exp (3 * h) - 1) * Ec + r ≤ δ)
    (hrate : k0 + 6 * r * Real.sqrt (11 * (P.κmom * P.L)) + 2 * r * Ec ≤ rate)
    (hsum : 2 * (P.J : ℝ) ^ 2 * rate ≤ Q) :
    PositiveTrajectoryTestedExp prior θ s q.1 (hullTestedTime s h)
      (fun p => dirApproxV3VAuxPoint P hJ s h score q.1 (dirApproxV3KLToSeeds q.2).toV3 kk p) Lc D Q δ :=
  dirKL_positiveTested_of_good prior P hJ s h score Ec k0 side klSide θ q kk hacc hside
    (fun σ hσ hf => hq (Set.mem_iUnion.mpr ⟨σ, hreach σ hσ, hf⟩)) hKLacc hKLside hqKL hh h3 r Lc D Q δ rate
    hexp_start hexp_tested hshift hr hLc hcov hD hQ0 hQ hδ hrate hsum

end Total

end SqrtDiffusion.Algorithm.DirectApprox
