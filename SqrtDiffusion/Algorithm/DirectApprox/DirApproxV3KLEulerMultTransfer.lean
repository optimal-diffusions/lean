import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLEulerMultMoments
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLCompTransfer

/-!
# Completeness (iii), the intermediate Euler points with the multiplicative `lem:kl-euler-moments`

`docs/implementation/T5-v3-euler-mult.md`.  Drop-in replacements of `klEulerFamily_of_tests`, `compEulerFamilyBound`, `compTransfer_hAE_family`
(`DirApproxV3KLSound`, `DirApproxV3KLCompTransfer`) whose family bound is the multiplicative `klEulerMultBound` (`DirApproxV3KLEulerMultMoments`):

* `klEulerFamily_of_tests_mult`: the second moments at every `θ ∈ [0, 1]` from the accepted starting covariance and look-ahead second moment tests and the forward KL certificate;
* `compEulerFamilyBoundMult κ K₀ h L ε = e^ε (e^{γ̄ R*(L)} L + L)`, `γ̄ = (e^{3h} - 1)²/2`;
* `compTransfer_hAE_family_mult`: the bound on `|A|_F` at every computed Euler quadrature point (hypothesis `hAE` of the assembly).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
open MeasureTheory InformationTheory
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Tests SqrtDiffusion.Algorithm.Execution

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The multiplicative bound of `lem:kl-euler-moments` at the Euler look-ahead factor `e^{3h}`:
`e^ε (e^{γ̄ R*(L)} L + L)`, `γ̄ = (e^{3h} - 1)²/2`, `R*(L) = (4/c) max{0, B + log(4/(cL))}`, `c = forwardMomentsExp κ`, `B = forwardMomentsConst κ · K₀`. -/
def compEulerFamilyBoundMult (κ K0 h L ε : ℝ) : ℝ :=
  klEulerMultBound κ K0 (Real.exp (3 * h)) L ε

theorem compEulerFamilyBoundMult_eq (κ K0 h L ε : ℝ) :
    compEulerFamilyBoundMult κ K0 h L ε =
      Real.exp ε * (Real.exp ((Real.exp (3 * h) - 1) ^ 2 / 2 * klEulerRstar κ K0 L) * L + L) := rfl

/-- **The intermediate Euler points from the accepted tests, multiplicative form** (`lem:kl-euler-moments`, exact cache `m_s(z)`): `klEulerFamily_of_tests` with the bound
`compEulerFamilyBoundMult` and without `hs2`. -/
theorem klEulerFamily_of_tests_mult {s h κ K0 L ε : ℝ} {z : EuclideanSpace ℝ ι} (hκ : 0 < κ) (hK0 : 0 ≤ K0)
    (hm : PosteriorExpMoment prior s z κ K0) (hh0 : 0 ≤ h) (h3 : 3 * h ≤ forwardMomentsTauStar κ)
    (hL : 0 < L)
    (hstart : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ L)
    (hlook : Tests.approxMomTarget prior s (Real.exp (3 * h)) (Channel.posteriorMean prior s z)
      (Tests.cachedEulerPoint z (Channel.posteriorMean prior s z) (Real.exp (3 * h))) ≤ L)
    (hKL : Tests.approxKLForward prior s h z (Channel.posteriorMean prior s z) ≤ ε)
    (hs1 : (Real.exp (3 * h) - 1) ^ 2 / 2 ≤ forwardMomentsExp κ / 2)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    Real.sqrt (frobeniusSq (Tests.testedSecondMomentMatrix prior s (klScale (Real.exp (3 * h)) θ) z
        (Tests.cachedEulerPoint z (Channel.posteriorMean prior s z) (klScale (Real.exp (3 * h)) θ)))) ≤
      compEulerFamilyBoundMult κ K0 h L ε := by
  have hvp1 : 1 ≤ Real.exp (3 * h) := Real.one_le_exp (by linarith)
  have hvp2 : Real.exp (3 * h) ≤ 1 + min (κ / 2) 1 := exp_le_of_le_forwardMomentsTauStar hκ h3
  have h0 : Real.sqrt (frobeniusSq (Tests.testedSecondMomentMatrix prior s 1 z z)) ≤ L := by
    rw [testedSecondMomentMatrix_start]; exact hstart
  have h1 : Real.sqrt (frobeniusSq (Tests.testedSecondMomentMatrix prior s (Real.exp (3 * h)) z
      (Tests.cachedEulerPoint z (Channel.posteriorMean prior s z) (Real.exp (3 * h))))) ≤ L := hlook
  have hKL' : (klDiv (Channel.posterior prior s z) (Channel.posterior prior (s + Real.log (Real.exp (3 * h)))
      (Tests.cachedEulerPoint z (Channel.posteriorMean prior s z) (Real.exp (3 * h))))).toReal ≤ ε := by
    rw [Real.log_exp]; exact hKL
  exact kl_euler_moments_mult prior hκ hK0 hm hvp1 hvp2 hL h0 h1 hKL' hs1 hθ0 hθ1

/-- **The second moments at every Euler quadrature point, multiplicative form** (the hypothesis `hAE` of the assembly): `compTransfer_hAE_family` with
`B' = compEulerFamilyBoundMult κ K₀ h B_x ε = e^ε (e^{γ̄R*} B_x + B_x)` (so `B' ≲ B_x` when `γ̄ R* ≲ 1`), `0 < B_x`, and without `hs2`. -/
theorem compTransfer_hAE_family_mult {s h κ K0 Bx ε E c K R : ℝ} {z cache : EuclideanSpace ℝ ι}
    (hκ : 0 < κ) (hK0 : 0 ≤ K0) (hm : PosteriorExpMoment prior s z κ K0) (hh0 : 0 ≤ h)
    (h3 : 3 * h ≤ forwardMomentsTauStar κ) (hBx : 0 < Bx)
    (hstart : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ Bx)
    (hlook : approxMomTarget prior s (Real.exp (3 * h)) (Channel.posteriorMean prior s z)
      (cachedEulerPoint z (Channel.posteriorMean prior s z) (Real.exp (3 * h))) ≤ Bx)
    (hKL : approxKLForward prior s h z (Channel.posteriorMean prior s z) ≤ ε)
    (hs1 : (Real.exp (3 * h) - 1) ^ 2 / 2 ≤ forwardMomentsExp κ / 2)
    (hE : 0 ≤ E) (hcache : ‖cache - Channel.posteriorMean prior s z‖ ≤ E)
    (hc : c ≤ forwardMomentsExp κ) (hK : forwardMomentsConst κ * K0 ≤ K)
    (hnum : CompShiftNum c K R (6 * h * E)) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    approxMomTarget prior s (klScale (Real.exp (3 * h)) θ) cache
        (cachedEulerPoint z cache (klScale (Real.exp (3 * h)) θ)) ≤
      3 * max 1 (4 * compEulerFamilyBoundMult κ K0 h Bx ε) +
        (Real.sqrt (compEulerFamilyBoundMult κ K0 h Bx ε) +
          3 * max 1 (4 * compEulerFamilyBoundMult κ K0 h Bx ε) * (6 * h * E) + E) ^ 2 := by
  have hupper : 3 * h ≤ Real.log 2 := h3.trans (forwardMomentsTauStar_le_log_two hκ)
  obtain ⟨hvp1, hvp2, -, -, -⟩ := exp_three_mul_scale_bounds h hh0 hupper
  have hv1 := one_le_klScale hvp1 hθ0
  have hvle := klScale_le hvp1 hθ1
  have hv2 : klScale (Real.exp (3 * h)) θ ≤ 2 := hvle.trans hvp2
  have hv2' : klScale (Real.exp (3 * h)) θ ≤ 1 + min (κ / 2) 1 :=
    hvle.trans (exp_le_of_le_forwardMomentsTauStar hκ h3)
  have hfam := klEulerFamily_of_tests_mult prior hκ hK0 hm hh0 h3 hBx hstart hlook hKL hs1 hθ0 hθ1
  have hA : approxMomTarget prior s (klScale (Real.exp (3 * h)) θ) (Channel.posteriorMean prior s z)
      (cachedEulerPoint z (Channel.posteriorMean prior s z) (klScale (Real.exp (3 * h)) θ)) ≤
      compEulerFamilyBoundMult κ K0 h Bx ε := hfam
  have hexp := dirCert_expMoment_weaken prior (compTransfer_expMoment_euler prior hκ hK0 hm hv1 hv2') hc hK
  exact compTransfer_target_le prior hv1 hv2 hcache hnum
    (compTransfer_euler_displacement prior hh0 hupper hv1 hvle hE hcache) hexp hA

end SqrtDiffusion.Algorithm.DirectApprox
