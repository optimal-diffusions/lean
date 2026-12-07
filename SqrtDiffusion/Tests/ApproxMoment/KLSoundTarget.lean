import SqrtDiffusion.Tests.ApproxMoment.KLTest
import SqrtDiffusion.Posterior.DyadicKLCertificate

/-! # `S*_KL` of the statistic is the dyadic quadrature of `lem:dyadic-kl-certificate`

Bridge between the target `Tests.approxKLTarget` of the forward KL statistic (`KLTest.lean`) and
`Posterior.klQuadratureSum` (`DyadicKLComparison.lean`), and the comparison
`KL(ν_0‖ν_{J+1}) - e_low ≤ S*_KL ≤ 2 KL(ν_0‖ν_{J+1}) + e_up` (`dyadic_kl_certificate_exp`) in the
notation of the statistic.  The KL is between the posteriors at the computed Euler points
(`z`, `z_+ = z + (v_+ - 1) m̂`), the cache `m̂` being arbitrary with `‖m̂ - m_s(z)‖² ≤ d₁`.
See `docs/implementation/T5-v3-kl-sound.md`.
-/

noncomputable section
open MeasureTheory InformationTheory
open scoped RealInnerProductSpace

namespace SqrtDiffusion.Tests

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-! ### Dictionary between the two formulations of the quadrature -/

theorem approxKLTheta_eq_klNode (J j : ℕ) : approxKLTheta J j = Posterior.klNode J j := by
  unfold approxKLTheta Posterior.klNode
  by_cases h0 : j = 0
  · subst h0; simp
  · simp [h0]

theorem approxKLScale_eq_klScale (vp : ℝ) (J j : ℕ) :
    approxKLScale vp J j = Posterior.klScale vp (Posterior.klNode J j) := by
  unfold approxKLScale Posterior.klScale
  rw [approxKLTheta_eq_klNode]

theorem approxKLWeight_succ_eq_klWidth (J i : ℕ) (hi : i ≤ J) :
    approxKLWeight J (i + 1) = Posterior.klWidth J i := by
  unfold approxKLWeight Posterior.klWidth Posterior.klNode
  by_cases h1 : i + 1 ≤ J
  · have h2 : i ≤ J := by omega
    simp only [Nat.succ_ne_zero, ite_false, h1, ite_true, h2]
    have : (1 / 2 : ℝ) ^ i = 2 * (1 / 2 : ℝ) ^ (i + 1) := by rw [pow_succ]; ring
    rw [this]; ring
  · have hiJ : i = J := by omega
    subst hiJ
    simp [h1]

/-- The scalar `g_j` of the statistic is `klG` at the node `θ_j` (`eq:kl-quadrature-scalars`). -/
theorem approxKLScalar_eq_klG {vp : ℝ} (hvp : 1 ≤ vp) (s : ℝ) (J : ℕ) (z cache : EuclideanSpace ℝ ι)
    (j : ℕ) (hj : j < J + 2) :
    approxKLScalar prior s vp J z cache ⟨j, hj⟩ =
      Posterior.klG prior s z cache vp (Posterior.klNode J j) := by
  have hθ : 0 ≤ Posterior.klNode J j := by rw [← approxKLTheta_eq_klNode]; exact (approxKLTheta_mem J j).1
  rw [Posterior.klG_eq_formula (prior := prior) (s := s) (z := z) (mhat := cache) hvp hθ]
  unfold approxKLScalar
  rw [approxKLScale_eq_klScale vp J j, approxKLScale_zero]
  unfold cachedResidual
  ring

/-- **`S*_KL` is the dyadic quadrature**: `Σ_{j=1}^{J+1} w_j g_j` of the statistic is
`Posterior.klQuadratureSum`. -/
theorem approxKLTarget_eq_klQuadratureSum {vp : ℝ} (hvp : 1 ≤ vp) (s : ℝ) (J : ℕ)
    (z cache : EuclideanSpace ℝ ι) :
    approxKLTarget prior s vp J z cache = Posterior.klQuadratureSum prior s z cache vp J := by
  unfold approxKLTarget Posterior.klQuadratureSum
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, approxKLWeight_zero, zero_mul, zero_add]
  rw [← Fin.sum_univ_eq_sum_range (fun i => Posterior.klWidth J i *
    Posterior.klG prior s z cache vp (Posterior.klNode J (i + 1))) (J + 1)]
  apply Finset.sum_congr rfl
  intro i _
  have hi : (i : ℕ) + 1 < J + 2 := by omega
  rw [Fin.val_succ, approxKLWeight_succ_eq_klWidth J i (by omega)]
  congr 1
  exact approxKLScalar_eq_klG prior hvp s J z cache (i + 1) hi

/-- The forward KL `KL(ν_{s,z} ‖ ν_{s+3h,z_+})` between the posteriors at the starting point and at the
computed Euler point `z_+ = z + (e^{3h} - 1) m̂^{cache}`, as a real number. -/
def approxKLForward (s h : ℝ) (z cache : EuclideanSpace ℝ ι) : ℝ :=
  (klDiv (Channel.posterior prior s z)
    (Channel.posterior prior (s + 3 * h) (cachedEulerPoint z cache (Real.exp (3 * h))))).toReal

/-- `K_H = C(K₀+d₁)/c + d₁/2` of `dyadic_kl_certificate`. -/
def klDyadicK (κ K0 d1 : ℝ) : ℝ :=
  Posterior.forwardMomentsConst κ * (K0 + d1) / Posterior.forwardMomentsExp κ + d1 / 2

/-- The lower quadrature error `18 h² K_H`. -/
def klDyadicLower (κ K0 d1 h : ℝ) : ℝ := 18 * h ^ 2 * klDyadicK κ K0 d1

/-- The upper quadrature error `54 h² K_H + 2^{-J} h (6 K_H + 9 T₀)`, `T₀ = 2K₀/κ + 2d₁`. -/
def klDyadicUpper (κ K0 d1 h : ℝ) (J : ℕ) : ℝ :=
  54 * h ^ 2 * klDyadicK κ K0 d1 +
    (1 / 2 : ℝ) ^ J * h * (6 * klDyadicK κ K0 d1 + 9 * (2 * K0 / κ + 2 * d1))

/-- **`lem:dyadic-kl-certificate` for the target of the statistic** (`eq:dyadic-kl-comparison`):
`KL(ν_{s,z}‖ν_{s+3h,z_+}) - 18h²K_H ≤ S*_KL ≤ 2KL(ν_{s,z}‖ν_{s+3h,z_+}) + 54h²K_H + 2^{-J}h(6K_H + 9T₀)`,
for the computed Euler point `z_+ = z + (e^{3h}-1) m̂` and any cache with `‖m̂ - m_s(z)‖² ≤ d₁`. -/
theorem approxKLTarget_certificate {s h κ K0 d1 : ℝ} {z cache : EuclideanSpace ℝ ι} (hκ : 0 < κ)
    (hK0 : 0 ≤ K0) (hm : Posterior.PosteriorExpMoment prior s z κ K0)
    (hcache : ‖cache - Channel.posteriorMean prior s z‖ ^ 2 ≤ d1) (hh0 : 0 ≤ h)
    (h3 : 3 * h ≤ Posterior.forwardMomentsTauStar κ) (J : ℕ) (hJ : 1 ≤ J) :
    approxKLForward prior s h z cache - klDyadicLower κ K0 d1 h ≤
        approxKLTarget prior s (Real.exp (3 * h)) J z cache ∧
      approxKLTarget prior s (Real.exp (3 * h)) J z cache ≤
        2 * approxKLForward prior s h z cache + klDyadicUpper κ K0 d1 h J := by
  rw [approxKLTarget_eq_klQuadratureSum prior (Real.one_le_exp (by linarith)) s J z cache]
  unfold approxKLForward klDyadicLower klDyadicUpper klDyadicK
  obtain ⟨h1, h2⟩ := Posterior.dyadic_kl_certificate_exp prior hκ hK0 hm hcache hh0 h3 J hJ
  exact ⟨h1, by linarith⟩

end SqrtDiffusion.Tests
