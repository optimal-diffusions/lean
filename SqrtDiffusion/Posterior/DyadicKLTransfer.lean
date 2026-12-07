import SqrtDiffusion.Posterior.ChannelPosteriorKL
import SqrtDiffusion.Tests.EqualTimeJeffreys

/-!
# Forward KL under a same-time displacement (manuscript `lem:forward-kl-transfer`)

For `S = ν_{s,z}`, `B = ν_{u,x}`, `P = ν_{u,x+Δ}`, `v = e^{u-s}` and `Y = e^s X_0`,
`KL(S‖P) = KL(S‖B) + vΔ·(E_P Y - E_S Y) - KL(P‖B) ≤ KL(S‖B) + vΔ·(E_P Y - E_S Y)`.

The proof combines the spatial three-point identity `Posterior.toReal_klDiv_posterior_spatial_threepoint`
with the exact equal-time Jeffreys identity `Tests.toReal_jeffreys_equalTime`
(`KL(B‖P) + KL(P‖B) = Δ·(m_P - m_B)`); all divergences are finite
(`Posterior.klDiv_posterior_pair_ne_top`).
-/

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Posterior

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The mean of the fixed variable `Y = e^s X_0` under a posterior (the manuscript's `E Y`). -/
def posteriorSignalMean (s : ℝ) (u : ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  ∫ y, Real.exp s • y ∂Channel.posterior prior u x

/-- The normalized posterior mean is `v` times the mean of the fixed variable `Y = e^s X_0`. -/
theorem posteriorMean_eq_exp_smul_signalMean (s u : ℝ) (x : EuclideanSpace ℝ ι) :
    Channel.posteriorMean prior u x = Real.exp (u - s) • posteriorSignalMean prior s u x := by
  unfold posteriorSignalMean
  rw [integral_smul, Channel.posteriorMean_eq_smul_integral, smul_smul,
    ← Real.exp_add]
  congr 2
  ring

theorem posteriorSignalMean_start (s : ℝ) (z : EuclideanSpace ℝ ι) :
    posteriorSignalMean prior s s z = Channel.posteriorMean prior s z := by
  rw [posteriorMean_eq_exp_smul_signalMean prior s s z]
  simp

/-- **`lem:forward-kl-transfer`**: the exact identity. -/
theorem forwardKL_transfer_eq (s u : ℝ) (z x Δ : EuclideanSpace ℝ ι) :
    (klDiv (Channel.posterior prior s z) (Channel.posterior prior u (x + Δ))).toReal =
      (klDiv (Channel.posterior prior s z) (Channel.posterior prior u x)).toReal +
        Real.exp (u - s) * ⟪Δ, posteriorSignalMean prior s u (x + Δ) -
          posteriorSignalMean prior s s z⟫ -
        (klDiv (Channel.posterior prior u (x + Δ)) (Channel.posterior prior u x)).toReal := by
  have h1 := toReal_klDiv_posterior_spatial_threepoint prior s u z x Δ
  have h0 := toReal_klDiv_posterior_spatial_threepoint prior u u x x Δ
  simp only [sub_self, Real.exp_zero, one_smul, inner_zero_right, klDiv_self,
    ENNReal.toReal_zero, zero_add] at h0
  have hJ := Tests.toReal_jeffreys_equalTime prior u x (x + Δ)
  rw [jeffreysDiv, ENNReal.toReal_add (klDiv_posterior_pair_ne_top prior u u x (x + Δ))
    (klDiv_posterior_pair_ne_top prior u u (x + Δ) x)] at hJ
  have hdiff : x - (x + Δ) = -Δ := by abel
  rw [hdiff, show Channel.posteriorMean prior u x - Channel.posteriorMean prior u (x + Δ) =
    -(Channel.posteriorMean prior u (x + Δ) - Channel.posteriorMean prior u x) by abel,
    inner_neg_neg] at hJ
  have hm : Real.exp (u - s) • posteriorSignalMean prior s u (x + Δ) =
      Channel.posteriorMean prior u (x + Δ) :=
    (posteriorMean_eq_exp_smul_signalMean prior s u (x + Δ)).symm
  have hs := posteriorSignalMean_start prior s z
  have hP : Real.exp (u - s) * ⟪Δ, posteriorSignalMean prior s u (x + Δ)⟫ =
      ⟪Δ, Channel.posteriorMean prior u (x + Δ)⟫ := by
    rw [← inner_smul_right, hm]
  rw [inner_sub_right, mul_sub, hP, hs]
  simp only [inner_sub_right, inner_smul_right] at h1 hJ
  linarith

/-- **`lem:forward-kl-transfer`**: the inequality used in the certificates. -/
theorem forwardKL_transfer_le (s u : ℝ) (z x Δ : EuclideanSpace ℝ ι) :
    (klDiv (Channel.posterior prior s z) (Channel.posterior prior u (x + Δ))).toReal ≤
      (klDiv (Channel.posterior prior s z) (Channel.posterior prior u x)).toReal +
        Real.exp (u - s) * ⟪Δ, posteriorSignalMean prior s u (x + Δ) -
          posteriorSignalMean prior s s z⟫ := by
  rw [forwardKL_transfer_eq prior s u z x Δ]
  have := ENNReal.toReal_nonneg (a := klDiv (Channel.posterior prior u (x + Δ))
    (Channel.posterior prior u x))
  linarith

end SqrtDiffusion.Posterior
