import SqrtDiffusion.ExpG.Predictor.RhoJ.RhoGood
import SqrtDiffusion.ExpG.Posterior.ExpMomentJensen
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxDomGood
import SqrtDiffusion.Posterior.ForwardMomentsPreserving

/-! # From moment constants `(θ, K)` to the record at exponent `ϑ` and level `16 d₁` (Jensen)

The exponent-generic chain (`ExpG.RhoGood ϑ`) has the level `16 d₁`.  A generic record
`RhoJ.RhoGoodG … κ` with exponent `κ.θ` and level `κ.K ≥ 16 d₁` gives `ExpG.RhoGood ϑ` for every
`ϑ ≤ κ.θ · 16 d₁/κ.K` (Jensen: divide exponent and level by `κ.K/(16 d₁)`).  The two instances of the
moments of `lem:forward-posterior-moments` and of the exponent-preserving lemma are given. -/
noncomputable section
open MeasureTheory InformationTheory
open scoped ENNReal
namespace SqrtDiffusion.Posterior

variable {ι : Type*} [Fintype ι]
variable {prior : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure prior]

/-- A moment bound `(θ, K)` with `K ≥ M > 0` gives `(ϑ, M)` for every `0 ≤ ϑ ≤ θ M/K`. -/
theorem PosteriorExpMoment.to_level {u : ℝ} {x : EuclideanSpace ℝ ι} {θ K M ϑ : ℝ}
    (h : PosteriorExpMoment prior u x θ K) (hθ : 0 ≤ θ) (hM : 0 < M) (hMK : M ≤ K)
    (hϑ : ϑ ≤ θ * M / K) : PosteriorExpMoment prior u x ϑ M := by
  have hK : 0 < K := lt_of_lt_of_le hM hMK
  have hν : 1 ≤ K / M := by rw [le_div_iff₀ hM]; linarith
  have hj := h.jensen_scale hθ hν
  have e1 : K / (K / M) = M := by field_simp
  have e2 : θ / (K / M) = θ * M / K := by field_simp
  rw [e1, e2] at hj
  exact hj.mono_exponent hϑ

end SqrtDiffusion.Posterior

namespace SqrtDiffusion.RhoJ
open SqrtDiffusion.Posterior SqrtDiffusion.Predictor SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Parameters
open SqrtDiffusion.RhoJ.ExpG

variable {ι : Type*} [Fintype ι]
variable {prior : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure prior]
variable {J : ℕ} {cρ : ℝ} [RhoJOK J cρ] {hJ : 2 ≤ J} {s h Cstar : ℝ} {z : EuclideanSpace ℝ ι} {m : ℕ}

/-- **The generic record at the moment constants `κ` gives the exponent-generic record at `ϑ`.** -/
theorem RhoGoodG.toExpG {κ : RhoGoodConsts} {ϑ eps L b d1 : ℝ}
    (hg : RhoGoodG cρ prior hJ s h Cstar κ z m)
    (hθκ : 0 ≤ κ.θ) (hd1 : 0 < d1) (hK : 16 * d1 ≤ κ.K)
    (hϑ0 : 0 < ϑ) (hϑ : ϑ ≤ κ.θ * (16 * d1) / κ.K) (hϑ32 : ϑ ≤ 1 / 32)
    (hLc : κ.Lc ≤ 12 * L) (hMe : κ.Me ≤ 3 * L) (hjc : κ.jc ≤ 2 / b)
    (hAa : κ.Aa ≤ 3 * L) (hAb : κ.Ab ≤ 3 * L) (hAm : κ.Am ≤ 3 * L) :
    ExpG.RhoGood ϑ cρ prior hJ s h Cstar eps L b d1 z m := by
  have hM : (0:ℝ) < 16 * d1 := by linarith
  refine ⟨hg.exp_start.to_level hθκ hM hK hϑ, hg.exp_euler.to_level hθκ hM hK hϑ,
    hg.cov_start.trans hLc, hg.cov_euler.trans hLc, hg.mean_euler.trans hMe,
    hg.kl_euler.trans (ENNReal.ofReal_le_ofReal hjc), ?_, hϑ0, hϑ32⟩
  intro k hk a
  obtain ⟨⟨c1, c2, c3⟩, hmo⟩ := hg.aux k hk a
  exact ⟨⟨c1.trans hAa, c2.trans hAb, c3.trans hAm⟩, hmo.to_level hθκ hM hK hϑ⟩

/-- **The instance `ϑ = 1/32` is the existing record**: `ExpG.RhoGood (1/32)` is `RhoJ.RhoGood` (the bridge to the
existing statements). -/
theorem _root_.SqrtDiffusion.RhoJ.ExpG.RhoGood.toRhoGood {eps L b d1 : ℝ}
    (hg : ExpG.RhoGood (1 / 32) cρ prior hJ s h Cstar eps L b d1 z m) :
    RhoGood cρ prior hJ s h Cstar eps L b d1 z m :=
  ⟨hg.exp_start, hg.exp_euler, hg.cov_start, hg.cov_euler, hg.mean_euler, hg.kl_euler, hg.aux⟩

theorem RhoGood.toExpG {eps L b d1 : ℝ} (hg : RhoGood cρ prior hJ s h Cstar eps L b d1 z m) :
    ExpG.RhoGood (1 / 32) cρ prior hJ s h Cstar eps L b d1 z m :=
  ⟨hg.exp_start, hg.exp_euler, hg.cov_start, hg.cov_euler, hg.mean_euler, hg.kl_euler, hg.aux,
    by norm_num, le_rfl⟩

end SqrtDiffusion.RhoJ
