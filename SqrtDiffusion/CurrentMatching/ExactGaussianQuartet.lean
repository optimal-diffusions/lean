import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import SqrtDiffusion.CurrentMatching.ExactPosteriorSupport
import SqrtDiffusion.CurrentMatching.ExactPosteriorRisk
import DiffusionLower.Revision20261203.PreprocessingExactReconstructionTV

/-! The actual conditioned Gaussian adaptive-measurement experiment has
an averaged four-draw obstruction. No regularity of a rank subtype is assumed. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Set
open scoped ENNReal BigOperators
namespace SqrtDiffusion.CurrentMatching.ExactGaussian
open DiffusionLower DiffusionLower.Revision20261203 ExactPosteriorPair
variable {S : Type*} [MeasurableSpace S] {M n : ℕ}

def nearPair (M : ℕ) : Set (Euc M × Euc M) := {p | ∑ i, |p.1 i-p.2 i| ≤ (M:ℝ)/64}

theorem measurable_nearPair (M : ℕ) : MeasurableSet (nearPair M) := by
  apply measurableSet_le _ measurable_const
  apply Finset.measurable_sum
  intro i _
  have he : Measurable (fun u : Euc M => u i) :=
    (measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 (Fin M → ℝ))
  exact continuous_abs.measurable.comp ((he.comp measurable_fst).sub (he.comp measurable_snd))

theorem far_of_not_bad {H : Type*} [MeasurableSpace H] (p : H × (Fin 4 → Euc M))
    (hp : p∉badFour (nearPair M)) :
    ∀ i k, i ≠ k → (M:ℝ)/64 ≤ ∑ j, |p.2 i j-p.2 k j| := by
  intro i k hik
  have hmem (a b : Fin 4) (hab : a < b) : (a,b)∈fourPairs := by
    simpa only [fourPairs,Finset.mem_filter,Finset.mem_univ,true_and] using hab
  have hn : (p.2 i,p.2 k) ∉ nearPair M := by
    intro hh
    apply hp
    rcases lt_or_gt_of_ne hik with hlt | hgt
    · exact mem_iUnion.2 ⟨(i,k),mem_iUnion.2 ⟨hmem i k hlt,hh⟩⟩
    · exact mem_iUnion.2 ⟨(k,i),mem_iUnion.2 ⟨hmem k i hgt, by
        simpa only [nearPair,mem_ofPred_eq,abs_sub_comm] using hh⟩⟩
  exact (lt_of_not_ge hn).le

theorem conditioned_four_risk_lower (hM : 0 < M) (hCap : 4*n ≤ M)
    (A : AdaptiveLinearProgram S M) (ν : Measure S) [IsProbabilityMeasure ν]
    {B : ℝ} (hBox : ENNReal.ofReal (Real.exp (-(M:ℝ)/32)) ≤
      (stdGaussian (Euc M)) (gaussianCoordinateBox B))
    (g : GaussianStage S M n × Euc M → ℝ) (hg : Measurable g)
    (hg0 : ∀ p, 0 ≤ g p) (hg1 : ∀ p, g p ≤ 1)
    {a : ℝ} (ha : 0 ≤ a)
    (hquartet : ∀ (h : GaussianStage S M n) (u : Fin 4 → Euc M),
      (∀ k i, |u k i| ≤ B) →
      (∀ i k, i ≠ k → (M:ℝ)/64 ≤ ∑ j, |u i j-u k j|) →
      a ≤ (∑ i, g (h,u i))/4) :
    a*(1-6*Real.exp (-(M:ℝ)/32)) ≤ ∫ p, g p ∂gaussianStageConditioned A ν n B := by
  let μ := gaussianStageConditioned A ν n B
  let := gaussianStageConditioned_probability (n:=n) A ν B hBox
  let ρ := μ.fst
  let κ := μ.condKernel
  have hμ : ρ.compProd κ = μ := Measure.disintegrate μ μ.condKernel
  have hsmall (b : GaussianStage S M n → Euc M) (hb : Measurable b) :
      (ρ.compProd κ) {p | (p.2,b p.1)∈nearPair M} ≤ ENNReal.ofReal (Real.exp (-(M:ℝ)/32)) := by
    rw [hμ]
    exact adaptive_linear_small_reconstruction_conditioned hM hCap A ν b hb hBox
  have hbad := posterior_four_bad_bound ρ κ (nearPair M) (measurable_nearPair M) hsmall
  have hbad' : (ρ.compProd (powerKernel κ 4)) (badFour (nearPair M)) ≤
      ENNReal.ofReal (6*Real.exp (-(M:ℝ)/32)) := by
    apply hbad.trans_eq
    rw [ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hLegal : ∀ᵐ p ∂ρ.compProd κ, ∀ i, |p.2 i| ≤ B := by
    rw [hμ]
    apply Measure.ae_smul_measure
    exact ae_restrict_mem ((gaussianCoordinateBox_measurable B).preimage measurable_snd)
  have hLegal4 := power_ae_all ρ κ 4 (fun p => ∀ i, |p.2 i| ≤ B)
    ((gaussianCoordinateBox_measurable B).preimage measurable_snd) hLegal
  have h := posterior_four_average_lower ρ κ (nearPair M) (measurable_nearPair M)
    g hg hg0 hg1 ha (by positivity : 0 ≤ 6*Real.exp (-(M:ℝ)/32)) hbad' ?_
  · rwa [hμ] at h
  · filter_upwards [hLegal4] with p hp
    intro hn
    exact hquartet p.1 p.2 hp (far_of_not_bad p hn)

theorem conditioned_four_risk_five_eighths (hM : 0 < M) (hCap : 4*n ≤ M)
    (A : AdaptiveLinearProgram S M) (ν : Measure S) [IsProbabilityMeasure ν]
    {B : ℝ} (hBox : ENNReal.ofReal (Real.exp (-(M:ℝ)/32)) ≤
      (stdGaussian (Euc M)) (gaussianCoordinateBox B))
    (hLarge : 6*Real.exp (-(M:ℝ)/32) ≤ 1/11)
    (g : GaussianStage S M n × Euc M → ℝ) (hg : Measurable g)
    (hg0 : ∀ p, 0 ≤ g p) (hg1 : ∀ p, g p ≤ 1)
    (hquartet : ∀ (h : GaussianStage S M n) (u : Fin 4 → Euc M),
      (∀ k i, |u k i| ≤ B) →
      (∀ i k, i ≠ k → (M:ℝ)/64 ≤ ∑ j, |u i j-u k j|) →
      (11:ℝ)/16 ≤ (∑ i, g (h,u i))/4) :
    (5:ℝ)/8 ≤ ∫ p, g p ∂gaussianStageConditioned A ν n B := by
  have h := conditioned_four_risk_lower hM hCap A ν hBox g hg hg0 hg1
    (by norm_num : 0 ≤ (11:ℝ)/16) hquartet
  nlinarith

end SqrtDiffusion.CurrentMatching.ExactGaussian
