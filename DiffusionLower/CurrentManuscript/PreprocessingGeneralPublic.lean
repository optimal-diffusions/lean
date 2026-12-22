import DiffusionLower.CurrentManuscript.PreprocessingDensePublic
import DiffusionLower.CurrentManuscript.PreprocessingPointwisePublic

/-! Both current preprocessing lower rates on the same literal public input class. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript
open Revision20261203 SqrtDiffusion.CurrentMatching.Preprocessing
set_option maxHeartbeats 600000

theorem current_general_public_preprocessing_rate :
    ∃ d₀ : ℕ, ∃ cpre c C : ℝ, 256≤d₀ ∧ 0<cpre ∧ 0<c ∧ 258≤C ∧
      ∀ {d N : ℕ}, d₀≤d → (N:ℝ)≤exp (cpre*d) →
      ∀ {δ esc eps : ℝ}, 0<δ → δ≤1 → 0<esc → esc≤1 → 0<eps → eps≤1/10 →
      ∀ (A : PublicTwoStage d N) (S : Set (Input d d δ esc)),
      allTimeBothScoresClass d d δ esc C ⊆ S →
      (∀ I∈S,publicTerminates A I) →
      (∀ I∈S,publicConditionalLoss true A I≤eps) →
      ENNReal.ofReal (c*max 1 (max (sqrt ((d:ℝ)/currentScoreLog esc))
        ((d:ℝ)*esc^2/eps^2)))≤publicFreshCountOn A S := by
  obtain ⟨dw,cpw,cw,Cw,hdw,hcpw,hcw,_hCw,hWindow⟩ := current_pointwise_public_preprocessing_rate
  obtain ⟨dd,cpd,cd,Cd,hdd,hcpd,hcd,hCd,hDense⟩ := current_dense_public_preprocessing_rate
  let c := min cw cd
  have hc : 0<c := lt_min hcw hcd
  refine ⟨max dw dd,min cpw cpd,c,max Cw Cd,hdd.trans (le_max_right _ _),
    lt_min hcpw hcpd,hc,hCd.trans (le_max_right _ _),?_⟩
  intro d N hd hN δ esc eps hδ hδ1 he he1 heps heps1 A S hClass hTerm hRisk
  have hNw : (N:ℝ)≤exp (cpw*d) := hN.trans (exp_le_exp.2
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg d)))
  have hNd : (N:ℝ)≤exp (cpd*d) := hN.trans (exp_le_exp.2
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg d)))
  have hClassW : allTimePointwiseBothScoresClass d d δ esc Cw ⊆ S := by
    intro I hI
    exact hClass (allTimeBothScoresClass_mono hδ.le (le_max_left Cw Cd) hI.2)
  have hClassD : allTimeBothScoresClass d d δ esc Cd ⊆ S :=
    (allTimeBothScoresClass_mono hδ.le (le_max_right Cw Cd)).trans hClass
  have hW := hWindow ((le_max_left dw dd).trans hd) hNw hδ hδ1 he he1
    (by linarith : eps≤49/100) true A S hClassW hTerm hRisk
  have hD := hDense ((le_max_right dw dd).trans hd) hNd hδ hδ1 heps heps1 A S hClassD hTerm hRisk
  have hW' : ENNReal.ofReal (c*max 1 (sqrt ((d:ℝ)/currentScoreLog esc)))≤publicFreshCountOn A S :=
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left cw cd)
      (le_trans zero_le_one (le_max_left _ _)))).trans hW
  have hD' : ENNReal.ofReal (c*max 1 ((d:ℝ)*esc^2/eps^2))≤publicFreshCountOn A S :=
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_right cw cd)
      (le_trans zero_le_one (le_max_left _ _)))).trans hD
  have hMax : max 1 (max (sqrt ((d:ℝ)/currentScoreLog esc)) ((d:ℝ)*esc^2/eps^2))=
      max (max 1 (sqrt ((d:ℝ)/currentScoreLog esc))) (max 1 ((d:ℝ)*esc^2/eps^2)) := by
    rw [max_max_max_comm,max_self]
  rw [hMax,mul_max_of_nonneg _ _ hc.le,ENNReal.ofReal_max]
  exact max_le hW' hD'

end DiffusionLower.CurrentManuscript
