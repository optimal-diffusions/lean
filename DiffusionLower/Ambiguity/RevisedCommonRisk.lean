import DiffusionLower.Ambiguity.RevisedSmallNoise
import DiffusionLower.Ambiguity.RevisedLargeNoise
import DiffusionLower.Cloud.RevisedDilation

/-! Convexly join the two actual MSE estimates at the literal two endpoints T, 2T. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace DiffusionLower.Ambiguity.Revised

def commonRiskConstant (M : ℝ) : ℝ :=
  66+(1+2*M)^2+affineTailConstant

theorem commonRiskConstant_pos (M : ℝ) : 0 < commonRiskConstant M := by
  unfold commonRiskConstant
  linarith [sq_nonneg (1+2*M),affineTailConstant_nonneg]

private theorem convex_two_square {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (u v : E) :
    ‖(1-θ) • u+θ • v‖^2 ≤ (1-θ)*‖u‖^2+θ*‖v‖^2 := by
  have h := norm_add_le ((1-θ) • u) (θ • v)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hθ1),abs_of_nonneg hθ] at h
  refine ((sq_le_sq₀ (norm_nonneg _) (by positivity)).2 h).trans ?_
  nlinarith only [mul_nonneg (mul_nonneg hθ (sub_nonneg.mpr hθ1)) (sq_nonneg (‖u‖-‖v‖))]


private theorem finite_convex_energy {X : Type*} [MeasurableSpace X]
    (π : Measure X) {F U V : X → ℝ} {θ t K : ℝ}
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (ht : 0 ≤ t)
    (hm : AEStronglyMeasurable F π)
    (hF : ∀ x, 0 ≤ F x)
    (hpoint : ∀ x, F x ≤ (1-θ)*U x+θ*V x)
    (hu : Integrable U π ∧ t*(∫ x, U x ∂π) ≤ K)
    (hv : Integrable V π ∧ t*(∫ x, V x ∂π) ≤ K) :
    Integrable F π ∧ t*(∫ x, F x ∂π) ≤ K := by
  have hG : Integrable (fun x => (1-θ)*U x+θ*V x) π :=
    (hu.1.const_mul _).add (hv.1.const_mul _)
  have hFI : Integrable F π := hG.mono' hm
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hF x)]; exact hpoint x)
  refine ⟨hFI,?_⟩
  apply (mul_le_mul_of_nonneg_left (integral_mono hFI hG hpoint) ht).trans
  rw [integral_add (hu.1.const_mul _) (hv.1.const_mul _),integral_const_mul,integral_const_mul]
  have hu' := mul_le_mul_of_nonneg_left hu.2 (sub_nonneg.mpr hθ1)
  have hv' := mul_le_mul_of_nonneg_left hv.2 hθ
  linarith only [hu',hv']

variable {d : ℕ}

private theorem measurable_fixed_field (s : Field d) (h : Measurable s.onQueries) (t : ℝ) :
    Measurable (s t) := by
  let F : Euc d → Query d := fun x => (t,x)
  have hf : Measurable F := measurable_const.prodMk measurable_id
  exact h.comp hf

private theorem measurable_fixed_exactScore {ι : Type*} [Fintype ι] (P : FiniteMixture ι d)
    {t : ℝ} (ht : 0 < t) : Measurable (exactScore P.prior t) := by
  have h : Measurable (P.scoreField t) :=
    P.measurable_scoreField.comp (measurable_const.prodMk measurable_id)
  have he : P.scoreField t = exactScore P.prior t := funext (P.scoreField_eq_exactScore ht)
  exact he ▸ h

set_option maxHeartbeats 700000 in
private theorem common_error_convex (hd : 0 < d) {β a t : ℝ}
    (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (ht : 0 < t) (x : Euc d) :
    let P := twoAtoms hd β a hβ hβ1
    let R := twoAtoms hd β (anchor d β) hβ hβ1
    let k := Dense.cutoff (t/blendTime d β)
    ‖twoAtomCommonField hd hβ hβ1 t x-exactScore P.prior t x‖^2 ≤
      (1-k)*‖reconstructField hd (anchor d β) t x-exactScore P.prior t x‖^2 +
        k*‖exactScore R.prior t x-exactScore P.prior t x‖^2 := by
  dsimp only
  let P := twoAtoms hd β a hβ hβ1
  let R := twoAtoms hd β (anchor d β) hβ hβ1
  let B := reconstructField hd (anchor d β)
  let k := Dense.cutoff (t/blendTime d β)
  change ‖(1-k) • B t x + k • R.scoreField t x - exactScore P.prior t x‖^2 ≤ _
  rw [R.scoreField_eq_exactScore ht,
    show (1-k) • B t x + k • exactScore R.prior t x - exactScore P.prior t x =
      (1-k) • (B t x-exactScore P.prior t x)+k • (exactScore R.prior t x-exactScore P.prior t x) by module]
  exact convex_two_square (Dense.cutoff_nonneg _) (Dense.cutoff_le_one _) _ _

set_option maxHeartbeats 450000 in
theorem common_score_risk (hd : 0 < d) {β a t M : ℝ} (hβ : 0 < β)
    (hβcap : β ≤ betaCap) (hβ1 : β ≤ 1)
    (ha : a ∈ Set.Icc (anchor d β) ((1+relativeWidth β)*anchor d β))
    (ht : 0 < t) (hM : 0 ≤ M) (hχ : ∀ z, |deriv Dense.cutoff z| ≤ M) :
    let P := twoAtoms hd β a hβ.le hβ1
    let s := twoAtomCommonField hd hβ.le hβ1
    Integrable (fun x => ‖s t x-exactScore P.prior t x‖^2) (smoothed P.prior t) ∧
    t*(∫ x, ‖s t x-exactScore P.prior t x‖^2 ∂smoothed P.prior t) ≤ commonRiskConstant M*β := by
  dsimp only
  let P := twoAtoms hd β a hβ.le hβ1
  let R := twoAtoms hd β (anchor d β) hβ.le hβ1
  let s := twoAtomCommonField hd hβ.le hβ1
  let B := reconstructField hd (anchor d β)
  let T := blendTime d β
  let π := smoothed P.prior t
  let F := fun x : Euc d => ‖s t x-exactScore P.prior t x‖^2
  let U := fun x : Euc d => ‖B t x-exactScore P.prior t x‖^2
  let V := fun x : Euc d => ‖exactScore R.prior t x-exactScore P.prior t x‖^2
  let K := commonRiskConstant M*β
  have hT : 0 < T := blendTime_pos hd hβ hβcap
  have hconst0 : (1+2*M)^2+affineTailConstant ≤ commonRiskConstant M := by
    unfold commonRiskConstant
    linarith
  have hconst1 : (66:ℝ) ≤ commonRiskConstant M := by
    unfold commonRiskConstant
    linarith [sq_nonneg (1+2*M),affineTailConstant_nonneg]
  have hSmall (htime : t ≤ 2*T) : Integrable U π ∧ t*(∫ x, U x ∂π) ≤ K := by
    have hs := smallNoise_risk hd hβ hβcap hβ1 ha.1 ht htime hM hχ
    exact ⟨hs.1,hs.2.trans (mul_le_mul_of_nonneg_right hconst0 hβ.le)⟩
  have hLarge (htime : T ≤ t) : Integrable V π ∧ t*(∫ x, V x ∂π) ≤ K := by
    let V' := fun x : Euc d => ‖exactScore P.prior t x-exactScore R.prior t x‖^2
    have heq : V = V' := by
      funext x
      unfold V V'
      rw [norm_sub_rev]
    rw [heq]
    have hs := largeNoise_risk hd hβ hβcap hβ1 ha htime
    exact ⟨hs.1,hs.2.trans (mul_le_mul_of_nonneg_right hconst1 hβ.le)⟩
  change Integrable F π ∧ t*(∫ x, F x ∂π) ≤ K
  by_cases h0 : t ≤ T
  · have hFU : F = U := by
      funext x
      unfold F U s B
      rw [field_eq_reconstruction hd hβ hβcap hβ1 h0]
    rw [hFU]
    exact hSmall (by linarith only [h0,hT])
  by_cases h2 : 2*T ≤ t
  · have hFV : F = V := by
      funext x
      unfold F V s
      rw [field_eq_reference hd hβ hβcap hβ1 h2,FiniteMixture.scoreField_eq_exactScore _ ht]
    rw [hFV]
    exact hLarge (le_of_not_ge h0)
  have hs : Measurable s.onQueries := measurable_twoAtomCommonField hd hβ.le hβ1
  have hS : Measurable (s t) := measurable_fixed_field s hs t
  have hFM : Measurable F := (hS.sub (measurable_fixed_exactScore P ht)).norm.pow_const 2
  let θ := Dense.cutoff (t/T)
  exact finite_convex_energy π (F:=F) (U:=U) (V:=V) (t:=t) (K:=K) (θ:=θ) (Dense.cutoff_nonneg _) (Dense.cutoff_le_one _) ht.le
    hFM.aestronglyMeasurable (fun _ => sq_nonneg _)
    (common_error_convex hd hβ.le hβ1 ht) (hSmall (le_of_not_ge h2)) (hLarge (le_of_not_ge h0))

theorem common_score_lintegral (hd : 0 < d) {β a t M : ℝ} (hβ : 0 < β)
    (hβcap : β ≤ betaCap) (hβ1 : β ≤ 1)
    (ha : a ∈ Set.Icc (anchor d β) ((1+relativeWidth β)*anchor d β))
    (ht : 0 < t) (hM : 0 ≤ M) (hχ : ∀ z, |deriv Dense.cutoff z| ≤ M) :
    let P := twoAtoms hd β a hβ.le hβ1
    let s := twoAtomCommonField hd hβ.le hβ1
    ENNReal.ofReal t *
      (∫⁻ x, ENNReal.ofReal (‖s t x-exactScore P.prior t x‖^2) ∂smoothed P.prior t)
      ≤ ENNReal.ofReal (commonRiskConstant M*β) := by
  dsimp only
  have h := common_score_risk hd hβ hβcap hβ1 ha ht hM hχ
  rw [DiffusionLower.Cloud.Revised.normalized_lintegral_error_eq _ _ ht.le h.1]
  exact ENNReal.ofReal_le_ofReal h.2

end DiffusionLower.Ambiguity.Revised
