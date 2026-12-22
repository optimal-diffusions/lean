import DiffusionLower.Revision20261203.PreprocessingDenseRate

/-! Recognition under the first moment of Hellinger, as in (3.15).
In particular one does not replace the guarantee by the stronger
expected squared Hellinger assumption. -/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1000000

theorem integrate_recognition_first_moment_Hellinger {S : Type*} [MeasurableSpace S]
    (ν : Measure S) [IsProbabilityMeasure ν] (p a b H : S → ℝ)
    {α ε : ℝ} (hα : 0≤α)
    (hp0 : ∀ s, 0≤p s) (ha0 : ∀ s, 0≤a s)
    (hb0 : ∀ s, 0≤b s) (hb1 : ∀ s, b s≤1)
    (hp : Integrable p ν) (ha : Integrable a ν) (hb : Integrable b ν) (hH : Integrable H ν)
    (hMass : ∀ s, α*(1-b s)≤p s)
    (hTest : ∀ s, sqrt (p s)≤sqrt (a s)+H s) (hAcc : (∫ s, H s ∂ν)≤ε) :
    (max 0 (sqrt α*(1-(∫ s, b s ∂ν))-ε))^2 ≤ ∫ s, a s ∂ν := by
  have hLp (f : S → ℝ) (h0 : ∀ s, 0≤f s) (hf : Integrable f ν) :
      MemLp (fun x => sqrt (f x)) 2 ν := by
    have hE : Integrable (fun x => (sqrt (f x))^2) ν := by
      simpa only [sq_sqrt (h0 _)] using hf
    exact (memLp_two_iff_integrable_sq
      (continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable)).2 hE
  have hp' := (hLp p hp0 hp).integrable (by norm_num : (1:ℝ≥0∞)≤2)
  have ha' := (hLp a ha0 ha).integrable (by norm_num : (1:ℝ≥0∞)≤2)
  have ht : (∫ s, sqrt (p s) ∂ν)≤∫ s, sqrt (a s)+H s ∂ν :=
    integral_mono hp' (ha'.add hH) hTest
  rw [integral_add ha' hH] at ht
  have hL (s : S) : sqrt α*(1-b s)≤sqrt (p s) := by
    have hs : 0≤1-b s := sub_nonneg.2 (hb1 s)
    have hsq : (1-b s)^2≤1-b s := by
      rw [pow_two]
      exact mul_le_of_le_one_right hs (by linarith only [hb0 s])
    apply (sq_le_sq₀ (mul_nonneg (sqrt_nonneg _) hs) (sqrt_nonneg _)).1
    rw [mul_pow,sq_sqrt hα,sq_sqrt (hp0 s)]
    exact (mul_le_mul_of_nonneg_left hsq hα).trans (hMass s)
  have hG : (∫ s, sqrt α*(1-b s) ∂ν)≤∫ s, sqrt (p s) ∂ν :=
    integral_mono (((integrable_const (1:ℝ)).sub hb).const_mul _) hp' hL
  rw [integral_const_mul,integral_sub (integrable_const _) hb] at hG
  simp only [integral_const,probReal_univ,one_smul] at hG
  have hC := SqrtDiffusion.Probability.integral_mul_sq_le_integral_sq_mul_integral_sq ν
    (fun s => sqrt (a s)) (fun _ => 1) (hLp a ha0 ha) (memLp_const _)
  simp only [mul_one,one_pow,integral_const,probReal_univ,one_smul,sq_sqrt (ha0 _)] at hC
  have hA : (∫ s, sqrt (a s) ∂ν)≤sqrt (∫ s, a s ∂ν) := by
    apply (sq_le_sq₀ (integral_nonneg (fun _ => sqrt_nonneg _)) (sqrt_nonneg _)).1
    rw [sq_sqrt (integral_nonneg ha0)]
    exact hC
  have hS : sqrt α*(1-(∫ s, b s ∂ν))-ε ≤ sqrt (∫ s, a s ∂ν) := by linarith
  have hz := max_le_iff.2 ⟨sqrt_nonneg _,hS⟩
  exact ((sq_le_sq₀ (le_max_left _ _) (sqrt_nonneg _)).2 hz).trans_eq
    (sq_sqrt (integral_nonneg ha0))

theorem finite_average_first_moment_Hellinger_fresh_rate {S : Type*} [MeasurableSpace S]
    (ν : Measure S) [IsProbabilityMeasure ν]
    (p a b H : S → ℝ) {α ε blind ρ : ℝ} {q : ℝ≥0∞}
    (hα : 0≤α) (hρ : 0<ρ) (hblind : 0≤blind) (hBlind : blind≤α/8)
    (hε : ε≤sqrt α/4)
    (hp0 : ∀ s, 0≤p s) (ha0 : ∀ s, 0≤a s)
    (hb0 : ∀ s, 0≤b s) (hb1 : ∀ s, b s≤1)
    (hp : Integrable p ν) (ha : Integrable a ν) (hb : Integrable b ν)
    (hH : Integrable H ν) (hMass : ∀ s, α*(1-b s)≤p s)
    (hTest : ∀ s, sqrt (p s)≤sqrt (a s)+H s)
    (hAcc : (∫ s, H s ∂ν)≤ε) (hSeen : (∫ s, b s ∂ν)≤1/4)
    (hCharge : ENNReal.ofReal (∫ s, a s ∂ν)≤6*ENNReal.ofReal ρ*q+ENNReal.ofReal blind) :
    ENNReal.ofReal (α/(48*ρ))≤q := by
  have H₀ := integrate_recognition_first_moment_Hellinger ν p a b H hα hp0 ha0 hb0 hb1 hp ha hb hH
    hMass hTest hAcc
  have hl := mul_le_mul_of_nonneg_left (sub_le_sub_left hSeen (1:ℝ)) (sqrt_nonneg α)
  have hB : sqrt α/2≤max 0 (sqrt α*(1-(∫ s, b s ∂ν))-ε) := by
    apply (show sqrt α/2≤sqrt α*(1-(∫ s, b s ∂ν))-ε by linarith only [hl,hε]).trans
    exact le_max_right _ _
  have hQ : (sqrt α/2)^2≤_ := (sq_le_sq₀ (by positivity) (le_max_left _ _)).2 hB
  rw [div_pow,Real.sq_sqrt hα] at hQ
  exact paid_fresh_count_from_recognition hα hρ hblind hBlind _ (by linarith only [hQ,H₀]) hCharge

end
end DiffusionLower.Revision20261203
