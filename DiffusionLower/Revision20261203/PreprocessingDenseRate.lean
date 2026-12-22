import DiffusionLower.Revision20261203.PreprocessingConditionalScoreTransfer

/-! Sign-correct numeric passage from the actual conditional TV or
Hellinger risk to paid fresh count. The TV and Hellinger private-mass
scales stay distinct; the reference execution has no assumed budget. -/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section

variable {S : Type*} [MeasurableSpace S]

theorem paid_fresh_count_from_recognition {α b ρ : ℝ} {q : ℝ≥0∞}
    (hα : 0≤α) (hρ : 0<ρ) (hb : 0≤b) (hbSmall : b≤α/8)
    (a : ℝ) (hLower : α/4≤a) (hUpper : ENNReal.ofReal a≤6*ENNReal.ofReal ρ*q+ENNReal.ofReal b) :
    ENNReal.ofReal (α/(48*ρ))≤q := by
  have h1 : ENNReal.ofReal (α/8)+ENNReal.ofReal b≤6*ENNReal.ofReal ρ*q+ENNReal.ofReal b := by
    exact (show ENNReal.ofReal (α/8)+ENNReal.ofReal b ≤ ENNReal.ofReal a from by
      rw [← ENNReal.ofReal_add (by positivity) hb]
      exact ENNReal.ofReal_le_ofReal (by linarith)).trans hUpper
  have hB : ENNReal.ofReal (α/8)≤6*ENNReal.ofReal ρ*q :=
    ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top h1
  have hYes : 6*ENNReal.ofReal ρ≠0 := mul_ne_zero (by norm_num) (ENNReal.ofReal_pos.2 hρ).ne'
  have hFin : 6*ENNReal.ofReal ρ≠∞ := ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
  have X : 6*ENNReal.ofReal ρ*ENNReal.ofReal (α/(48*ρ))=ENNReal.ofReal (α/8) := by
    rw [← show ENNReal.ofReal 6=6 by norm_num,← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤6),
      ← ENNReal.ofReal_mul (by positivity : 0≤6*ρ)]
    congr 1
    field_simp [hρ.ne']
    ring
  let C : ℝ≥0∞ := 6*ENNReal.ofReal ρ
  have hCancel (v : ℝ≥0∞) : C⁻¹*(C*v)=v := by
    rw [← mul_assoc,ENNReal.inv_mul_cancel hYes hFin,one_mul]
  calc
    _ = C⁻¹*(C*ENNReal.ofReal (α/(48*ρ))) := (hCancel _).symm
    _ = C⁻¹*ENNReal.ofReal (α/8) := by unfold C; rw [X]
    _ ≤ C⁻¹*(C*q) := mul_le_mul' le_rfl hB
    _ = _ := hCancel _

theorem finite_average_TV_fresh_rate
    (ν : Measure S) [IsProbabilityMeasure ν]
    (p a b TV : S → ℝ) {α τ blind ρ : ℝ} {q : ℝ≥0∞}
    (hα : 0≤α) (hρ : 0<ρ) (hblind : 0≤blind) (hBlind : blind≤α/8)
    (hτ : τ≤α/4) (hp : Integrable p ν) (ha : Integrable a ν) (hb : Integrable b ν)
    (hTV : Integrable TV ν) (hMass : ∀ s, α*(1-b s)≤p s)
    (hTest : ∀ s, p s-a s≤TV s) (hAcc : (∫ s, TV s ∂ν)≤τ)
    (hSeen : (∫ s, b s ∂ν)≤1/4)
    (hCharge : ENNReal.ofReal (∫ s, a s ∂ν)≤6*ENNReal.ofReal ρ*q+ENNReal.ofReal blind) :
    ENNReal.ofReal (α/(48*ρ))≤q := by
  have H := integrate_recognition_TV ν p a b TV hα hp ha hb hTV hMass hTest hAcc
  have hl := mul_le_mul_of_nonneg_left (sub_le_sub_left hSeen (1:ℝ)) hα
  exact paid_fresh_count_from_recognition hα hρ hblind hBlind _ (by linarith only [H,hl,hα,hτ]) hCharge

theorem finite_average_Hellinger_fresh_rate
    (ν : Measure S) [IsProbabilityMeasure ν]
    (p a b H : S → ℝ) {α ε blind ρ : ℝ} {q : ℝ≥0∞}
    (hα : 0≤α) (hρ : 0<ρ) (hblind : 0≤blind) (hBlind : blind≤α/8)
    (hε0 : 0≤ε) (hε : ε≤sqrt α/4)
    (hp0 : ∀ s, 0≤p s) (ha0 : ∀ s, 0≤a s) (hH0 : ∀ s, 0≤H s)
    (hb0 : ∀ s, 0≤b s) (hb1 : ∀ s, b s≤1)
    (hp : Integrable p ν) (ha : Integrable a ν) (hb : Integrable b ν)
    (hH : Integrable H ν) (hMass : ∀ s, α*(1-b s)≤p s)
    (hTest : ∀ s, sqrt (p s)≤sqrt (a s)+sqrt (H s))
    (hAcc : (∫ s, H s ∂ν)≤ε^2) (hSeen : (∫ s, b s ∂ν)≤1/4)
    (hCharge : ENNReal.ofReal (∫ s, a s ∂ν)≤6*ENNReal.ofReal ρ*q+ENNReal.ofReal blind) :
    ENNReal.ofReal (α/(48*ρ))≤q := by
  have H₀ := integrate_recognition_Hellinger ν p a b H hα hε0 hp0 ha0 hH0 hb0 hb1 hp ha hb hH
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
