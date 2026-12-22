import SqrtDiffusion.CurrentMatching.Picard.Velocity

/-! Pure scalar controls of the source complex-Picard statements.
The actual prior, start and Picard tests are not fields of this packet. -/
noncomputable section
open MeasureTheory Set Metric SqrtDiffusion.Posterior Real
namespace SqrtDiffusion.CurrentMatching.Picard
open SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Predictor.NovemberCausal.SelectedMargins

structure Parameters where
  D : ℝ
  L : ℝ
  h : ℝ
  γ : ℝ
  τ : ℝ
  p : ℝ
  κ : ℝ
  cA : ℝ
  dimension : 1≤D
  level : 1≤L
  level_dimension : L≤8*D
  step_pos : 0<h
  step_small : h≤1/8
  taper_pos : 0<γ
  taper_small : γ≤1/16
  origin_pos : 0<τ
  origin_small : τ≤h
  exponent : 4≤p
  confidence : 1≤κ
  amplitude_pos : 0<cA
  amplitude_small : cA≤1
  time : p*h≤1/(512*(exp 1+(exp 1)^2))
  ratio : κ/p≤1/5120
  ratio_amplitude : κ/p≤(cA/4)^2/(11520*128)
  high_moment : 6*(κ+1+log (2+D))≤p

def Parameters.A (P : Parameters) : ℝ := P.cA*sqrt P.L

def Parameters.domain (P : Parameters) : Set ℂ := centeredPicardTimeDomain P.h P.γ P.τ

theorem Parameters.A_nonneg (P : Parameters) : 0≤P.A := mul_nonneg P.amplitude_pos.le (sqrt_nonneg _)

theorem Parameters.A_le_radius (P : Parameters) : P.A≤sqrt (512*P.D) := by
  apply (sq_le_sq₀ P.A_nonneg (sqrt_nonneg _)).mp
  rw [Parameters.A,mul_pow,sq_sqrt (by linarith [P.level]),sq_sqrt (by linarith [P.dimension])]
  have hs : P.cA^2≤1 := by nlinarith [P.amplitude_pos,P.amplitude_small]
  have H := mul_le_mul_of_nonneg_right hs (show 0≤P.L by linarith [P.level])
  nlinarith [P.level_dimension,P.dimension]

theorem Parameters.time_norm (P : Parameters) {t : ℂ} (ht : t∈P.domain) : ‖t‖≤2*P.h :=
  timeDomain_norm_le_two P.step_pos.le P.taper_pos.le (by linarith [P.taper_small]) P.origin_small ht

theorem Parameters.short (P : Parameters) : P.h+2*P.γ*(P.h+P.τ)≤1/4 := by
  have H := mul_le_mul_of_nonneg_left (add_le_add_left P.origin_small P.h) (show 0≤2*P.γ by linarith [P.taper_pos])
  have G := mul_le_mul_of_nonneg_right P.taper_small P.step_pos.le
  nlinarith [P.step_small]

variable {ι : Type} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

theorem Parameters.velocity (P : Parameters) (s : ℝ) {z : EuclideanSpace ℝ ι}
    (hz : z∈initialSet prior s P.D 128 P.L) {t : ℂ} (ht : t∈P.domain)
    {Δ : EuclideanSpace ℂ ι} (hΔ : ‖Δ‖≤P.h*P.A)
    (hK : centeredPotential prior s z (t,Δ) P.p≤P.κ) :
    centeredPartition prior s z (t,Δ)≠0 ∧ ‖centeredVelocity prior s z (t,Δ)‖≤P.A/4 ∧
      complexFrobeniusNorm (centeredVelocitySpatialMatrix prior s z (t,Δ))≤complexVelocityConstant*P.L := by
  have H := complex_velocity_caps prior s P.dimension P.level P.amplitude_pos.le P.step_pos.le P.step_small
    P.taper_pos.le (by linarith [P.taper_small]) P.origin_pos.le P.origin_small P.exponent (by linarith [P.confidence])
    P.A_le_radius P.time P.ratio P.ratio_amplitude P.high_moment hz ht hΔ hK
  refine ⟨H.1,H.2.1,?_⟩
  exact (le_add_of_nonneg_left (sqrt_nonneg _)).trans H.2.2.2.2

theorem Parameters.startTilt (P : Parameters) (s : ℝ) {z : EuclideanSpace ℝ ι}
    (hz : z∈initialSet prior s P.D 128 P.L) {t : ℂ} (ht : t∈P.domain)
    {Δ : EuclideanSpace ℂ ι} (hΔ : ‖Δ‖≤P.h*P.A)
    (hK : centeredPotential prior s z (t,Δ) P.p≤P.κ) :
    StartTiltBounds prior s z (t,Δ) 2 (complexVelocityConstant*P.L) := by
  have hp0 : 0≤P.p := by linarith [P.exponent]
  have hκ0 : 0≤P.κ := by linarith [P.confidence]
  have hCaps := initialSet_caps prior s P.dimension hz
  have hInt := ((initial_potential_properties prior s P.dimension P.step_pos.le P.step_small P.taper_pos.le
    (by linarith [P.taper_small]) P.origin_pos.le P.origin_small hp0 P.A_le_radius P.time hz).1 t ht Δ hΔ).1
  have hSlice : Δ∈centeredPicardSlice prior s z t P.p P.κ (P.h*P.A) :=
    (centeredPicardSlice_iff_potential prior s z t P.p P.κ _ hp0 Δ hInt).2 ⟨hΔ,hK⟩
  have hS := small_cap (show 0≤P.κ/P.p by positivity) (by norm_num : (0:ℝ)<128) P.ratio P.ratio_amplitude
  have hSmall : (2+2*exp 2)*(2*exp (4*P.κ/P.p)-2)≤1/16 := by simpa only [mul_div_assoc] using hS.1
  have hTail := tail_cap P.dimension hκ0 P.high_moment
  have hWT := weighted_tail (by norm_num : (0:ℝ)≤2560) P.dimension hTail
  apply startTiltBounds_of_retainedSlice prior s z t Δ P.exponent hSlice hSmall
  calc
    _≤exp 1*(128*P.L)+(2560*P.D)*sqrt (exp (2-P.p)*((4/3:ℝ)^P.p*exp P.κ)) := add_le_add
      (mul_le_mul_of_nonneg_left hCaps.frob (exp_nonneg _))
      (mul_le_mul_of_nonneg_right hCaps.fourth (sqrt_nonneg _))
    _≤3*(128*P.L)+2560 := add_le_add (mul_le_mul_of_nonneg_right exp_one_lt_three.le (by linarith [P.level])) hWT
    _≤_ := by unfold complexVelocityConstant; nlinarith [P.level]

end SqrtDiffusion.CurrentMatching.Picard
