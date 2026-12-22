import SqrtDiffusion.CurrentMatching.Picard.AnalyticVector
import SqrtDiffusion.CurrentMatching.Picard.PotentialFinite
import SqrtDiffusion.Predictor.NovemberTwoStartCaps
import SqrtDiffusion.Predictor.NovemberSelectedPaperParameters

/-! The complex velocity lemma, including the absolute real second-moment
matrix and mass. One common absolute constant controls the matrix sum. -/
noncomputable section
open MeasureTheory Set Metric SqrtDiffusion.Posterior Real
namespace SqrtDiffusion.CurrentMatching.Picard
open SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Predictor.NovemberCausal.SelectedMargins
variable {ι : Type} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

def complexVelocityConstant : ℝ := 40000

theorem complex_velocity_caps (s : ℝ) {D L h γ τ₀ p κ cA : ℝ}
    (hD : 1≤D) (hL : 1≤L) (hcA : 0≤cA) (hh : 0≤h) (hh1 : h≤1/8)
    (hγ : 0≤γ) (hγ1 : γ≤1/4) (hτ : 0≤τ₀) (hτh : τ₀≤h)
    (hp : 4≤p) (hκ : 0≤κ) (hAmpRadius : cA*sqrt L≤sqrt (512*D))
    (hTime : p*h≤1/(512*(exp 1+(exp 1)^2)))
    (hRatio1 : κ/p≤1/5120) (hRatio2 : κ/p≤(cA/4)^2/(11520*128))
    (hHigh : 6*(κ+1+log (2+D))≤p)
    {z : EuclideanSpace ℝ ι} (hz : z∈initialSet prior s D 128 L)
    {t : ℂ} (ht : t∈centeredPicardTimeDomain h γ τ₀)
    {Δ : EuclideanSpace ℂ ι} (hΔ : ‖Δ‖≤h*(cA*sqrt L))
    (hK : centeredPotential prior s z (t,Δ) p≤κ) :
    let μ := SqrtDiffusion.Channel.posterior prior s z
    let U := SqrtDiffusion.Channel.posteriorFluctuation prior s z
    let ρ := normalizedDensity μ (fun x => Complex.exp (centeredLikelihood prior s z (t,Δ) x))
    centeredPartition prior s z (t,Δ)≠0 ∧
      ‖centeredVelocity prior s z (t,Δ)‖≤cA*sqrt L/4 ∧
      MemLp ρ 2 μ ∧ (∫ x, ‖ρ x‖ ∂μ)≤complexVelocityConstant ∧
      sqrt (frobeniusSq (realWeightedSecondMoment μ (fun x => ‖ρ x‖) U))+
        complexFrobeniusNorm (centeredVelocitySpatialMatrix prior s z (t,Δ))≤complexVelocityConstant*L := by
  dsimp only
  rw [show normalizedDensity (SqrtDiffusion.Channel.posterior prior s z)
      (fun x => Complex.exp (centeredLikelihood prior s z (t,Δ) x))=
      channelComplexTiltDensity prior s z (t,Δ) from funext (centeredLikelihood_normalized prior s z (t,Δ))]
  have hp0 : 0≤p := by linarith
  have hCaps := initialSet_caps prior s hD hz
  have hInt := (initial_potential_properties prior s hD hh hh1 hγ hγ1 hτ hτh hp0 hAmpRadius hTime hz).1 t ht Δ hΔ |>.1
  have hSlice : Δ∈centeredPicardSlice prior s z t p κ (h*(cA*sqrt L)) :=
    (centeredPicardSlice_iff_potential prior s z t p κ _ hp0 Δ hInt).2 ⟨hΔ,hK⟩
  let J := 4*((2+2*exp 2)*(2*exp (4*κ/p)-2))
  let Tail := sqrt (exp (2-p)*((4/3:ℝ)^p*exp κ))
  have hS := small_cap (show 0≤κ/p by positivity) (by norm_num : (0:ℝ)<128) hRatio1 hRatio2
  have hSmall : (2+2*exp 2)*(2*exp (4*κ/p)-2)≤1/16 := by
    simpa only [mul_div_assoc] using hS.1
  have hJ0 : 0≤J := by simpa only [mul_div_assoc,J] using hS.2.1
  have hJ1 : J≤1/4 := by simpa only [mul_div_assoc,J] using hS.2.2.1
  have hJA : J≤(cA/4)^2/(9*128) := by simpa only [mul_div_assoc,J] using hS.2.2.2
  have hTail : Tail≤(2+D)⁻¹ := tail_cap hD hκ hHigh
  have hWT : (2560*D)*Tail≤2560*L :=
    (weighted_tail (by norm_num : (0:ℝ)≤2560) hD hTail).trans (by nlinarith)
  have he0 : 0≤exp 1 := (exp_pos _).le
  have he3 : exp 1≤3 := exp_one_lt_three.le
  have he9 : (exp 1)^2≤9 := by nlinarith
  have hL0 : 0≤L := by linarith
  have hVel : sqrt ((exp 1)^2*((128*L)*J))≤cA*sqrt L/4 := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    calc
      _≤9*((128*L)*J) := mul_le_mul_of_nonneg_right he9 (by positivity)
      _≤9*((128*L)*((cA/4)^2/(9*128))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJA (by positivity)) (by norm_num)
      _=(cA*sqrt L/4)^2 := by simp only [div_pow,mul_pow,sq_sqrt hL0]; ring
  have hShort : h+2*γ*(h+τ₀)≤1/4 := by
    have H := mul_le_mul_of_nonneg_left (add_le_add_left hτh h) (show 0≤2*γ by positivity)
    have G := mul_le_mul_of_nonneg_right hγ1 hh
    nlinarith
  have hNorm : ‖t‖≤1 := (norm_le_of_mem_centeredPicardTimeDomain hγ ht).trans (hShort.trans (by norm_num))
  have hDamp := centeredPicardTimeDomain_posDamping hγ hShort ht
  have hVJ := centeredPicardSlice_velocity_jacobian_caps prior s z hp hκ hCaps.frob hCaps.fourth hSmall hNorm hDamp hSlice
  have hJac : complexFrobeniusNorm (centeredVelocitySpatialMatrix prior s z (t,Δ))≤27648*L := by
    apply hVJ.2.2.trans
    change (exp 1)^2*((exp 1+J)*(128*L)+(2560*D)*Tail)≤_
    calc
      _≤9*((3+1/4)*(128*L)+2560*L) := by
        apply mul_le_mul he9 _ (by positivity) (by norm_num)
        exact add_le_add (mul_le_mul_of_nonneg_right (add_le_add he3 hJ1) (by positivity)) hWT
      _≤_ := by nlinarith
  have hAbs : exp 1*sqrt (frobeniusSq (channelCovarianceMatrix prior s z))+
      sqrt (∫ x, ‖SqrtDiffusion.Channel.posteriorFluctuation prior s z x‖^4
        ∂SqrtDiffusion.Channel.posterior prior s z)*Tail≤2944*L := by
    calc
      _≤exp 1*(128*L)+(2560*D)*Tail := add_le_add
        (mul_le_mul_of_nonneg_left hCaps.frob he0) (mul_le_mul_of_nonneg_right hCaps.fourth (sqrt_nonneg _))
      _≤3*(128*L)+2560*L := add_le_add (mul_le_mul_of_nonneg_right he3 (by positivity)) hWT
      _=_ := by ring
  have hTilt := startTiltBounds_of_retainedSlice prior s z t Δ hp hSlice hSmall hAbs
  refine ⟨?_,hVJ.2.1.trans hVel,hTilt.density_memLp,?_,?_⟩
  · change (∫ x, Complex.exp (centeredLikelihood prior s z (t,Δ) x) ∂SqrtDiffusion.Channel.posterior prior s z)≠0
    rw [centeredLikelihood_partition]
    exact mul_ne_zero (Complex.exp_ne_zero _) hVJ.1
  · exact hTilt.absMass.trans (by norm_num [complexVelocityConstant])
  · have H := add_le_add hTilt.absFrobenius hJac
    exact H.trans (by unfold complexVelocityConstant; nlinarith)

end SqrtDiffusion.CurrentMatching.Picard
