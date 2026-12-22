import SqrtDiffusion.CurrentMatching.Picard.PotentialConvexity
import SqrtDiffusion.CurrentMatching.Picard.TimeDomain

/-! Before the real logarithm is used, its true exponential integral is
finite on the whole permitted time/displacement domain. -/
noncomputable section
open MeasureTheory Set Metric SqrtDiffusion.Posterior
namespace SqrtDiffusion.CurrentMatching.Picard
open SqrtDiffusion.Predictor.NovemberCausal
variable {ι : Type} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

theorem potential_integrable_on_timeDomain (s : ℝ) (z : EuclideanSpace ℝ ι)
    {h γ τ₀ p c K F W R : ℝ} (hh : 0≤h) (hγ : 0≤γ) (hτ : 0≤τ₀)
    (hp : 0≤p) (hc : 0<c) (hK : 0≤K) (hStart : PicardStartingCaps prior s z c K F W)
    (hShort : h+2*γ*(h+τ₀)≤1)
    (hR : R≤(h+2*γ*(h+τ₀))*Real.sqrt K)
    (hSmall : 2*p*(Real.exp 1+(Real.exp 1)^2)*(h+2*γ*(h+τ₀))≤c/4)
    {t : ℂ} (ht : t∈centeredPicardTimeDomain h γ τ₀) {Δ : EuclideanSpace ℂ ι} (hΔ : ‖Δ‖≤R) :
    Integrable (fun x => Real.exp (centeredPotentialIntegrand prior s z (t,Δ) p x))
      (SqrtDiffusion.Channel.posterior prior s z) :=
  integrable_centeredPotential_on_unitDisk prior s z t Δ hp hc hK (by positivity)
    hShort (norm_le_of_mem_centeredPicardTimeDomain hγ ht) (hΔ.trans hR)
    hStart.trace hSmall hStart.eulerInt hStart.eulerExp

theorem initial_potential_properties (s : ℝ) {D Cstart L h γ τ₀ p A : ℝ}
    (hD : 1≤D) (hh : 0≤h) (hh1 : h≤1/8) (hγ : 0≤γ) (hγ1 : γ≤1/4)
    (hτ : 0≤τ₀) (hτh : τ₀≤h) (hp : 0≤p) (hA : A≤Real.sqrt (512*D))
    (hSmall : p*h≤1/(512*(Real.exp 1+(Real.exp 1)^2)))
    {z : EuclideanSpace ℝ ι} (hz : z∈initialSet prior s D Cstart L) :
    (∀ t∈centeredPicardTimeDomain h γ τ₀, ∀ Δ : EuclideanSpace ℂ ι, ‖Δ‖≤h*A →
      Integrable (fun x => Real.exp (centeredPotentialIntegrand prior s z (t,Δ) p x))
        (SqrtDiffusion.Channel.posterior prior s z) ∧ 0≤centeredPotential prior s z (t,Δ) p) ∧
    (∀ t∈centeredPicardTimeDomain h γ τ₀,
      ConvexOn ℝ (closedBall (0:EuclideanSpace ℂ ι) (h*A))
        (fun Δ => centeredPotential prior s z (t,Δ) p)) ∧
    centeredPotential prior s z (0,0) p=0 := by
  let H := h+2*γ*(h+τ₀)
  have hH : 0≤H := by unfold H; positivity
  have hHh : h≤H := by
    unfold H
    linarith [mul_nonneg hγ (add_nonneg hh hτ)]
  have hHtwo : H≤2*h := by
    have h1 := mul_le_mul_of_nonneg_left (add_le_add_left hτh h) (show 0≤2*γ by positivity)
    have h2 := mul_le_mul_of_nonneg_right hγ1 hh
    unfold H
    nlinarith
  have hShort : H≤1 := by linarith
  have hE : 0<Real.exp 1+(Real.exp 1)^2 := by positivity
  have hMom : 2*p*(Real.exp 1+(Real.exp 1)^2)*H≤(1/32:ℝ)/4 := by
    have H1 := mul_le_mul_of_nonneg_left hHtwo (show 0≤2*p*(Real.exp 1+(Real.exp 1)^2) by positivity)
    have H2 := (le_div_iff₀ (by positivity : 0<512*(Real.exp 1+(Real.exp 1)^2))).1 hSmall
    nlinarith
  have hRad : h*A≤H*Real.sqrt (512*D) :=
    (mul_le_mul_of_nonneg_left hA hh).trans (mul_le_mul_of_nonneg_right hHh (Real.sqrt_nonneg _))
  have hInt (t : ℂ) (ht : t∈centeredPicardTimeDomain h γ τ₀) (Δ : EuclideanSpace ℂ ι) (hΔ : ‖Δ‖≤h*A) :=
    potential_integrable_on_timeDomain prior s z hh hγ hτ hp (by norm_num : (0:ℝ)<1/32)
      (by positivity : 0≤512*D) (initialSet_caps prior s hD hz) hShort hRad hMom ht hΔ
  refine ⟨fun t ht Δ hΔ => ⟨hInt t ht Δ hΔ,potential_nonneg_of_integrable prior s z (t,Δ) hp (hInt t ht Δ hΔ)⟩,?_,
    centeredPotential_zero prior s z p⟩
  intro t ht
  apply potential_convexOn_of_integrable prior s z t hp _ (convex_closedBall _ _)
  intro Δ hΔ
  exact hInt t ht Δ (by simpa only [mem_closedBall,dist_zero_right] using hΔ)

end SqrtDiffusion.CurrentMatching.Picard
