import SqrtDiffusion.CurrentMatching.Picard.AnalyticVector
import SqrtDiffusion.CurrentMatching.Picard.PotentialFinite

/-! Fixed-time potential convexity has no displacement restriction.
The exponential integral is genuine at each displacement, with a proof
envelope whose additive scale may depend on that displacement. -/
noncomputable section
open MeasureTheory Set SqrtDiffusion.Posterior Real
namespace SqrtDiffusion.CurrentMatching.Picard
open SqrtDiffusion.Predictor.NovemberCausal
variable {ι : Type} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

theorem potential_integrable_all_displacements (s : ℝ) {D Cstart L h γ τ₀ p : ℝ}
    (hD : 1≤D) (hh : 0<h) (hh1 : h≤1/8) (hγ : 0≤γ) (hγ1 : γ≤1/4)
    (hτ : 0≤τ₀) (hτh : τ₀≤h) (hp : 0≤p)
    (hSmall : p*h≤1/(512*(exp 1+(exp 1)^2)))
    {z : EuclideanSpace ℝ ι} (hz : z∈initialSet prior s D Cstart L)
    {t : ℂ} (ht : t∈centeredPicardTimeDomain h γ τ₀) (Δ : EuclideanSpace ℂ ι) :
    Integrable (fun x => exp (centeredPotentialIntegrand prior s z (t,Δ) p x))
      (SqrtDiffusion.Channel.posterior prior s z) := by
  let A := ‖Δ‖/h
  let D' := D+A^2
  have hA0 : 0≤A := div_nonneg (norm_nonneg _) hh.le
  have hD' : 1≤D' := by unfold D'; nlinarith [sq_nonneg A]
  have hDD' : D≤D' := by unfold D'; nlinarith [sq_nonneg A]
  have hz' : z∈initialSet prior s D' Cstart L :=
    ⟨hz.1,hz.2.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hDD' (by norm_num)))⟩
  have hAmp : A≤sqrt (512*D') := by
    apply (sq_le_sq₀ hA0 (sqrt_nonneg _)).mp
    rw [sq_sqrt (by positivity : 0≤512*D')]
    unfold D'
    nlinarith [sq_nonneg A]
  have hΔ : ‖Δ‖≤h*A := by
    unfold A
    exact le_of_eq (by field_simp)
  exact ((initial_potential_properties prior s hD' hh.le hh1 hγ hγ1 hτ hτh hp hAmp hSmall hz').1 t ht Δ hΔ).1

theorem potential_convex_all_displacements (s : ℝ) {D Cstart L h γ τ₀ p : ℝ}
    (hD : 1≤D) (hh : 0<h) (hh1 : h≤1/8) (hγ : 0≤γ) (hγ1 : γ≤1/4)
    (hτ : 0≤τ₀) (hτh : τ₀≤h) (hp : 0≤p)
    (hSmall : p*h≤1/(512*(exp 1+(exp 1)^2)))
    {z : EuclideanSpace ℝ ι} (hz : z∈initialSet prior s D Cstart L)
    {t : ℂ} (ht : t∈centeredPicardTimeDomain h γ τ₀) :
    ConvexOn ℝ univ (fun Δ : EuclideanSpace ℂ ι => centeredPotential prior s z (t,Δ) p) :=
  potential_convexOn_of_integrable prior s z t hp univ convex_univ
    (fun Δ _ => potential_integrable_all_displacements prior s hD hh hh1 hγ hγ1 hτ hτh hp hSmall hz ht Δ)

theorem centeredPartition_ne_zero_iff (s : ℝ) (z : EuclideanSpace ℝ ι) (v : EulerTiltParameter ι) :
    centeredPartition prior s z v≠0 ↔ channelComplexTiltPartition prior s z v≠0 := by
  unfold centeredPartition
  rw [centeredLikelihood_partition]
  exact mul_ne_zero_iff.trans (and_iff_right (Complex.exp_ne_zero _))

theorem holomorphic_velocity_at (s : ℝ) (z : EuclideanSpace ℝ ι)
    {v : EulerTiltParameter ι} (hv : 0<((Complex.exp v.1)^2).re)
    (hZ : centeredPartition prior s z v≠0) :
    DifferentiableAt ℂ (centeredVelocity prior s z) v :=
  differentiableAt_centeredVelocity prior s z hv ((centeredPartition_ne_zero_iff prior s z v).1 hZ)

theorem real_velocity (s τ : ℝ) (z Δ : EuclideanSpace ℝ ι) :
    centeredVelocity prior s z (channelComplexRealParameter τ Δ)=
      realEuclideanComplexification
        (SqrtDiffusion.Channel.posteriorMean prior (s+τ) (channelEulerPoint prior s τ z Δ)-
          exp τ • SqrtDiffusion.Channel.posteriorMean prior s z) :=
  centeredVelocity_real prior s τ z Δ

end SqrtDiffusion.CurrentMatching.Picard
