import SqrtDiffusion.November.ReplicaPosteriorNumerator
import SqrtDiffusion.November.PersistenceRegularResidual

open MeasureTheory ProbabilityTheory Real Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Channel
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The physical Gaussian-reference R/16 moment under the two regular-start predicates. -/
theorem persistence_regular_r16_of_replicas (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D s η p ch L Cclip Cn Cd cA Cf Cr τ₀ K₀ D2 B d1 : ℝ} (hD : 0≤D)
    (hm : (∫⁻ t,ENNReal.ofReal (‖t‖^2) ∂π₀)≤ENNReal.ofReal D)
    (hp : 1≤p) (hc : ch∈Ioc 0 (1/128:ℝ)) (hL : 1≤L) (he : η∈Ioc 0 1)
    (hK₀ : 1≤K₀) (hB : 0≤B) (coarse : η*d1≤L) (upper : D2≤B*d1)
    (tune : 72*ch*B≤1) (offset : (Cd*(cA*sqrt L))^2≤D2) (hN : 0≤Cn) (hV : 0≤Cd*cA)
    (clip : 16*(162*Cn*sqrt ch+6*(Cd*cA))≤Cclip) (rP : ℕ) (z : E) (p1 : z∈startP1 π₀ s K₀) :
    let γ : ℝ := 1/4096
    let sh := ch/(4*p)
    let h := 4*sh/L
    let R := Cclip*(2*sqrt (η*sh/h))
    let K := 4*K₀+128*(h*(Cd*(cA*sqrt L)))^2
    16*K≤γ*D2 → 3*sqrt (2*(exp 1*Cf^2+16/γ^2))≤Cn →
    ∀ hh : 0<h,
    let G := persistencePR π₀ hD hm s h η 0 h hh.le le_rfl hh.le z
    let Y := persistenceResidualNorm π₀ hD hm s η hh.le hh.le z
    z∈startP2 π₀ hD hm s h hh rP τ₀ L cA Cd Cr Cf →
    ∀ r∈Ioc 0 h, Integrable (fun w => Y r w^(4*p)) G ∧ (∫ w,Y r w^(4*p) ∂G)≤(R/16)^(4*p) := by
  intro γ sh h R K lower cn hh G Y p2
  have pk : 1≤K := by dsimp only [K];nlinarith only [hK₀,sq_nonneg (h*(Cd*(cA*sqrt L)))]
  have gp : 0<γ := by norm_num [γ]
  have sharp := persistence_numerator_of_replicas π₀ (memLp_prior_of_nn_moment π₀ hm) (by linarith : 2≤4*p) gp pk hL lower cn
  have pp := zero_lt_one.trans_le hp
  have pl := zero_lt_one.trans_le hL
  have mesh : h*p*L=ch := by dsimp [h,sh];field_simp
  have small : h≤1/128 := by
    apply le_trans _ hc.2
    rw [←mesh]
    exact (le_mul_of_one_le_right hh.le hp).trans (le_mul_of_one_le_right (mul_nonneg hh.le pp.le) hL)
  have hc1 : ch∈Ioc 0 1 := ⟨hc.1,by linarith [hc.2]⟩
  apply persistence_calibrated_residual π₀ hD hm hp hc1 hL he gp pk hB coarse upper
    (show 8*K≤γ*D2 by linarith only [pk,lower]) tune offset hN hV clip sharp rP z hh p2
  exact fun v hv => persistence_exact_flow_centered_exp π₀ hD hm hh small (zero_le_one.trans hK₀) rP z p1 p2 hv


/-- Exact low-to-high probability on the physical reverse kernel at a fixed regular start. -/
theorem persistence_regular_reverse_high_of_replicas (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D s η p ch L Cclip Cn Cd cA Cf Cr τ₀ K₀ D2 B d1 T A : ℝ} (hD : 0≤D)
    (hm : (∫⁻ t,ENNReal.ofReal (‖t‖^2) ∂π₀)≤ENNReal.ofReal D)
    (hp : 1≤p) (hc : ch∈Ioc 0 (1/128:ℝ)) (hL : 1≤L) (he : η∈Ioc 0 1)
    (hK₀ : 1≤K₀) (hB : 0≤B) (coarse : η*d1≤L) (upper : D2≤B*d1)
    (tune : 72*ch*B≤1) (offset : (Cd*(cA*sqrt L))^2≤D2)
    (hN : 0≤Cn) (hV : 0≤Cd*cA) (hC : 0<Cclip) (hA : 0≤A)
    (clip : 16*(162*Cn*sqrt ch+6*(Cd*cA))≤Cclip) (energy : 3*ch*Cclip^2≤2)
    (rP : ℕ) (z : E) (p1 : z∈startP1 π₀ s K₀) (hT : 0<T) :
    let γ : ℝ := 1/4096
    let sh := ch/(4*p)
    let h := 4*sh/L
    let K := 4*K₀+128*(h*(Cd*(cA*sqrt L)))^2
    16*K≤γ*D2 → 3*sqrt (2*(exp 1*Cf^2+16/γ^2))≤Cn → 8*exp 3*(exp 1*Cf^2+16/γ^2)≤(A/16)^2 →

    ∀ lag : T≤h,
    let hh := hT.trans_le lag
    let st : s≤s+h := by linarith
    z∈startP2 π₀ hD hm s h hh rP τ₀ L cA Cd Cr Cf →
    (reversePathKernel π₀ hD hm he.1.le st z).real
      {w | A*L/16<sqrt (covarianceEnergy π₀ (s+T) (w ⟨s+T,by linarith,by linarith⟩))}≤6*(exp 1+1)*exp (-p) := by
  intro γ sh h K lower cn cal lag hh st p2
  have pk : 1≤K := by dsimp only [K];nlinarith only [hK₀,sq_nonneg (h*(Cd*(cA*sqrt L)))]
  have gp : 0<γ := by norm_num [γ]
  have sharp := persistence_numerator_of_replicas π₀ (memLp_prior_of_nn_moment π₀ hm) (by linarith : 2≤4*p) gp pk hL lower cn
  exact persistence_regular_reverse_high π₀ hD hm hp hc hL he hK₀ hB coarse upper tune offset hN hV hC hA
    clip energy rP z p1 hT (show 8*K≤γ*D2 by linarith only [pk,lower]) cal sharp lag p2

end SqrtDiffusion.November
