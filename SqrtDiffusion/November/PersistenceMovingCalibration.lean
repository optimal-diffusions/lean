import SqrtDiffusion.November.PersistencePicardTransport
import SqrtDiffusion.November.PersistenceZeroExitMass

open MeasureTheory Real Set SqrtDiffusion.Channel
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem persistence_moving_far_calibration {H K L p a c B₀ B₁ : ℝ} (hH : 0≤H) (hK : 1≤K)
    (hL : 0≤L) (hp : 1≤p) (ha : a∈Icc 0 (8*H)) (hc : |c|≤16*H^2)
    (hb₀ : 0≤B₀) (hb₁ : 0≤B₁) (amp : 4*p*B₀≤1/8) (jac : 4*p*B₁≤1/8)
    (dim : (p*H)^2*K≤1/65536) (cov : p*H*L≤1/256) :
    let k := 4*p
    let w := k*|c|+k^2*a^2
    0≤a ∧ k*(a*L+B₁)≤1/2 ∧ w≤1/32 ∧ k*|c| * (32*K)+k^2*B₀^2+
      4*k^2*(a^2*L^2+B₁^2)+32*w*K≤1 := by
  intro k w
  have p0 := zero_le_one.trans hp
  have K0 := zero_le_one.trans hK
  have a2 := pow_le_pow_left₀ ha.1 ha.2 2
  have wp : w≤1088*(p*H)^2 := by
    dsimp only [w,k]
    nlinarith only [mul_le_mul_of_nonneg_left hc p0,mul_le_mul_of_nonneg_left a2 (sq_nonneg p),
      mul_nonneg (mul_nonneg p0 (sub_nonneg.mpr hp)) (sq_nonneg H)]
  have dim' := (le_mul_of_one_le_right (sq_nonneg (p*H)) hK).trans dim
  have sk := mul_le_mul_of_nonneg_right ha.2 (mul_nonneg p0 hL)
  have cv2 := pow_le_pow_left₀ (mul_nonneg (mul_nonneg p0 hH) hL) cov 2
  have bs0 := pow_le_pow_left₀ (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤4) p0) hb₀) amp 2
  have bs1 := pow_le_pow_left₀ (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤4) p0) hb₁) jac 2
  refine ⟨ha.1,?_,by linarith only [wp,dim'],?_⟩
  · dsimp only [k];nlinarith only [sk,cov,jac]
  · dsimp only [k]
    nlinarith only [mul_le_mul_of_nonneg_left hc (mul_nonneg p0 K0),
      mul_nonneg (mul_nonneg (mul_nonneg p0 (sub_nonneg.mpr hp)) (sq_nonneg H)) K0,
      mul_le_mul_of_nonneg_right a2 (mul_nonneg (sq_nonneg p) (sq_nonneg L)),cv2,
      mul_le_mul_of_nonneg_right wp K0,dim,bs0,bs1]

/-- A single charge covers the entire time neighborhood. The spatial
derivative data are needed only outside the small disk. -/
theorem persistence_picard_charge (π₀ : Measure E) [IsProbabilityMeasure π₀] (hπ : MemLp id 2 π₀)
    {s K p L V B₀ B₁ ε H γ τ₀ : ℝ} (hK : 1≤K) (hp : 1≤p) (hL : 0≤L)
    (hH : H≤1/16) (hg : γ∈Icc 0 (1/16384:ℝ)) (hτ : τ₀∈Icc 0 H)
    (dim : (p*H)^2*K≤1/65536) (cov : p*H*L≤1/256)
    (prec : 96*γ*p*τ₀≤1/32) (near : 96*γ*p*τ₀*(64*K+V^2)≤1)
    (hb₀ : 0≤B₀) (hb₁ : 0≤B₁) (amp : 4*p*B₀≤1/8) (jac : 4*p*B₁≤1/8) (he : ε<1)
    (S : Set E) (hS : MeasurableSet S) (good : S⊆startP1 π₀ s K)
    (low : ∀ z∈S,sqrt (covarianceEnergy π₀ s z)≤L) {t : ℂ} (ht : t∈startPicardDomain H γ τ₀)
    (d : E→E×E) (md : Measurable d)
    (small : ‖t‖≤12*γ*τ₀ → ∀ z∈S,‖(d z).1‖+‖(d z).2‖≤V*‖t‖)
    (far : 12*γ*τ₀<‖t‖ → ∃ D : ℝ→E→E→L[ℝ]E, ∀ σ∈({-1,1}:Finset ℝ),
      PersistenceSpatialBounds π₀ s (4*p) (transportSign σ (Complex.exp t-1)) B₀ B₁ ε S
        (fun z => transportSignedField t σ (d z)) (D σ)) :
    (∫⁻ z in S,ENNReal.ofReal (exp (startPicardPotential π₀ s p z t (d z))) ∂outputLaw π₀ s)
      ≤1+4*(1+ENNReal.ofReal (exp 1)) := by
  have p0 := zero_le_one.trans hp
  have K0 := zero_le_one.trans hK
  have cone := persistence_cone_bounds hH ⟨hg.1,by linarith only [hg.2]⟩ hτ ht
  by_cases ns : ‖t‖≤12*γ*τ₀
  · have pr : 8*p*‖t‖≤1/32 := by
      nlinarith only [mul_le_mul_of_nonneg_left ns p0,prec]
    have v0 : 0≤64*K+V^2 := by positivity
    have ep : 8*p*‖t‖*(64*K+V^2)≤1 := by
      nlinarith only [mul_le_mul_of_nonneg_left ns (mul_nonneg p0 v0),near]
    calc
      _ ≤ ∫⁻ _ in S,ENNReal.ofReal (exp 1) ∂outputLaw π₀ s := by
        apply setLIntegral_mono' hS
        intro z hz
        exact ENNReal.ofReal_le_ofReal ((persistence_short_potential π₀ K0 p0 (good hz) t (d z)
          (by linarith only [cone.1,hH]) (small ns z hz) pr).trans (exp_le_exp.mpr ep))
      _ ≤ ∫⁻ _ : E,ENNReal.ofReal (exp 1) ∂outputLaw π₀ s := setLIntegral_le_lintegral _ _
      _ ≤ _ := by
        simp only [lintegral_const,measure_univ,mul_one]
        have h : ENNReal.ofReal (exp 1) ≤ 1+ENNReal.ofReal (exp 1) := le_add_self
        exact (h.trans (show 1+ENNReal.ofReal (exp 1) ≤ 4*(1+ENNReal.ofReal (exp 1)) from
          le_mul_of_one_le_left' (by norm_num))).trans le_add_self
  · have long := lt_of_not_ge ns
    obtain ⟨D,g⟩ := far long
    apply persistence_picard_far_charge π₀ hπ p0 hL hb₁ he S hS good low t d md D g
    intro σ hσ
    obtain ⟨ha,hu,hc⟩ := cone.2 long σ hσ
    exact persistence_moving_far_calibration (hτ.1.trans hτ.2) hK hL hp ⟨ha,hu⟩ hc hb₀ hb₁ amp jac dim cov
end SqrtDiffusion.November
