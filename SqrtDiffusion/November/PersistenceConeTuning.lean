import SqrtDiffusion.November.PersistenceRetainedMass
open Set Real
noncomputable section
namespace SqrtDiffusion.November

/-- The short-time charge uses γpτ₀. A large constant relating the P1
budget to d₁ can be absorbed in γ, leaving the manuscript's τ₀ intact. -/
theorem persistence_origin_tuning {p d₁ H K V B γ : ℝ} (hp : 0<p) (hD : 1≤d₁)
    (hH : 0≤H) (hB : 1≤B) (hK : K≤B*d₁) (v : V^2≤B*d₁)
    (cone : γ∈Icc 0 (1/(65536*B):ℝ)) :
    let τ₀ := min H (1/(p*d₁))
    96*γ*(2*p)*τ₀≤1/32 ∧ 96*γ*(2*p)*τ₀*(64*K+V^2)≤1 := by
  intro τ₀
  have dp : 0<d₁ := by linarith
  have bp : 0<B := by linarith
  have τ0 : 0≤τ₀ := le_min hH (by positivity)
  have limit : p*τ₀*d₁≤1 := by
    have h := (le_div_iff₀ (mul_pos hp dp)).mp (min_le_right H (1/(p*d₁)))
    linarith only [h]
  have gb : γ*(65536*B)≤1 := (le_div_iff₀ (by positivity)).mp cone.2
  have gbd : (γ*B)*(p*τ₀*d₁)≤1/65536 := by
    apply (mul_le_mul_of_nonneg_left limit (mul_nonneg cone.1 bp.le)).trans
    linarith only [gb]
  have pt : p*τ₀≤1 := (le_mul_of_one_le_right (mul_nonneg hp.le τ0) hD).trans limit
  have g : γ≤1/65536 := by
    nlinarith only [gb,mul_le_mul_of_nonneg_left hB cone.1]
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left pt cone.1,g]
  · nlinarith only [mul_le_mul_of_nonneg_left hK (mul_nonneg (mul_nonneg cone.1 hp.le) τ0),
      mul_le_mul_of_nonneg_left v (mul_nonneg (mul_nonneg cone.1 hp.le) τ0),gbd]

theorem persistence_net_tuning {K p V : ℝ} (hK : 1≤K) (hp : 0<p) :
    let ρ := 1/(24*p*(64*K+V^2))
    0<ρ ∧ 24*p*ρ*(64*K+V^2)=1 := by
  intro ρ
  have K0 : 0<K := by linarith
  have pos : 0<64*K+V^2 := by positivity
  exact ⟨by dsimp only [ρ];positivity,by dsimp only [ρ];field_simp⟩
end SqrtDiffusion.November
