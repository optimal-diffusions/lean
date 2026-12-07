import SqrtDiffusion.November.PersistenceZeroPotential
import SqrtDiffusion.November.PersistenceShortCharge

open MeasureTheory Real Set SqrtDiffusion.Channel
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November

/-- Quantitative cone geometry of the exact complex Picard neighborhood. -/
theorem persistence_cone_bounds {H γ τ₀ : ℝ} (hH : H≤1/16) (hg : γ∈Icc 0 (1/100:ℝ))
    (hτ : τ₀∈Icc 0 H) {t : ℂ} (ht : t∈startPicardDomain H γ τ₀) :
    ‖t‖≤2*H ∧ (12*γ*τ₀<‖t‖ →
      ∀ σ∈({-1,1}:Finset ℝ),
        let a := transportSign σ (Complex.exp t-1)
        let c := -transportSign σ ((Complex.exp t-1)^2)/2
        0≤a ∧ a≤8*H ∧ |c|≤16*H^2) := by
  obtain ⟨τ,hτr,hd⟩ := ht
  let r := ‖t‖
  let d := ‖t-(τ:ℂ)‖
  have htτ : r≤d+τ := by simpa [r,d,abs_of_nonneg hτr.1] using norm_add_le (t-(τ:ℂ)) (τ:ℂ)
  have hτt : τ≤r+d := by
    have hh := norm_sub_le t (t-(τ:ℂ))
    simpa [r,d,abs_of_nonneg hτr.1] using hh
  change d≤2*γ*(τ+τ₀) at hd
  have gd : 0≤d := norm_nonneg _
  have r0 : 0≤r := norm_nonneg _
  have hr : r≤2*H := by
    nlinarith only [hd,htτ,hτr.2,mul_le_mul_of_nonneg_right hg.2 (add_nonneg hτr.1 hτ.1),hτ.2,hτ.1]
  refine ⟨hr,?_⟩
  intro long σ hσ
  have dr : d≤r/5 := by
    have tmp := mul_le_mul_of_nonneg_right hg.2 hτr.1
    dsimp only [d,r] at *
    nlinarith only [hd,long,tmp,hτt,r0]
  have hR : r≤1/8 := by linarith
  have le1 : ‖t‖≤1 := by linarith only [hR]
  let α := Complex.exp t-1
  have diff : ‖α-t‖≤r/8 := by
    apply (Complex.norm_exp_sub_one_sub_id_le le1).trans
    nlinarith only [mul_le_mul_of_nonneg_right hR r0]
  have normA : ‖α‖≤2*r := Complex.norm_exp_sub_one_le le1
  have hRe := (abs_le.mp (Complex.abs_re_le_norm (t-(τ:ℂ)))).1
  have hIm := Complex.abs_im_le_norm (t-(τ:ℂ))
  simp only [Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,sub_zero] at hRe hIm
  have hRa := (abs_le.mp (Complex.abs_re_le_norm (α-t))).1
  have hIa := abs_le.mp (Complex.abs_im_le_norm (α-t))
  simp only [Complex.sub_re,Complex.sub_im] at hRa hIa
  have sig (z : ℂ) : |transportSign σ z|≤2*‖z‖ := by
    have hs : |σ|=1 := by simp only [Finset.mem_insert,Finset.mem_singleton] at hσ;rcases hσ with rfl|rfl <;> norm_num
    apply (abs_add_le _ _).trans
    rw [abs_mul,hs,one_mul]
    linarith only [Complex.abs_re_le_norm z,Complex.abs_im_le_norm z]
  have pos : 0≤transportSign σ α := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hσ
    have il := (abs_le.mp hIm).1
    have iu := (abs_le.mp hIm).2
    rcases hσ with rfl|rfl <;> simp only [transportSign,neg_mul,one_mul] <;>
      linarith only [htτ,dr,hRe,hRa,hIa.1,hIa.2,il,iu,diff]
  refine ⟨pos,?_,?_⟩
  · linarith only [le_abs_self (transportSign σ α),sig α,normA,hr]
  · rw [abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have aux := sig (α^2)
    rw [norm_pow] at aux
    have ah : ‖α‖≤4*H := by linarith only [normA,hr]
    nlinarith only [aux,pow_le_pow_left₀ (norm_nonneg α) ah 2]

theorem persistence_far_calibration {H K L p a c : ℝ} (hH : 0≤H) (hK : 1≤K) (hL : 0≤L)
    (hp : 1≤p) (ha : a∈Icc 0 (8*H)) (hc : |c|≤16*H^2)
    (dim : (p*H)^2*K≤1/16384) (cov : p*H*L≤1/128) :
    let k := 2*p
    let w := k*|c|+k^2*a^2/2
    0≤a ∧ k*a*L≤1/2 ∧ w≤1/32 ∧ k*|c| * (32*K)+2*k^2*a^2*L^2+32*w*K≤1 := by
  intro k w
  have p0 := zero_le_one.trans hp
  have K0 := zero_le_one.trans hK
  have a2 := pow_le_pow_left₀ ha.1 ha.2 2
  have wp : w≤160*(p*H)^2 := by
    dsimp only [w,k]
    nlinarith only [mul_le_mul_of_nonneg_left hc p0,mul_le_mul_of_nonneg_left a2 (sq_nonneg p),
      mul_nonneg (mul_nonneg p0 (sub_nonneg.mpr hp)) (sq_nonneg H)]
  have dim' : (p*H)^2≤1/16384 := (le_mul_of_one_le_right (sq_nonneg _) hK).trans dim
  have sk : k*a*L≤16*(p*H*L) := by
    dsimp only [k];nlinarith only [mul_le_mul_of_nonneg_right ha.2 (mul_nonneg p0 hL)]
  have cv2 := pow_le_pow_left₀ (mul_nonneg (mul_nonneg p0 hH) hL) cov 2
  refine ⟨ha.1,by linarith only [sk,cov],by linarith only [wp,dim'],?_⟩
  dsimp only [k]
  nlinarith only [mul_le_mul_of_nonneg_left hc (mul_nonneg p0 K0),
    mul_nonneg (mul_nonneg (mul_nonneg p0 (sub_nonneg.mpr hp)) (sq_nonneg H)) K0,
    mul_le_mul_of_nonneg_right a2 (mul_nonneg (sq_nonneg p) (sq_nonneg L)),cv2,
    mul_le_mul_of_nonneg_right wp K0,dim]
end SqrtDiffusion.November
