import DiffusionLower.Revision20261203.PreprocessingSineActualBorel
import DiffusionLower.Revision20261203.PreprocessingFreshTest

/-! Final quantitative bookkeeping for the genuine signed orthant test:
visibility is charged to the true online queries, and its calibrated
geometric windows remain visible at the actual terminal variance. -/

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1900000

def sineCalibratedGridCount (M B δ : ℝ) : ℕ := 1+⌊log (1/(10*M*sqrt δ))/log B⌋₊

theorem sineCalibratedGrid_frequency_terminal {M B δ : ℝ}
    (hM : 0<M) (hB : 1<B) (hδ : 0<δ) (hδM : 10*M*sqrt δ≤1)
    (i : Fin (sineCalibratedGridCount M B δ)) :
    δ*(M*B^(i:ℕ))^2≤1/100 := by
  let a := 10*M*sqrt δ
  let w := log (1/a)/log B
  have ha : 0<a := by unfold a; positivity
  have hb : 0<log B := log_pos hB
  have hw : 0≤w := div_nonneg (log_nonneg ((one_le_div ha).2 hδM)) hb.le
  have hN : (i:ℕ)≤⌊w⌋₊ := by
    have h := i.isLt
    change (i:ℕ)<1+⌊w⌋₊ at h
    omega
  have hi : (i:ℝ)≤w := (by exact_mod_cast hN : (i:ℝ)≤(⌊w⌋₊:ℝ)).trans (Nat.floor_le hw)
  have hLog : (i:ℝ)*log B≤log (1/a) := (le_div_iff₀ hb).1 hi
  have hP : B^(i:ℕ)≤1/a := by
    have H := exp_le_exp.2 hLog
    rw [exp_nat_mul,exp_log ((by norm_num : (0:ℝ)<1).trans hB),
      exp_log (by positivity : 0<1/a)] at H
    exact H
  have hA : a * B^(i:ℕ)≤1 := by simpa only [mul_comm] using (le_div_iff₀ ha).1 hP
  have hBound := (sq_le_sq₀ (by positivity : 0≤a*B^(i:ℕ)) zero_le_one).2 hA
  rw [one_pow] at hBound
  unfold a at hBound
  have he : (10*M*sqrt δ*B^(i:ℕ))^2=100*(δ*(M*B^(i:ℕ))^2) := by
    rw [mul_pow,mul_pow,mul_pow,sq_sqrt hδ.le]
    ring
  rw [he] at hBound
  linarith only [hBound]

theorem small_smoothing_true_count_lower {S : Type*} [MeasurableSpace S]
    (ν : Measure S) [IsProbabilityMeasure ν] (p a seen tv : S → ℝ)
    {r h δroot : ℝ} {k : ℕ} {q : ℝ≥0∞} (hk : 0<k) (hQ : q≠∞)
    (hp : Integrable p ν) (ha : Integrable a ν) (hv : Integrable seen ν) (hTV : Integrable tv ν)
    (hMask : ∀ s, (1/5:ℝ)*(1-seen s-4*r*h)-4*r*δroot≤p s)
    (hTest : ∀ s, p s-a s≤2*tv s)
    (hSeen : (∫ s, seen s ∂ν)≤1/4) (hAcc : (∫ s, tv s ∂ν)≤1/100)
    (hStrip : r*h≤1/100) (hNoise : r*δroot≤1/400)
    (hCount : (∫ s, a s ∂ν)≤2*(6*(k:ℝ≥0∞)⁻¹*q).toReal) :
    ENNReal.ofReal ((k:ℝ)/120)≤q := by
  let u := fun s => (1/5:ℝ)*(1-seen s-4*r*h)-4*r*δroot
  have hU : Integrable u ν :=
    ((((integrable_const (1:ℝ)).sub hv).sub (integrable_const _)).const_mul _).sub (integrable_const _)
  have h1 := integral_mono hU hp hMask
  have h2 := integral_mono (hp.sub ha) (hTV.const_mul 2) hTest
  let C := (1/5:ℝ)*(1-4*r*h)-4*r*δroot
  have hUeq : u=fun s => C-(1/5:ℝ)*seen s := funext (fun s => by unfold u C; ring)
  rw [hUeq,integral_sub (integrable_const C) (hv.const_mul (1/5:ℝ)),integral_const,
    probReal_univ,one_smul,integral_const_mul] at h1
  unfold C at h1
  change (∫ s, p s - a s ∂ν) ≤ (∫ s, 2 * tv s ∂ν) at h2
  rw [integral_sub hp ha,integral_const_mul] at h2
  have hA : (1/10:ℝ)≤∫ s, a s ∂ν := by
    nlinarith only [h1,h2,hSeen,hAcc,hStrip,hNoise]
  have hB := hA.trans hCount
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofNat,ENNReal.toReal_inv,
    ENNReal.toReal_natCast] at hB
  have hkR : 0<(k:ℝ) := by exact_mod_cast hk
  have hD : (k:ℝ)/120≤q.toReal := by
    have H : 1/10≤12*q.toReal/(k:ℝ) := by
      calc
        _ ≤ 2*(6*(k:ℝ)⁻¹*q.toReal) := hB
        _ = _ := by ring
    have H' := (le_div_iff₀ hkR).1 H
    linarith only [H']
  exact (ENNReal.ofReal_le_ofReal hD).trans_eq (ENNReal.ofReal_toReal hQ)

end
end DiffusionLower.Revision20261203
