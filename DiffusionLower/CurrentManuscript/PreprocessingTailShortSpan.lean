import DiffusionLower.CurrentManuscript.PreprocessingTailPair
import DiffusionLower.CurrentManuscript.TailShortSpan

/-! The tiny-accuracy preprocessing branch uses current paired score fields and a genuine matching-batch coupling. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set SqrtDiffusion
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript
open Revision20261203
variable {d N : ℕ} {Ω Λ S : Type*}
  [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace S]

theorem current_tail_batch_short_span (hd : 1≤d) {J esc ε : ℝ}
    (hJ : 128≤J) (hJd : J≤d) (hε : 0<ε) (hε' : ε≤Real.exp (-4*J))
    (hN : (N:ℝ)≤Real.exp J)
    (A : OriginalPrep d N Ω S) (F : OriginalFresh d N S Λ) (kind : TrainingKind)
    (offline : Measure Ω) (fresh : Measure Λ) [IsProbabilityMeasure offline] [IsProbabilityMeasure fresh]
    (hAcc : ∀ I ∈ allTimeBothScoresClass d d 1 esc 258,
      (∫ x, ambientConditionalLoss true A F fresh I x ∂originalTrainingLaw kind 1 I.prior offline)≤ε) :
    esc^2*J≤327680*ε^2 := by
  let β := Real.exp (-2*J)
  let R := Real.exp J/4
  let h := 256*ε*Real.exp J
  have hexp : 4*Real.exp (-4*J)≤Real.exp (-2*J) := by
    have hh := mul_le_mul_of_nonneg_right (show (4:ℝ)≤Real.exp (2*J) by linarith [Real.add_one_le_exp (2*J)])
      (Real.exp_pos (-4*J)).le
    rw [← Real.exp_add,show 2*J+-4*J=-2*J by ring] at hh
    exact hh
  have hε4 : 4*ε≤Real.exp (-2*J) :=
    (mul_le_mul_of_nonneg_left hε' (by norm_num : (0:ℝ)≤4)).trans hexp
  have hp := short_tail_parameters (by exact_mod_cast hd : (1:ℝ)≤d) (by linarith : 64≤J)
    (by positivity : 0<4*ε) hε4
  obtain ⟨hβ,hβsmall,hβ',haR,hR,hlog,hlogβ,hh,hh1,hmass⟩ := hp
  have heqh : 64*(4*ε)*Real.exp J=h := by dsimp [h]; ring
  rw [heqh] at hh hh1 hmass
  change h^2*β=4096*(4*ε)^2 at hmass
  have hmass' : h^2*β=65536*ε^2 := by nlinarith only [hmass]
  have hsquare : (h*Real.sqrt β)^2=(256*ε)^2 := by rw [mul_pow,Real.sq_sqrt hβ.le,hmass']; ring
  have hsqrt : h*Real.sqrt β=256*ε := (sq_eq_sq₀ (mul_nonneg hh (Real.sqrt_nonneg _)) (by positivity)).mp hsquare
  have hsep : 4*ε<h*Real.sqrt β/32 := by rw [hsqrt]; linarith
  have hcancel : (Real.exp J)^2*β=1 := by
    dsimp [β]
    rw [pow_two,← Real.exp_add,← Real.exp_add]
    convert Real.exp_zero using 1
    ring
  have hprod : Real.exp J*(h*β)=256*ε := by
    dsimp [h]
    calc
      _ = 256*ε*((Real.exp J)^2*β) := by ring
      _ = _ := by rw [hcancel]; ring
  have htiny : Real.exp (-4*J)≤1/512 := by
    rw [show -4*J=-(4*J) by ring,Real.exp_neg,one_div]
    apply (inv_le_inv₀ (Real.exp_pos (4*J)) (by norm_num : (0:ℝ)<512)).mpr
    linarith [Real.add_one_le_exp (4*J)]
  have hBatch : (N:ℝ)*(h*β)≤1/2 := by
    calc
      _ ≤ Real.exp J*(h*β) := mul_le_mul_of_nonneg_right hN (mul_nonneg hh hβ.le)
      _ = 256*ε := hprod
      _ ≤ 1/2 := by linarith [hε'.trans htiny]
  have haR' : Real.sqrt (1:ℝ)/4<R := by simpa only [Real.sqrt_one] using haR
  have hlog' : Real.log (R/(Real.sqrt (1:ℝ)/4))=J := by simpa only [Real.sqrt_one] using hlog
  have hspan : -Real.log β≤2*Real.log (R/(Real.sqrt (1:ℝ)/4)) := by rw [hlog',hlogβ]
  have hs := current_tail_batch_paired_accuracy hd (by norm_num : (0:ℝ)<1) (by norm_num) haR' hβ hβ' hR
    (by rw [hlog']; linarith) hh hh1 hβsmall hspan (hlog'.trans_le hJd) hBatch hε.le hsep A F kind offline fresh hAcc
  rw [hlog'] at hs
  have hb := (lt_div_iff₀ (by linarith : 0<J)).mp
    (show esc^2<5*h^2*β/J by convert hs using 1; ring)
  rw [show 5*h^2*β=5*(h^2*β) by ring,hmass'] at hb
  linarith

end DiffusionLower.CurrentManuscript
