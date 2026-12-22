import SqrtDiffusion.Algorithm.DigestionLiteralLogFacts

/-! The exact source horizon turns exp(-4T) into the printed epsilon^4/16 remainder. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper.Count
open Real SqrtDiffusion.Algorithm.Digestion

theorem source_time_tail (p : Parameters) {d : ℕ} (hd : 1≤d)
    (hδ : 0<p.delta) (hδ1 : p.delta≤1) (he : 0<p.epsilon) :
    exp (-4*((p.config d).b-(p.config d).a))≤p.epsilon^4/16 := by
  have hd1 : (1:ℝ)≤d:=by exact_mod_cast hd
  have hd0 : (0:ℝ)<d:=zero_lt_one.trans_le hd1
  let A:=4*(d:ℝ)/p.epsilon^2
  have hA : 0<A:=by dsimp [A]; positivity
  have hT : -2*((p.config d).b-(p.config d).a)=log p.delta-log A := by
    change -2*(-log p.delta/2-(-log A/2))=_
    ring
  have hFirst : exp (-2*((p.config d).b-(p.config d).a))=p.delta*p.epsilon^2/(4*(d:ℝ)) := by
    rw [hT,exp_sub,exp_log hδ,exp_log hA]
    dsimp [A]
    field_simp
  have hSquare : exp (-4*((p.config d).b-(p.config d).a))=
      (exp (-2*((p.config d).b-(p.config d).a)))^2 := by
    rw [pow_two,←exp_add]
    congr 1
    ring
  have hR0 : 0≤p.delta*p.epsilon^2/(4*(d:ℝ)):=by positivity
  have hR : p.delta*p.epsilon^2/(4*(d:ℝ))≤p.epsilon^2/4 := by
    apply (div_le_iff₀ (by positivity : 0<4*(d:ℝ))).2
    have h1:=mul_le_mul_of_nonneg_right hδ1 (sq_nonneg p.epsilon)
    have h2:=mul_le_mul_of_nonneg_left hd1 (sq_nonneg p.epsilon)
    nlinarith only [h1,h2]
  rw [hSquare,hFirst]
  have hh:=pow_le_pow_left₀ hR0 hR 2
  convert hh using 1; ring

end SqrtDiffusion.CurrentUpper.Count
