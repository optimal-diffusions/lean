import SqrtDiffusion.CurrentMatching.DDPM.MirrorClock
import SqrtDiffusion.CurrentMatching.DDPM.ReversedExponential

/-! Causal integration-by-parts formula for the two-reversal exponential clock. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SqrtDiffusion.CurrentMatching.DDPM
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Algorithm.Execution
variable {ι : Type*} [Fintype ι] {h : ℝ}

theorem reversedClock_formula (hh : 0≤h) (w : VectorPath 0 (exponentialClockEnd h) ι) (t : Icc (0:ℝ) h) :
    reversePath hh (dampedClockPathTransform (by norm_num : (0:ℝ)<1) hh
      (reversePath (correctorClock_nonneg (by norm_num : (0:ℝ)<1) hh) w)) t=
      Real.exp ((t:ℝ)-h) • clockMirror hh w t-
        Real.exp (-h) • w ⟨0,le_rfl,correctorClock_nonneg (by norm_num : (0:ℝ)<1) hh⟩-
          ∫ v in (0:ℝ)..(t:ℝ),Real.exp (v-h) • forcingExtension hh (clockMirror hh w) v := by
  let r:=reversalNode hh t
  let H : Icc (0:ℝ) h:=⟨h,hh,le_rfl⟩
  let v:=reversePath (correctorClock_nonneg (by norm_num : (0:ℝ)<1) hh) w
  let Y:=forcingExtension hh (clockMirror hh w)
  have hY : Continuous Y:=Y.continuous
  have hYt : Y t=clockMirror hh w t:=forcingExtension_of_mem hh _ t.property
  have hY0 : Y 0=w ⟨0,le_rfl,correctorClock_nonneg (by norm_num : (0:ℝ)<1) hh⟩ := by
    rw [show Y 0=clockMirror hh w ⟨0,le_rfl,hh⟩ from forcingExtension_of_mem hh _ ⟨le_rfl,hh⟩,clockMirror_zero]
  have hDiff (q : Icc (0:ℝ) h) :
      v (physicalClockNode (by norm_num : (0:ℝ)<1) hh q)-
        v (physicalClockNode (by norm_num : (0:ℝ)<1) hh r)=
      Y t-Y (h-(q:ℝ)) := by
    have hYq : Y (h-(q:ℝ))=clockMirror hh w (reversalNode hh q) :=
      by simpa only [Y,reversalNode,zero_add] using
        forcingExtension_of_mem hh (clockMirror hh w) (reversalNode hh q).property
    rw [hYt,hYq,clockMirror_reflected]
    change (w _-w _)-(w _-w _)=w (clockMirrorNode hh t)-w _
    change (w _-w _)-(w _-w _)=w (reversalNode _ (physicalClockNode (by norm_num : (0:ℝ)<1) hh r))-w _
    abel
  have hSuffix:=dampedClockPathTransform_suffix (by norm_num : (0:ℝ)<1) hh v r H r.property.2
  have hD0 : Y (h-(H:ℝ))=Y 0:=by dsimp [H]; rw [sub_self]
  have hIntegral : (∫ q in (r:ℝ)..(H:ℝ),Real.exp (-1*q) •
      (v (physicalClockNode (by norm_num : (0:ℝ)<1) hh q)-
        v (physicalClockNode (by norm_num : (0:ℝ)<1) hh r)))=
      ∫ q in (h-(t:ℝ))..h,Real.exp (-q) • (Y t-Y (h-q)) := by
    have hr : (r:ℝ)=h-(t:ℝ) := by dsimp [r,reversalNode]; ring
    rw [hr,show (H:ℝ)=h from rfl]
    apply intervalIntegral.integral_congr
    intro q hq
    rw [uIcc_of_le (show h-(t:ℝ)≤h by linarith [t.property.1])] at hq
    have hq' : q∈Icc (0:ℝ) h:=⟨by linarith [t.property.2,hq.1],hq.2⟩
    simpa only [neg_one_mul,hr] using
      congrArg (fun z : EuclideanSpace ℝ ι => Real.exp (-q) • z) (hDiff ⟨q,hq'⟩)
  simp only [one_smul] at hSuffix
  rw [hDiff H,hD0,hIntegral] at hSuffix
  have hFormula:=reversed_exponential_integral Y hY h t
  rw [hYt,hY0] at hFormula
  change _= _
  calc
    _ = Real.exp (-h) • (Y t-Y 0)+
        ∫ q in (h-(t:ℝ))..h,Real.exp (-q) • (Y t-Y (h-q)) := by
      simpa only [v,H,r,reversePath,ContinuousMap.coe_mk,one_mul,neg_one_mul] using hSuffix
    _ = _ := by simpa only [hYt,hY0,Y] using hFormula

end SqrtDiffusion.CurrentMatching.DDPM
