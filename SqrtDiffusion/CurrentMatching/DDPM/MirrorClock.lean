import SqrtDiffusion.CurrentMatching.DDPM.ConcaveClock

/-! The reflected exponential clock is a genuine continuous concave clock. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SqrtDiffusion.CurrentMatching.DDPM
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Algorithm.Execution
variable {ι : Type*} [Fintype ι] {h : ℝ}

theorem reversalNode_twice {a b : ℝ} (hab : a≤b) (t : Icc a b) :
    reversalNode hab (reversalNode hab t)=t := by
  apply Subtype.ext
  change a+b-(a+b-(t:ℝ))=t
  ring

theorem continuous_physicalClockNode_one (hh : 0≤h) :
    Continuous (physicalClockNode (by norm_num : (0:ℝ)<1) hh) := by
  apply Continuous.subtype_mk
  exact (continuous_correctorClock 1).comp (continuous_subtype_val.comp continuous_projIcc)

def clockMirrorNode (hh : 0≤h) (t : Icc (0:ℝ) h) : Icc (0:ℝ) (exponentialClockEnd h) :=
  reversalNode (correctorClock_nonneg (by norm_num : (0:ℝ)<1) hh)
    (physicalClockNode (by norm_num : (0:ℝ)<1) hh (reversalNode hh t))

theorem continuous_clockMirrorNode (hh : 0≤h) : Continuous (clockMirrorNode hh) :=
  (continuous_reversalNode _).comp ((continuous_physicalClockNode_one hh).comp
    (continuous_subtype_val.comp (continuous_reversalNode hh)))

def clockMirror (hh : 0≤h) (w : VectorPath 0 (exponentialClockEnd h) ι) : VectorPath 0 h ι :=
  ⟨fun t => w (clockMirrorNode hh t),w.continuous.comp (continuous_clockMirrorNode hh)⟩

theorem clockMirrorNode_zero (hh : 0≤h) :
    clockMirrorNode hh ⟨0,le_rfl,hh⟩=⟨0,le_rfl,correctorClock_nonneg (by norm_num : (0:ℝ)<1) hh⟩ := by
  apply Subtype.ext
  change 0+correctorClock 1 h-correctorClock 1 (projIcc 0 h hh (0+h-0))=0
  simp only [zero_add,sub_zero]
  rw [projIcc_of_mem hh ⟨hh,le_rfl⟩,sub_self]

theorem clockMirror_zero (hh : 0≤h) (w : VectorPath 0 (exponentialClockEnd h) ι) :
    clockMirror hh w ⟨0,le_rfl,hh⟩=w ⟨0,le_rfl,correctorClock_nonneg (by norm_num : (0:ℝ)<1) hh⟩ := by
  change w (clockMirrorNode hh _)=_
  rw [clockMirrorNode_zero]

theorem clockMirror_reflected (hh : 0≤h) (w : VectorPath 0 (exponentialClockEnd h) ι) (t : Icc (0:ℝ) h) :
    clockMirror hh w (reversalNode hh t)=
      w (reversalNode (correctorClock_nonneg (by norm_num : (0:ℝ)<1) hh)
        (physicalClockNode (by norm_num : (0:ℝ)<1) hh t)) := by
  simp only [clockMirror,ContinuousMap.coe_mk,clockMirrorNode,reversalNode_twice]

end SqrtDiffusion.CurrentMatching.DDPM
