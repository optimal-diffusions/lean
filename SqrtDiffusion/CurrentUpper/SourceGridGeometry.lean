import SqrtDiffusion.Algorithm.DigestionPureSchedule
import SqrtDiffusion.Algorithm.DigestionRealQueryDomain
import SqrtDiffusion.Algorithm.NovemberGridLengthLedger

/-! Every actual dyadic source length has the admissibility required by
the local analytic theorems. Feasible lengths also obey the original cutoff. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open Set
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.Algorithm.UniformDyadicSelector
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath

theorem source_grid_length_bounds (p : Parameters) {d : ℕ} (g : p.GridSetup d)
    (j : Level (p.scaleCount d)) :
    0<(p.config d).stepAt (p.gridCount d) j ∧
      (p.config d).sigma/(2*(p.config d).D)≤(p.config d).stepAt (p.gridCount d) j ∧
      (p.config d).stepAt (p.gridCount d) j≤
        (p.config d).sigma/max (Real.sqrt (p.config d).D) (p.eta*(p.config d).D) := by
  have hlo : (p.config d).hf (p.gridCount d)≤(p.config d).stepAt (p.gridCount d) j:=by
    simpa only [ProgramConfig.stepAt,step_zero] using step_le_of_le g.fine_pos.le (Nat.zero_le j.val)
  have hhi : (p.config d).stepAt (p.gridCount d) j≤(p.config d).hc (p.gridCount d) (p.scaleCount d):=
    step_le_of_le g.fine_pos.le (Nat.le_of_lt_succ j.isLt)
  exact ⟨(p.config d).stepAt_pos g.time g.count j,g.fine_lower.trans hlo,hhi.trans g.coarse_upper⟩

theorem source_grid_finest_level (p : Parameters) {d : ℕ} (g : p.GridSetup d) :
    4*(p.config d).D≤4*(p.config d).sigma/(p.config d).hf (p.gridCount d) := by
  have hD : 0<(p.config d).D:=zero_lt_one.trans_le g.dimension
  have hmul:=(le_div_iff₀ hD).mp g.fine_upper
  apply (le_div_iff₀ g.fine_pos).mpr
  nlinarith only [hmul]

theorem source_grid_length_end (c : ProgramConfig) {N J : ℕ}
    (hab : c.a<c.b) (hN : 0<N) (s : Site N) (j : Level J) (hj : admissible s j) :
    uniformClock c.a c.b s+c.stepAt N j≤c.b := by
  have he : uniformClock c.a c.b (nextSite s j)=uniformClock c.a c.b s+c.stepAt N j:=
    physicalTime_nextSite_of_admissible c.a ((c.b-c.a)/N) s j hj
  rw [←he]
  exact (uniformClock_mem hN hab.le _).2

theorem source_grid_length_sum (c : ProgramConfig) {N J : ℕ} (hab : c.a<c.b)
    (hN : 0<N) (s : Site N) :
    (∑ j : Level J,candidateWeight (c.hf N) s j)≤2*availableWeight J (c.hf N) s :=
  sum_candidateWeight_le_twice_available (div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN)).le s

end SqrtDiffusion.CurrentUpper
