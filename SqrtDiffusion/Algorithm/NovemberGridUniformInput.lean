import SqrtDiffusion.Algorithm.NovemberGridFixedTimeAdapter
import SqrtDiffusion.Algorithm.NovemberGridTerminalScaling

/-! Exact clock and kernel-row facts used when supplying a fixed-time
reverse diffusion on the November fine grid. -/

open MeasureTheory ProbabilityTheory
noncomputable section

namespace SqrtDiffusion.NovemberGridPadding.SinglePath

def uniformClock {N : ℕ} (a b : ℝ) : Site N → ℝ :=
  physicalTime a ((b - a) / (N : ℝ))

theorem uniformClock_mono {N : ℕ} {a b : ℝ} (hab : a ≤ b) :
    Monotone (uniformClock (N := N) a b) := by
  intro i j hij
  have hijR : (i.val : ℝ) ≤ (j.val : ℝ) := by
    exact_mod_cast (show i.val ≤ j.val from hij)
  have hh : 0 ≤ (b - a) / (N : ℝ) :=
    div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg N)
  exact add_le_add_right (mul_le_mul_of_nonneg_right hijR hh) a

theorem uniformClock_start (N : ℕ) (a b : ℝ) :
    uniformClock (N := N) a b 0 = a := by
  simp [uniformClock, physicalTime]

theorem uniformClock_end {N : ℕ} (hN : 0 < N) (a b : ℝ) :
    uniformClock (N := N) a b (terminal N) = b :=
  physicalTime_terminal_uniform hN a b

theorem uniformClock_mem {N : ℕ} (hN : 0 < N) {a b : ℝ}
    (hab : a ≤ b) (i : Site N) : a ≤ uniformClock a b i ∧ uniformClock a b i ≤ b := by
  have h0 : (0 : Site N) ≤ i := Fin.zero_le i
  have hN' : i ≤ terminal N := Nat.le_of_lt_succ i.isLt
  have hl := (uniformClock_mono hab) h0
  have hu := (uniformClock_mono hab) hN'
  rw [uniformClock_start] at hl
  rw [uniformClock_end hN] at hu
  exact ⟨hl,hu⟩

/-- The Markov grid uses the transition's diagonal row without testing
any sample-path event. Identity at deterministic equal times suffices. -/
theorem frozenGridKernel_diag_of_dirac {N : ℕ} {E : Type*} [MeasurableSpace E]
    (time : Site N → ℝ) (Tr : ℝ → Kernel (ℝ × E) E)
    (hdiag : ∀ (i : Site N) (z : E), Tr (time i) (time i,z) = Measure.dirac z)
    (i : Site N) : frozenGridKernel time Tr (i,i) = Kernel.id := by
  ext z s hs
  rw [frozenGridKernel_apply, hdiag, Kernel.id_apply]

/-- Deterministic channel marginals of the uniform grid pushforward are
marginals of the same process. The terminal case entails no conditioning
on whether the path's grid-adaptive history visited a particular site. -/
theorem uniformGrid_terminal_map {N : ℕ} {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (Z : ℝ → Ω → E) (hm : ∀ t, Measurable (Z t))
    (hN : 0 < N) (a b : ℝ) :
    (sampledGridLaw P (uniformClock a b) Z).map (fun p => p (terminal N)) =
      P.map (Z b) :=
  (sampledGridLaw_map_eval P (uniformClock a b) Z hm (terminal N)).trans
    (congrArg (fun t => P.map (Z t)) (uniformClock_end hN a b))

end SqrtDiffusion.NovemberGridPadding.SinglePath
