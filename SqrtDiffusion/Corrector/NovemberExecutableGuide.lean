import SqrtDiffusion.Corrector.NovemberComputedGuideExtension

/-! The AC representative appearing in the physical implementation is
pointwise the *stored predictor guide* evaluated at the clamped time:
computing an integral is not an oracle operation of the sampler. -/

open MeasureTheory Set SqrtDiffusion.Predictor.NovemberCausal
noncomputable section
namespace SqrtDiffusion.Corrector.November
variable {ι : Type} [Fintype ι] {r : ℕ}
local notation "E" => EuclideanSpace ℝ ι

theorem computedGuide_globalPrimitive_eq_clamped
    (m : NodalMesh r) (w : CellWeights m) (z cache : E) (oracle : ℕ → E → E)
    (hzero : m.time 0 = 0) (hstep : ∀ i, m.time i < m.time (i+1))
    (hweight : ∀ j, Continuous (w.weight j)) {N : ℕ} (hN : 0 < N)
    {η h : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1) (hh : 0 ≤ h) (hhN : h ≤ m.time N) :
    let mean := computedGuideMean m w z cache oracle N η
    let force := computedGuideForce m w z cache oracle N η
    extendedGuidePrimitive z (extendedGuideDerivative η h mean force) =
      fun t => mean (projIcc 0 h hh t) := by
  intro mean force
  let D := extendedGuideDerivative η h mean force
  let γ := extendedGuidePrimitive z D
  obtain ⟨hi,_,_,_,hinside⟩ := computedGuide_globalPrimitive m w z cache oracle hzero hstep
    hweight hN hη hη1 hh hhN
  have hR (a b : ℝ) (hab : a ≤ b) (hd : ∀ u ∈ Ioo a b, u ∉ Icc 0 h) :
      (∫ u in a..b, D u) = 0 := by
    calc
      _ = ∫ _ in a..b, (0 : E) := intervalIntegral.integral_congr_Ioo_of_le hab
        (fun u hu => Set.indicator_of_notMem (hd u hu) _)
      _ = 0 := intervalIntegral.integral_zero
  funext t
  change γ t = _
  by_cases hleft : t < 0
  · rw [projIcc_of_le_left hh hleft.le]
    have hneg := hR t 0 hleft.le (fun _ hu hmem => (not_lt_of_ge hmem.1) hu.2)
    have hr : (∫ u in 0..t, D u) = 0 := by rw [intervalIntegral.integral_symm t 0, hneg,neg_zero]
    have hz : γ t = γ 0 := by simp [γ,extendedGuidePrimitive,hr]
    exact hz.trans (hinside 0 ⟨le_rfl,hh⟩).1
  · have ht := le_of_not_gt hleft
    by_cases hend : t ≤ h
    · rw [projIcc_of_mem hh ⟨ht,hend⟩]
      exact (hinside t ⟨ht,hend⟩).1
    · have hht := (lt_of_not_ge hend).le
      rw [projIcc_of_right_le hh hht]
      have hz := hR h t hht (fun _ hu hmem => (not_lt_of_ge hmem.2) hu.1)
      have hj := intervalIntegral.integral_add_adjacent_intervals (hi.intervalIntegrable (a := 0) (b := h))
        (hi.intervalIntegrable (a := h) (b := t))
      rw [show (∫ u in h..t, extendedGuideDerivative η h mean force u) = 0 from hz, add_zero] at hj
      have hsame : γ t = γ h := congrArg (fun v => z+v) hj.symm
      exact hsame.trans (hinside h ⟨hh,le_rfl⟩).1
end SqrtDiffusion.Corrector.November
