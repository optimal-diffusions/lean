import DiffusionLower.CurrentManuscript.WrappedFiniteShared
import DiffusionLower.CurrentManuscript.WrappedActualVisibility

/-! The actual uniform hidden-size average in the fixed-query visibility bound. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal BigOperators
namespace DiffusionLower.CurrentManuscript
open Revision20261203 SquareRoot.ImportanceCutoff
set_option maxHeartbeats 900000

private theorem shared_probability_average_enn {k : ℕ} {X : Fin k → Type*}
    [∀i,MeasurableSpace (X i)] (ν : ∀i,Measure (X i)) [∀i,IsProbabilityMeasure (ν i)]
    (hk : 0<k) (E : ∀i,Set (X i)) {b : ℝ}
    (h : (k:ℝ)⁻¹*(∑i,(ν i).real (E i))≤b) :
    (k:ℝ≥0∞)⁻¹*(∑i,ν i (E i))≤ENNReal.ofReal b := by
  have hh := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 hk)] at hh
  simp only [ENNReal.ofReal_natCast] at hh
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => measureReal_nonneg)] at hh
  simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using hh

 theorem current_wrapped_finite_shared_average {ell β : ℝ} (hl : 0<ell) (hβ : 0<β) :
    ∃ v T : ℝ, 1<v ∧ 1<T ∧ ∀ ζ : ℝ, 0<ζ → ζ≤1 →
    ∃ C : ℝ, ∃ m₀ : ℕ, 0<C ∧ 1≤m₀ ∧ ∀ m≥m₀,
      let k := (currentWrappedDyadicBand (β*m)).card
      let n := currentWrappedBandSizes β m
      let θ := exp (-(β/16)*m)
      let μ := Measure.pi (fun _ : Fin m => wrappedPhaseLaw ell)
      let E := fun i : Fin k => originalWrappedRetentionEvent ell v T θ m (n i)
      0<k ∧ (∀i,0<n i ∧ exp (β*m)≤(n i:ℝ) ∧ (n i:ℝ)≤exp (2*β*m)) ∧
      (∀i,MeasurableSet (E i) ∧ (1/2:ℝ≥0∞) ≤ iidLaw μ (n i) (E i)) ∧
      ∀ {esc : ℝ}, 0<esc → esc≤1 → currentScoreLog esc≤m →
      ∀ t,1/2≤t → t≤2*T → ∀ x : Euc m,
      (k:ℝ≥0∞)⁻¹*(∑i : Fin k,(retainedBookLaw (iidLaw μ (n i)) (E i))
        (currentWrappedPayloadBad ell v t (ζ*esc) x))≤ENNReal.ofReal (C*sqrt (currentScoreLog esc/(m:ℝ))) := by
  obtain ⟨v,T,hv,hT,hAll⟩ := current_wrapped_finite_shared_variances hl hβ
  refine ⟨v,T,hv,hT,?_⟩
  intro ζ hζ hζ1
  obtain ⟨C,m₀,hC,hm₀,h⟩ := hAll ζ hζ hζ1
  refine ⟨C,m₀,hC,hm₀,?_⟩
  intro m hm k n θ μ E
  obtain ⟨hk,hn,hE,hLocal⟩ := h m hm
  refine ⟨hk,hn,hE,?_⟩
  intro esc he he1 hLm t ht htT x
  let _ : IsProbabilityMeasure (wrappedPhaseLaw ell) := wrappedPhaseLaw_probability hl
  let _ : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
  let ν := fun i : Fin k => retainedBookLaw (iidLaw μ (n i)) (E i)
  let _ : ∀i,IsProbabilityMeasure (ν i) := fun i => by
    exact retainedBookLaw_probability _ _
      (ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ≥0∞)<1/2) (hE i).2)) (measure_ne_top _ _)
  exact shared_probability_average_enn ν hk (fun _ => currentWrappedPayloadBad ell v t (ζ*esc) x) (hLocal he he1 hLm t ht htT x)

end DiffusionLower.CurrentManuscript
