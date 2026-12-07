import SqrtDiffusion.Diffusion.FilteredCompensatedPath

/-! Finite left sums under actual ordinary-drift driver compensation.
This is deterministic pathwise algebra, not a terminal Ito identity. -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian ProgressiveAverage
open scoped RealInnerProductSpace
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {a b K : ℝ} {hab : a≤b}
variable {F : Filtration (Icc a b) (inferInstance : MeasurableSpace Ω)}
variable {B : Ω → VectorPath a b ι}

/-- The literal ordinary-integral cross sum on the selected finite prefix. -/
def filteredPredictableDriftCross {N : ℕ} (times : Fin (N+1) → Icc a b)
    (theta : Fin N → Ω → EuclideanSpace ℝ ι)
    (Theta : ℝ → Ω → EuclideanSpace ℝ ι) (k : Fin (N+1)) (omega : Ω) : ℝ :=
  brownianScalarPrefix (fun j omega => ⟪theta j omega,
    (∫ u in Icc a (times j.succ).val,Theta u omega)-
      (∫ u in Icc a (times j.castSucc).val,Theta u omega)⟫) k omega

/-- Actual compensated-driver finite sums differ by the literal ordinary drift
cross sum. No probabilistic or finite-coefficient measurability premise is used. -/
theorem filteredPredictableSum_compensatedPath {N : ℕ}
    (Theta : Icc a b → Ω → EuclideanSpace ℝ ι) (hTheta : IsProgressive F Theta)
    (hK : 0≤K) (hb : ∀ t omega,‖Theta t omega‖≤K)
    (times : Fin (N+1) → Icc a b) (theta : Fin N → Ω → EuclideanSpace ℝ ι)
    (lambda : ℝ) (k : Fin (N+1)) (omega : Ω) :
    filteredPredictableSum
      (B := filteredCompensatedPath (hab := hab) (B := B) Theta hTheta hK hb lambda)
      times theta k omega =
    filteredPredictableSum (B := B) times theta k omega-
      lambda*filteredPredictableDriftCross times theta (intervalZero Theta) k omega := by
  classical
  unfold filteredPredictableSum filteredPredictableDriftCross brownianScalarPrefix
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only
  rw [filteredCompensatedPath_apply,filteredCompensatedPath_apply]
  simp only [inner_sub_right,inner_smul_right]
  ring

include hab in
/-- The terminal ordinary cross sum is the actual half-open finite-field
inner-product integral. Partial grids and repeated nodes need no endpoint rule. -/
theorem filteredPredictableDriftCross_eq_integral {N : ℕ}
    (Theta : Icc a b → Ω → EuclideanSpace ℝ ι) (hTheta : IsProgressive F Theta)
    (hK : 0≤K) (hb : ∀ t omega,‖Theta t omega‖≤K)
    (times : Fin (N+1) → Icc a b) (htimes : Monotone times)
    (theta : Fin N → Ω → EuclideanSpace ℝ ι) (omega : Ω) :
    filteredPredictableDriftCross times theta (intervalZero Theta) (Fin.last N) omega =
      ∫ u in Icc a b,⟪filteredPredictableField times theta u omega,intervalZero Theta u omega⟫ := by
  classical
  let G := fun u => intervalZero Theta u omega
  have hi : Integrable G volume :=
    integrable_intervalZero Theta (measurable_process F hab Theta hTheta) hK hb omega
  have hdiff (j : Fin N) :
      (∫ u in Icc a (times j.succ).val,G u)-(∫ u in Icc a (times j.castSucc).val,G u)=
        ∫ u in Icc (times j.castSucc).val (times j.succ).val,G u := by
    have hst : (times j.castSucc).val≤(times j.succ).val := htimes (Nat.le_succ _)
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (times j.succ).property.1,
      integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (times j.castSucc).property.1,
      integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hst]
    exact intervalIntegral.integral_interval_sub_left hi.intervalIntegrable hi.intervalIntegrable
  have hpoint (u : ℝ) : ⟪filteredPredictableField times theta u omega,G u⟫=
      ∑ j : Fin N,(Ico (times j.castSucc).val (times j.succ).val).indicator
        (fun v => ⟪theta j omega,G v⟫) u := by
    unfold filteredPredictableField
    rw [sum_inner]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : (times j.castSucc).val≤u ∧ u<(times j.succ).val <;>
      simp [hj,Set.indicator,Set.mem_Ico]
  have hout (u : ℝ) (hu : u∉Icc a b) :
      ⟪filteredPredictableField times theta u omega,G u⟫=0 := by
    have hzero : G u=0 := by
      change (if ht : u∈Icc a b then Theta ⟨u,ht⟩ omega else 0)=0
      exact dite_eq_right hu
    rw [hzero,inner_zero_right]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hout]
  simp_rw [hpoint]
  rw [integral_finsetSum]
  · unfold filteredPredictableDriftCross brownianScalarPrefix
    have hfilter : Finset.univ.filter (fun j : Fin N => j.val<(Fin.last N).val)=Finset.univ := by
      ext j
      simp
    rw [hfilter]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only
    rw [hdiff j,integral_indicator measurableSet_Ico,← integral_Icc_eq_integral_Ico,
      integral_inner hi.integrableOn]
  · intro j _
    exact ((hi.const_inner (theta j omega)).indicator measurableSet_Ico)

end SqrtDiffusion.Diffusion
