import SqrtDiffusion.Diffusion.BrownianPredictableApproximation

/-! Support-preserving canonical predictable approximation.
The event has no measurability premise: support is pointwise at every history.
The convergence proof exposes the literal retained diagonal construction.
This supplier alone does not assert endpoint Ito or stopped-law locality. -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory Set Filter Brownian ProgressiveAverage
open scoped Topology
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b K : ℝ}

omit [MeasurableSpace H] in
theorem brownianAverageCoefficients_eq_zero_on (hab : a ≤ b) (n m : ℕ)
    (theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (omega : H × VectorPath a b ι) (hzero : ∀ t, theta t omega = 0)
    (j : Fin (2 ^ m)) : brownianAverageCoefficients hab n m theta j omega = 0 := by
  have hz (t : ℝ) : intervalZero theta t omega = 0 := by
    by_cases ht : t ∈ Icc a b
    · simp [intervalZero, ht, hzero]
    · simp [intervalZero, ht]
  simp [brownianAverageCoefficients, brownianProgressiveAverage, backward, hz]

/-- Actual predictable arrays for a nondegenerate interval, with no sequence premise. -/
theorem exists_brownianPredictableEventApproximation_of_lt (hab : a < b)
    (mu : Measure H) [IsProbabilityMeasure mu]
    (theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (htheta : IsProgressive (brownianHistoryFiltration hab.le) theta)
    (hK : 0 ≤ K) (hbound : ∀ t omega, ‖theta t omega‖ ≤ K)
    (A : Set (H × VectorPath a b ι))
    (hzero : ∀ omega ∈ A, ∀ t, theta t omega = 0) :
    ∃ (N : ℕ → ℕ) (times : (n : ℕ) → Fin (N n + 1) → Icc a b)
      (coeff : (n : ℕ) → Fin (N n) → H × VectorPath a b ι → EuclideanSpace ℝ ι),
      (∀ n, Monotone (times n)) ∧
      (∀ n, (times n 0).val = a) ∧
      (∀ n, (times n (Fin.last (N n))).val = b) ∧
      (∀ n j, Measurable[brownianHistoryFiltration hab.le (times n j.castSucc)]
        (coeff n j)) ∧
      (∀ n j omega, ‖coeff n j omega‖ ≤ K) ∧
      (∀ n j omega, omega ∈ A → coeff n j omega = 0) ∧
      (∀ n, Integrable (fun p : ℝ × (H × VectorPath a b ι) =>
        ‖brownianPredictableField (times n) (coeff n) p.1 p.2 -
          intervalZero theta p.1 p.2‖^2)
        ((volume.restrict (Icc a b)).prod (mu.prod (vectorPathLaw hab.le ι)))) ∧
      Tendsto (fun n => ∫ p : ℝ × (H × VectorPath a b ι),
        ‖brownianPredictableField (times n) (coeff n) p.1 p.2 -
          intervalZero theta p.1 p.2‖^2
        ∂((volume.restrict (Icc a b)).prod (mu.prod (vectorPathLaw hab.le ι))))
        atTop (𝓝 (0:ℝ)) := by
  let level := fun n => brownianApproximationLevel hab mu n theta htheta hK hbound
  let N := fun n => 2 ^ level n
  let times := fun n => brownianApproximationTimes hab.le (level n)
  let coeff := fun n => brownianAverageCoefficients hab.le n (level n) theta
  let P := (volume.restrict (Icc a b)).prod (mu.prod (vectorPathLaw hab.le ι))
  let target := fun p : ℝ × (H × VectorPath a b ι) => intervalZero theta p.1 p.2
  let avg := fun n (p : ℝ × (H × VectorPath a b ι)) =>
    brownianProgressiveAverage (window a b n) theta p.1 p.2
  let field := fun n (p : ℝ × (H × VectorPath a b ι)) =>
    brownianPredictableField (times n) (coeff n) p.1 p.2
  have hm : Measurable target :=
    measurable_intervalZero theta (measurable_process _ hab.le theta htheta)
  have hf (n : ℕ) : Measurable (field n) :=
    measurable_brownianPredictableField hab.le _ _
      (measurable_brownianAverageCoefficients hab n (level n) theta htheta)
  have hbfield (n : ℕ) (p : ℝ × (H × VectorPath a b ι)) : ‖field n p‖ ≤ K :=
    norm_brownianPredictableField_le _ (monotone_brownianApproximationTimes hab.le _) _
      K hK (norm_brownianAverageCoefficients_le hab n (level n) theta hK hbound) p.1 p.2
  have hbtarget (p : ℝ × (H × VectorPath a b ι)) : ‖target p‖ ≤ K :=
    intervalZero_norm_le theta hK hbound p.1 p.2
  have hi (n : ℕ) : Integrable (fun p => ‖field n p-target p‖^2) P := by
    apply (integrable_const (4*K^2)).mono' (((hf n).sub hm).norm.pow_const 2).aestronglyMeasurable
    apply Eventually.of_forall
    intro p
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hd := (norm_sub_le _ _).trans (add_le_add (hbfield n p) (hbtarget p))
    calc
      _ ≤ (K+K)^2 := pow_le_pow_left₀ (norm_nonneg _) hd 2
      _ = 4*K^2 := by ring
  have hia (n : ℕ) : Integrable (fun p => ‖avg n p-target p‖^2) P :=
    integrable_brownianProgressiveAverage_error hab.le mu (window_pos hab n) theta htheta hK hbound
  have his (n : ℕ) : Integrable (fun p => ‖field n p-avg n p‖^2) P :=
    integrable_brownianAverageSamplingError hab mu n (level n) theta htheta hK hbound
  have hsample (n : ℕ) : (∫ p, ‖field n p-avg n p‖^2 ∂P) ≤ (1/2:ℝ)^n :=
    brownianApproximationLevel_error hab mu n theta htheta hK hbound
  have havg : Tendsto (fun n => ∫ p, ‖avg n p-target p‖^2 ∂P) atTop (𝓝 (0:ℝ)) := by
    have h := tendsto_brownianProgressiveAverage_error hab.le mu theta htheta hK hbound
    have he (n : ℕ) := integral_brownianProgressiveAverage_error hab.le mu
      (window_pos hab n) theta htheta hK hbound
    simpa only [← he] using h
  have hupper (n : ℕ) : (∫ p, ‖field n p-target p‖^2 ∂P) ≤
      2*(1/2:ℝ)^n+2*(∫ p, ‖avg n p-target p‖^2 ∂P) := by
    have hpt (p : ℝ × (H × VectorPath a b ι)) : ‖field n p-target p‖^2 ≤
        2*‖field n p-avg n p‖^2+2*‖avg n p-target p‖^2 := by
      have ht : ‖field n p-target p‖ ≤ ‖field n p-avg n p‖+‖avg n p-target p‖ := by
        calc
          _ = ‖(field n p-avg n p)+(avg n p-target p)‖ := by congr 1; abel
          _ ≤ _ := norm_add_le _ _
      have hs := pow_le_pow_left₀ (norm_nonneg _) ht 2
      nlinarith [sq_nonneg (‖field n p-avg n p‖-‖avg n p-target p‖)]
    have hint := integral_mono (hi n) (((his n).const_mul 2).add ((hia n).const_mul 2)) hpt
    simp only [Pi.add_apply] at hint
    rw [integral_add ((his n).const_mul 2) ((hia n).const_mul 2),
      integral_const_mul, integral_const_mul] at hint
    exact hint.trans (by linarith [hsample n])
  have hlimitZero : Tendsto (fun n : ℕ => 2*(1/2:ℝ)^n+2*(∫ p, ‖avg n p-target p‖^2 ∂P))
      atTop (𝓝 (0:ℝ)) := by
    have hp : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 (0:ℝ)) :=
      tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)
    simpa using (hp.const_mul 2).add (havg.const_mul 2)
  refine ⟨N, times, coeff,
    fun n => monotone_brownianApproximationTimes hab.le (level n),
    fun n => brownianApproximationTimes_first hab.le (level n),
    fun n => brownianApproximationTimes_last hab.le (level n),
    fun n => measurable_brownianAverageCoefficients hab n (level n) theta htheta,
    fun n => norm_brownianAverageCoefficients_le hab n (level n) theta hK hbound,
    (fun n j omega homega => brownianAverageCoefficients_eq_zero_on hab.le n
      (level n) theta omega (hzero omega homega) j),
    hi, ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlimitZero
    (fun n => integral_nonneg fun _ => sq_nonneg _) hupper

/-- Full supplier, including a literal empty array on a zero-duration interval. -/
theorem exists_brownianPredictableEventApproximation (hab : a ≤ b)
    (mu : Measure H) [IsProbabilityMeasure mu]
    (theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (htheta : IsProgressive (brownianHistoryFiltration hab) theta)
    (hK : 0 ≤ K) (hbound : ∀ t omega, ‖theta t omega‖ ≤ K)
    (A : Set (H × VectorPath a b ι))
    (hzero : ∀ omega ∈ A, ∀ t, theta t omega = 0) :
    ∃ (N : ℕ → ℕ) (times : (n : ℕ) → Fin (N n + 1) → Icc a b)
      (coeff : (n : ℕ) → Fin (N n) → H × VectorPath a b ι → EuclideanSpace ℝ ι),
      (∀ n, Monotone (times n)) ∧
      (∀ n, (times n 0).val = a) ∧
      (∀ n, (times n (Fin.last (N n))).val = b) ∧
      (∀ n j, Measurable[brownianHistoryFiltration hab (times n j.castSucc)]
        (coeff n j)) ∧
      (∀ n j omega, ‖coeff n j omega‖ ≤ K) ∧
      (∀ n j omega, omega ∈ A → coeff n j omega = 0) ∧
      (∀ n, Integrable (fun p : ℝ × (H × VectorPath a b ι) =>
        ‖brownianPredictableField (times n) (coeff n) p.1 p.2 -
          intervalZero theta p.1 p.2‖^2)
        ((volume.restrict (Icc a b)).prod (mu.prod (vectorPathLaw hab ι)))) ∧
      Tendsto (fun n => ∫ p : ℝ × (H × VectorPath a b ι),
        ‖brownianPredictableField (times n) (coeff n) p.1 p.2 -
          intervalZero theta p.1 p.2‖^2
        ∂((volume.restrict (Icc a b)).prod (mu.prod (vectorPathLaw hab ι))))
        atTop (𝓝 (0:ℝ)) := by
  rcases lt_or_eq_of_le hab with hlt | he
  · exact exists_brownianPredictableEventApproximation_of_lt hlt mu theta htheta hK hbound A hzero
  · subst b
    let times : (n : ℕ) → Fin (0+1) → Icc a a := fun _ _ => ⟨a, le_rfl, le_rfl⟩
    let coeff : (n : ℕ) → Fin 0 → H × VectorPath a a ι → EuclideanSpace ℝ ι :=
      fun _ j => Fin.elim0 j
    refine ⟨fun _ => 0, times, coeff, fun _ _ _ _ => le_rfl,
      fun _ => rfl, fun _ => rfl, fun _ j => Fin.elim0 j,
      fun _ j => Fin.elim0 j, fun _ j => Fin.elim0 j, ?_, ?_⟩
    · intro n
      simp
    · simp

end SqrtDiffusion.Diffusion
