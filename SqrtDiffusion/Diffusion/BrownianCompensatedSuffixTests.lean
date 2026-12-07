import SqrtDiffusion.Diffusion.BrownianCompensatedProductTests

noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian
variable {ι H : Type*} [Fintype ι] {a b : ℝ} {N : ℕ}
local notation "E" => EuclideanSpace ℝ ι
local notation "Ω" => H × VectorPath a b ι

/-- Product of tests from start through stop, with all earlier factors literally one.
For stop≤start the product is empty. -/
def brownianCompensatedTestSuffix (times : Fin (N+1) → Icc a b)
    (theta : Fin N → Ω → E) (lambda : ℝ) (φ : Fin N → E → ℝ)
    (start stop : Fin (N+1)) (ω : Ω) : ℝ :=
  brownianCompensatedTestPrefix times theta lambda
    (fun j x => if j.val < start.val then 1 else φ j x) stop ω

/-- The actual terminally weighted future tests factor against any bounded
original raw history multiplier at the start node. The weighted expectation
of f is retained; it is not replaced by its original-law expectation. -/
theorem brownianPredictableExponential_compensated_suffix_product [MeasurableSpace H]
    (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ]
    (times : Fin (N+1) → Icc a b) (htimes : Monotone times) (theta : Fin N → Ω → E)
    (htheta : ∀ j, Measurable[brownianHistoryFiltration hab (times j.castSucc)] (theta j))
    (lambda : ℝ) (start stop : Fin (N+1)) (f : Ω → ℝ)
    (hf : Measurable[brownianHistoryFiltration hab (times start)] f)
    (F : ℝ) (hF : ∀ ω, ‖f ω‖≤F)
    (φ : Fin N → E → ℝ) (hφ : ∀ j, Measurable (φ j))
    (C : Fin N → ℝ) (hC : ∀ j x, ‖φ j x‖≤C j) :
    Integrable (fun ω => f ω * brownianPredictableExponential times theta lambda (Fin.last N) ω *
      brownianCompensatedTestSuffix times theta lambda φ start stop ω)
      (μ.prod (vectorPathLaw hab ι)) ∧
    (∫ ω, f ω * brownianPredictableExponential times theta lambda (Fin.last N) ω *
      brownianCompensatedTestSuffix times theta lambda φ start stop ω
      ∂μ.prod (vectorPathLaw hab ι)) =
      (∫ ω, f ω * brownianPredictableExponential times theta lambda (Fin.last N) ω
        ∂μ.prod (vectorPathLaw hab ι)) *
      Fin.partialProd (fun j => if j.val < start.val then 1 else
        ∫ g, φ j (Real.sqrt ((times j.succ).val-(times j.castSucc).val) • g)
          ∂stdGaussian E) stop := by
  classical
  let P := μ.prod (vectorPathLaw hab ι)
  let Z := brownianPredictableExponential times theta lambda (Fin.last N)
  let ψ := fun j x => if j.val < start.val then (1 : ℝ) else φ j x
  let D := fun j : Fin N => if j.val < start.val then (1 : ℝ) else C j
  have hψ (j : Fin N) : Measurable (ψ j) := by
    by_cases hj : j.val < start.val
    · simpa only [ψ,hj,ite_true] using (measurable_const : Measurable (fun _ : E => (1 : ℝ)))
    · simpa only [ψ,hj,ite_false] using hφ j
  have hD (j : Fin N) (x : E) : ‖ψ j x‖ ≤ D j := by
    by_cases hj : j.val < start.val
    · simp [ψ,D,hj]
    · simpa only [ψ,D,hj,ite_false] using hC j x
  let T := brownianCompensatedTestPrefix times theta lambda ψ
  let q := fun j : Fin N => if j.val < start.val then (1 : ℝ) else
    ∫ g, φ j (Real.sqrt ((times j.succ).val-(times j.castSucc).val) • g) ∂stdGaussian E
  have htest := brownianCompensatedTestPrefix_measurable_bound hab times htimes theta htheta
    lambda ψ hψ D hD
  have hbase := (brownianPredictableExponential_weighted_prefix hab μ times htimes theta htheta
    lambda start (Fin.last N) (Fin.le_last _) f hf F hF).1
  change Integrable (fun ω => f ω * Z ω * T stop ω) P ∧
    (∫ ω, f ω * Z ω * T stop ω ∂P) = (∫ ω, f ω * Z ω ∂P) * Fin.partialProd q stop
  refine Fin.induction ?_ (fun j ih => ?_) stop
  · simpa only [T,brownianCompensatedTestPrefix,Fin.partialProd_zero,mul_one] using
      (And.intro hbase (rfl : (∫ ω, f ω * Z ω ∂P) = _))
  · by_cases hj : j.val < start.val
    · have he : T j.succ = T j.castSucc := by
        funext ω
        dsimp only [T,brownianCompensatedTestPrefix]
        rw [Fin.partialProd_succ]
        simp only [ψ,hj,ite_true,mul_one]
      have hq : q j = 1 := by simp only [q,hj,ite_true]
      simpa only [he,Fin.partialProd_succ,hq,mul_one] using ih
    · have hsj : start ≤ j.castSucc := Nat.le_of_not_gt hj
      have hfm := hf.mono ((brownianHistoryFiltration hab).mono (htimes hsj)) le_rfl
      have hfmul := hfm.mul (htest j.castSucc).1
      have hfb : ∀ ω, ‖f ω * T j.castSucc ω‖ ≤ F * Fin.partialProd D j.castSucc := by
        intro ω
        rw [norm_mul]
        exact mul_le_mul (hF ω) ((htest j.castSucc).2 ω) (norm_nonneg _)
          ((norm_nonneg _).trans (hF ω))
      have hs := brownianPredictableExponential_compensated_cell hab μ times htimes theta htheta
        lambda j (Fin.last N) (Fin.le_last _) (fun ω => f ω * T j.castSucc ω)
        hfmul (F * Fin.partialProd D j.castSucc) hfb (φ j) (hφ j) (C j) (hC j)
      have he : (fun ω => (f ω * T j.castSucc ω) * Z ω *
          φ j (brownianCompensatedIncrement times theta lambda j ω)) =
          (fun ω => f ω * Z ω * T j.succ ω) := by
        funext ω
        dsimp only [T,brownianCompensatedTestPrefix]
        rw [Fin.partialProd_succ]
        simp only [ψ,hj,ite_false]
        ring
      have hp : (fun ω => (f ω * T j.castSucc ω) * Z ω) =
          (fun ω => f ω * Z ω * T j.castSucc ω) := by funext ω; ring
      have hq : q j = ∫ g, φ j (Real.sqrt ((times j.succ).val-(times j.castSucc).val) • g)
          ∂stdGaussian E := by simp only [q,hj,ite_false]
      rw [← hq] at hs
      change Integrable (fun ω => (f ω * T j.castSucc ω) * Z ω *
        φ j (brownianCompensatedIncrement times theta lambda j ω)) P ∧
        (∫ ω, (f ω * T j.castSucc ω) * Z ω *
          φ j (brownianCompensatedIncrement times theta lambda j ω) ∂P) =
          (∫ ω, (f ω * T j.castSucc ω) * Z ω ∂P) * q j at hs
      rw [he,hp] at hs
      refine ⟨hs.1, ?_⟩
      rw [hs.2,ih.2,Fin.partialProd_succ,mul_assoc]


/-- Stopping no later than the suffix start gives the literal empty product. -/
theorem brownianCompensatedTestSuffix_eq_one_of_le
    (times : Fin (N+1) → Icc a b) (theta : Fin N → Ω → E) (lambda : ℝ)
    (φ : Fin N → E → ℝ) (start stop : Fin (N+1)) (hstop : stop≤start) (ω : Ω) :
    brownianCompensatedTestSuffix times theta lambda φ start stop ω = 1 := by
  change Fin.partialProd (fun j => if j.val < start.val then 1 else
    φ j (brownianCompensatedIncrement times theta lambda j ω)) stop = 1
  revert hstop
  refine Fin.induction ?_ (fun j ih => ?_) stop
  · intro _
    exact Fin.partialProd_zero _
  · intro hj
    have hprev : j.castSucc≤start := le_trans (Nat.le_succ _) hj
    have hlt : j.val<start.val := lt_of_lt_of_le (Nat.lt_succ_self _) hj
    rw [Fin.partialProd_succ,ih hprev]
    simp only [hlt,ite_true,mul_one]

/-- Covering refinements retain the original terminal density and allow the
bounded past multiplier at any selected refined node. -/
theorem brownianPredictableExponential_compensated_refined_suffix_product [MeasurableSpace H]
    {M : ℕ} (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ]
    (times : Fin (N+1) → Icc a b) (htimes : Monotone times) (theta : Fin N → Ω → E)
    (htheta : ∀ j, Measurable[brownianHistoryFiltration hab (times j.castSucc)] (theta j))
    (fine : Fin (M+1) → Icc a b) (hfine : Monotone fine)
    (hcover : Set.range times ⊆ Set.range fine) (lambda : ℝ)
    (start stop : Fin (M+1)) (f : Ω → ℝ)
    (hf : Measurable[brownianHistoryFiltration hab (fine start)] f)
    (F : ℝ) (hF : ∀ ω, ‖f ω‖≤F)
    (φ : Fin M → E → ℝ) (hφ : ∀ j, Measurable (φ j))
    (C : Fin M → ℝ) (hC : ∀ j x, ‖φ j x‖≤C j) :
    Integrable (fun ω => f ω * brownianPredictableExponential times theta lambda (Fin.last N) ω *
      brownianCompensatedTestSuffix fine (brownianRefinedCoefficients times theta fine)
        lambda φ start stop ω) (μ.prod (vectorPathLaw hab ι)) ∧
    (∫ ω, f ω * brownianPredictableExponential times theta lambda (Fin.last N) ω *
      brownianCompensatedTestSuffix fine (brownianRefinedCoefficients times theta fine)
        lambda φ start stop ω ∂μ.prod (vectorPathLaw hab ι)) =
      (∫ ω, f ω * brownianPredictableExponential times theta lambda (Fin.last N) ω
        ∂μ.prod (vectorPathLaw hab ι)) *
      Fin.partialProd (fun j => if j.val < start.val then 1 else
        ∫ g, φ j (Real.sqrt ((fine j.succ).val-(fine j.castSucc).val) • g)
          ∂stdGaussian E) stop := by
  have h := brownianPredictableExponential_compensated_suffix_product hab μ fine hfine
    (brownianRefinedCoefficients times theta fine)
    (measurable_brownianRefinedCoefficients_at hab times theta htheta fine)
    lambda start stop f hf F hF φ hφ C hC
  rw [brownianPredictableExponential_refinement times htimes theta fine hfine hcover lambda] at h
  exact h

end SqrtDiffusion.Diffusion
