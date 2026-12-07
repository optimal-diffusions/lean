import SqrtDiffusion.Diffusion.FilteredCompensatedProductTests

noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {a b : ℝ} {N : ℕ}
variable {hab : a ≤ b} {F : Filtration (Icc a b) (inferInstance : MeasurableSpace Ω)}
variable {Q : Measure Ω} {B : Ω → VectorPath a b ι}
local notation "E" => EuclideanSpace ℝ ι

/-- Product of tests from start through stop, with all earlier factors literally one.
For stop≤start the product is empty. -/
def filteredCompensatedTestSuffix (times : Fin (N+1) → Icc a b)
    (theta : Fin N → Ω → EuclideanSpace ℝ ι) (lambda : ℝ) (φ : Fin N → EuclideanSpace ℝ ι → ℝ)
    (start stop : Fin (N+1)) (ω : Ω) : ℝ :=
  filteredCompensatedTestPrefix (B := B) times theta lambda
    (fun j x => if j.val < start.val then 1 else φ j x) stop ω

/-- The actual terminally weighted future tests factor against any bounded
original raw history multiplier at the start node. The weighted expectation
of f is retained; it is not replaced by its original-law expectation. -/
theorem IsFilteredBrownianPath.finiteExponential_compensated_suffix_product 
    (hB : IsFilteredBrownianPath hab F Q B)
    (times : Fin (N+1) → Icc a b) (htimes : Monotone times) (theta : Fin N → Ω → EuclideanSpace ℝ ι)
    (htheta : ∀ j, Measurable[F (times j.castSucc)] (theta j))
    (lambda : ℝ) (start stop : Fin (N+1)) (f : Ω → ℝ)
    (hf : Measurable[F (times start)] f)
    (M : ℝ) (hM : ∀ ω, ‖f ω‖≤M)
    (φ : Fin N → EuclideanSpace ℝ ι → ℝ) (hφ : ∀ j, Measurable (φ j))
    (C : Fin N → ℝ) (hC : ∀ j x, ‖φ j x‖≤C j) :
    Integrable (fun ω => f ω * filteredPredictableExponential (B := B) times theta lambda (Fin.last N) ω *
      filteredCompensatedTestSuffix (B := B) times theta lambda φ start stop ω)
      Q ∧
    (∫ ω, f ω * filteredPredictableExponential (B := B) times theta lambda (Fin.last N) ω *
      filteredCompensatedTestSuffix (B := B) times theta lambda φ start stop ω
      ∂Q) =
      (∫ ω, f ω * filteredPredictableExponential (B := B) times theta lambda (Fin.last N) ω
        ∂Q) *
      Fin.partialProd (fun j => if j.val < start.val then 1 else
        ∫ g, φ j (Real.sqrt ((times j.succ).val-(times j.castSucc).val) • g)
          ∂stdGaussian (EuclideanSpace ℝ ι)) stop := by
  classical
  let : IsProbabilityMeasure Q := hB.probability
  let P := Q
  let Z := filteredPredictableExponential (B := B) times theta lambda (Fin.last N)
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
  let T := filteredCompensatedTestPrefix (B := B) times theta lambda ψ
  let q := fun j : Fin N => if j.val < start.val then (1 : ℝ) else
    ∫ g, φ j (Real.sqrt ((times j.succ).val-(times j.castSucc).val) • g) ∂stdGaussian (EuclideanSpace ℝ ι)
  have htest := filteredCompensatedTestPrefix_measurable_bound hB times htimes theta htheta
    lambda ψ hψ D hD
  have hbase := (hB.finiteExponential_weighted_prefix times htimes theta htheta
    lambda start (Fin.last N) (Fin.le_last _) f hf M hM).1
  change Integrable (fun ω => f ω * Z ω * T stop ω) P ∧
    (∫ ω, f ω * Z ω * T stop ω ∂P) = (∫ ω, f ω * Z ω ∂P) * Fin.partialProd q stop
  refine Fin.induction ?_ (fun j ih => ?_) stop
  · simpa only [T,filteredCompensatedTestPrefix,Fin.partialProd_zero,mul_one] using
      (And.intro hbase (rfl : (∫ ω, f ω * Z ω ∂P) = _))
  · by_cases hj : j.val < start.val
    · have he : T j.succ = T j.castSucc := by
        funext ω
        dsimp only [T,filteredCompensatedTestPrefix]
        rw [Fin.partialProd_succ]
        simp only [ψ,hj,ite_true,mul_one]
      have hq : q j = 1 := by simp only [q,hj,ite_true]
      simpa only [he,Fin.partialProd_succ,hq,mul_one] using ih
    · have hsj : start ≤ j.castSucc := Nat.le_of_not_gt hj
      have hfm := hf.mono (F.mono (htimes hsj)) le_rfl
      have hfmul := hfm.mul (htest j.castSucc).1
      have hfb : ∀ ω, ‖f ω * T j.castSucc ω‖ ≤ M * Fin.partialProd D j.castSucc := by
        intro ω
        rw [norm_mul]
        exact mul_le_mul (hM ω) ((htest j.castSucc).2 ω) (norm_nonneg _)
          ((norm_nonneg _).trans (hM ω))
      have hs := hB.finiteExponential_compensated_cell times htimes theta htheta
        lambda j (Fin.last N) (Fin.le_last _) (fun ω => f ω * T j.castSucc ω)
        hfmul (M * Fin.partialProd D j.castSucc) hfb (φ j) (hφ j) (C j) (hC j)
      have he : (fun ω => (f ω * T j.castSucc ω) * Z ω *
          φ j (filteredCompensatedIncrement (B := B) times theta lambda j ω)) =
          (fun ω => f ω * Z ω * T j.succ ω) := by
        funext ω
        dsimp only [T,filteredCompensatedTestPrefix]
        rw [Fin.partialProd_succ]
        simp only [ψ,hj,ite_false]
        ring
      have hp : (fun ω => (f ω * T j.castSucc ω) * Z ω) =
          (fun ω => f ω * Z ω * T j.castSucc ω) := by funext ω; ring
      have hq : q j = ∫ g, φ j (Real.sqrt ((times j.succ).val-(times j.castSucc).val) • g)
          ∂stdGaussian (EuclideanSpace ℝ ι) := by simp only [q,hj,ite_false]
      rw [← hq] at hs
      change Integrable (fun ω => (f ω * T j.castSucc ω) * Z ω *
        φ j (filteredCompensatedIncrement (B := B) times theta lambda j ω)) P ∧
        (∫ ω, (f ω * T j.castSucc ω) * Z ω *
          φ j (filteredCompensatedIncrement (B := B) times theta lambda j ω) ∂P) =
          (∫ ω, (f ω * T j.castSucc ω) * Z ω ∂P) * q j at hs
      rw [he,hp] at hs
      refine ⟨hs.1, ?_⟩
      rw [hs.2,ih.2,Fin.partialProd_succ,mul_assoc]


omit [MeasurableSpace Ω] in
/-- Stopping no later than the suffix start gives the literal empty product. -/
theorem filteredCompensatedTestSuffix_eq_one_of_le
    (times : Fin (N+1) → Icc a b) (theta : Fin N → Ω → EuclideanSpace ℝ ι) (lambda : ℝ)
    (φ : Fin N → EuclideanSpace ℝ ι → ℝ) (start stop : Fin (N+1)) (hstop : stop≤start) (ω : Ω) :
    filteredCompensatedTestSuffix (B := B) times theta lambda φ start stop ω = 1 := by
  change Fin.partialProd (fun j => if j.val < start.val then 1 else
    φ j (filteredCompensatedIncrement (B := B) times theta lambda j ω)) stop = 1
  revert hstop
  refine Fin.induction ?_ (fun j ih => ?_) stop
  · intro _
    exact Fin.partialProd_zero _
  · intro hj
    have hprev : j.castSucc≤start := le_trans (Nat.le_succ _) hj
    have hlt : j.val<start.val := lt_of_lt_of_le (Nat.lt_succ_self _) hj
    rw [Fin.partialProd_succ,ih hprev]
    simp only [hlt,ite_true,mul_one]


end SqrtDiffusion.Diffusion
