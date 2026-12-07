import SqrtDiffusion.Diffusion.FilteredExponentialUniformIntegrable

/-! Preservation of the full original initial sigma algebra under actual finite
exponentials and their genuine L1 limits. No Brownian natural-filtration
substitution or independent-label representation is used. -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian Filter
open scoped ENNReal Topology
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {a b : ℝ} {hab : a ≤ b}
variable {F : Filtration (Icc a b) (inferInstance : MeasurableSpace Ω)}
variable {Q : Measure Ω} {B : Ω → VectorPath a b ι}

theorem IsFilteredBrownianPath.condExp_finiteExponential_initial
    (hB : IsFilteredBrownianPath hab F Q B) {N : ℕ}
    (times : Fin (N+1) → Icc a b) (htimes : Monotone times)
    (theta : Fin N → Ω → EuclideanSpace ℝ ι)
    (htheta : ∀ j,Measurable[F (times j.castSucc)] (theta j))
    (hfirst : (times 0).val=a) (lambda : ℝ) (k : Fin (N+1)) :
    Q[filteredPredictableExponential (B := B) times theta lambda k | F ⟨a,le_rfl,hab⟩] =ᵐ[Q]
      fun _ => (1 : ℝ) := by
  let : IsProbabilityMeasure Q := hB.probability
  have hi := (hB.finiteExponential_mass times htimes theta htheta lambda k).1
  have hzero : times 0 = (⟨a,le_rfl,hab⟩ : Icc a b) := Subtype.ext hfirst
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (F.le ⟨a,le_rfl,hab⟩) hi
  · intro A hA hfin
    exact (integrable_const 1).integrableOn
  · intro A hA hfin
    have hA0 : MeasurableSet[F (times 0)] A :=
      (congrArg (fun t : Icc a b => MeasurableSet[F t] A) hzero).mpr hA
    have he := hB.finiteExponential_setIntegral times htimes theta htheta lambda 0 k (Fin.zero_le _) A hA0
    simp only [filteredPredictableExponential_zero] at he
    exact he.symm
  · exact stronglyMeasurable_const.aestronglyMeasurable

/-- Initial conditional mass passes to the actual in-measure limit through
proved uniform integrability and L1 convergence on the unchanged original law. -/
theorem IsFilteredBrownianPath.condExp_finiteExponential_limit_initial
    (hB : IsFilteredBrownianPath hab F Q B)
    (N : ℕ → ℕ) (times : (n : ℕ) → Fin (N n+1) → Icc a b)
    (htimes : ∀ n,Monotone (times n))
    (theta : (n : ℕ) → Fin (N n) → Ω → EuclideanSpace ℝ ι)
    (htheta : ∀ n j,Measurable[F (times n j.castSucc)] (theta n j))
    (lambda K : ℝ) (hK : 0 ≤ K) (hb : ∀ n j omega,‖theta n j omega‖ ≤ K)
    (hfirst : ∀ n,(times n 0).val=a) (k : (n : ℕ) → Fin (N n+1))
    (Z : Ω → ℝ) (hZ : TendstoInMeasure Q
      (fun n => filteredPredictableExponential (B := B) (times n) (theta n) lambda (k n)) atTop Z) :
    Q[Z | F ⟨a,le_rfl,hab⟩] =ᵐ[Q] fun _ => (1 : ℝ) := by
  let : IsProbabilityMeasure Q := hB.probability
  let f : ℕ → Ω → ℝ := fun n =>
    filteredPredictableExponential (B := B) (times n) (theta n) lambda (k n)
  have hlim := hB.finiteExponential_limit_mass N times htimes theta htheta lambda K hK hb hfirst k Z hZ
  have hf (n : ℕ) : Integrable (f n) Q :=
    (hB.finiteExponential_mass (times n) (htimes n) (theta n) (htheta n) lambda (k n)).1
  have hc (n : ℕ) : Q[f n | (F ⟨a,le_rfl,hab⟩)] =ᵐ[Q] fun _ => (1 : ℝ) :=
    hB.condExp_finiteExponential_initial (times n) (htimes n) (theta n) (htheta n) (hfirst n) lambda (k n)
  have hboundL1 (n : ℕ) : eLpNorm ((fun _ : Ω => (1 : ℝ))-Q[Z|(F ⟨a,le_rfl,hab⟩)]) 1 Q ≤ eLpNorm (f n-Z) 1 Q := by
    have he := (condExp_sub (hf n) hlim.1 (F ⟨a,le_rfl,hab⟩)).trans ((hc n).sub (EventuallyEq.refl _ _))
    rw [← eLpNorm_congr_ae he]
    exact eLpNorm_condExp_le_eLpNorm _ le_rfl
  have hzero : eLpNorm ((fun _ : Ω => (1 : ℝ))-Q[Z|(F ⟨a,le_rfl,hab⟩)]) 1 Q = 0 := by
    apply le_antisymm _ bot_le
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds hlim.2.1 hboundL1
  have he := (eLpNorm_eq_zero_iff (by norm_num : (1 : ℝ≥0∞) ≠ 0)).mp hzero
  filter_upwards [he] with omega homega
  change 1-Q[Z|(F ⟨a,le_rfl,hab⟩)] omega = 0 at homega
  linarith

end SqrtDiffusion.Diffusion
