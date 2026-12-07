import SqrtDiffusion.Diffusion.FilteredBrownianWeightedStep
import SqrtDiffusion.Diffusion.BrownianPredictableFiniteSum

/-! Literal finite predictable exponentials on arbitrary filtered Brownian
spaces. Normalization and past-event identities need no bound on the
coefficients; a uniform bound is used only for the square-integral estimate. -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian
open scoped RealInnerProductSpace ENNReal

private theorem filteredScalarPrefix_succ {Ω : Type*} {N : ℕ}
    (U : Fin N → Ω → ℝ) (j : Fin N) (omega : Ω) :
    brownianScalarPrefix U j.succ omega = brownianScalarPrefix U j.castSucc omega+U j omega := by
  classical
  have he : Finset.univ.filter (fun i : Fin N => i.val<j.succ.val) =
      insert j (Finset.univ.filter (fun i : Fin N => i.val<j.castSucc.val)) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,
      Fin.val_succ,Fin.val_castSucc]
    constructor
    · intro hi
      by_cases hij : i=j
      · exact Or.inl hij
      · exact Or.inr (by have hn : i.val≠j.val := fun e => hij (Fin.ext e); omega)
    · intro hi
      rcases hi with rfl|hi <;> omega
  have hj : j∉Finset.univ.filter (fun i : Fin N => i.val<j.castSucc.val) := by simp
  simp only [brownianScalarPrefix,he,Finset.sum_insert hj]
  exact add_comm _ _

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {a b : ℝ} {N : ℕ}
variable {hab : a ≤ b} {F : Filtration (Icc a b) (inferInstance : MeasurableSpace Ω)}
variable {Q : Measure Ω} {B : Ω → VectorPath a b ι}
variable (times : Fin (N+1) → Icc a b) (htimes : Monotone times)
variable (theta : Fin N → Ω → EuclideanSpace ℝ ι)
variable (htheta : ∀ j, Measurable[F (times j.castSucc)] (theta j))

def filteredPredictableSum (k : Fin (N+1)) (omega : Ω) : ℝ :=
  brownianScalarPrefix (fun j omega =>
    ⟪theta j omega, B omega (times j.succ)-B omega (times j.castSucc)⟫) k omega

def filteredPredictableEnergy (k : Fin (N+1)) (omega : Ω) : ℝ :=
  brownianScalarPrefix (fun j omega => ‖theta j omega‖^2*
    ((times j.succ).val-(times j.castSucc).val)) k omega

def filteredPredictableExponential (lambda : ℝ) (k : Fin (N+1)) (omega : Ω) : ℝ :=
  Real.exp (lambda*filteredPredictableSum (B := B) times theta k omega-
    lambda^2*filteredPredictableEnergy times theta k omega/2)

omit [MeasurableSpace Ω] in
@[simp] theorem filteredPredictableExponential_zero (lambda : ℝ) (omega : Ω) :
    filteredPredictableExponential (B := B) times theta lambda 0 omega = 1 := by
  simp [filteredPredictableExponential,filteredPredictableSum,
    filteredPredictableEnergy,brownianScalarPrefix]

omit [MeasurableSpace Ω] in
theorem filteredPredictableExponential_succ (lambda : ℝ) (j : Fin N) (omega : Ω) :
    filteredPredictableExponential (B := B) times theta lambda j.succ omega =
      filteredPredictableExponential (B := B) times theta lambda j.castSucc omega *
        Real.exp (lambda*⟪theta j omega,B omega (times j.succ)-B omega (times j.castSucc)⟫-
          lambda^2*‖theta j omega‖^2*((times j.succ).val-(times j.castSucc).val)/2) := by
  unfold filteredPredictableExponential filteredPredictableSum filteredPredictableEnergy
  rw [filteredScalarPrefix_succ,filteredScalarPrefix_succ,← Real.exp_add]
  congr 1
  ring

include htimes htheta in
theorem measurable_filteredPredictableSum_at (hB : IsFilteredBrownianPath hab F Q B)
    (k : Fin (N+1)) : Measurable[F (times k)] (filteredPredictableSum (B := B) times theta k) := by
  unfold filteredPredictableSum brownianScalarPrefix
  apply Finset.measurable_sum
  intro j hj
  have hjk : j.succ ≤ k := by
    have := (Finset.mem_filter.mp hj).2
    change j.val+1 ≤ k.val
    omega
  have hj0 : j.castSucc ≤ k := (show j.castSucc ≤ j.succ from Nat.le_succ _).trans hjk
  have hc := (htheta j).mono (F.mono (htimes hj0)) le_rfl
  have hr := (hB.adapted (times j.succ)).measurable.mono (F.mono (htimes hjk)) le_rfl
  have hl := (hB.adapted (times j.castSucc)).measurable.mono (F.mono (htimes hj0)) le_rfl
  exact hc.inner (hr.sub hl)

include htimes htheta in
theorem measurable_filteredPredictableEnergy_at (k : Fin (N+1)) :
    Measurable[F (times k)] (filteredPredictableEnergy times theta k) := by
  let : MeasurableSpace Ω := F (times k)
  unfold filteredPredictableEnergy brownianScalarPrefix
  apply Finset.measurable_sum
  intro j hj
  have hjk : j.castSucc ≤ k := by
    have := (Finset.mem_filter.mp hj).2
    change j.val ≤ k.val
    omega
  exact (((htheta j).mono (F.mono (htimes hjk)) le_rfl).norm.pow_const 2).mul_const _

include htimes htheta in
theorem measurable_filteredPredictableExponential_at (hB : IsFilteredBrownianPath hab F Q B)
    (lambda : ℝ) (k : Fin (N+1)) :
    Measurable[F (times k)] (filteredPredictableExponential (B := B) times theta lambda k) := by
  have hS := measurable_filteredPredictableSum_at times htimes theta htheta hB k
  have hV := measurable_filteredPredictableEnergy_at times htimes theta htheta k
  let : MeasurableSpace Ω := F (times k)
  unfold filteredPredictableExponential
  fun_prop

include htimes htheta in
/-- Finite normalization is derived with no boundedness assumption on the
predictable coefficients. -/
theorem IsFilteredBrownianPath.finiteExponential_mass (hB : IsFilteredBrownianPath hab F Q B)
    (lambda : ℝ) (k : Fin (N+1)) :
    Integrable (filteredPredictableExponential (B := B) times theta lambda k) Q ∧
    (∫ omega,filteredPredictableExponential (B := B) times theta lambda k omega ∂Q) = 1 := by
  let : IsProbabilityMeasure Q := hB.probability
  refine Fin.induction ?_ (fun j ih => ?_) k
  · have he : filteredPredictableExponential (B := B) times theta lambda 0 = (fun _ => 1) :=
      funext (filteredPredictableExponential_zero times theta lambda)
    rw [he]
    exact ⟨integrable_const 1, by simp⟩
  · have hw := hB.weighted_step (htimes (show j.castSucc ≤ j.succ from Nat.le_succ _))
      lambda (theta j) (filteredPredictableExponential (B := B) times theta lambda j.castSucc)
      (htheta j) (measurable_filteredPredictableExponential_at times htimes theta htheta hB lambda j.castSucc)
      ih.1
    have he := funext (filteredPredictableExponential_succ (B := B) times theta lambda j)
    rw [← he] at hw
    exact ⟨hw.1,hw.2.trans ih.2⟩

include htimes htheta in
/-- Exact martingale identity against every event in the prescribed original
past; the later prefix is not asserted independent of that past. -/
theorem IsFilteredBrownianPath.finiteExponential_setIntegral (hB : IsFilteredBrownianPath hab F Q B)
    (lambda : ℝ) (j k : Fin (N+1)) (hjk : j ≤ k) (A : Set Ω)
    (hA : MeasurableSet[F (times j)] A) :
    (∫ omega in A,filteredPredictableExponential (B := B) times theta lambda k omega ∂Q) =
      ∫ omega in A,filteredPredictableExponential (B := B) times theta lambda j omega ∂Q := by
  have hall : ∀ k : Fin (N+1), ∀ j : Fin (N+1), j ≤ k →
      ∀ A : Set Ω, MeasurableSet[F (times j)] A →
      (∫ omega in A,filteredPredictableExponential (B := B) times theta lambda k omega ∂Q) =
        ∫ omega in A,filteredPredictableExponential (B := B) times theta lambda j omega ∂Q := by
    intro k
    refine Fin.induction ?_ (fun l ih => ?_) k
    · intro j hj A hA
      have he : j=0 := le_antisymm hj (Fin.zero_le _)
      subst j
      rfl
    · intro j hj A hA
      by_cases he : j=l.succ
      · subst j
        rfl
      have hjl : j ≤ l.castSucc := by
        change j.val ≤ l.val
        have hn : j.val ≠ l.val+1 := fun h => he (Fin.ext h)
        have := hj
        change j.val ≤ l.val+1 at this
        omega
      have hAl : MeasurableSet[F (times l.castSucc)] A := F.mono (htimes hjl) A hA
      have hAm : MeasurableSet A := F.le (times j) A hA
      let Z := filteredPredictableExponential (B := B) times theta lambda l.castSucc
      have hZ := measurable_filteredPredictableExponential_at times htimes theta htheta hB lambda l.castSucc
      have hiZ := (hB.finiteExponential_mass times htimes theta htheta lambda l.castSucc).1
      have hw := (hB.weighted_step (htimes (show l.castSucc ≤ l.succ from Nat.le_succ _))
        lambda (theta l) (A.indicator Z) (htheta l) (hZ.indicator hAl) (hiZ.indicator hAm)).2
      have heq : (fun omega => A.indicator Z omega * Real.exp
          (lambda*⟪theta l omega,B omega (times l.succ)-B omega (times l.castSucc)⟫-
            lambda^2*‖theta l omega‖^2*((times l.succ).val-(times l.castSucc).val)/2)) =
          A.indicator (filteredPredictableExponential (B := B) times theta lambda l.succ) := by
        funext omega
        by_cases ha : omega ∈ A
        · simpa only [indicator_of_mem ha] using
            (filteredPredictableExponential_succ (B := B) times theta lambda l omega).symm
        · simp only [indicator_of_notMem ha,zero_mul]
      rw [heq,integral_indicator hAm,integral_indicator hAm] at hw
      exact hw.trans (ih j hjl A hA)
  exact hall k j hjk A hA

omit [MeasurableSpace Ω] in
include htimes in
/-- The deterministic energy bound telescopes on the actual finite time grid. -/
theorem filteredPredictableEnergy_bounds (K : ℝ) (hK : 0 ≤ K)
    (hbound : ∀ j omega, ‖theta j omega‖ ≤ K) (hfirst : (times 0).val=a)
    (k : Fin (N+1)) (omega : Ω) :
    0 ≤ filteredPredictableEnergy times theta k omega ∧
      filteredPredictableEnergy times theta k omega ≤ K^2*((times k).val-a) := by
  refine Fin.induction ?_ (fun j ih => ?_) k
  · simp [filteredPredictableEnergy,brownianScalarPrefix,hfirst]
  · unfold filteredPredictableEnergy at *
    rw [filteredScalarPrefix_succ]
    have hgap : 0 ≤ (times j.succ).val-(times j.castSucc).val :=
      sub_nonneg.mpr (htimes (show j.castSucc ≤ j.succ from Nat.le_succ _))
    have hs : ‖theta j omega‖^2 ≤ K^2 := (sq_le_sq₀ (norm_nonneg _) hK).mpr (hbound j omega)
    refine ⟨add_nonneg ih.1 (mul_nonneg (sq_nonneg _) hgap), ?_⟩
    calc
      _ ≤ K^2*((times j.castSucc).val-a)+K^2*((times j.succ).val-(times j.castSucc).val) :=
        add_le_add ih.2 (mul_le_mul_of_nonneg_right hs hgap)
      _ = _ := by ring

omit [MeasurableSpace Ω] in
theorem filteredPredictableExponential_sq (lambda : ℝ) (k : Fin (N+1)) (omega : Ω) :
    (filteredPredictableExponential (B := B) times theta lambda k omega)^2 =
      filteredPredictableExponential (B := B) times theta (2*lambda) k omega *
        Real.exp (lambda^2*filteredPredictableEnergy times theta k omega) := by
  unfold filteredPredictableExponential
  rw [← Real.exp_nat_mul,← Real.exp_add]
  congr 1
  ring

include htimes htheta in
/-- A uniform coefficient bound yields the actual prefix square-integral budget. -/
theorem IsFilteredBrownianPath.finiteExponential_secondMoment
    (hB : IsFilteredBrownianPath hab F Q B) (lambda K : ℝ) (hK : 0 ≤ K)
    (hbound : ∀ j omega, ‖theta j omega‖ ≤ K) (hfirst : (times 0).val=a)
    (k : Fin (N+1)) :
    Integrable (fun omega => (filteredPredictableExponential (B := B) times theta lambda k omega)^2) Q ∧
    (∫ omega,(filteredPredictableExponential (B := B) times theta lambda k omega)^2 ∂Q) ≤
      Real.exp (lambda^2*K^2*((times k).val-a)) := by
  let budget := Real.exp (lambda^2*K^2*((times k).val-a))
  have hd := hB.finiteExponential_mass times htimes theta htheta (2*lambda) k
  have hp (omega : Ω) : (filteredPredictableExponential (B := B) times theta lambda k omega)^2 ≤
      budget*filteredPredictableExponential (B := B) times theta (2*lambda) k omega := by
    rw [filteredPredictableExponential_sq]
    have hV := (filteredPredictableEnergy_bounds times htimes theta K hK hbound hfirst k omega).2
    have he : Real.exp (lambda^2*filteredPredictableEnergy times theta k omega) ≤ budget := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left hV (sq_nonneg lambda)]
    exact (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le).trans_eq (mul_comm _ _)
  have hm := (measurable_filteredPredictableExponential_at times htimes theta htheta hB lambda k).mono
    (F.le (times k)) le_rfl
  have hi : Integrable (fun omega => (filteredPredictableExponential (B := B) times theta lambda k omega)^2) Q := by
    apply (hd.1.const_mul budget).mono' (hm.pow_const 2).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun omega => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hp omega)
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ omega,budget*filteredPredictableExponential (B := B) times theta (2*lambda) k omega ∂Q :=
      integral_mono hi (hd.1.const_mul budget) hp
    _ = _ := by rw [integral_const_mul,hd.2,mul_one]

include htimes htheta in
theorem IsFilteredBrownianPath.memLp_finiteExponential_two
    (hB : IsFilteredBrownianPath hab F Q B) (lambda K : ℝ) (hK : 0 ≤ K)
    (hbound : ∀ j omega, ‖theta j omega‖ ≤ K) (hfirst : (times 0).val=a)
    (k : Fin (N+1)) : MemLp (filteredPredictableExponential (B := B) times theta lambda k) 2 Q := by
  have hm := (measurable_filteredPredictableExponential_at times htimes theta htheta hB lambda k).mono
    (F.le (times k)) le_rfl
  exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
    (hB.finiteExponential_secondMoment times htimes theta htheta lambda K hK hbound hfirst k).1

end SqrtDiffusion.Diffusion
