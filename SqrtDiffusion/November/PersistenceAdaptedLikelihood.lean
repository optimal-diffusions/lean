import SqrtDiffusion.November.PersistenceInnovationDensity

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Likelihood and compensated Gaussian moment on the same innovation history. -/
def WindowInnovationBound (G R : Measure Ω) (V : ℝ) : Prop :=
  ∃ L : Ω → ℝ, Measurable L ∧
    (∀ φ : Ω → ℝ≥0∞, Measurable φ →
      (∫⁻ x,φ x ∂R)=∫⁻ x,windowExp (L x)*φ x ∂G) ∧
    ∀ q : ℝ, 0≤q → (∫⁻ x,windowExp (q*L x) ∂R)≤windowExp ((q^2+q)*V/2)

theorem window_innovation_initial (G : Measure Ω) [IsProbabilityMeasure G] :
    WindowInnovationBound G G 0 := by
  refine ⟨fun _ => 0,measurable_const,?_,?_⟩ <;> simp [windowExp]

/-- The conditional shift is chosen from the past and applied to a fresh draw. -/
def windowShiftStep (R : Measure Ω) (v : Ω → E) : Measure (Ω × E) :=
  (R.prod (stdGaussian E)).map (fun a => (a.1,a.2+v a.1))

theorem window_innovation_step (G R : Measure Ω) [IsProbabilityMeasure G] [IsProbabilityMeasure R]
    {V c : ℝ} (hist : WindowInnovationBound G R V) (v : Ω → E) (mv : Measurable v)
    (budget : ∀ x, ‖v x‖^2≤c) :
    WindowInnovationBound (G.prod (stdGaussian E)) (windowShiftStep R v) (V+c) := by
  obtain ⟨L,mL,density,moment⟩ := hist
  let B := fun a : Ω × E => inner ℝ (v a.1) a.2-‖v a.1‖^2/2
  let d := fun a : Ω × E => L a.1+B a
  let shift := fun a : Ω × E => (a.1,a.2+v a.1)
  have mB : Measurable B := by dsimp [B];fun_prop
  have md : Measurable d := (mL.comp measurable_fst).add mB
  have ms : Measurable shift := by dsimp [shift];fun_prop
  refine ⟨d,md,?_,?_⟩
  · intro φ mφ
    rw [windowShiftStep,lintegral_map mφ ms,lintegral_prod (fun a => φ (shift a)) (mφ.comp ms).aemeasurable]
    let cond := fun x => ∫⁻ g : E, φ (x,g+v x) ∂stdGaussian E
    have mc : Measurable cond := (mφ.comp ms).lintegral_prod_right'
    change (∫⁻ x,cond x ∂R)=_
    rw [density cond mc,lintegral_prod _ (by unfold windowExp;fun_prop)]
    apply lintegral_congr
    intro x
    have atx := window_shiftedGaussian_test (v x) (fun g => φ (x,g)) (mφ.comp (measurable_const.prodMk measurable_id))
    dsimp only [cond]
    rw [atx,←lintegral_const_mul _ (by unfold windowExp;fun_prop)]
    apply lintegral_congr
    intro y
    simp [d,B,windowExp_add,mul_assoc]
  · intro q hq
    have mq : Measurable (fun a => windowExp (q*d a)) := by unfold windowExp;fun_prop
    rw [windowShiftStep,lintegral_map mq ms,lintegral_prod (fun a => windowExp (q*d (shift a))) (mq.comp ms).aemeasurable]
    have inc x : (∫⁻ g : E,windowExp (q*d (shift (x,g))) ∂stdGaussian E)=
        windowExp (q*L x)*windowExp ((q^2+q)*‖v x‖^2/2) := by
      dsimp only [d,B,shift];simp_rw [mul_add,windowExp_add]
      rw [lintegral_const_mul _ (by unfold windowExp;fun_prop),window_shiftedGaussian_mgf]
    simp_rw [inc]
    calc
      _ ≤ ∫⁻ x,windowExp (q*L x)*windowExp ((q^2+q)*c/2) ∂R := by
        apply lintegral_mono;intro x
        apply mul_le_mul_right
        apply ENNReal.ofReal_le_ofReal
        apply exp_le_exp.mpr;gcongr;exact budget x
      _ = (∫⁻ x,windowExp (q*L x) ∂R)*windowExp ((q^2+q)*c/2) := lintegral_mul_const _ (by unfold windowExp;fun_prop)
      _ ≤ windowExp ((q^2+q)*V/2)*windowExp ((q^2+q)*c/2) := mul_le_mul_left (moment q hq) _
      _ = _ := by rw [←windowExp_add];congr 1;ring

/-- Uniform bounded-loss transfer at the paper's energy threshold, for every
bounded measurable loss of the innovation record or any measurable decoder. -/
theorem window_innovation_loss (G R : Measure Ω) [IsProbabilityMeasure G] [IsProbabilityMeasure R]
    {V p : ℝ} (hist : WindowInnovationBound G R V) (hp : 0≤p)
    (budget : (1+2*p)*V≤1) (φ : Ω → ℝ≥0∞) (mφ : Measurable φ) (cap : ∀ x,φ x≤1) :
    (∫⁻ x,φ x ∂R)≤windowExp 1*(∫⁻ x,φ x ∂G)+windowExp (-p) := by
  obtain ⟨L,mL,density,moment⟩ := hist
  let q := 2*p
  have hq : 0≤q := by dsimp [q];positivity
  have me : Measurable (fun x => windowExp (q*L x)) := by unfold windowExp;fun_prop
  let ψ := fun x => windowExp (L x)*windowExp (q*L x)
  have mψ : Measurable ψ := by dsimp [ψ,windowExp];fun_prop
  rw [density _ mφ]
  calc
    _ ≤ ∫⁻ x,windowExp 1*φ x+windowExp (-q)*ψ x ∂G := by
      apply lintegral_mono;intro x
      by_cases h : L x≤1
      · exact le_add_of_le_of_nonneg (mul_le_mul_left (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr h)) _) (bot_le)
      · apply le_add_of_nonneg_of_le (bot_le)
        apply (mul_le_of_le_one_right' (cap x)).trans
        dsimp only [ψ]
        rw [mul_left_comm,←windowExp_add]
        apply le_mul_of_one_le_right' (show 1≤windowExp (-q+q*L x) by
          change 1≤ENNReal.ofReal (exp _);rw [←ENNReal.ofReal_one]
          apply ENNReal.ofReal_le_ofReal;apply one_le_exp
          nlinarith only [mul_nonneg hq (sub_nonneg.mpr (lt_of_not_ge h).le)])
    _ = _ := lintegral_add_left (by unfold windowExp;fun_prop) _
    _ = _ := by rw [lintegral_const_mul _ mφ,lintegral_const_mul _ mψ,
      ←density (fun x => windowExp (q*L x)) me]
    _ ≤ windowExp 1*(∫⁻ x,φ x ∂G)+windowExp (-q)*windowExp ((q^2+q)*V/2) := add_le_add (le_refl _) (mul_le_mul_right (moment q hq) _)
    _ ≤ _ := by
      apply add_le_add le_rfl
      rw [←windowExp_add];apply ENNReal.ofReal_le_ofReal;apply exp_le_exp.mpr
      dsimp only [q];nlinarith only [mul_le_mul_of_nonneg_left budget hp]

end SqrtDiffusion.November
