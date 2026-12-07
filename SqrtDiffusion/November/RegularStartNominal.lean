import SqrtDiffusion.November.RegularStartExclusion

open MeasureTheory ProbabilityTheory Set Real
open SqrtDiffusion.Channel
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- For one deterministic row, restricting further to P1 at the nominal lag
costs at most one additional unconditional covering tail. -/
theorem regularStart_nominal_lag_loss (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D s H v δ ℓ₀ Cconf ε : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D) (hH : 0<H)
    (hδ : 0<δ) (hs : s+v≤ -log δ/2) (hℓ : 0≤ℓ₀)
    (μ : Measure E) (marginal : μ=outputLaw π₀ s) (low reg : Set E) (loss : μ.real (low \ reg)≤ε)
    (lagLaw : μ.map (fun z => startFlow π₀ hD hm s H hH.le z v)=outputLaw π₀ (s+v)) :
    let K := max 16 Cconf*(intrinsicDimension (Fintype.card ι) δ π₀.support+ℓ₀)
    let g := fun z => startFlow π₀ hD hm s H hH.le z v
    let lag := g ⁻¹' startP1 π₀ (s+v) K
    μ.real (low \ (reg ∩ lag))≤ε+exp (-(Cconf*ℓ₀)) := by
  subst μ
  intro K g lag
  have mg : Measurable g := (continuous_startFlow_start π₀ hD hm s H hH.le v).measurable
  have bad := startP1_failure π₀ (Cconf:=Cconf) hδ hs hℓ ((outputLaw π₀ s).map g) lagLaw
  rw [map_measureReal_apply mg (measurableSet_startP1 π₀ (s+v) K).compl] at bad
  apply le_trans (measureReal_mono (s₂:=(low \ reg) ∪ lagᶜ) ?_)
  · exact (measureReal_union_le _ _).trans (add_le_add loss bad)
  · intro z hz
    by_cases hr : z∈reg
    · exact Or.inr (fun hl => hz.2 ⟨hr,hl⟩)
    · exact Or.inl ⟨hz.1,hr⟩

/-- Exact-flow affine endpoint in (affine-velocity) with the true cache. -/
def regularStartAffineEndpoint (π₀ : Measure E) [IsProbabilityMeasure π₀] {D : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D) (s H : ℝ) (hH : 0≤H)
    (η τ : ℝ) (z : E) : Measure E :=
  let v := (1-η)*τ
  let b := exp (η*τ)
  let a := b^2-1
  (stdGaussian E).map (fun g : E => b⁻¹ • (startFlow π₀ hD hm s H hH z v +
    a • (exp v • posteriorMean π₀ s z) + sqrt a • g))

theorem regularStart_nominalData (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D s H η τ τ₀ L cA Cd Cr Cf K c T k : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D) (hH : 0<H)
    (rangeη : η∈Icc 0 1) (time : τ∈Icc 0 H) (rP : ℕ) (z : E)
    (p2 : z∈startP2 π₀ hD hm s H hH rP τ₀ L cA Cd Cr Cf)
    (p1lag : startFlow π₀ hD hm s H hH.le z ((1-η)*τ)∈startP1 π₀ (s+((1-η)*τ)) K)
    (hc : c≤1/32) (hK : 1≤K) (radius : 8*K≤c*T)
    (small : k*((exp (η*τ))^2-1)*T≤1) (short : 2*(η*τ)≤log 2)
    (offsetBudget : (Cd*(cA*sqrt L))^2≤T) :
    WindowNominalData π₀ (regularStartAffineEndpoint π₀ hD hm s H hH.le η τ z)
      (s+τ) k c Cf L := by
  let v := (1-η)*τ
  let b := exp (η*τ)
  have hv : v∈Icc 0 H := ⟨mul_nonneg (sub_nonneg.mpr rangeη.2) time.1,
    (mul_le_of_le_one_left time.1 (sub_le_self _ rangeη.1)).trans time.2⟩
  have hb : 1≤b := Real.one_le_exp (mul_nonneg rangeη.1 time.1)
  have bs : b^2=exp (2*(η*τ)) := by dsimp [b];rw [two_mul,exp_add,pow_two]
  have maxb : b^2≤2 := bs.trans_le ((exp_le_exp.mpr short).trans_eq (exp_log (by norm_num)))
  have hlo := (p2 v hv).1 0 (by omega)
  simp only [startVelocityJet,Nat.factorial_zero,Nat.cast_one,mul_one,pow_zero] at hlo
  have hcov := (p2 v hv).2
  have he := sq_sqrt (covarianceEnergy_nonneg π₀ (s+v) (startFlow π₀ hD hm s H hH.le z v))
  obtain ⟨hi,em⟩ := startP1_nominal_moment π₀ p1lag hc
  refine ⟨s+v,b^2-1,b,T,K,startFlow π₀ hD hm s H hH.le z v,exp v • posteriorMean π₀ s z,
    by nlinarith,exp_pos _,by ring,maxb,hK,radius,small,?_,?_,rfl,hi,em,?_⟩
  · rw [norm_sub_rev]
    exact (pow_le_pow_left₀ (norm_nonneg _) hlo 2).trans offsetBudget
  · dsimp [b,v];rw [log_exp];ring
  · rw [←he]
    exact pow_le_pow_left₀ (sqrt_nonneg _) hcov 2

end SqrtDiffusion.November
