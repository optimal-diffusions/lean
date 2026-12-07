import SqrtDiffusion.November.PersistenceThresholdSplit

open MeasureTheory ProbabilityTheory Set Real
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Algorithm.UniformDyadicSelector
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The exact reverse covariance is jointly measurable and has continuous
sample paths, giving the integrability needed by the visit-count proof. -/
theorem visitCovariance_regular (π₀ : Measure E) [IsProbabilityMeasure π₀] {D η a b : ℝ}
    (hD : 0≤D) (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂π₀) ≤ ENNReal.ofReal D)
    (hη : 0≤η) (hab : a≤b) :
    let F := visitCovariance π₀ hD hm hη hab
    Measurable (Function.uncurry F) ∧ ∀ ω, Continuous (fun u ↦ F u ω) := by
  intro F
  have cont := occupation_continuous_F π₀ (memLp_prior_of_nn_moment π₀ hm)
  let Z := reverseSolutionPath π₀ hD hm hη hab
  have cz : Continuous Z := continuous_reverseSolutionPath π₀ hD hm hη hab
  let T := projIcc a b hab
  have ct : Continuous T := continuous_projIcc
  let ev : VectorPath a b ι × Icc a b → E := fun y ↦ y.1 y.2
  have ce : Continuous ev := continuous_eval
  have cp : Continuous (fun y : ℝ × (E × VectorPath a b ι) ↦ (Z y.2,T y.1)) :=
    (cz.comp continuous_snd).prodMk (ct.comp continuous_fst)
  have space := ce.comp cp
  have fst : Continuous (Prod.fst : ℝ × (E × VectorPath a b ι) → ℝ) := continuous_fst
  have full := cont.comp (fst.prodMk space)
  have meas := full.measurable
  refine ⟨meas,fun ω ↦ ?_⟩
  have fixed : Continuous (fun u : ℝ ↦ (u,ω)) := continuous_id.prodMk continuous_const
  have section_cont := full.comp fixed
  exact section_cont

/-- Compose the two-time event with the full dyadic run and the occupation
tail. Use visit_persistence_below_intrinsic_threshold for the physical input.
The bad event is strictly more than M visits. -/
theorem visit_cap_from_two_time {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : ℝ → Ω → ℝ) (N J A M : ℕ) (a hf σ C δloc threshold εocc : ℝ)
    (est : Ω → ℕ → ℝ) (stepBad : Set Ω) (hhf : 0<hf) (hσ : 0<σ)
    (hC : 1≤C) (hA : 16*C<A) (hd : 0≤δloc)
    (mf : Measurable (Function.uncurry F)) (cf : ∀ p, Continuous (fun u ↦ F u p))
    (pos : ∀ p t, t∈Icc a (site a hf N) → 0≤F t p)
    (hp : TwoTimePersistence P F a (site a hf N) hf (step hf J) σ C δloc)
    (steps : ∀ p ∉ stepBad, LowerStepsize N J a hf σ (est p) (fun u ↦ F u p))
    (tail : P.real {p | threshold ≤ ∫ u in a..site a hf N,F u p} ≤ εocc)
    (reserve : (2*(A:ℝ)+3)*(1+((N:ℝ)*hf)/step hf J+J)+(2*(A:ℝ)+3)/σ*threshold ≤ M) :
    P.real {p | M < fullVisits N J hf σ (est p)} ≤ P.real stepBad+(N*(J+1):ℕ)*(2*δloc)+εocc := by
  let b := site a hf N
  have hab : a≤b := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hhf.le)
  obtain ⟨_,grid,count⟩ := physical_step_occupation P F mf N J A a hf σ C δloc hhf hσ hC hA hd
    (fun p ↦ (cf p).integrableOn_Icc) pos hp
  have event := cap_tail_interface P (fun p ↦ fullVisits N J hf σ (est p)) M stepBad
    (physicalGridBad F N J A a hf σ) a b F (C := 2*(A:ℝ)+3) (L := (N:ℝ)*hf)
    (hc := step hf J) (σ := σ) (threshold := threshold) (J := J) (by positivity)
    (fun p hs hg ↦ by
      apply (count p (est p) (steps p hs) hg).trans
      apply le_of_eq
      change (2*(A:ℝ)+3)*(1+((N:ℝ)*hf)/step hf J+J+1/σ*occupation a b F p) = _
      ring) reserve
  have clock p : occupation a b F p = ∫ u in a..b,F u p := by
    rw [occupation,intervalIntegral.integral_of_le hab,Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have inc : {p | threshold < occupation a b F p} ⊆ {p | threshold ≤ ∫ u in a..b,F u p} :=
    fun p h ↦ (show threshold < occupation a b F p from h).le.trans_eq (clock p)
  exact event.trans (add_le_add (add_le_add le_rfl grid) ((measureReal_mono inc).trans tail))

/-- Specialize the cap to the original reverse path. Only below-threshold
windows require local comparison estimates on their Gaussian and clipped laws. -/
theorem physical_visit_cap (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D η a hf σ C k δ p d δ₀ ρ δH threshold εocc : ℝ}
    (hD : 0≤D) (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂π₀) ≤ ENNReal.ofReal D) (hη : 0≤η)
    (N J A M : ℕ) (hhf : 0<hf) (hσ : 0<σ) (hC : 1≤2*C) (hk : 0<k)
    (hρ : 0≤ρ) (hH : 0≤δH) (hA : 16*(2*C)<A) (hδ : 0<δ)
    (endTime : site a hf N ≤ -log δ/2) (hd : intrinsicDimension (Fintype.card ι) δ π₀.support ≤ d)
    (est : (E × VectorPath a (site a hf N) ι) → ℕ → ℝ) (stepBad : Set (E × VectorPath a (site a hf N) ι)) :
    let b := site a hf N
    let hab : a≤b := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg N) hhf.le)
    let P := (outputLaw π₀ a).prod (vectorPathLaw hab ι)
    let F := visitCovariance π₀ hD hm hη hab
    let δloc := max (exp (-p)) (δ₀+2*(exp 1*(1/2:ℝ)^k+ρ)+2*δH)
    (∀ t : Icc a b, visitStateLaw π₀ hD hm hη t.2.1 = outputLaw π₀ t) →
    (∀ r t L, 4*σ/step hf J ≤ L → L ≤ 4*σ/hf → (har : a≤r) → (hrt : r<t) →
      (htv : t≤r+4*σ/L) → r+4*σ/L≤b → 2*C*L<32*(16*d+p) →
      Nonempty (PersistenceLocalBounds π₀ hD hm hη hrt.le htv L C k δ₀ ρ δH (visitStateLaw π₀ hD hm hη har))) →
    (∀ ω ∉ stepBad, LowerStepsize N J a hf σ (est ω) (fun t ↦ F t ω)) →
    P.real {ω | threshold ≤ ∫ u in a..b,F u ω} ≤ εocc →
    (2*(A:ℝ)+3)*(1+((N:ℝ)*hf)/step hf J+J)+(2*(A:ℝ)+3)/σ*threshold ≤ M →
    P.real {ω | M < fullVisits N J hf σ (est ω)} ≤ P.real stepBad+(N*(J+1):ℕ)*(2*δloc)+εocc := by
  intro b hab P F δloc marginals rows steps occ reserve
  have reg := visitCovariance_regular π₀ hD hm hη hab
  have hp := visit_persistence_below_intrinsic_threshold π₀ hD hm hη hab hδ endTime marginals hd
    (step_pos hhf J) hσ (show 0<C by linarith) hk hρ hH rows
  exact visit_cap_from_two_time P F N J A M a hf σ (2*C) δloc threshold εocc est stepBad hhf hσ hC hA
    ((exp_pos _).le.trans (le_max_left _ _)) reg.1 reg.2 (fun _ _ _ ↦ sqrt_nonneg _) hp steps occ reserve

end SqrtDiffusion.November
