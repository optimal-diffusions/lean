import SqrtDiffusion.November.RegularStartEvents
import SqrtDiffusion.Predictor.NovemberFlowExclusion
import SqrtDiffusion.November.WindowPhysicalNominalTransfer

open MeasureTheory Set Real
open SqrtDiffusion.Channel SqrtDiffusion.Predictor.NovemberCausal
open scoped ENNReal NNReal
set_option maxHeartbeats 850000
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The complex neighborhood in (picard-domain). -/
def startPicardDomain (H γ τ₀ : ℝ) : Set ℂ :=
  {t | ∃ τ∈Icc 0 H, ‖t-(τ:ℂ)‖≤2*γ*(τ+τ₀)}

/-- The bilinear extension of the spatial pairing in (flow-centered-likelihood).
The displacement is represented by its real and imaginary Euclidean parts. -/
def startPicardExponent (π₀ : Measure E) [IsProbabilityMeasure π₀] (s : ℝ) (z : E)
    (t : ℂ) (d : E × E) (x : E) : ℂ :=
  let U := posteriorFluctuation π₀ s z x
  let Q := ‖U‖^2-operatorTrace (posteriorCovariance π₀ s z)
  (Complex.exp t-1)*(inner ℝ (z-posteriorMean π₀ s z) U : ℝ)+
    Complex.exp t*((inner ℝ d.1 U : ℝ)+Complex.I*(inner ℝ d.2 U : ℝ))-
    (Complex.exp (2*t)-1)/2*(Q:ℂ)

def startPicardPotential (π₀ : Measure E) [IsProbabilityMeasure π₀] (s p : ℝ) (z : E)
    (t : ℂ) (d : E × E) : ℝ :=
  log (∫ x, let B := startPicardExponent π₀ s z t d x
            exp (p*(B.re+|B.im|)) ∂posterior π₀ s z)

theorem measurable_startPicardPotential (π₀ : Measure E) [IsProbabilityMeasure π₀]
    (s p : ℝ) (t : ℂ) {d : E → E × E} (md : Measurable d) :
    Measurable (fun z => startPicardPotential π₀ s p z t (d z)) := by
  let B := fun q : (ℝ × E) × E => startPicardExponent π₀ q.1.1 q.1.2 t (d q.1.2) q.2
  have mU := measurable_posteriorFluctuation π₀
  have mm : Measurable (fun q : (ℝ × E) × E => posteriorMean π₀ q.1.1 q.1.2) :=
    (measurable_posteriorMean π₀).comp measurable_fst
  have mt : Measurable (fun q : (ℝ × E) × E => operatorTrace (posteriorCovariance π₀ q.1.1 q.1.2)) :=
    (measurable_trace_posteriorCovariance π₀).comp measurable_fst
  have md' : Measurable (fun q : (ℝ × E) × E => d q.1.2) := md.comp (measurable_snd.comp measurable_fst)
  have mB : Measurable B := by
    dsimp [B,startPicardExponent]
    fun_prop (disch := assumption)
  have mi := measurable_posterior_integral π₀
    (f := fun q => exp (p*((B q).re+|(B q).im|))) (by fun_prop)
  convert mi.log.comp (show Measurable (fun z : E => (s,z)) by fun_prop) using 1
  rfl

theorem startPicardPotential_origin (π₀ : Measure E) [IsProbabilityMeasure π₀] (s p : ℝ) (z : E) :
    startPicardPotential π₀ s p z 0 0=0 := by
  simp [startPicardPotential,startPicardExponent]

/-- Finite exclusion under the original physical start measure for the exact
P1/P2 events. All unresolved complex-flow estimates concern the indicated
posterior potential on restricted Picard iterates. -/
theorem regularStart_mass_from_picard (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D η a s H δ ℓ₀ Cconf : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D) (hη : 0≤η) (as' : a≤s)
    (marginal : visitStateLaw π₀ hD hm hη as'=outputLaw π₀ s)
    (hH : 0<H) (hδ : 0<δ) (hs : s≤ -log δ/2) (hℓ : 0≤ℓ₀)
    (rP nPic : ℕ) (L cA Cd Cr Cf Csp Camp γ : ℝ) (J : Finset ℂ) (C : ℝ≥0)
    (iter : ℕ → E → ℂ → E × E) :
    let d₁ := intrinsicDimension (Fintype.card ι) δ π₀.support+ℓ₀
    let ℓ₁ := Cconf*ℓ₀
    let ℓ := Csp*ℓ₁
    let p := Camp*ℓ
    let τ₀ := min H (1/(p*d₁))
    let P1 := startP1 π₀ s (max 16 Cconf*d₁)
    let P2 := startP2 π₀ hD hm s H hH rP τ₀ L cA Cd Cr Cf
    let low := {z | sqrt (covarianceEnergy π₀ s z)≤L}
    let S := low ∩ P1
    let U := startPicardDomain H γ τ₀
    let K := fun k z t => startPicardPotential π₀ s p z t (iter k z t)
    (∀ k<nPic+1, ∀ z∈picardRetained S U K ℓ k, ∀ t∈U, ∃ u∈J,K k z t≤K k z u+1) →
    (∀ k<nPic+1, ∀ u∈J, Measurable (fun z => iter k z u)) →
    (∀ k<nPic+1, ∀ u∈J,
      (∫⁻ z in picardRetained S U K ℓ k,ENNReal.ofReal (exp (K k z u)) ∂outputLaw π₀ s)≤C) →
    picardRetained S U K ℓ (nPic+1) ⊆ P2 →
    (visitStateLaw π₀ hD hm hη as').real (low \ (P1 ∩ P2)) ≤
      exp (-ℓ₁) + ((nPic+1:ℕ):ℝ)*(J.card:ℝ)*(C:ℝ) /exp (ℓ-3) := by
  intro d₁ ℓ₁ ℓ p τ₀ P1 P2 low S U K hn hme htr hfinish
  rw [marginal]
  let μ := outputLaw π₀ s
  let R := picardRetained S U K ℓ (nPic+1)
  have incl : low \ (P1 ∩ P2) ⊆ P1ᶜ ∪ (S \ R) := by
    intro z hz
    by_cases hp : z∈P1
    · exact Or.inr ⟨⟨hz.1,hp⟩,fun hr => hz.2 ⟨hp,hfinish hr⟩⟩
    · exact Or.inl hp
  have bound := picardRetained_finite_exclusion μ S U K ℓ J C (nPic+1) hn
    (fun k hk u hu => measurable_startPicardPotential π₀ s p u (hme k hk u hu)) htr
  have pos : ENNReal.ofReal (exp (ℓ-3)) ≠ 0 := (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'
  have finite : ((nPic+1:ℕ):ℝ≥0∞)*(J.card:ℝ≥0∞)*(C/ENNReal.ofReal (exp (ℓ-3)):ℝ≥0∞) ≠ ⊤ := by finiteness
  have b := ENNReal.toReal_mono finite bound
  simp only [ENNReal.toReal_mul,ENNReal.toReal_div,ENNReal.toReal_natCast,ENNReal.coe_toReal,
    ENNReal.toReal_ofReal (exp_pos _).le] at b
  calc
    μ.real _ ≤ μ.real (P1ᶜ ∪ (S \ R)) := measureReal_mono incl
    _ ≤ μ.real P1ᶜ+μ.real (S \ R) := measureReal_union_le _ _
    _ ≤ _ := add_le_add (startP1_failure π₀ hδ hs hℓ μ rfl) (by simpa only [Measure.real,R,Nat.cast_add,Nat.cast_one,mul_div_assoc] using b)

end SqrtDiffusion.November
