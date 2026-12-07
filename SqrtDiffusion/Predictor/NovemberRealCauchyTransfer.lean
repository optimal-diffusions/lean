import SqrtDiffusion.Predictor.NovemberRetainedStartLimit
import SqrtDiffusion.Predictor.NovemberStartingCapsGoodSet
import SqrtDiffusion.Predictor.NovemberSignedPicardMap
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Transfer the analytic Cauchy bound, with no change in constants, to
the ordinary real derivatives of the real centered Picard solution. -/
noncomputable section
open MeasureTheory Set Metric SqrtDiffusion.Posterior
open scoped Topology
namespace SqrtDiffusion.Predictor.NovemberCausal
variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "CF" => EuclideanSpace ℂ ι

/-- Higher derivatives commute with restricting complex time to the real
axis and taking coordinate real parts, locally on an open analytic
domain. No values of the extension outside that domain are used. -/
theorem iteratedDeriv_picardRealPart_comp_ofReal {T : Set ℂ} (hT : IsOpen T)
    (f : ℂ → CF) (hf : DifferentiableOn ℂ f T) (n : ℕ) {r : ℝ} (hr : (r:ℂ) ∈ T) :
    iteratedDeriv n (fun x : ℝ => picardRealPart (f (x:ℂ))) r =
      picardRealPart (iteratedDeriv n f (r:ℂ)) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    let U : Set ℝ := Complex.ofReal ⁻¹' T
    have hU : IsOpen U := hT.preimage Complex.continuous_ofReal
    have heq : EqOn (deriv (fun x : ℝ => picardRealPart (f (x:ℂ))))
        (fun x : ℝ => picardRealPart (deriv f (x:ℂ))) U := by
      intro x hx
      have hD := (hf.differentiableAt (hT.mem_nhds hx)).hasDerivAt
      have hOfReal : HasDerivAt (fun y : ℝ => (y:ℂ)) (1:ℂ) x := Complex.ofRealCLM.hasDerivAt
      have hRes := hD.scomp x hOfReal
      rw [one_smul] at hRes
      have hRes' : HasDerivAt (fun y : ℝ => f (y:ℂ)) (deriv f (x:ℂ)) x := hRes
      exact ((picardRealPart (ι := ι)).hasFDerivAt.comp_hasDerivAt x hRes').deriv
    have hAnalytic : DifferentiableOn ℂ (deriv f) T := by
      intro x hx
      exact (hf.analyticAt (hT.mem_nhds hx)).deriv.differentiableAt.differentiableWithinAt
    exact (heq.iteratedDeriv_of_isOpen hU n hr).trans (ih (deriv f) hAnalytic)

/-- If `P' = V` in the open complex time domain, any Cauchy bound on the
`n`th complex derivative of `V` controls the `(n+1)`st ordinary real
derivative of the real displacement. This includes the two real
endpoints whenever they are interior to the complex taper. -/
theorem realPicardDisplacement_deriv_bound {T : Set ℂ} (hT : IsOpen T)
    {P V : ℂ → CF} (hODE : ∀ x ∈ T, HasDerivAt P (V x) x) (n : ℕ)
    {r b : ℝ} (hr : (r:ℂ) ∈ T) (hBound : ‖iteratedDeriv n V (r:ℂ)‖ ≤ b) :
    ‖iteratedDeriv (n+1) (fun x : ℝ => picardRealPart (P (x:ℂ))) r‖ ≤ b := by
  have hP : DifferentiableOn ℂ P T := fun x hx =>
    (hODE x hx).differentiableAt.differentiableWithinAt
  have heq : EqOn (deriv P) V T := fun x hx => (hODE x hx).deriv
  rw [iteratedDeriv_picardRealPart_comp_ofReal hT P hP (n+1) hr,
    iteratedDeriv_succ', heq.iteratedDeriv_of_isOpen hT n hr]
  exact (norm_picardRealPart_apply_le _).trans hBound

/-- Instantiate the generic transfer at every real time of the same
taper and preserve the exact factorial/radius bound of the Picard limit. -/
theorem realPicardDisplacement_cauchy (prior : Measure E) [IsProbabilityMeasure prior]
    (s : ℝ) (z : E) {H γ τ A : ℝ} (hγ : 0 < γ) (hτ : 0 < τ) {P : ℂ → CF}
    (hODE : ∀ t ∈ interior (centeredPicardTimeDomain H γ τ),
      HasDerivAt P (centeredVelocity prior s z (t,P t)) t)
    (hCauchy : ∀ r ∈ Icc (0:ℝ) H, ∀ n : ℕ,
      ‖iteratedDeriv n (fun t => centeredVelocity prior s z (t,P t)) (r:ℂ)‖ ≤
        n.factorial*A/(γ*(r+τ))^n) :
    ∀ r ∈ Icc (0:ℝ) H, ∀ n : ℕ,
      ‖iteratedDeriv (n+1) (fun x : ℝ => picardRealPart (P (x:ℂ))) r‖ ≤
        n.factorial*A/(γ*(r+τ))^n := by
  intro r hr n
  exact realPicardDisplacement_deriv_bound isOpen_interior hODE n
    (closedBall_subset_interior_centeredPicardTimeDomain hγ hτ hr
      (mem_closedBall_self (mul_nonneg hγ.le (add_nonneg hr.1 hτ.le)))) (hCauchy r hr n)

/-- Source-facing real derivative conclusion: the literal retained start
(the two gates followed by the finite probability-flow tests) gives a
solution of the real centered ODE with the manuscript's derivative
bounds. There is no extra regularity, holomorphic-extension, or moment
assumption on this solution. The scalar margins and the identification
with a separately defined exact flow are not conclusions here. -/
theorem exists_realPicard_on_sourceStartingSet (prior : Measure E) [IsProbabilityMeasure prior]
    (s : ℝ) (z : E) {H γ τ p ℓ K₀ F A B : ℝ} (hH : 0 ≤ H) (hγ : 0 < γ) (hτ : 0 < τ)
    (hp : 4 ≤ p) (hℓ : 0 ≤ ℓ) (hK₀ : 1 ≤ K₀)
    (hSmall : (2+2*Real.exp 2)*(2*Real.exp (4*ℓ/p)-2) ≤ 1/16) (N : ℕ)
    (hz : z ∈ picardRetainedStart prior (picardSourceStartingSet prior s K₀ F)
      s H γ τ p ℓ (N+1)) :
    let K := 32*K₀
    let H' := H+2*γ*(H+τ)
    let e := Real.exp 1
    let M := (8/(1/32)+4)*p*e*Real.sqrt K
    let J := 4*((2+2*Real.exp 2)*(2*Real.exp (4*ℓ/p)-2))
    let Tail := Real.sqrt (Real.exp (2-p)*((4/3:ℝ)^p*Real.exp ℓ))
    H' ≤ 1/4 → 2*p*(e+e^2)*H' ≤ (1/32)/4 →
    Real.sqrt (e^2*(F*J)) ≤ A → e^2*((e+J)*F+(160*K₀)*Tail) ≤ B →
    B*H' < 1 → A ≤ Real.sqrt K → M*((A*H')*((B*H')^N/(1-B*H'))) ≤ 1 →
    ∃ Q : ℝ → E, Q 0 = 0 ∧
      (∀ r ∈ Icc (0:ℝ) H, HasDerivAt Q (realCenteredPicardVelocity prior s z r (Q r)) r) ∧
      (∀ r ∈ Icc (0:ℝ) H, ∀ n : ℕ, ‖iteratedDeriv (n+1) Q r‖ ≤
        n.factorial*A/(γ*(r+τ))^n) := by
  dsimp only
  intro hShort hMoment hVel hJac hContraction hAr hSlack
  have hK : 0 < 32*K₀ := by linarith
  obtain ⟨P,_,hZero,hDer,hReal,hCauchy⟩ := centeredPicard_solution_of_retainedStart prior
    (picardSourceStartingSet prior s K₀ F) s z hH hγ hτ hp hℓ
    (by norm_num : (0:ℝ) < 1/32) hK (picardStartingCaps_on_sourceStartingSet prior s hK₀)
    hSmall N hz hShort hMoment hVel hJac hContraction hAr hSlack
  refine ⟨fun r => picardRealPart (P (r:ℂ)),?_,hReal,
    realPicardDisplacement_cauchy prior s z hγ hτ hDer hCauchy⟩
  simp only [Complex.ofReal_zero, hZero, map_zero]

end SqrtDiffusion.Predictor.NovemberCausal
