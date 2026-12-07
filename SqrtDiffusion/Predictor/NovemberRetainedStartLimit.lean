import SqrtDiffusion.Predictor.NovemberStartingCapsBridge
import SqrtDiffusion.Predictor.NovemberPicardReal

/-! The finite retained set contains precisely the log tests at level
`ℓ-2`. Recover the strict integral slices, including integrability,
and consume them in the finite-to-infinite analytic Picard theorem.
This file does not select a level or assert the scalar schedule. -/
noncomputable section
open MeasureTheory Set Metric SqrtDiffusion.Posterior
namespace SqrtDiffusion.Predictor.NovemberCausal
variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "CF" => EuclideanSpace ℂ ι
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The strengthened retained slice at an actually tested round. The
weaker slice supplies integrability; the stored log test supplies the
exact threshold. Do not take the log of a totalized divergent integral. -/
theorem strictSlice_of_testedRound (initial : Set E) (s : ℝ) (z : E)
    {H γ τ p ℓ R : ℝ} {N j : ℕ} (hj : j < N)
    (hz : z ∈ picardRetainedStart prior initial s H γ τ p ℓ N)
    {t : ℂ} (ht : t ∈ centeredPicardTimeDomain H γ τ)
    (hslice : centeredPicardIterate prior s z j t ∈ centeredPicardSlice prior s z t p ℓ R) :
    centeredPicardIterate prior s z j t ∈ centeredPicardSlice prior s z t p (ℓ-2) R := by
  have hlog := retainedStart_sublevel initial (centeredPicardTimeDomain H γ τ)
    (picardStartScore prior s p) (ℓ-2) hj hz t ht
  exact ⟨hslice.1, hslice.2.1,
    (Real.log_le_iff_le_exp (integral_exp_pos hslice.2.1)).mp hlog⟩

/-- A start tested through index `N` gives the actual convergent Picard
sequence, its real centered ODE and Cauchy bounds. There is no assumption
of membership in integral slices, of existence of an analytic limit, or
of retention beyond the finite cutoff. `R (N+1)` is the paper's `Z_N`. -/
theorem centeredPicard_solution_of_retainedStart (initial : Set E) (s : ℝ) (z : E)
    {H γ τ p ℓ c K F W A B : ℝ} (hH : 0 ≤ H) (hγ : 0 < γ) (hτ : 0 < τ)
    (hp : 4 ≤ p) (hℓ : 0 ≤ ℓ) (hc : 0 < c) (hK : 0 < K)
    (hInit : ∀ z₀ ∈ initial, PicardStartingCaps prior s z₀ c K F W)
    (hSmall : (2+2*Real.exp 2)*(2*Real.exp (4*ℓ/p)-2) ≤ 1/16)
    (N : ℕ) (hz : z ∈ picardRetainedStart prior initial s H γ τ p ℓ (N+1)) :
    let T := centeredPicardTimeDomain H γ τ
    let H' := H+2*γ*(H+τ)
    let e := Real.exp 1
    let M := (8/c+4)*p*e*Real.sqrt K
    let J := 4*((2+2*Real.exp 2)*(2*Real.exp (4*ℓ/p)-2))
    let Tail := Real.sqrt (Real.exp (2-p)*((4/3:ℝ)^p*Real.exp ℓ))
    H' ≤ 1/4 → 2*p*(e+e^2)*H' ≤ c/4 →
    Real.sqrt (e^2*(F*J)) ≤ A → e^2*((e+J)*F+W*Tail) ≤ B →
    B*H' < 1 → A ≤ Real.sqrt K → M*((A*H')*((B*H')^N/(1-B*H'))) ≤ 1 →
    ∃ P : ℂ → CF, TendstoUniformlyOn (centeredPicardIterate prior s z) P Filter.atTop T ∧
      P 0 = 0 ∧ (∀ t ∈ interior T, HasDerivAt P (centeredVelocity prior s z (t,P t)) t) ∧
      (∀ r ∈ Icc (0:ℝ) H, HasDerivAt (fun v : ℝ => picardRealPart (P (v:ℂ)))
        (realCenteredPicardVelocity prior s z r (picardRealPart (P (r:ℂ)))) r) ∧
      (∀ r ∈ Icc (0:ℝ) H, ∀ n : ℕ,
        ‖iteratedDeriv n (fun t => centeredVelocity prior s z (t,P t)) (r:ℂ)‖ ≤
          n.factorial*A/(γ*(r+τ))^n) := by
  dsimp only
  intro hShort hMoment hVel hJac hContraction hAr hSlack
  let T := centeredPicardTimeDomain H γ τ
  let H' := H+2*γ*(H+τ)
  let R := H'*Real.sqrt K
  have h := hInit z (retainedStart_subset_initial initial T (picardStartScore prior s p)
    (ℓ-2) (N+1) hz)
  have hFull (t : ℂ) (ht : t ∈ T) (Δ : CF)
      (hΔ : Δ ∈ centeredPicardSlice prior s z t p ℓ R) : ‖centeredVelocity prior s z (t,Δ)‖ ≤ A :=
    (centeredPicardSlice_velocity_jacobian_caps prior s z hp hℓ h.frob h.fourth hSmall
      ((norm_le_of_mem_centeredPicardTimeDomain hγ.le ht).trans (hShort.trans (by norm_num)))
      (centeredPicardTimeDomain_posDamping hγ.le hShort ht) hΔ).2.1.trans hVel
  have hSlices := (retainedPicardSlices_and_size prior initial s z hH hγ hτ (by linarith) hc
    hK.le ((Real.sqrt_nonneg _).trans hVel) hAr h.trace h.eulerInt h.eulerExp (N+1) hz
    (hShort.trans (by norm_num)) hMoment hFull).2
  have hStrict (j : ℕ) (hj : j ≤ N) (t : ℂ) (ht : t ∈ T) :
      centeredPicardIterate prior s z j t ∈ centeredPicardSlice prior s z t p (ℓ-2) R :=
    strictSlice_of_testedRound prior initial s z (Nat.lt_succ_of_le hj) hz ht
      (hSlices j (Nat.lt_succ_of_le hj) t ht)
  obtain ⟨P,hConv,hZero,hDer,hCauchy⟩ := centeredPicardTimeDomain_solution_of_source_moments
    prior s z hH hγ hτ hp hℓ hc hK h.frob h.fourth h.trace h.eulerInt h.eulerExp hSmall N
    hShort hMoment hVel hJac hContraction hAr hSlack hStrict
  refine ⟨P,hConv,hZero,hDer,?_,hCauchy⟩
  intro r hr
  have hrInt : (r:ℂ) ∈ interior T :=
    closedBall_subset_interior_centeredPicardTimeDomain hγ hτ hr
      (mem_closedBall_self (mul_nonneg hγ.le (add_nonneg hr.1 hτ.le)))
  exact hasDerivAt_realPart_centeredPicardLimit prior s z hConv
    (interior_subset hrInt) (hDer _ hrInt)

end SqrtDiffusion.Predictor.NovemberCausal
