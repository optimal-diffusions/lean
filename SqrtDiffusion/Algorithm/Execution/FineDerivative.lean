import SqrtDiffusion.Algorithm.Execution.FineResidual

/-! # Derivative bound of the exact-score fine candidate (T4 / F4)

Source: `lem:single-panel-fine`, `eq:single-panel-fine-residual`, second line, and `prop:exact-predictor-certificate`
(`eq:exact-predictor-derivative`, fine case): `‖Ż^P - e^{u-s} m_s(z)‖_I ≲ h d₁^{3/2} log(J+1)`.

The candidate `Z^{[k+1]} = Z^E + 𝒰 f^{[k]}` is a polynomial: its derivative at every real `u` is
`e^{u-s} m_s(z) + 𝓘 f^{[k]}(u)`, the exponential Euler derivative plus the real Lobatto interpolant of the nodal data
(`hasDerivAt_directFineNodalIntegral`).  The nodal data are bounded by `2 A h d₁^{3/2}` (`fineTrajectory_nodal_bound`),
so the real Lebesgue bound (`directFine_interpolant_bound_log`, `Λ = 6 + 2 log N`) gives

`‖Ż^P(u) - e^{u-s} m_s(z)‖ ≤ Λ · 2 A h d₁^{3/2}`

at every `u ∈ [s, s+h]`, including both endpoints (the ordinary derivative gives both one-sided derivatives, with the same
value).  Uniform over every `0 < h`. -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory Set
open Predictor Posterior
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The explicit derivative bound `Ω = Λ · 2 A h d₁^{3/2}`, `Λ = lebesgueLog N = 6 + 2 log N`. -/
def fineDerivativeBound (c C d1 h : ℝ) (N : ℕ) : ℝ :=
  lebesgueLog N * (2 * fineLocalMeanTimeConstant c C * h * (d1 * Real.sqrt d1))

section Derivative
variable {c C d1 h : ℝ} {N : ℕ} (hJ : 2 ≤ N + 1) (s : ℝ) (z : EuclideanSpace ℝ ι)

/-- **The derivative of the candidate at every real time** is the exponential Euler derivative plus the real
Lobatto interpolant of the nodal data of the previous iterate. -/
theorem fineCandidate_hasDerivAt (k : ℕ) (u : ℝ) :
    HasDerivAt (fun t => canonicalFinePicard prior hJ s h (k + 1) t z)
      (Real.exp (u - s) • Channel.posteriorMean prior s z +
        lobattoInterpolate hJ s (s + h)
          (directFineSamples hJ s h (Channel.posteriorMean prior s z) (Channel.posteriorMean prior)
            (directFinePicard hJ s h z (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) k)) u) u :=
  (hasDerivAt_directEulerCurve s z (Channel.posteriorMean prior s z) u).add
    (hasDerivAt_directFineNodalIntegral hJ s h _ u)

/-- **Derivative bound of the final exact-score fine candidate** (`eq:single-panel-fine-residual`, second line):
for every `k`, every `u ∈ [s, s+h]` and every derivative `d` of `Z^{[k+1]}` at `u`,
`‖d - e^{u-s} m_s(z)‖ ≤ Λ · 2 A h d₁^{3/2}` with `Λ = 6 + 2 log N`. -/
theorem fineTrajectory_derivative_bound (hN : 0 < N) (reg : FineRegime c C d1 h (N + 1))
    (hm : LocalMoments prior s z c C d1) (k : ℕ) :
    ∀ u ∈ Icc s (s + h), ∀ d : EuclideanSpace ℝ ι,
      HasDerivAt (fun t => canonicalFinePicard prior hJ s h (k + 1) t z) d u →
      ‖d - Real.exp (u - s) • Channel.posteriorMean prior s z‖ ≤ fineDerivativeBound c C d1 h N := by
  intro u hu d hd
  have hA := fineLocalMeanTimeConstant_pos reg.c_pos reg.C_one
  have hd0 : 0 ≤ d1 := by linarith [reg.d1_one]
  have hB : 0 ≤ 2 * fineLocalMeanTimeConstant c C * h * (d1 * Real.sqrt d1) := by
    have := reg.h_pos
    positivity
  have heq := hd.unique (fineCandidate_hasDerivAt prior hJ s z k u)
  rw [heq, add_sub_cancel_left]
  exact directFine_interpolant_bound_log hN s reg.h_pos _ _ hB
    (fun j => fineTrajectory_nodal_bound prior hJ s z reg hm k j) u hu

end Derivative

end SqrtDiffusion.Algorithm.Execution
