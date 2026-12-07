import SqrtDiffusion.Algorithm.Execution.FineContraction

/-! # Residual of the final exact-score fine candidate (T4 / F4)

Source: `lem:single-panel-fine`, the residual paragraph of its proof and `eq:single-panel-fine-residual`:

`Ż^P - m(Z^P) = 𝓘 f^{[K-1]} - f^{[K-1]} + f^{[K-1]} - f^{[K]}`.

The generic deterministic residual theorem `Predictor.directFinePredictor_residual_le` is stated for a *complex*
normed space `V` (the analytic interpolation error needs an analytic extension of the centered field).  It is applied
to `V = ℂ^d` with the complexified starting data, the continued field `fineContinuedField` (F3), and the complexified
canonical iterates.  The three inputs are

* the real Lipschitz bound of the posterior mean along consecutive iterates (`fineTrajectory_lipschitz`, F4(1)),
  transported through the isometric embedding `ℝ^d → ℂ^d` (`directFinePicard_map_real`);
* the nodal bound `B₀ = 2 A h d₁^{3/2}` (`fineTrajectory_nodal_bound`);
* the analyticity of the centered field of the `K`-th iterate on `E_{ρ_*}([s,s+h])`, `ρ_* = 26/25`, with sup bound
  `M = 4 A h d₁^{3/2}` (`fineTrajectory_analytic_iterate`, F3), matched at real times with the stored real centered
  field by `fineCenteredFieldC_picard_real` (F1).

The result is `‖d - m_u(Z^P(u))‖ ≤ 202 (1+2N) A h d₁^{3/2} (25/26)^N` for every derivative `d` of the final candidate
`Z^P = Z^{[J]}`, `J = N + 1`, at every `u ∈ [s,s+h]`: explicit constants, uniform in the (shortened) step size `h`, and
independent of the number of Picard iterations beyond `K_Pic = J` (the contraction remainder is absorbed because
`κ ≤ 1/10 < 25/26`).
-/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory Set
open Predictor Posterior

/-! ### Complexification of the stored real recursion -/

section Complexify
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℂ V] {J : ℕ}

theorem directEulerCurve_map_real (emb : E →ₗ[ℝ] V) (s : ℝ) (z m : E) (t : ℝ) :
    directEulerCurve s (emb z) (emb m) t = emb (directEulerCurve s z m t) := by
  unfold directEulerCurve
  rw [map_add, map_smul]

theorem directCenteredField_map_real (emb : E →ₗ[ℝ] V) (s : ℝ) (m : E) (F : ℝ → E → E)
    (FV : ℝ → V → V) (hFV : ∀ (t : ℝ) (x : E), FV t (emb x) = emb (F t x)) (previous : ℝ → E)
    (t : ℝ) :
    directCenteredField FV s (emb m) (fun u => emb (previous u)) t =
      emb (directCenteredField F s m previous t) := by
  unfold directCenteredField
  rw [hFV, map_sub, map_smul]

theorem directFineNodalIntegral_map_real (emb : E →ₗ[ℝ] V) (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h)
    (v : Fin J → E) (u : ℝ) :
    directFineNodalIntegral hJ s h (fun j => emb (v j)) u =
      emb (directFineNodalIntegral hJ s h v u) := by
  rw [← fineNodalIntegralC_real hJ s hh]
  exact fineNodalIntegralC_map_real emb hJ s hh v u

/-- **Complexification of the stored fine recursion**: for a real-linear map `emb : E → V` and a field `FV`
on `V` that restricts to `F` on `emb`-images, the stored recursion `directFinePicard` of the complexified data is the
`emb`-image of the real stored recursion, at every real time. -/
theorem directFinePicard_map_real (emb : E →ₗ[ℝ] V) (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (hh : 0 < h) (z m : E)
    (F : ℝ → E → E) (FV : ℝ → V → V) (hFV : ∀ (t : ℝ) (x : E), FV t (emb x) = emb (F t x))
    (k : ℕ) (t : ℝ) :
    directFinePicard hJ s h (emb z) (emb m) FV k t = emb (directFinePicard hJ s h z m F k t) := by
  induction k generalizing t with
  | zero => exact directEulerCurve_map_real emb s z m t
  | succ k ih =>
    have hfun : directFinePicard hJ s h (emb z) (emb m) FV k =
        fun u => emb (directFinePicard hJ s h z m F k u) := funext ih
    have hs : directFineSamples hJ s h (emb m) FV (directFinePicard hJ s h (emb z) (emb m) FV k) =
        fun j => emb (directFineSamples hJ s h m F (directFinePicard hJ s h z m F k) j) := by
      funext j
      rw [hfun]
      exact directCenteredField_map_real emb s m F FV hFV _ _
    change directFineUpdate hJ s h (emb z) (emb m) FV (directFinePicard hJ s h (emb z) (emb m) FV k) t =
      emb (directFineUpdate hJ s h z m F (directFinePicard hJ s h z m F k) t)
    unfold directFineUpdate
    rw [hs, directFineNodalIntegral_map_real emb hJ s hh, directEulerCurve_map_real, map_add]

end Complexify

section Residual
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {c C d1 h : ℝ} {N : ℕ} (hJ : 2 ≤ N + 1) (s : ℝ) (z : EuclideanSpace ℝ ι)

/-- The explicit residual bound `202 (1 + 2N) A h d₁^{3/2} (25/26)^N`, `A = fineLocalMeanTimeConstant c C`. -/
def fineResidualBound (c C d1 h : ℝ) (N : ℕ) : ℝ :=
  202 * (1 + 2 * N) * fineLocalMeanTimeConstant c C * h * (d1 * Real.sqrt d1) * (25 / 26) ^ N

omit [DecidableEq ι] in
/-- The complexified stored recursion for the continued field is the complexification of the canonical iterates. -/
theorem fineContinuedPicard_eq (hh : 0 < h) (k : ℕ) (t : ℝ) :
    directFinePicard hJ s h (realEuclideanComplexification z)
        (realEuclideanComplexification (Channel.posteriorMean prior s z))
        (fun t x => fineContinuedField prior s z (t : ℂ) x) k t =
      realEuclideanComplexification (canonicalFinePicard prior hJ s h k t z) :=
  directFinePicard_map_real (realEmbedding (ι := ι)) hJ s hh z (Channel.posteriorMean prior s z)
    (Channel.posteriorMean prior) (fun t x => fineContinuedField prior s z (t : ℂ) x)
    (fineContinuedField_real prior s z) k t

/-- **Residual of the final exact-score fine candidate** (`eq:single-panel-fine-residual`, first line, with
explicit constants).  For the candidate `Z^P = Z^{[N+1]}` (`J = N + 1` updates), at every `u ∈ [s, s+h]` and for every
derivative `d` of `Z^P` at `u`,

`‖d - m_u(Z^P(u))‖ ≤ 202 (1 + 2N) A h d₁^{3/2} (25/26)^N`.

Hypotheses: the cube condition `J³ h d₁ ≤ fineSmallness c C N` (as `FineDensityRegime`), the starting-point moment
bound `eq:local-moments`.  Uniform over every `0 < h`. -/
theorem fineTrajectory_residual (hp : MemLp id 2 prior) (hN : 0 < N)
    (reg : FineDensityRegime c C d1 h N) (hm : LocalMoments prior s z c C d1) :
    ∀ u ∈ Icc s (s + h), ∀ d : EuclideanSpace ℝ ι,
      HasDerivAt (fun t => canonicalFinePicard prior hJ s h (N + 1) t z) d u →
      ‖d - Channel.posteriorMean prior u (canonicalFinePicard prior hJ s h (N + 1) u z)‖ ≤
        fineResidualBound c C d1 h N := by
  intro u hu d hd
  have hh := reg.h_pos
  have hA := fineLocalMeanTimeConstant_pos reg.c_pos reg.C_one
  have hd0 : 0 ≤ d1 := by linarith [reg.d1_one]
  have hD := fineLocalCovConstant_nonneg reg.c_pos reg.C_one
  set A := fineLocalMeanTimeConstant c C with hAdef
  set P := h * (d1 * Real.sqrt d1) with hPdef
  have hP : 0 ≤ P := by positivity
  -- the generic residual theorem for `V = ℂ^d`
  set emb : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℂ ι := realEmbedding with hemb
  set FV : ℝ → EuclideanSpace ℂ ι → EuclideanSpace ℂ ι :=
    fun t x => fineContinuedField prior s z (t : ℂ) x with hFVdef
  have hFV : ∀ (t : ℝ) (x : EuclideanSpace ℝ ι), FV t (emb x) = emb (Channel.posteriorMean prior t x) :=
    fineContinuedField_real prior s z
  have hpic : ∀ k t, directFinePicard hJ s h (emb z) (emb (Channel.posteriorMean prior s z)) FV k t =
      emb (canonicalFinePicard prior hJ s h k t z) := fun k t =>
    directFinePicard_map_real emb hJ s hh z (Channel.posteriorMean prior s z) (Channel.posteriorMean prior)
      FV hFV k t
  have hnorm : ∀ x : EuclideanSpace ℝ ι, ‖emb x‖ = ‖x‖ := fun x => realEuclideanComplexification.norm_map x
  have hκ0 := fineContractionFactor_nonneg reg.c_pos reg.C_one reg.d1_one hh N
  have hκ := fineContractionFactor_le reg
  have hres := directFinePredictor_residual_le hN s hh (lebesgueLog_nonneg N)
    (directFine_nodal_bound_log hN s hh) (emb z) (emb (Channel.posteriorMean prior s z)) FV
    (L := fineLocalCovConstant c C * d1) (B₀ := 2 * A * P) (ρ := 26 / 25) (M := 4 * A * P)
    (mul_nonneg hD hd0) (by positivity) ?hB₀ N ?hLip (by norm_num)
    (fineCenteredFieldC (fineContinuedField prior s z) s
      (realEuclideanComplexification (Channel.posteriorMean prior s z))
      (fineIterateComplex prior hJ s h z N)) ?hg
    ?hf u hu (emb d) ?hd
  · -- final bound
    rw [hpic, hFV] at hres
    rw [← map_sub, hnorm] at hres
    have hres2 : ‖d - Channel.posteriorMean prior u (canonicalFinePicard prior hJ s h (N + 1) u z)‖ ≤
        picardResidualBound N (4 * A * P) (26 / 25) (fineContractionFactor c C d1 h N) (2 * A * P) N :=
      hres
    refine hres2.trans ?_
    rw [picardResidualBound_rho_star]
    have hq : (0 : ℝ) ≤ (25 / 26) ^ N := by positivity
    have hκ' : fineContractionFactor c C d1 h N ^ (N + 1) ≤ (25 / 26) ^ N := by
      calc fineContractionFactor c C d1 h N ^ (N + 1) ≤ (25 / 26 : ℝ) ^ (N + 1) :=
            pow_le_pow_left₀ hκ0 (by linarith) _
        _ ≤ (25 / 26) ^ N := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hκ'' : fineContractionFactor c C d1 h N ^ (N + 1) * (2 * A * P) ≤ (25 / 26) ^ N * (2 * A * P) :=
      mul_le_mul_of_nonneg_right hκ' (by positivity)
    unfold fineResidualBound
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hAP : 0 ≤ A * P := by positivity
    have : (A * P) * (25 / 26) ^ N * 2 ≤ (A * P) * (25 / 26) ^ N * (2 * N) + (A * P) * (25 / 26) ^ N * 2 := by
      nlinarith [mul_nonneg hAP hq]
    have e1 : 50 * (1 + 2 * (N : ℝ)) * (4 * A * P) * (25 / 26) ^ N =
        200 * (1 + 2 * N) * ((A * P) * (25 / 26) ^ N) := by ring
    have e2 : 202 * (1 + 2 * (N : ℝ)) * A * h * (d1 * Real.sqrt d1) * (25 / 26) ^ N =
        202 * (1 + 2 * N) * ((A * P) * (25 / 26) ^ N) := by rw [hPdef]; ring
    rw [e1, e2]
    have hW : 0 ≤ (A * P) * (25 / 26) ^ N := by positivity
    have e3 : (25 / 26 : ℝ) ^ N * (2 * A * P) = 2 * ((A * P) * (25 / 26) ^ N) := by ring
    rw [e3] at hκ''
    nlinarith [mul_nonneg hW (Nat.cast_nonneg (α := ℝ) N)]
  case hB₀ =>
    intro j
    have hs : directFineSamples hJ s h (emb (Channel.posteriorMean prior s z)) FV
        (directEulerCurve s (emb z) (emb (Channel.posteriorMean prior s z))) j =
        emb (directFineSamples hJ s h (Channel.posteriorMean prior s z) (Channel.posteriorMean prior)
          (directFinePicard hJ s h z (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) 0) j) := by
      have h0 : directEulerCurve s (emb z) (emb (Channel.posteriorMean prior s z)) =
          fun u => emb (directEulerCurve s z (Channel.posteriorMean prior s z) u) :=
        funext fun u => directEulerCurve_map_real emb s z _ u
      unfold directFineSamples
      rw [h0]
      exact directCenteredField_map_real emb s _ (Channel.posteriorMean prior) FV hFV
        (directEulerCurve s z (Channel.posteriorMean prior s z)) _
    rw [hs, hnorm]
    exact le_of_le_of_eq (fineTrajectory_nodal_bound prior hJ s z reg.toFineRegime hm 0 j)
      (by rw [hPdef]; ring)
  case hLip =>
    intro j _ v hv
    rw [hpic, hpic, hFV, hFV, ← map_sub, hnorm, ← map_sub, hnorm]
    exact fineTrajectory_lipschitz prior hJ s z hp reg.toFineRegime hm j hv
  case hg =>
    intro t ht
    have hdir : directCenteredField FV s (emb (Channel.posteriorMean prior s z))
        (directFinePicard hJ s h (emb z) (emb (Channel.posteriorMean prior s z)) FV N) t =
        emb (directCenteredField (Channel.posteriorMean prior) s (Channel.posteriorMean prior s z)
          (directFinePicard hJ s h z (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) N) t) := by
      have hfun : directFinePicard hJ s h (emb z) (emb (Channel.posteriorMean prior s z)) FV N =
          fun u => emb (directFinePicard hJ s h z (Channel.posteriorMean prior s z)
            (Channel.posteriorMean prior) N u) := funext fun u => hpic N u
      rw [hfun]
      exact directCenteredField_map_real emb s _ (Channel.posteriorMean prior) FV hFV _ t
    rw [hdir]
    have hEq : fineIterateComplex prior hJ s h z N = finePicardC hJ s h
        (realEuclideanComplexification z)
        (realEuclideanComplexification (Channel.posteriorMean prior s z))
        (fineContinuedField prior s z) N :=
      funext fun u => fineIterateComplex_eq_finePicardC_continued prior hJ s h hh z N u
    rw [hEq]
    exact fineCenteredFieldC_picard_real emb hJ s hh z (Channel.posteriorMean prior s z)
      (Channel.posteriorMean prior) (fineContinuedField prior s z) hFV N t
  case hf =>
    have := fineTrajectory_analytic_iterate prior hJ s z reg.toFineRegime hm
      (by norm_num : (1.04 : ℝ) ≤ 26 / 25) (by norm_num : (26 / 25 : ℝ) ≤ 21 / 20) N
    have e : 4 * A * P = 4 * fineLocalMeanTimeConstant c C * h * (d1 * Real.sqrt d1) := by
      rw [hPdef]; ring
    rw [e]
    exact this
  case hd =>
    have h1 := (realEuclideanComplexification.toContinuousLinearMap.hasFDerivAt
      (x := canonicalFinePicard prior hJ s h (N + 1) u z)).comp_hasDerivAt u hd
    have hfun : directFinePicard hJ s h (emb z) (emb (Channel.posteriorMean prior s z)) FV (N + 1) =
        fun u => emb (canonicalFinePicard prior hJ s h (N + 1) u z) := funext fun u => hpic (N + 1) u
    rw [hfun]
    exact h1

end Residual

end SqrtDiffusion.Algorithm.Execution
