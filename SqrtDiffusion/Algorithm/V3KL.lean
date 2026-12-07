import SqrtDiffusion.Algorithm.V3KLAssembly
import SqrtDiffusion.Algorithm.V3KLHellinger
import SqrtDiffusion.Algorithm.V3KLAuxiliary

/-! # Section 8 of `top_down_proof.tex`: KL accuracy (`thm:kl`)

`docs/implementation/V3-kl.md`.

This module composes the pieces of Section 8:

* `hellingerCapStatement_of_comparison`: `prop:hellinger-cap` (`HellingerCapStatement`) from the
  `CapComparison` data (`V3KLHellinger`), i.e. from `lem:comparison-exact`, `lem:hybrid-comparison`
  and Claims `claim:exceptions`, `claim:count`, with the bounds `ε_exc ≲ B² ε_sc² + ξ²/W` and
  `ε₂ ≲ ξ²/W + B² ε_sc²` of the proof;
* `auxSamplerStatement_of_histories`: `prop:auxiliary-kl` (`AuxSamplerStatement`) from the finite
  history laws of the auxiliary sampler (`V3KLAuxiliary.auxiliary_kl_of_inputs`) and its count
  bound on every execution (`V3KLAuxiliary.auxSampler_count_le`);
* `thm_kl_of_comparison`: `thm:kl` (`V3KLAssembly.thm_kl_of_inputs`) from these.
-/

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace SqrtDiffusion.Algorithm.V3KL

section HellingerFamily

variable {Ξ Ω : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω]

/-- `prop:hellinger-cap` from the comparison data of every cap `W₀ < M ≤ W`.  The caps' run laws
`A M` are the run laws of the implementation of the `CapComparison`; `ε_exc(M) ≤ C_exc t` and
`ε₂(M) ≤ C_ε t` with `t = B² ε_sc² + ξ²/W` are the bounds of the proof (Claim `claim:exceptions`
and the choice of `B`; the local Hellinger sum `eq:eps2`).  The constants are
`C₁ = 4 + 4 C_exc + 14 C_ε` and `C₂ = 2 + 2 C_exc + 14 C_ε`. -/
theorem hellingerCapStatement_of_comparison (sc : KLScales) (π : Measure Ω)
    [IsProbabilityMeasure π] (A : ℕ → ProbabilityMeasure (Ω × ℕ)) (εexc ε2 : ℕ → ℝ)
    (cmp : ∀ M : ℕ, sc.W0 < M → M ≤ sc.W →
      CapComparison (Ξ := Ξ) π M sc.W sc.W0 sc.V0 (εexc M) (ε2 M))
    (hA : ∀ (M : ℕ) (h1 : sc.W0 < M) (h2 : M ≤ sc.W),
      (A M : Measure (Ω × ℕ)) = (cmp M h1 h2).runLaw)
    {Cexc Ceps : ℝ} (hCexc : 0 ≤ Cexc) (hCeps : 0 ≤ Ceps)
    (hexc : ∀ M, εexc M ≤ Cexc * (sc.B ^ 2 * sc.epsSc ^ 2 + sc.xi ^ 2 / sc.W))
    (hε2 : ∀ M, ε2 M ≤ Ceps * (sc.B ^ 2 * sc.epsSc ^ 2 + sc.xi ^ 2 / sc.W))
    (hε2nn : ∀ M, 0 ≤ ε2 M) :
    HellingerCapStatement π A sc (4 + 4 * Cexc + 14 * Ceps) (2 + 2 * Cexc + 14 * Ceps) := by
  have hW1 : (1 : ℝ) ≤ sc.W := by exact_mod_cast sc.one_le_W
  have ht : 0 ≤ sc.B ^ 2 * sc.epsSc ^ 2 + sc.xi ^ 2 / sc.W := by positivity
  refine ⟨?_, ?_, ?_⟩
  · intro M h1 h2
    have hh := (cmp M h1 h2).hellinger_le h1
    have hcongr : squaredHellinger π (output (A M : Measure (Ω × ℕ))) =
        squaredHellinger π ((cmp M h1 h2).Q.map (cmp M h1 h2).out) :=
      CapComparison.squaredHellinger_congr rfl (by rw [hA M h1 h2, CapComparison.output_runLaw])
    rw [hcongr]
    refine hh.trans ?_
    have hp : 0 ≤ (if M = sc.W then (0 : ℝ) else sc.V0 / ((M : ℝ) - sc.W0) ^ 2) := by
      split_ifs
      · exact le_rfl
      · have := sc.V0_pos
        positivity
    have e1 := hexc M
    have e2 := hε2 M
    nlinarith [mul_nonneg hCexc ht, mul_nonneg hCeps ht]
  · intro M h1 h2
    have := (cmp M h1 h2).expectedCount_le sc.W0_nonneg sc.V0_pos (hε2nn M)
    rw [hA M h1 h2]
    refine this.trans (ENNReal.ofReal_le_ofReal ?_)
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    have hs := Real.sqrt_nonneg sc.V0
    have e1 := hexc M
    have e2 := hε2 M
    have := sc.W0_nonneg
    have hMt : 0 ≤ (M : ℝ) * (sc.B ^ 2 * sc.epsSc ^ 2 + sc.xi ^ 2 / sc.W) := mul_nonneg hM0 ht
    nlinarith [mul_le_mul_of_nonneg_left e1 hM0, mul_le_mul_of_nonneg_left e2 hM0,
      mul_nonneg hCexc hMt, mul_nonneg hCeps hMt]
  · intro M h1 h2
    rw [hA M h1 h2]
    have hcap := (cmp M h1 h2).cap_impl
    unfold CountLE CapComparison.runLaw
    have hs : MeasurableSet {ω : Ω × ℕ | (ω.2 : ℝ) ≤ (M : ℝ)} :=
      measurableSet_le ((measurable_from_nat (f := fun n : ℕ => (n : ℝ))).comp measurable_snd)
        measurable_const
    refine (ae_map_iff (cmp M h1 h2).measurable_run.aemeasurable hs).2 ?_
    filter_upwards [hcap] with x hx
    exact_mod_cast hx

end HellingerFamily

section AuxiliaryGlue

variable {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)] [∀ n, MeasurableSpace.CountablyGenerated (X n)]
variable {Ω : Type*} [MeasurableSpace Ω]

/-- `prop:auxiliary-kl` (`AuxSamplerStatement`, `C_a = 60`) for the run law `S` of the auxiliary sampler,
from the history laws of its numerical simulation.

* `hSout`: the output law of `S` is the output of the law `finiteHistoryLaw μ η n` of the numerical
  simulation (`n = M_aux` intervals, initial law `μ = N(0,I_d)`);
* `hcount`: the count bound on every execution, `auxCountBound` (`eq:auxiliary-count`; by
  `V3KLAuxiliary.auxSampler_count_le` for the program `iterateProgram` of `auxInterval`);
* `hPout`, `hdrift`, `hτ`, `hE`: the law `P` of the exact diffusion on the grid has output `π_δ`, the drift
  comparison `lem:drift-comparison`, the clipping tail and the pointwise energy bound;
* `hAC`, `hlocal`, `hε`: the conditional `D₂` bounds of the bounded-drift simulation on every interval.

The conclusion is that of `V3KLAuxiliary.auxiliary_kl_of_inputs` with `L_u = u_max - u_min`. -/
theorem auxSamplerStatement_of_histories (sc : KLScales) (π : Measure Ω)
    (S : ProbabilityMeasure (Ω × ℕ)) (κ0 : ℝ≥0∞) {C Caux ε Ctail τ : ℝ} {umin umax : ℝ}
    (hLu : sc.Lu = umax - umin) (hu : umin ≤ umax)
    (μ : Measure (Π i : Finset.Iic 0, X i)) [IsProbabilityMeasure μ]
    (κ η : (n : ℕ) → Kernel (Π i : Finset.Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] [∀ n, IsMarkovKernel (η n)] (n : ℕ)
    (outH : (Π i : Finset.Iic n, X i) → Ω) (hout : Measurable outH)
    (hSout : output (S : Measure (Ω × ℕ)) = (finiteHistoryLaw μ η n).map outH)
    (hcount : CountLE (S : Measure (Ω × ℕ))
      (auxCountBound C (Real.sqrt (auxRadiusSq Caux sc.dstar sc.Lu ε)) sc.Lu ε))
    (P : Measure (Π i : Finset.Iic n, X i)) [IsProbabilityMeasure P] (hPout : P.map outH = π)
    (E : ℝ → ℝ) (hint : IntervalIntegrable E MeasureTheory.volume umin umax)
    (hCtail : 1 ≤ Ctail) (hε0 : 0 ≤ ε)
    (hdrift : κ0 ≤ ENNReal.ofReal ε → klDiv P (finiteHistoryLaw μ κ n) ≤
      ENNReal.ofReal (κ0.toReal + (1 / 4) * ∫ u in umin..umax, E u))
    (hτ : τ ≤ ε / (Ctail * (1 + (umax - umin))))
    (hE : ∀ u ∈ Set.Icc umin umax,
      E u ≤ 3 * (τ + 4 * Real.exp 2 * sc.epsSc ^ 2 + 4 * sc.epsSc ^ 2))
    (εl : ℕ → ℝ)
    (hAC : ∀ i < n, ∀ᵐ a ∂finiteHistoryLaw μ κ i, κ i a ≪ η i a)
    (hlocal : ∀ i < n, ∀ᵐ a ∂finiteHistoryLaw μ κ i,
      (∫⁻ b, ((κ i a).rnDeriv (η i a) b) ^ 2 ∂η i a) ≤ ENNReal.ofReal (Real.exp (εl i)))
    (hε : ∑ i ∈ Finset.range n, εl i ≤ ε) :
    AuxSamplerStatement π S κ0 sc C Caux 60 ε := by
  refine ⟨fun hκ => ?_, hcount⟩
  have hfin : κ0 ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hκ
  have hinit : κ0.toReal ≤ ε := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hκ
    rwa [ENNReal.toReal_ofReal hε0] at this
  have h := auxiliary_kl_of_inputs μ κ η n outH hout π P hPout κ0.toReal E hu hint hCtail hε0
    hinit (hdrift hκ) hτ hE εl hAC hlocal hε
  rw [hSout, hLu]
  exact h

end AuxiliaryGlue

section Main

variable {Ξ Ω : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω]

/-- **`thm:kl`** from the comparison data of the adaptive sampler (`prop:hellinger-cap` from
`lem:comparison-exact`, `lem:hybrid-comparison`, Claims `claim:exceptions`, `claim:count`) and the
`prop:auxiliary-kl` statement of the auxiliary sampler, with the rare mixture lemma. -/
theorem thm_kl_of_comparison (sc : KLScales) (π : Measure Ω) [IsProbabilityMeasure π]
    (κ0 : ℝ≥0∞) (hκ0 : κ0 ≤ ENNReal.ofReal (sc.xi ^ 2))
    (A : ℕ → ProbabilityMeasure (Ω × ℕ)) (εexc ε2 : ℕ → ℝ)
    (cmp : ∀ M : ℕ, sc.W0 < M → M ≤ sc.W →
      CapComparison (Ξ := Ξ) π M sc.W sc.W0 sc.V0 (εexc M) (ε2 M))
    (hA : ∀ (M : ℕ) (h1 : sc.W0 < M) (h2 : M ≤ sc.W),
      (A M : Measure (Ω × ℕ)) = (cmp M h1 h2).runLaw)
    {Cexc Ceps : ℝ} (hCexc : 0 ≤ Cexc) (hCeps : 0 ≤ Ceps)
    (hexc : ∀ M, εexc M ≤ Cexc * (sc.B ^ 2 * sc.epsSc ^ 2 + sc.xi ^ 2 / sc.W))
    (hε2 : ∀ M, ε2 M ≤ Ceps * (sc.B ^ 2 * sc.epsSc ^ 2 + sc.xi ^ 2 / sc.W))
    (hε2nn : ∀ M, 0 ≤ ε2 M)
    (hCH : (4 + 4 * Cexc + 14 * Ceps) * (1 + 1 / sc.CM ^ 2) ≤ sc.CH)
    {C Caux Ca : ℝ} (hC : 1 ≤ C) (hCaux : 0 ≤ Caux) (hCa : 0 ≤ Ca)
    (S : ProbabilityMeasure (Ω × ℕ)) (hS : AuxSamplerStatement π S κ0 sc C Caux Ca sc.epsH) :
    IsProbabilityMeasure (probabilityMixture (A sc.Mvarpi : Measure (Ω × ℕ))
        (S : Measure (Ω × ℕ)) sc.theta) ∧
      klDiv π (output (probabilityMixture (A sc.Mvarpi : Measure (Ω × ℕ))
          (S : Measure (Ω × ℕ)) sc.theta)) ≤
        ENNReal.ofReal ((sc.CH * (21 + Ca * (1 + sc.Cu)) * sc.CB ^ 2) * sc.L0 *
          (sc.xi ^ 2 + sc.dstar / sc.n0 * sc.L0 ^ (2 * sc.b) * sc.epsbar ^ 2)) ∧
      expectedCount (probabilityMixture (A sc.Mvarpi : Measure (Ω × ℕ))
          (S : Measure (Ω × ℕ)) sc.theta) ≤
        ENNReal.ofReal (((2 + 2 * Cexc + 14 * Ceps) * (5 / 2 + sc.CM / 2) +
          auxCountConst C Caux sc.Cu / 4) * sc.n0 * (sc.Lam + sc.L0 ^ 4)) ∧
      CountLE (probabilityMixture (A sc.Mvarpi : Measure (Ω × ℕ))
          (S : Measure (Ω × ℕ)) sc.theta)
        (max sc.CW (auxCountConst C Caux sc.Cu) * sc.dstar * (sc.Lam + sc.L0 ^ 4)) :=
  thm_kl_of_inputs sc π κ0 hκ0 (C1 := 4 + 4 * Cexc + 14 * Ceps)
    (C2 := 2 + 2 * Cexc + 14 * Ceps) (by positivity) hCH (by positivity) hC hCaux hCa A
    (hellingerCapStatement_of_comparison sc π A εexc ε2 cmp hA hCexc hCeps hexc hε2 hε2nn) S hS

end Main

end SqrtDiffusion.Algorithm.V3KL
