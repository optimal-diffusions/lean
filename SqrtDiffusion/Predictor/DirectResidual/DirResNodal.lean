import SqrtDiffusion.Predictor.DirectResidual.DirResCoarse
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxLogFree

/-!
# Nodal data bound and completeness transfer for the computed coarse candidate (T5 item 8, part 5)

* `dirRes_data_norm_le`, `dirRes_previous_centered_bound`, `dirRes_data_bound_of_previous`: the bound `B` of the
  centered nodal data `f = F(u_j, previous(u_j)) - e^{u_j-s} m̂` used by `dirRes_coarse_sound`
  (`lem:propagation(b)`: `‖f‖_nodes ≲ √(L_h/L_2) + E_h`).  It is the sum of the estimate error at the nodes and the
  bound `2 √(128 C(2) Q L) + 2 E_c` for `ζ̂ = m_u(previous(u)) - v_u m̂` along the *previous* iterate, which is the
  continuation `directComputedFieldHat` of the previous round's hull (its own tests are hypotheses).
* `dirRes_coarse_nodal_residual_transfer`: the transfer of the exact-score residual to the computed residual through
  `eq:picard-error-stability` (completeness argument of `lem:propagation`/`prop:predictor-certificate`(iii)):
  `‖R̂‖ ≤ r* + [e^h ε + Λ_I((1+e^h) ε + L D*)] + L D*` at every point of every panel, for every one-sided derivative.
* `dirRes_coarse_accepts`: completeness of the residual test for the computed candidate
  (`residual_validation_complete` in the real form).

The exact-score residual `r*` of the comparison candidate (`ρ_J`/`ρ_*` exact chain) is a hypothesis.
-/

noncomputable section
set_option linter.unusedSectionVars false

open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace

namespace SqrtDiffusion.DirRes

open Posterior Predictor Algorithm.Execution Algorithm.DirectApprox

section Data

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}

/-- The centered nodal datum is the estimate error plus the exact centered field of the previous iterate. -/
theorem dirRes_data_norm_le (hJ : 2 ≤ N + 1) (s h : ℝ) (m : E) (F Fexact : ℝ → E → E)
    (previous : ℝ → E) {εn Bz : ℝ} (q j : Fin (N + 1))
    (hest : ‖F (lobattoNode (N + 1) hJ (directCoarseEndpoint (N + 1) s h q.castSucc)
        (directCoarseEndpoint (N + 1) s h q.succ) j)
        (previous (lobattoNode (N + 1) hJ (directCoarseEndpoint (N + 1) s h q.castSucc)
          (directCoarseEndpoint (N + 1) s h q.succ) j)) -
      Fexact (lobattoNode (N + 1) hJ (directCoarseEndpoint (N + 1) s h q.castSucc)
        (directCoarseEndpoint (N + 1) s h q.succ) j)
        (previous (lobattoNode (N + 1) hJ (directCoarseEndpoint (N + 1) s h q.castSucc)
          (directCoarseEndpoint (N + 1) s h q.succ) j))‖ ≤ εn)
    (hprev : ‖Fexact (lobattoNode (N + 1) hJ (directCoarseEndpoint (N + 1) s h q.castSucc)
        (directCoarseEndpoint (N + 1) s h q.succ) j)
        (previous (lobattoNode (N + 1) hJ (directCoarseEndpoint (N + 1) s h q.castSucc)
          (directCoarseEndpoint (N + 1) s h q.succ) j)) -
      Real.exp (lobattoNode (N + 1) hJ (directCoarseEndpoint (N + 1) s h q.castSucc)
        (directCoarseEndpoint (N + 1) s h q.succ) j - s) • m‖ ≤ Bz) :
    ‖directCoarseSamples hJ s h m F previous q j‖ ≤ Bz + εn := by
  unfold directCoarseSamples directCenteredField
  calc _ = ‖(Fexact (lobattoNode (N + 1) hJ (directCoarseEndpoint (N + 1) s h q.castSucc)
        (directCoarseEndpoint (N + 1) s h q.succ) j)
        (previous (lobattoNode (N + 1) hJ (directCoarseEndpoint (N + 1) s h q.castSucc)
          (directCoarseEndpoint (N + 1) s h q.succ) j)) -
      Real.exp (lobattoNode (N + 1) hJ (directCoarseEndpoint (N + 1) s h q.castSucc)
        (directCoarseEndpoint (N + 1) s h q.succ) j - s) • m) +
      (F (lobattoNode (N + 1) hJ (directCoarseEndpoint (N + 1) s h q.castSucc)
        (directCoarseEndpoint (N + 1) s h q.succ) j)
        (previous (lobattoNode (N + 1) hJ (directCoarseEndpoint (N + 1) s h q.castSucc)
          (directCoarseEndpoint (N + 1) s h q.succ) j)) -
      Fexact (lobattoNode (N + 1) hJ (directCoarseEndpoint (N + 1) s h q.castSucc)
        (directCoarseEndpoint (N + 1) s h q.succ) j)
        (previous (lobattoNode (N + 1) hJ (directCoarseEndpoint (N + 1) s h q.castSucc)
          (directCoarseEndpoint (N + 1) s h q.succ) j)))‖ := by congr 1; abel
    _ ≤ Bz + εn := (norm_add_le _ _).trans (add_le_add hprev hest)

end Data

section Previous

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {N : ℕ} {s h Cstar ρ : ℝ} {z mhat : EuclideanSpace ℝ ι}
  {d' : Fin (N + 1) → Fin (N + 1) → EuclideanSpace ℝ ι} {L D Q δ Ec : ℝ}

/-- **Exact centered posterior mean along the previous iterate.**  If the previous iterate is, on the real panel
`I_q`, the computed Euler curve plus the hull displacement of a coefficient array `d'` whose computed auxiliary
points pass the genuine posterior tests, then `‖m_t(previous(t)) - e^{t-s} m̂‖ ≤ 2 √(128 C(2) Q L) + 2 E_c`
(`directComputedFieldHat_norm_le` on the real points of `E_ρ(I_q)`). -/
theorem dirRes_previous_centered_bound (q : Fin (N + 1)) (hh : 0 < h) (h3 : 3 * h ≤ Real.log 2)
    (hC : 32 ≤ Cstar) (hρ : 1 ≤ ρ) (hρ' : ρ ≤ 21 / 20)
    (hT : PositiveTrajectoryTested prior s z (hullTestedTime s h)
      (directComputedAuxPoint (N + 1) h Cstar ρ z mhat d') L D Q δ)
    (hmhat : ‖mhat - Channel.posteriorMean prior s z‖ ≤ Ec)
    (hc : 64 * (34 * h ^ 2) * (retainedTrajCCBudget L D Q δ Ec +
      Real.log (16 / ((1 / 120) * min 1 L))) ≤ 1 / 120)
    (heps : 3584 * (34 * h ^ 2 * retainedTrajCCBudget L D Q δ Ec / (1 / 120)) ^ 2 ≤
      32 * interpolationRemainderConstant 2 * Q)
    (previous : ℝ → EuclideanSpace ℝ ι) {t : ℝ} (ht : t ∈ directCoarsePanel (N + 1) s h q)
    (hprev : previous t = directEulerCurve s z mhat t +
      hullRealDisplacement (N + 1) s h d' q t) :
    ‖Channel.posteriorMean prior t (previous t) - Real.exp (t - s) • mhat‖ ≤
      2 * Real.sqrt (128 * interpolationRemainderConstant 2 * Q * L) + 2 * Ec := by
  have hab : directCoarseEndpoint (N + 1) s h q.castSucc < directCoarseEndpoint (N + 1) s h q.succ :=
    sub_pos.mp (directCoarsePanel_width_pos (N + 1) s hh q)
  have hell := ofReal_mem_panelEllipse hab hρ ht
  have hς : hullTotalWeight s h (t : ℂ) ≠ 0 :=
    hullTotalWeight_ne_zero_of_mem_panelEllipse s hh h3 hρ hρ' q hell
  have hζ := directComputedFieldHat_real prior (N + 1) s h Cstar ρ z mhat d' q (by omega) hh
    (by linarith) (by linarith) t hς
  have hb := directComputedFieldHat_norm_le prior (by omega : N + 1 ≠ 0) q hh h3 hρ hρ' hC hT hmhat hc
    heps hell
  rw [hζ, LinearIsometry.norm_map] at hb
  rw [hprev]
  exact hb

end Previous

section Transfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}

/-- **Transfer of the exact-score residual to the computed residual, coarse** (`eq:picard-error-stability`).
Let `Ẑ = dirApproxCoarsePicard … m' F' (K+1)` and `Z* = directCoarsePicard … m F (K+1)` (exact cache `m`, exact
field `F`).  If every one-sided derivative of `Z*` within a panel has residual at most `r` at every point of the
panel, then every one-sided derivative `d'` of `Ẑ` within the panel satisfies
`‖d' - F_t(Ẑ(t))‖ ≤ r + [e^h ε + Λ_I((1 + e^h) ε + L D*)] + L D*`
(`Λ_I = 6 + 2 log N`, `D* = ((e^h - 1) ε + 4h(1 + e^h) ε)/(1 - 4hL)`). -/
theorem dirRes_coarse_nodal_residual_transfer (hN : 0 < N) (hJ : 2 ≤ N + 1) (s : ℝ) {h : ℝ}
    (hh : 0 < h) (z m m' : E) (F : ℝ → E → E) (F' : ℕ → ℝ → E → E) {L ε r : ℝ} (hL : 0 ≤ L)
    (hε : 0 ≤ ε) (hm : ‖m' - m‖ ≤ ε) (K : ℕ)
    (hest : ∀ k ≤ K, ∀ i j : Fin (N + 1),
      ‖F' k (directCoarseNode hJ s h (i, j))
          (dirApproxCoarsePicard hJ s h z m' F' k (directCoarseNode hJ s h (i, j))) -
        F (directCoarseNode hJ s h (i, j))
          (dirApproxCoarsePicard hJ s h z m' F' k (directCoarseNode hJ s h (i, j)))‖ ≤ ε)
    (hLip : ∀ k ≤ K + 1, ∀ u ∈ Icc s (s + h),
      ‖F u (dirApproxCoarsePicard hJ s h z m' F' k u) - F u (directCoarsePicard hJ s h z m F k u)‖ ≤
        L * ‖dirApproxCoarsePicard hJ s h z m' F' k u - directCoarsePicard hJ s h z m F k u‖)
    (hκ : 4 * h * L < 1)
    (hexact : ∀ q : Fin (N + 1), ∀ t ∈ directCoarsePanel (N + 1) s h q, ∀ d : E,
      HasDerivWithinAt (directCoarsePicard hJ s h z m F (K + 1)) d (directCoarsePanel (N + 1) s h q) t →
      ‖d - F t (directCoarsePicard hJ s h z m F (K + 1) t)‖ ≤ r) :
    ∀ q : Fin (N + 1), ∀ t ∈ directCoarsePanel (N + 1) s h q, ∀ d' : E,
      HasDerivWithinAt (dirApproxCoarsePicard hJ s h z m' F' (K + 1)) d'
        (directCoarsePanel (N + 1) s h q) t →
      ‖d' - F t (dirApproxCoarsePicard hJ s h z m' F' (K + 1) t)‖ ≤
        r + (Real.exp h * ε + lebesgueLog N * ((1 + Real.exp h) * ε + L *
          (((Real.exp h - 1) * ε + 4 * h * (1 + Real.exp h) * ε) / (1 - 4 * h * L)))) +
        L * (((Real.exp h - 1) * ε + 4 * h * (1 + Real.exp h) * ε) / (1 - 4 * h * L)) := by
  intro q t ht d'' hd''
  obtain ⟨hmean, hder⟩ := dirApproxCoarsePicard_final_stability_logfree hN hJ s hh
    z m m' F F' hL hε hm K hest hLip hκ
  obtain ⟨d', d, hd', hd, hdd⟩ := hder q ht
  have htI : t ∈ Icc s (s + h) := by
    have h1 : t ∈ ⋃ i : Fin (N + 1), directCoarsePanel (N + 1) s h i := mem_iUnion.mpr ⟨q, ht⟩
    rw [iUnion_directCoarsePanel hJ s hh] at h1
    have := directCoarseStartup_pos (N + 1) hh
    exact ⟨by linarith [h1.1], h1.2⟩
  have hab : directCoarseEndpoint (N + 1) s h q.castSucc < directCoarseEndpoint (N + 1) s h q.succ :=
    sub_pos.mp (directCoarsePanel_width_pos (N + 1) s hh q)
  have huniq : d'' = d' := (uniqueDiffOn_Icc hab t ht).eq_deriv _ hd'' hd'
  subst huniq
  have h1 := hexact q t ht d hd
  have h2 := hmean t htI
  calc ‖d'' - F t (dirApproxCoarsePicard hJ s h z m' F' (K + 1) t)‖
      = ‖(d - F t (directCoarsePicard hJ s h z m F (K + 1) t)) + (d'' - d) +
          (F t (directCoarsePicard hJ s h z m F (K + 1) t) -
            F t (dirApproxCoarsePicard hJ s h z m' F' (K + 1) t))‖ := by congr 1; abel
    _ ≤ ‖d - F t (directCoarsePicard hJ s h z m F (K + 1) t)‖ + ‖d'' - d‖ +
          ‖F t (directCoarsePicard hJ s h z m F (K + 1) t) -
            F t (dirApproxCoarsePicard hJ s h z m' F' (K + 1) t)‖ := norm_add₃_le
    _ ≤ _ := by
        have h3 : ‖F t (directCoarsePicard hJ s h z m F (K + 1) t) -
            F t (dirApproxCoarsePicard hJ s h z m' F' (K + 1) t)‖ ≤
            L * (((Real.exp h - 1) * ε + 4 * h * (1 + Real.exp h) * ε) / (1 - 4 * h * L)) := by
          rw [norm_sub_rev]; exact h2
        linarith

end Transfer

section Bound

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {N : ℕ} (hN : 0 < N) {s h Cstar ρ : ℝ} {z mhat : EuclideanSpace ℝ ι}
  {d' : Fin (N + 1) → Fin (N + 1) → EuclideanSpace ℝ ι} {L D Q δ Ec εn : ℝ}
  {F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {previous : ℝ → EuclideanSpace ℝ ι}

/-- **The bound `B` of the centered nodal data** of the final update (`lem:propagation(b)`):
`‖f(u_{q,j})‖ ≤ 2 √(128 C(2) Q L) + 2 E_c + ε_n`, where `ε_n` is the estimate error of `F` at the nodes of the
previous iterate and the first terms bound the exact centered mean along the previous iterate. -/
theorem dirRes_data_bound_of_previous (hh : 0 < h) (h3 : 3 * h ≤ Real.log 2)
    (hC : 32 ≤ Cstar) (hρ : 1 ≤ ρ) (hρ' : ρ ≤ 21 / 20)
    (hT : PositiveTrajectoryTested prior s z (hullTestedTime s h)
      (directComputedAuxPoint (N + 1) h Cstar ρ z mhat d') L D Q δ)
    (hmhat : ‖mhat - Channel.posteriorMean prior s z‖ ≤ Ec)
    (hc : 64 * (34 * h ^ 2) * (retainedTrajCCBudget L D Q δ Ec +
      Real.log (16 / ((1 / 120) * min 1 L))) ≤ 1 / 120)
    (heps : 3584 * (34 * h ^ 2 * retainedTrajCCBudget L D Q δ Ec / (1 / 120)) ^ 2 ≤
      32 * interpolationRemainderConstant 2 * Q)
    (hprev : ∀ q : Fin (N + 1), ∀ t ∈ directCoarsePanel (N + 1) s h q,
      previous t = directEulerCurve s z mhat t + hullRealDisplacement (N + 1) s h d' q t)
    (hest : ∀ q j : Fin (N + 1),
      ‖F (lobattoNode (N + 1) (by omega) (directCoarseEndpoint (N + 1) s h q.castSucc)
          (directCoarseEndpoint (N + 1) s h q.succ) j)
          (previous (lobattoNode (N + 1) (by omega) (directCoarseEndpoint (N + 1) s h q.castSucc)
            (directCoarseEndpoint (N + 1) s h q.succ) j)) -
        Channel.posteriorMean prior
          (lobattoNode (N + 1) (by omega) (directCoarseEndpoint (N + 1) s h q.castSucc)
            (directCoarseEndpoint (N + 1) s h q.succ) j)
          (previous (lobattoNode (N + 1) (by omega) (directCoarseEndpoint (N + 1) s h q.castSucc)
            (directCoarseEndpoint (N + 1) s h q.succ) j))‖ ≤ εn) :
    ∀ q j : Fin (N + 1), ‖dirResData hN s h mhat F previous q j‖ ≤
      (2 * Real.sqrt (128 * interpolationRemainderConstant 2 * Q * L) + 2 * Ec) + εn := by
  intro q j
  have hab : directCoarseEndpoint (N + 1) s h q.castSucc < directCoarseEndpoint (N + 1) s h q.succ :=
    sub_pos.mp (directCoarsePanel_width_pos (N + 1) s hh q)
  have hmem := lobattoNode_mem (by omega : 2 ≤ N + 1) (directCoarseEndpoint (N + 1) s h q.castSucc)
    (directCoarseEndpoint (N + 1) s h q.succ) hab.le j
  exact dirRes_data_norm_le (by omega : 2 ≤ N + 1) s h mhat F (Channel.posteriorMean prior) previous q j
    (hest q j)
    (dirRes_previous_centered_bound prior q hh h3 hC hρ hρ' hT hmhat hc heps previous hmem
      (hprev q _ hmem))

end Bound

section Complete

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {N Nv : ℕ} (hN : 0 < N) (hNv : 0 < Nv) {s h : ℝ} {mhat z : EuclideanSpace ℝ ι}
  {F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {previous : ℝ → EuclideanSpace ℝ ι}
  {CL Cest ε εest : ℝ}

/-- **Completeness of the residual test for the computed coarse candidate** (second implication of
`lem:residual-validation`, real form): a small residual of the candidate at the validation nodes, for every
one-sided derivative, and estimates of accuracy `ε_est ≤ ε/(C_est log J_val)`, `C_est ≥ 16 C_L`, force
acceptance.  No analyticity is needed. -/
theorem dirRes_coarse_accepts (hh : 0 < h) (hε : 0 < ε) (hCL : 1 ≤ CL * Real.log ((Nv : ℝ) + 1))
    (hCest : 16 * CL ≤ Cest) (hest : εest ≤ ε / (Cest * Real.log ((Nv : ℝ) + 1)))
    (dZ mval : Fin (N + 1) → Fin (Nv + 1) → EuclideanSpace ℝ ι)
    (hdZ : ∀ q j, HasDerivWithinAt
      (directCoarseUpdate (by omega : 2 ≤ N + 1) s h z mhat F previous) (dZ q j)
      (directCoarsePanel (N + 1) s h q)
      (lobattoNode (Nv + 1) (by omega) (directCoarseEndpoint (N + 1) s h q.castSucc)
        (directCoarseEndpoint (N + 1) s h q.succ) j))
    (hmval : ∀ q j, ‖mval q j - Channel.posteriorMean prior
        (lobattoNode (Nv + 1) (by omega) (directCoarseEndpoint (N + 1) s h q.castSucc)
          (directCoarseEndpoint (N + 1) s h q.succ) j)
        (directCoarseUpdate (by omega : 2 ≤ N + 1) s h z mhat F previous
          (lobattoNode (Nv + 1) (by omega) (directCoarseEndpoint (N + 1) s h q.castSucc)
            (directCoarseEndpoint (N + 1) s h q.succ) j))‖ ≤ εest)
    (hnodes : ∀ q j, ∀ d : EuclideanSpace ℝ ι,
      HasDerivWithinAt (directCoarseUpdate (by omega : 2 ≤ N + 1) s h z mhat F previous) d
        (directCoarsePanel (N + 1) s h q)
        (lobattoNode (Nv + 1) (by omega) (directCoarseEndpoint (N + 1) s h q.castSucc)
          (directCoarseEndpoint (N + 1) s h q.succ) j) →
      ‖d - Channel.posteriorMean prior
        (lobattoNode (Nv + 1) (by omega) (directCoarseEndpoint (N + 1) s h q.castSucc)
          (directCoarseEndpoint (N + 1) s h q.succ) j)
        (directCoarseUpdate (by omega : 2 ≤ N + 1) s h z mhat F previous
          (lobattoNode (Nv + 1) (by omega) (directCoarseEndpoint (N + 1) s h q.castSucc)
            (directCoarseEndpoint (N + 1) s h q.succ) j))‖ ≤ ε / (Cest * Real.log ((Nv : ℝ) + 1))) :
    ResidualTestAccepts CL ε Nv dZ mval := by
  have hcomp := residual_validation_complete (ι := Fin (N + 1)) (V := EuclideanSpace ℂ ι) hNv hε hCL
    hCest hest (fun q => directCoarseEndpoint (N + 1) s h q.castSucc)
    (fun q => directCoarseEndpoint (N + 1) s h q.succ) (dirResZp hN s h mhat F previous z)
    (retainedTrajCMfield prior) (fun q j => realEuclideanComplexification (dZ q j))
    (fun q j => realEuclideanComplexification (mval q j))
    (fun q j => hasDerivWithinAt_dirResZp hN s h mhat F previous z (hdZ q j))
    (fun q j => by
      rw [dirResMfield_Zp, ← map_sub, LinearIsometry.norm_map]
      exact hmval q j)
    (fun q j d hd => by
      have hab : directCoarseEndpoint (N + 1) s h q.castSucc <
          directCoarseEndpoint (N + 1) s h q.succ :=
        sub_pos.mp (directCoarsePanel_width_pos (N + 1) s hh q)
      have hnm := lobattoNode_mem (by omega : 2 ≤ Nv + 1)
        (directCoarseEndpoint (N + 1) s h q.castSucc) (directCoarseEndpoint (N + 1) s h q.succ)
        hab.le j
      have hd2 := hasDerivWithinAt_dirResZp hN s h mhat F previous z (hdZ q j)
      have huniq : d = realEuclideanComplexification (dZ q j) :=
        (uniqueDiffOn_Icc hab _ hnm).eq_deriv _ hd hd2
      rw [huniq, dirResMfield_Zp, ← map_sub, LinearIsometry.norm_map]
      exact hnodes q j (dZ q j) (hdZ q j))
  intro q j
  have := hcomp q j
  rwa [← map_sub, LinearIsometry.norm_map] at this

end Complete

section CompleteExact

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {N Nv : ℕ} (hN : 0 < N) (hNv : 0 < Nv) {s h : ℝ} {z : EuclideanSpace ℝ ι}

include hN hNv in
/-- **Completeness for the computed coarse candidate from the exact-score residual** (the completeness argument
of `prop:predictor-certificate`(iii)).  Let `Ẑ = dirApproxCoarsePicard … m' F' (K+1)` (cache `m'`, per-round estimated
fields `F'`), with estimate errors `ε_e`, `L`-Lipschitz exact field and `4hL < 1`.  If the exact-score candidate
`Z* = directCoarsePicard … (m_s(z)) m (K+1)` has residual at most `r` at every point of every panel (hypothesis: the
output of the `ρ_J`/`ρ_*` exact chain), and
`r + e^h ε_e + Λ_I((1 + e^h) ε_e + L D*) + L D* ≤ ε/(C_est log J_val)`, then the residual test accepts. -/
theorem dirRes_coarse_accepts_of_exact (hJ : 2 ≤ N + 1) (hh : 0 < h)
    (m' : EuclideanSpace ℝ ι) (F' : ℕ → ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    {L εe r CL Cest ε εest : ℝ} (hL : 0 ≤ L) (hεe : 0 ≤ εe)
    (hm : ‖m' - Channel.posteriorMean prior s z‖ ≤ εe) (K : ℕ)
    (hestn : ∀ k ≤ K, ∀ i j : Fin (N + 1),
      ‖F' k (directCoarseNode hJ s h (i, j))
          (dirApproxCoarsePicard hJ s h z m' F' k (directCoarseNode hJ s h (i, j))) -
        Channel.posteriorMean prior (directCoarseNode hJ s h (i, j))
          (dirApproxCoarsePicard hJ s h z m' F' k (directCoarseNode hJ s h (i, j)))‖ ≤ εe)
    (hLip : ∀ k ≤ K + 1, ∀ u ∈ Icc s (s + h),
      ‖Channel.posteriorMean prior u (dirApproxCoarsePicard hJ s h z m' F' k u) -
          Channel.posteriorMean prior u
            (directCoarsePicard hJ s h z (Channel.posteriorMean prior s z)
              (Channel.posteriorMean prior) k u)‖ ≤
        L * ‖dirApproxCoarsePicard hJ s h z m' F' k u -
          directCoarsePicard hJ s h z (Channel.posteriorMean prior s z)
            (Channel.posteriorMean prior) k u‖)
    (hκ : 4 * h * L < 1)
    (hexact : ∀ q : Fin (N + 1), ∀ t ∈ directCoarsePanel (N + 1) s h q, ∀ d : EuclideanSpace ℝ ι,
      HasDerivWithinAt (directCoarsePicard hJ s h z (Channel.posteriorMean prior s z)
        (Channel.posteriorMean prior) (K + 1)) d (directCoarsePanel (N + 1) s h q) t →
      ‖d - Channel.posteriorMean prior t (directCoarsePicard hJ s h z (Channel.posteriorMean prior s z)
        (Channel.posteriorMean prior) (K + 1) t)‖ ≤ r)
    (hε : 0 < ε) (hCL : 1 ≤ CL * Real.log ((Nv : ℝ) + 1)) (hCest : 16 * CL ≤ Cest)
    (hest : εest ≤ ε / (Cest * Real.log ((Nv : ℝ) + 1)))
    (hsum : r + (Real.exp h * εe + lebesgueLog N * ((1 + Real.exp h) * εe + L *
          (((Real.exp h - 1) * εe + 4 * h * (1 + Real.exp h) * εe) / (1 - 4 * h * L)))) +
        L * (((Real.exp h - 1) * εe + 4 * h * (1 + Real.exp h) * εe) / (1 - 4 * h * L)) ≤
      ε / (Cest * Real.log ((Nv : ℝ) + 1)))
    (dZ mval : Fin (N + 1) → Fin (Nv + 1) → EuclideanSpace ℝ ι)
    (hdZ : ∀ q j, HasDerivWithinAt (dirApproxCoarsePicard hJ s h z m' F' (K + 1)) (dZ q j)
      (directCoarsePanel (N + 1) s h q)
      (lobattoNode (Nv + 1) (by omega) (directCoarseEndpoint (N + 1) s h q.castSucc)
        (directCoarseEndpoint (N + 1) s h q.succ) j))
    (hmval : ∀ q j, ‖mval q j - Channel.posteriorMean prior
        (lobattoNode (Nv + 1) (by omega) (directCoarseEndpoint (N + 1) s h q.castSucc)
          (directCoarseEndpoint (N + 1) s h q.succ) j)
        (dirApproxCoarsePicard hJ s h z m' F' (K + 1)
          (lobattoNode (Nv + 1) (by omega) (directCoarseEndpoint (N + 1) s h q.castSucc)
            (directCoarseEndpoint (N + 1) s h q.succ) j))‖ ≤ εest) :
    ResidualTestAccepts CL ε Nv dZ mval := by
  have htr := dirRes_coarse_nodal_residual_transfer hN hJ s hh z (Channel.posteriorMean prior s z) m'
    (Channel.posteriorMean prior) F' hL hεe hm K hestn hLip hκ hexact
  exact dirRes_coarse_accepts prior hN hNv (mhat := m') (F := F' K)
    (previous := dirApproxCoarsePicard hJ s h z m' F' K) hh hε hCL hCest hest dZ mval hdZ hmval
    (fun q j d hd => by
      have hab : directCoarseEndpoint (N + 1) s h q.castSucc <
          directCoarseEndpoint (N + 1) s h q.succ :=
        sub_pos.mp (directCoarsePanel_width_pos (N + 1) s hh q)
      have hnm := lobattoNode_mem (by omega : 2 ≤ Nv + 1)
        (directCoarseEndpoint (N + 1) s h q.castSucc) (directCoarseEndpoint (N + 1) s h q.succ)
        hab.le j
      exact (htr q _ hnm d hd).trans hsum)

end CompleteExact

section PreviousHull

variable {ι : Type*} [Fintype ι]
variable {N : ℕ} (hN : 0 < N) (s h : ℝ) (mhat z : EuclideanSpace ℝ ι)

/-- The previous iterate, when it is an update, is on every panel the Euler curve plus the hull displacement of
its own coefficient array (the hypothesis `hprev` of `dirRes_data_bound_of_previous`). -/
theorem dirRes_update_eq_euler_add_hull (hh : 0 < h)
    (F2 : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (previous2 : ℝ → EuclideanSpace ℝ ι)
    (q : Fin (N + 1)) {t : ℝ} (ht : t ∈ directCoarsePanel (N + 1) s h q) :
    directCoarseUpdate (by omega : 2 ≤ N + 1) s h z mhat F2 previous2 t =
      directEulerCurve s z mhat t +
        hullRealDisplacement (N + 1) s h (dirResCoeff hN s h mhat F2 previous2) q t :=
  directCoarseUpdate_eq_euler_add_hull hN s hh z mhat F2 previous2 q ht

/-- The Euler curve (round `0`) is the hull of the zero array. -/
theorem dirRes_euler_eq_hull_zero (q : Fin (N + 1)) (t : ℝ) :
    directEulerCurve s z mhat t =
      directEulerCurve s z mhat t +
        hullRealDisplacement (N + 1) s h (fun _ _ => (0 : EuclideanSpace ℝ ι)) q t := by
  simp [hullRealDisplacement]

end PreviousHull

end SqrtDiffusion.DirRes
