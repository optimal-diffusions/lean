import SqrtDiffusion.Algorithm.V3ClaimAWireSampler
import SqrtDiffusion.Algorithm.V3KLCapChain
import SqrtDiffusion.Algorithm.V3KLCapArith
import SqrtDiffusion.Algorithm.V3KLParameters
import SqrtDiffusion.Parameters.V3ArithKL
import Mathlib.MeasureTheory.Function.Floor

/-! # `prop:hellinger-cap` for the concrete v3 sampler
(`top_down_proof.tex`, Section 8.2; Section 3.1 (budget rule), Section 4.4, Section 7)

`docs/implementation/V3-kl-cap.md`.

For the sampler of `V3SamplerDef` with the corrector kernels `corrKc` (`V3ClaimAWire`) run with the cap `N = M`, the run law
`capRunLaw M` is the joint law of the output `outFun` and the query count `reservedCount = ⌊A_loc Q⌋` (the sum of the
allowances reserved by the budget rule) of the implementation.  `capBounds_v3` proves, for every `W₀ < M ≤ W`,

* `H²(π_δ, π̂_M) ≤ 4(ε_exc + p_cap) + 14 ε₂` with `p_cap = V₀/(M - W₀)²` (absent at `M = W`), `ε_exc = L_C ε_sc²/η + ξ²/(C_x W)`
  and `ε₂ = ξ²/(2 C_T W) + W a_loc + (C_A/η) ε_sc² L_u`;
* `E 𝒬_M ≤ 4 (W₀ + √V₀) + 4 M ε_exc + 14 M ε₂`;
* `𝒬_M ≤ M` on every execution.

`hellingerCap_v3` is `HellingerCapStatement` (`V3KLAssembly`) for the scalar data `klScalesOfTable` of the table.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxHeartbeats 1600000

noncomputable section
open MeasureTheory ProbabilityTheory Finset Preorder Set InformationTheory
open scoped ENNReal Classical

namespace SqrtDiffusion.Algorithm.V3KL

open SqrtDiffusion SqrtDiffusion.Algorithm SqrtDiffusion.Algorithm.DirectApprox SqrtDiffusion.Parameters
  SqrtDiffusion.Algorithm.V3Comparison SqrtDiffusion.Parameters.V3Arith
  SqrtDiffusion.Algorithm.DirectApprox.KLParamTable SqrtDiffusion.Algorithm.V3Sampler
  SqrtDiffusion.Algorithm.V3ClaimAWire

theorem isProbabilityMeasure_implLaw {S : DirApproxSchedData} {prior : Measure (Pt S)} [IsProbabilityMeasure prior]
    {score : ℝ → Pt S → Pt S} {N : ℕ} [SamplerHyp S prior score]
    (tf : TransFamily (Channel.outputLaw prior) (Gr S).uMin (Gr S).uMax)
    (Kc : Item → Kernel (Pt S × Seeds S) (Pt S)) [∀ c, IsMarkovKernel (Kc c)] :
    IsProbabilityMeasure (implLaw prior score N tf Kc) := by
  unfold implLaw; infer_instance

section Cap

variable (T : EarlyChoiceV3A) (data : ProblemData) (sched : ReferenceSchedule T.c data)
  (prior : Measure (Pt (T.S data sched))) [IsProbabilityMeasure prior]
  (hmem : MemLp id 2 prior) (hm : ∫ x, ‖x‖ ^ 2 ∂prior ≤ (data.d : ℝ))
  (score : ℝ → Pt (T.S data sched) → Pt (T.S data sched))
  [hSH : SamplerHyp (T.S data sched) prior score] [hSM : ScoreMeasurable (T.S data sched) score]

local notation "𝓢" => T.S data sched

/-- The exact transition family of the sampler. -/
abbrev capTF : TransFamily (Channel.outputLaw prior) (Gr (T.S data sched)).uMin (Gr (T.S data sched)).uMax :=
  v3TF T.toEarlyChoiceV3 data sched prior (lintegral_sq_le prior hmem _ hm)

/-- The law of the recorded history of the implementation with cap `M` (corrector kernels `corrKc`). -/
abbrev capImpl (M : ℕ) : Measure (RecHist (T.S data sched) (nMax (T.S data sched))) :=
  implLaw prior score M (capTF T data sched prior hmem hm) (corrKc T data sched score)

/-- The law of the recorded history of the comparison process with cap `M`. -/
abbrev capComp (M : ℕ) : Measure (RecHist (T.S data sched) (nMax (T.S data sched))) :=
  compLaw prior score M (capTF T data sched prior hmem hm) (corrKc T data sched score)

instance (M : ℕ) : IsProbabilityMeasure (capImpl T data sched prior hmem hm score M) :=
  isProbabilityMeasure_implLaw _ _

/-- The run law of the implementation with cap `M`: the joint law of the output and of the query count. -/
def capRunLaw (M : ℕ) : Measure (Pt (T.S data sched) × ℕ) :=
  (capImpl T data sched prior hmem hm score M).map
    (fun x => (outFun (nMax (T.S data sched)) x, reservedCount (T.S data sched) x))

theorem measurable_capRun : Measurable (fun x : RecHist (T.S data sched) (nMax (T.S data sched)) =>
    (outFun (nMax (T.S data sched)) x, reservedCount (T.S data sched) x)) :=
  (measurable_outFun _).prodMk measurable_reservedCount

instance (M : ℕ) : IsProbabilityMeasure (capRunLaw T data sched prior hmem hm score M) := by
  unfold capRunLaw
  infer_instance

/-- The run laws of the adaptive sampler, as probability measures (`A M` of `HellingerCapStatement`). -/
def capRun (M : ℕ) : ProbabilityMeasure (Pt (T.S data sched) × ℕ) :=
  ⟨capRunLaw T data sched prior hmem hm score M, inferInstance⟩

/-- The target `π_δ = law(X₀ + √δ G)`. -/
def targetLaw : Measure (Pt (T.S data sched)) :=
  (prior.prod (stdGaussian (Pt (T.S data sched)))).map (fun q => q.1 + Real.sqrt data.delta • q.2)

instance : IsProbabilityMeasure (targetLaw T data sched prior) := by
  unfold targetLaw
  infer_instance

theorem output_capRunLaw (M : ℕ) :
    output (capRunLaw T data sched prior hmem hm score M) =
      (capImpl T data sched prior hmem hm score M).map (outFun (nMax (T.S data sched))) := by
  unfold output capRunLaw
  rw [Measure.map_map measurable_fst (measurable_capRun T data sched)]
  rfl

/-- **`prop:hellinger-cap` for the concrete sampler, in the exact quantities of the proof.**  For `W₀ < M ≤ W`,
with `ε_exc = L_C ε_sc²/η + ξ²/(C_x W)`, `ε₂ = ξ²/(2 C_T W) + W a_loc + (C_A/η) ε_sc² L_u` and `p_cap = V₀/(M - W₀)²`
(absent at `M = W`): the Hellinger accuracy, the expected count and the cap. -/
theorem capBounds_v3 (εsc : ℝ) (hεsc : 0 ≤ εsc)
    (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) (-Real.log data.delta / 2) εsc)
    (hdim : Channel.intrinsicDimension (Fintype.card (Fin data.d)) data.delta prior.support ≤ data.dstar)
    (M : ℕ) (hM : (T.G data sched).W0 sched.common.localAllowance < M) (hMW : M ≤ sched.common.W) :
    squaredHellinger (targetLaw T data sched prior) (output (capRunLaw T data sched prior hmem hm score M)) ≤
        4 * ((LCof T.toEarlyChoiceV3 data sched * εsc ^ 2 / sched.eta +
            data.xi ^ 2 / (T.P.Cx * (sched.common.W : ℝ))) +
          (if M = sched.common.W then 0 else
            V0of T.toEarlyChoiceV3 data sched / ((M : ℝ) - (T.G data sched).W0 sched.common.localAllowance) ^ 2)) +
        14 * (εinitOf T.toEarlyChoiceV3 data sched + (sched.common.W : ℝ) * aLocOf T.toEarlyChoiceV3 data sched +
          T.P.CA / sched.eta * (εsc ^ 2 * ((Gr (T.S data sched)).uMax - (Gr (T.S data sched)).uMin))) ∧
      expectedCount (capRunLaw T data sched prior hmem hm score M) ≤
        ENNReal.ofReal (4 * ((T.G data sched).W0 sched.common.localAllowance +
            Real.sqrt (V0of T.toEarlyChoiceV3 data sched)) +
          4 * M * (LCof T.toEarlyChoiceV3 data sched * εsc ^ 2 / sched.eta +
            data.xi ^ 2 / (T.P.Cx * (sched.common.W : ℝ))) +
          14 * M * (εinitOf T.toEarlyChoiceV3 data sched + (sched.common.W : ℝ) * aLocOf T.toEarlyChoiceV3 data sched +
            T.P.CA / sched.eta * (εsc ^ 2 * ((Gr (T.S data sched)).uMax - (Gr (T.S data sched)).uMin)))) ∧
      CountLE (capRunLaw T data sched prior hmem hm score M) M := by
  have hm' := lintegral_sq_le prior hmem _ hm
  have L := approxLayer_table T.toEarlyChoiceV3 data sched prior hmem hm score εsc hass hdim
  have F := v3_arith T.toEarlyChoiceV3 data sched
  have hW1 : (1 : ℝ) ≤ (sched.common.W : ℝ) := by exact_mod_cast sched.common.W_pos
  have hA1 : 1 ≤ sched.common.localAllowance := by
    unfold Common.localAllowance
    exact one_le_pow₀ sched.common.one_lt_L1.le
  -- the full allowance exceeds `A_loc` times the number of potential intervals
  have hApot : sched.common.localAllowance * ((Item.potential 𝓢).card : ℝ) < (sched.common.W : ℝ) := by
    have h1 : sched.common.localAllowance * (((Gr 𝓢).boundaryCount : ℝ) + ((Gr 𝓢).coarse.card : ℝ)) <
        (sched.common.W : ℝ) :=
      V3GridSchedule.A_Ntot_lt_W sched (T.toEarlyChoice.schedData data sched).retained.1
    have h2 : ((Item.potential 𝓢).card : ℝ) ≤ ((Gr 𝓢).boundaryCount : ℝ) + ((Gr 𝓢).coarse.card : ℝ) := by
      have : (Item.potential 𝓢).card ≤ (Gr 𝓢).coarse.card + (Gr 𝓢).boundaryCount := by
        unfold Item.potential
        refine (Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le ?_)
        exact Finset.card_image_le.trans (by simp)
      exact_mod_cast (by omega : _ ≤ (Gr 𝓢).boundaryCount + (Gr 𝓢).coarse.card)
    have := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ sched.common.localAllowance)
    linarith
  have hpot : ((Item.potential 𝓢).card : ℝ) ≤ (sched.common.W : ℝ) := by
    have h3 : ((Item.potential 𝓢).card : ℝ) ≤ sched.common.localAllowance * ((Item.potential 𝓢).card : ℝ) := by
      have : (0 : ℝ) ≤ ((Item.potential 𝓢).card : ℝ) := by positivity
      nlinarith
    linarith
  have hinit : squaredHellinger (Channel.outputLaw prior (Gr 𝓢).uMin) (stdGaussian (Pt 𝓢)) ≤
      εinitOf T.toEarlyChoiceV3 data sched :=
    @init_hellinger_le sched.common prior ‹_› hmem hm
  have hA := claimAHyp_v3TF prior hm' score
  set tf := capTF T data sched prior hmem hm with htf
  set Kc := corrKc T data sched score with hKc
  have hC := claimC_concrete prior score M tf Kc L (Cu T.c) F.Cu_nonneg F.span
    (data.xi ^ 2 / (T.P.Cx * (sched.common.W : ℝ))) F.tail
  have hrej : ∀ x : RecHist 𝓢 (nMax 𝓢), IsChain prior score M (nMax 𝓢) (rr x) → rr x 0 = default →
      x ∈ RejSet (nMax 𝓢) → x ∈ ExcSet (nMax 𝓢) := by
    intro x hx h0
    exact rej_sub_concrete prior score M (T.toEarlyChoice.cal data sched) (T.toEarlyChoice.calLast data sched)
      L.hprior L.hscore hass x hx h0
  have hexh : ∀ x : RecHist 𝓢 (nMax 𝓢), IsChain prior score M (nMax 𝓢) (rr x) → rr x 0 = default →
      x ∈ ExhSet (nMax 𝓢) → x ∉ ExcSet (nMax 𝓢) → (M : ℝ) < qgood prior M T.P.cv x := by
    intro x hx h0
    exact exh_sub_concrete prior score M (T.toEarlyChoice.cal data sched) (T.toEarlyChoice.calLast data sched)
      L.hprior L.hscore hass F.cv_pos.le F.cv_le x hx h0
  have hmom := qgood_second_moment prior score M tf Kc (T.toEarlyChoice.cal data sched)
    (T.toEarlyChoice.calLast data sched) L.hprior hdim L.hscore hass F.cv_pos F.cv_le F.aux F.hexp
  have claims := mkClaims prior score M tf Kc L sched.eta data.xi (sched.common.W : ℝ)
    ((T.G data sched).W0 sched.common.localAllowance) (V0of T.toEarlyChoiceV3 data sched) sched.n0
    (Lc T.toEarlyChoiceV3 data sched) T.P.CA (aLocOf T.toEarlyChoiceV3 data sched)
    (εinitOf T.toEarlyChoiceV3 data sched) (LCof T.toEarlyChoiceV3 data sched) T.P.Cx hA hinit hpot hC
    (qgood prior M T.P.cv) (measurable_qgood prior M T.P.cv) hrej hexh F.W0_le hmom F.V0_nonneg F.V0_le
  have hn : 1 ≤ nMax 𝓢 := by unfold nMax; omega
  have hσ : ∀ i, Measurable (flagDec (S := 𝓢) i) := fun i => measurable_flagDec i
  have hW0nn : 0 ≤ (T.G data sched).W0 sched.common.localAllowance := F.W0_nonneg
  have hV0pos : 0 < V0of T.toEarlyChoiceV3 data sched := by
    have h1 := data.one_le_dstar
    have h2 := sched.common.L2_pos
    unfold V0of; positivity
  -- abbreviations
  set W0 := (T.G data sched).W0 sched.common.localAllowance with hW0
  set V0 := V0of T.toEarlyChoiceV3 data sched with hV0
  set εexc := LCof T.toEarlyChoiceV3 data sched * εsc ^ 2 / sched.eta +
    data.xi ^ 2 / (T.P.Cx * (sched.common.W : ℝ)) with hεexc
  set ε2 := εinitOf T.toEarlyChoiceV3 data sched + (sched.common.W : ℝ) * aLocOf T.toEarlyChoiceV3 data sched +
    T.P.CA / sched.eta * (εsc ^ 2 * ((Gr 𝓢).uMax - (Gr 𝓢).uMin)) with hε2
  set pcap : ℝ := if M = sched.common.W then 0 else V0 / ((M : ℝ) - W0) ^ 2 with hpcap
  set P := capComp T data sched prior hmem hm score M with hP
  set Q := capImpl T data sched prior hmem hm score M with hQ
  have hC' : P.real (ExcSet (nMax 𝓢)) ≤ εexc := hC
  have hεexc0 : 0 ≤ εexc := (measureReal_nonneg).trans hC'
  have hpcap0 : 0 ≤ pcap := by
    rw [hpcap]; split_ifs
    · exact le_rfl
    · positivity
  have hε20 : 0 ≤ ε2 := by
    have h1 := F.εinit_nonneg
    have h2 : 0 ≤ (sched.common.W : ℝ) * aLocOf T.toEarlyChoiceV3 data sched :=
      mul_nonneg (by linarith) F.aLoc_nonneg
    have h3 : 0 ≤ T.P.CA / sched.eta * (εsc ^ 2 * ((Gr 𝓢).uMax - (Gr 𝓢).uMin)) := by
      have := sub_nonneg.2 (Gr 𝓢).uMin_lt_uMax.le
      have := T.P.CA_nonneg
      have := sched.eta_pos
      positivity
    linarith
  -- the flag is rare
  have hflag : P.real (flagS 𝓢 (nMax 𝓢)) ≤ εexc + pcap := by
    by_cases hMW' : M = sched.common.W
    · have hN : sched.common.localAllowance * ((Item.potential 𝓢).card : ℝ) ≤ (M : ℝ) := by
        rw [hMW']; exact hApot.le
      have hsub : flagS 𝓢 (nMax 𝓢) ⊆ ExcSet (nMax 𝓢) ∪ {x | x ∉ GoodSet prior score M} := by
        intro x hx
        by_cases hg : x ∈ GoodSet prior score M
        · left
          rcases flag_sub_good prior score M hg hx with (h | h) | h
          · exact h
          · exact hrej x hg.1 hg.2 h
          · exact absurd h (not_exh_of_full hg.1 hg.2 hN)
        · right; exact hg
      have hnull : P.real {x | x ∉ GoodSet prior score M} = 0 := by
        have h0 : P {x | x ∉ GoodSet prior score M} = 0 := ae_iff.1 (ae_goodSet prior score M tf Kc)
        rw [measureReal_def, h0]; simp
      calc P.real (flagS 𝓢 (nMax 𝓢)) ≤ P.real (ExcSet (nMax 𝓢) ∪ {x | x ∉ GoodSet prior score M}) :=
            measureReal_mono hsub
        _ ≤ P.real (ExcSet (nMax 𝓢)) + P.real {x | x ∉ GoodSet prior score M} := measureReal_union_le _ _
        _ ≤ εexc + pcap := by rw [hnull]; linarith [hC', hpcap0]
    · have hlt : (M : ℝ) < (sched.common.W : ℝ) := by
        exact_mod_cast lt_of_le_of_ne hMW hMW'
      have h := claims.flag_prob_le (N := (M : ℝ)) hM
      have e : pcap = V0 / ((M : ℝ) - W0) ^ 2 := by rw [hpcap, if_neg hMW']
      rw [e]
      exact h
  have hε₁ : P.real (flagS 𝓢 (nMax 𝓢)) ≤ min 1 (εexc + pcap) :=
    le_min measureReal_le_one hflag
  have hε₂ :=
    claims.integral_roundsBeforeFlag_le hn hσ F.aLoc_nonneg (by linarith) F.εinit_nonneg sched.eta_pos
      T.P.CA_nonneg (Gr 𝓢).uMin_lt_uMax.le
  have hyb := hybrid_comparison (X := fun _ : ℕ => Rec 𝓢) (mu0 𝓢) (fun _ => default) (flagDec (S := 𝓢)) hσ
    (kap 𝓢 prior score M tf Kc true) (kap 𝓢 prior score M tf Kc false) (nMax 𝓢) (min 1 (εexc + pcap)) ε2
    hε₁ hε₂
  have hmin0 : 0 ≤ min 1 (εexc + pcap) := le_min zero_le_one (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · -- Hellinger accuracy
    have hcomp := comp_output_law prior score M tf Kc
    have hmapP : P.map (outFun (nMax 𝓢)) = targetLaw T data sched prior := hcomp
    calc squaredHellinger (targetLaw T data sched prior) (output (capRunLaw T data sched prior hmem hm score M))
        = squaredHellinger (P.map (outFun (nMax 𝓢))) (Q.map (outFun (nMax 𝓢))) :=
          CapComparison.squaredHellinger_congr hmapP.symm (output_capRunLaw T data sched prior hmem hm score M)
      _ ≤ squaredHellinger P Q := squaredHellinger_map_le P Q _ (measurable_outFun _)
      _ ≤ 4 * min 1 (εexc + pcap) + 14 * ε2 := hyb.2.1
      _ ≤ 4 * (εexc + pcap) + 14 * ε2 := by
          have := min_le_right 1 (εexc + pcap)
          linarith
  · -- the expected count
    have hcntm : Measurable (reservedCount 𝓢) := measurable_reservedCount
    have hnat : Measurable (fun ω : Pt 𝓢 × ℕ => (ω.2 : ℝ≥0∞)) :=
      (measurable_from_nat (f := fun n : ℕ => (n : ℝ≥0∞))).comp measurable_snd
    have hexp : expectedCount (capRunLaw T data sched prior hmem hm score M) =
        ∫⁻ x, (reservedCount 𝓢 x : ℝ≥0∞) ∂Q := by
      unfold expectedCount capRunLaw
      rw [lintegral_map hnat (measurable_capRun T data sched)]
    obtain ⟨hint, hmomR⟩ := integrable_integral_le_of_lintegral_le (μ := P)
      (((measurable_qgood prior M T.P.cv).sub_const _).pow_const 2) (fun x => sq_nonneg _) F.V0_nonneg hmom
    have hmomR' : ∫ x, (qgood prior M T.P.cv x - W0) ^ 2 ∂P ≤ V0 := hmomR
    have hPcount : ∫⁻ x, (reservedCount 𝓢 x : ℝ≥0∞) ∂P ≤
        ENNReal.ofReal (W0 + Real.sqrt V0 + (M : ℝ) * εexc) := by
      calc ∫⁻ x, (reservedCount 𝓢 x : ℝ≥0∞) ∂P
          ≤ ∫⁻ x, ENNReal.ofReal (qgood prior M T.P.cv x +
              (M : ℝ) * (ExcSet (nMax 𝓢)).indicator (1 : RecHist 𝓢 (nMax 𝓢) → ℝ) x) ∂P := by
            apply lintegral_mono_ae
            filter_upwards [ae_goodSet prior score M tf Kc] with x hx
            have h := reservedCount_le_qgood (T.toEarlyChoice.cal data sched) (T.toEarlyChoice.calLast data sched)
              L.hprior L.hscore hass F.cv_pos.le F.cv_le hx.1 hx.2
            have e : (reservedCount 𝓢 x : ℝ≥0∞) = ENNReal.ofReal (reservedCount 𝓢 x : ℝ) := by simp
            rw [e]
            exact ENNReal.ofReal_le_ofReal h
        _ ≤ ENNReal.ofReal (W0 + Real.sqrt V0 + (M : ℝ) * εexc) :=
            CapComparison.lintegral_good_le (measurableSet_ExcSet _) hW0nn hV0pos (Nat.cast_nonneg M) hint
              hmomR' hC'
    have hδ0 : 0 ≤ 2 * min 1 (εexc + pcap) + 14 * ε2 := by linarith
    have htr : ∀ A : Set (RecHist 𝓢 (nMax 𝓢)), MeasurableSet A →
        Q.real A ≤ 2 * P.real A + (2 * min 1 (εexc + pcap) + 14 * ε2) := fun A hA => by
      have h : Q.real A ≤ 2 * P.real A + 2 * min 1 (εexc + pcap) + 14 * ε2 := hyb.2.2 A hA
      linarith
    have hcap : ∀ᵐ x ∂Q, reservedCount 𝓢 x ≤ M :=
      ae_reservedCount_le_cap_impl (prior := prior) (score := score) (N := M) tf Kc
    have hmain := expectedCount_le_of_transfer hcntm hcap hδ0 htr hPcount
    rw [hexp]
    refine hmain.trans ?_
    have hMr : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    have hs0 := Real.sqrt_nonneg V0
    have hG : 0 ≤ W0 + Real.sqrt V0 + (M : ℝ) * εexc := by
      have := mul_nonneg hMr hεexc0
      linarith
    have e : 2 * ENNReal.ofReal (W0 + Real.sqrt V0 + (M : ℝ) * εexc) +
        (M : ℝ≥0∞) * ENNReal.ofReal (2 * min 1 (εexc + pcap) + 14 * ε2) =
        ENNReal.ofReal (2 * (W0 + Real.sqrt V0 + (M : ℝ) * εexc) +
          (M : ℝ) * (2 * min 1 (εexc + pcap) + 14 * ε2)) := by
      rw [ENNReal.ofReal_add (by positivity) (mul_nonneg hMr hδ0), ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_mul hMr]
      simp
    rw [e]
    refine ENNReal.ofReal_le_ofReal ?_
    -- `M min {1, p_cap} ≤ W₀ + √V₀`
    have hMmin : (M : ℝ) * min 1 pcap ≤ W0 + Real.sqrt V0 := by
      by_cases hMW' : M = sched.common.W
      · have : pcap = 0 := by rw [hpcap, if_pos hMW']
        rw [this]
        simp
        linarith
      · have e' : pcap = V0 / ((M : ℝ) - W0) ^ 2 := by rw [hpcap, if_neg hMW']
        rw [e']
        exact mul_min_le hW0nn hV0pos.le hM
    have hmin : min 1 (εexc + pcap) ≤ εexc + min 1 pcap := by
      rcases le_total pcap 1 with h | h
      · rw [min_eq_right h]; exact min_le_right _ _
      · rw [min_eq_left h]; exact (min_le_left _ _).trans (by linarith)
    have := mul_le_mul_of_nonneg_left hmin hMr
    nlinarith
  · -- the cap
    unfold CountLE capRunLaw
    have hs : MeasurableSet {ω : Pt 𝓢 × ℕ | (ω.2 : ℝ) ≤ (M : ℝ)} :=
      measurableSet_le ((measurable_from_nat (f := fun n : ℕ => (n : ℝ))).comp measurable_snd)
        measurable_const
    refine (ae_map_iff (measurable_capRun T data sched).aemeasurable hs).2 ?_
    filter_upwards [ae_reservedCount_le_cap_impl (prior := prior) (score := score) (N := M) tf Kc] with x hx
    exact_mod_cast hx


/-- The constant `C = 4 + 14 (1 + e + C_a)` of `hellingerCap_v3`. -/
def capConst (T : EarlyChoiceV3A) : ℝ := 4 + 14 * (1 + Real.exp 1 + T.P.Caloc)

/-- **`prop:hellinger-cap` for the concrete v3 sampler** (`HellingerCapStatement` of `V3KLAssembly` for the scalar data
`klScalesOfTable` of the table), with `C₁ = C₂ = 4 + 14 (1 + e + C_a)`.  For `W₀ < M ≤ W` the run law `capRun M` of the
implementation with cap `M` (joint law of `outFun` and the reserved query count `⌊A_loc Q⌋`) satisfies
`H²(π_δ, π̂_M) ≤ C [B² ε_sc² + ξ²/W + V₀/(M - W₀)²]` (the last term absent at `M = W`),
`E 𝒬_M ≤ C [W₀ + √V₀ + M (B² ε_sc² + ξ²/W)]` and `𝒬_M ≤ M`. -/
theorem hellingerCap_v3 (εsc : ℝ) (hεsc : 0 ≤ εsc)
    (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) (-Real.log data.delta / 2) εsc)
    (hdim : Channel.intrinsicDimension (Fintype.card (Fin data.d)) data.delta prior.support ≤ data.dstar)
    (epsbar CH : ℝ) (hεle : εsc ≤ epsbar) (hCH : 1 ≤ CH)
    (hsmall : CH * (data.xi ^ 2 + (T.CB * Real.sqrt (data.dstar / sched.n0) * sched.common.L0 ^ T.bexp) ^ 2 *
      epsbar ^ 2) ≤ 1 / 4) :
    HellingerCapStatement (targetLaw T data sched prior) (capRun T data sched prior hmem hm score)
      (klScalesOfTable T.toEarlyChoiceV3 data sched epsbar εsc CH hεsc hεle hCH hsmall)
      (capConst T) (capConst T) := by
  set sc := klScalesOfTable T.toEarlyChoiceV3 data sched epsbar εsc CH hεsc hεle hCH hsmall with hsc
  have F := v3_arith T.toEarlyChoiceV3 data sched
  have hW1 : (1 : ℝ) ≤ (sched.common.W : ℝ) := by exact_mod_cast sched.common.W_pos
  have hWpos : (0 : ℝ) < (sched.common.W : ℝ) := by linarith
  have hBsc : sc.B = Bof T.toEarlyChoiceV3 data sched := rfl
  have hCe : (0 : ℝ) ≤ 1 + Real.exp 1 + T.P.Caloc := by
    have := T.P.Caloc_nonneg; have := (Real.exp_pos 1).le; linarith
  have hCe1 : (1 : ℝ) ≤ 1 + Real.exp 1 + T.P.Caloc := by
    have := T.P.Caloc_nonneg; have := (Real.exp_pos 1).le; linarith
  -- the scalar bounds `ε_exc ≤ t`, `ε₂ ≤ C_e t`, `V₀ ≤ sc.V₀`
  set t : ℝ := sc.B ^ 2 * sc.epsSc ^ 2 + sc.xi ^ 2 / sc.W with ht
  have hB2 : sc.B ^ 2 = Bof T.toEarlyChoiceV3 data sched ^ 2 := by rw [hBsc]
  have hxiW : sc.xi ^ 2 / (sc.W : ℝ) = data.xi ^ 2 / (sched.common.W : ℝ) := rfl
  have hxi0 : 0 ≤ data.xi ^ 2 / (sched.common.W : ℝ) := by positivity
  have hBe0 : 0 ≤ Bof T.toEarlyChoiceV3 data sched ^ 2 * εsc ^ 2 := by positivity
  have ht0 : 0 ≤ t := by
    show 0 ≤ sc.B ^ 2 * sc.epsSc ^ 2 + sc.xi ^ 2 / sc.W
    have : sc.B ^ 2 * sc.epsSc ^ 2 = Bof T.toEarlyChoiceV3 data sched ^ 2 * εsc ^ 2 := by rw [hB2]; rfl
    rw [this]; linarith
  have htdef : t = Bof T.toEarlyChoiceV3 data sched ^ 2 * εsc ^ 2 + data.xi ^ 2 / (sched.common.W : ℝ) := by
    show sc.B ^ 2 * sc.epsSc ^ 2 + sc.xi ^ 2 / sc.W = _
    rw [hB2]; rfl
  have hexc_le : LCof T.toEarlyChoiceV3 data sched * εsc ^ 2 / sched.eta +
      data.xi ^ 2 / (T.P.Cx * (sched.common.W : ℝ)) ≤ t := by
    have h1 : LCof T.toEarlyChoiceV3 data sched * εsc ^ 2 / sched.eta ≤
        Bof T.toEarlyChoiceV3 data sched ^ 2 * εsc ^ 2 := by
      have e : LCof T.toEarlyChoiceV3 data sched * εsc ^ 2 / sched.eta =
          LCof T.toEarlyChoiceV3 data sched / sched.eta * εsc ^ 2 := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right F.LC_eta (sq_nonneg _)
    have h2 : data.xi ^ 2 / (T.P.Cx * (sched.common.W : ℝ)) ≤ data.xi ^ 2 / (sched.common.W : ℝ) := by
      apply div_le_div_of_nonneg_left (sq_nonneg _) hWpos
      have := T.P.one_le_Cx
      nlinarith
    rw [htdef]; linarith
  have hε2_le : εinitOf T.toEarlyChoiceV3 data sched + (sched.common.W : ℝ) * aLocOf T.toEarlyChoiceV3 data sched +
      T.P.CA / sched.eta * (εsc ^ 2 * ((Gr (T.S data sched)).uMax - (Gr (T.S data sched)).uMin)) ≤
      (1 + Real.exp 1 + T.P.Caloc) * t := by
    have h1 : εinitOf T.toEarlyChoiceV3 data sched ≤ data.xi ^ 2 / (sched.common.W : ℝ) := by
      unfold εinitOf
      apply div_le_div_of_nonneg_left (sq_nonneg _) hWpos
      have := T.c.one_le_CT
      nlinarith
    have h2 := W_aLoc_le_div T.toEarlyChoiceV3 data sched
    have h3 : T.P.CA / sched.eta * (εsc ^ 2 * ((Gr (T.S data sched)).uMax - (Gr (T.S data sched)).uMin)) ≤
        Bof T.toEarlyChoiceV3 data sched ^ 2 * εsc ^ 2 := by
      have e : T.P.CA / sched.eta * (εsc ^ 2 * ((Gr (T.S data sched)).uMax - (Gr (T.S data sched)).uMin)) =
          εsc ^ 2 * (T.P.CA / sched.eta * ((Gr (T.S data sched)).uMax - (Gr (T.S data sched)).uMin)) := by ring
      rw [e, mul_comm (Bof T.toEarlyChoiceV3 data sched ^ 2)]
      exact mul_le_mul_of_nonneg_left F.CA_eta (sq_nonneg _)
    rw [htdef]
    nlinarith [mul_nonneg (sub_nonneg.2 hCe1) hBe0, mul_nonneg (sub_nonneg.2 hCe1) hxi0]
  have hV0_le : V0of T.toEarlyChoiceV3 data sched ≤ sc.V0 := by
    show data.dstar * sched.common.L2 ^ V3GridCountSchedule.CV T.c
        (SqrtDiffusion.Complexity.V3Count.virtualFailureExponent (T.S data sched) T.P.cv) ≤ data.dstar * sched.common.L2 ^ kexp T.toEarlyChoiceV3 data sched
    have h1 := data.one_le_dstar
    have hL2 : 1 ≤ sched.common.L2 := sched.common.one_lt_L2.le
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    apply pow_le_pow_right₀ hL2
    unfold kexp
    omega
  have hV0pos : 0 < V0of T.toEarlyChoiceV3 data sched := by
    have h1 := data.one_le_dstar
    have h2 := sched.common.L2_pos
    unfold V0of; positivity
  have hW0nn : 0 ≤ sc.W0 := F.W0_nonneg
  have hs_le : Real.sqrt (V0of T.toEarlyChoiceV3 data sched) ≤ Real.sqrt sc.V0 := Real.sqrt_le_sqrt hV0_le
  have hs0 := Real.sqrt_nonneg (V0of T.toEarlyChoiceV3 data sched)
  -- the three statements
  set εexc := LCof T.toEarlyChoiceV3 data sched * εsc ^ 2 / sched.eta +
    data.xi ^ 2 / (T.P.Cx * (sched.common.W : ℝ)) with hεexc
  set ε2 := εinitOf T.toEarlyChoiceV3 data sched + (sched.common.W : ℝ) * aLocOf T.toEarlyChoiceV3 data sched +
    T.P.CA / sched.eta * (εsc ^ 2 * ((Gr (T.S data sched)).uMax - (Gr (T.S data sched)).uMin)) with hε2
  refine ⟨?_, ?_, ?_⟩
  · intro M h1 h2
    obtain ⟨hH0, -, -⟩ := capBounds_v3 T data sched prior hmem hm score εsc hεsc hass hdim M h1 h2
    have hH : squaredHellinger (targetLaw T data sched prior)
        (output (capRunLaw T data sched prior hmem hm score M)) ≤
        4 * (εexc + (if M = sched.common.W then 0 else
          V0of T.toEarlyChoiceV3 data sched / ((M : ℝ) - sc.W0) ^ 2)) + 14 * ε2 := hH0
    refine hH.trans ?_
    have hp : (if M = sched.common.W then (0 : ℝ) else
        V0of T.toEarlyChoiceV3 data sched / ((M : ℝ) - sc.W0) ^ 2) ≤
        (if M = sc.W then (0 : ℝ) else sc.V0 / ((M : ℝ) - sc.W0) ^ 2) := by
      by_cases hMW : M = sched.common.W
      · have : M = sc.W := hMW
        rw [if_pos hMW, if_pos this]
      · have : ¬ M = sc.W := hMW
        rw [if_neg hMW, if_neg this]
        have hpos : 0 < ((M : ℝ) - sc.W0) ^ 2 := by
          have : 0 < (M : ℝ) - sc.W0 := by linarith
          positivity
        exact div_le_div_of_nonneg_right hV0_le hpos.le
    have hp0 : 0 ≤ (if M = sc.W then (0 : ℝ) else sc.V0 / ((M : ℝ) - sc.W0) ^ 2) := by
      split_ifs
      · exact le_rfl
      · have : 0 < (M : ℝ) - sc.W0 := by linarith
        have := sc.V0_pos
        positivity
    have hp0' : 0 ≤ (if M = sched.common.W then (0 : ℝ) else
        V0of T.toEarlyChoiceV3 data sched / ((M : ℝ) - sc.W0) ^ 2) := by
      split_ifs
      · exact le_rfl
      · have : 0 < (M : ℝ) - sc.W0 := by linarith
        positivity
    unfold capConst
    show _ ≤ (4 + 14 * (1 + Real.exp 1 + T.P.Caloc)) * (t + _)
    nlinarith [mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 4), mul_nonneg hCe ht0,
      mul_nonneg hCe hp0]
  · intro M h1 h2
    obtain ⟨-, hC0, -⟩ := capBounds_v3 T data sched prior hmem hm score εsc hεsc hass hdim M h1 h2
    have hC : expectedCount (capRunLaw T data sched prior hmem hm score M) ≤
        ENNReal.ofReal (4 * (sc.W0 + Real.sqrt (V0of T.toEarlyChoiceV3 data sched)) +
          4 * M * εexc + 14 * M * ε2) := hC0
    refine hC.trans (ENNReal.ofReal_le_ofReal ?_)
    have hMr : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    have e1 := mul_le_mul_of_nonneg_left hexc_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hMr)
    have e2 := mul_le_mul_of_nonneg_left hε2_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 14) hMr)
    have hMt : 0 ≤ (M : ℝ) * t := mul_nonneg hMr ht0
    unfold capConst
    show _ ≤ (4 + 14 * (1 + Real.exp 1 + T.P.Caloc)) * (sc.W0 + Real.sqrt sc.V0 + M * t)
    nlinarith [mul_nonneg hCe hMt, mul_nonneg hW0nn hCe, mul_nonneg hs0 hCe,
      mul_nonneg (add_nonneg hW0nn hs0) hCe]
  · intro M h1 h2
    obtain ⟨-, -, hcap⟩ := capBounds_v3 T data sched prior hmem hm score εsc hεsc hass hdim M h1 h2
    exact hcap


theorem capConst_nonneg (T : EarlyChoiceV3A) : 0 ≤ capConst T := by
  unfold capConst
  have := T.P.Caloc_nonneg
  have := (Real.exp_pos 1).le
  positivity

/-- `hellingerCap_v3` with the constant `C_H = chOf (C₁) C_M` of `thm_kl_of_table` (`V3ArithKL`): the hypothesis `hA` of
`thm_kl_of_table` for the adaptive branch, for the run laws `capRun` and `C₁ = C₂ = capConst T`. -/
theorem hellingerCap_v3_table (εsc : ℝ) (hεsc : 0 ≤ εsc)
    (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) (-Real.log data.delta / 2) εsc)
    (hdim : Channel.intrinsicDimension (Fintype.card (Fin data.d)) data.delta prior.support ≤ data.dstar)
    (epsbar : ℝ) (hεle : εsc ≤ epsbar)
    (hsmall : chOf (capConst T) T.CM * (data.xi ^ 2 + (T.CB * Real.sqrt (data.dstar / sched.n0) *
      sched.common.L0 ^ T.bexp) ^ 2 * epsbar ^ 2) ≤ 1 / 4) :
    HellingerCapStatement (targetLaw T data sched prior) (capRun T data sched prior hmem hm score)
      (klScalesOfTable T.toEarlyChoiceV3 data sched epsbar εsc (chOf (capConst T) T.CM) hεsc hεle
        (one_le_chOf _ _) hsmall) (capConst T) (capConst T) :=
  hellingerCap_v3 T data sched prior hmem hm score εsc hεsc hass hdim epsbar _ hεle (one_le_chOf _ _) hsmall


end Cap

end SqrtDiffusion.Algorithm.V3KL
