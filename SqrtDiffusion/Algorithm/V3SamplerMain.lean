import SqrtDiffusion.Algorithm.V3SamplerClaims
import SqrtDiffusion.Algorithm.V3SamplerTransition
import SqrtDiffusion.Parameters.V3Arith
import SqrtDiffusion.Algorithm.V3ComparisonTarget

/-! # `thm:main` for the concrete v3 sampler from Claims C and D

`docs/implementation/V3-sampler.md`.  `main_theorem_v3_of_claims`: the total variation bound of `thm:main` for the sampler of
`V3SamplerDef`, with the arithmetic discharged by `V3Arith.v3_arith` (the table `EarlyChoiceV3`), Claims A (hypothesis `ClaimAHyp`),
B (`V3SamplerClaimB`), the bookkeeping (`V3SamplerClaims`), and Claims C and D as hypotheses (`hC`, `hrej`, `hexh`, `hmom`),
which `V3SamplerFinal` supplies.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Preorder Set
open scoped ENNReal Classical

namespace SqrtDiffusion.Algorithm.V3Sampler

open SqrtDiffusion SqrtDiffusion.Algorithm SqrtDiffusion.Algorithm.DirectApprox SqrtDiffusion.Parameters
  SqrtDiffusion.Algorithm.V3Comparison SqrtDiffusion.Parameters.V3Arith SqrtDiffusion.Algorithm.DirectApprox.KLParamTable

variable {S : DirApproxSchedData}

/-- The output of a run: the default output `0`, or `√δ` times the final state. -/
theorem measurable_outFun (n : ℕ) : Measurable (outFun (S := S) n) := by
  unfold outFun
  have h1 : Measurable (fun x : RecHist S n => (lastRec n x).dflt) :=
    (show Measurable (fun r : Rec S => r.dflt) by fun_prop).comp (measurable_lastRec n)
  have h2 : Measurable (fun x : RecHist S n => Real.sqrt S.data.delta • (lastRec n x).z) :=
    by exact ((measurable_recz S).comp (measurable_lastRec n)).const_smul (Real.sqrt S.data.delta)
  exact Measurable.ite (h1 (measurableSet_singleton true)) measurable_const h2

variable (prior : Measure (Pt S)) [IsProbabilityMeasure prior] (score : ℝ → Pt S → Pt S) (N : ℕ)
  (tf : TransFamily (Channel.outputLaw prior) (Gr S).uMin (Gr S).uMax)
  (Kc : Item → Kernel (Pt S × Seeds S) (Pt S)) [∀ c, IsMarkovKernel (Kc c)] [SamplerHyp S prior score]

theorem readyG_dflt {prior : Measure (Pt S)} [IsProbabilityMeasure prior] {score : ℝ → Pt S → Pt S} {N : ℕ}
    (k : ReadyKey) (x : Pt S × Seeds S) : (readyG S prior score N k x).dflt = k.2.2.2.2 := by
  unfold readyG
  split_ifs <;> rfl

/-- The comparison process never returns the default output. -/
theorem ae_dflt_false : ∀ᵐ x ∂(compLaw prior score N tf Kc), (rr x (nMax S)).dflt = false := by
  filter_upwards [ae_isChain prior score N tf Kc] with x hx
  have key : ∀ i, 1 ≤ i → i ≤ nMax S → (rr x i).dflt = false := by
    intro i h1 hi
    induction i, h1 using Nat.le_induction with
    | base => rw [hx.init]; rfl
    | succ k hk ih =>
      have ih := ih (by omega)
      rcases step_cases (hx.step k hk (by omega)) with ⟨-, hb⟩ | ⟨-, hb⟩ | ⟨-, hb⟩ | ⟨-, -, -, hb⟩
      · have := readyG_dflt (prior := prior) (score := score) (N := N) (readyKey S (rr x k))
          ((rr x k).z, (rr x (k + 1)).sd)
        rw [← hb] at this
        rw [this]; exact ih
      · rw [hb]; simp [corrRec]; split_ifs <;> exact ih
      · rw [hb]; rfl
      · rw [hb]; exact ih
  exact key _ (by unfold nMax; omega) le_rfl

/-- **`lem:comparison-exact`, the output law**: the output of the comparison process has the law `π_δ = law(X₀ + √δ G)`. -/
theorem comp_output_law :
    (compLaw prior score N tf Kc).map (outFun (S := S) (nMax S)) =
      (prior.prod (stdGaussian (Pt S))).map (fun q => q.1 + Real.sqrt S.data.delta • q.2) := by
  have hδ : 0 < S.data.delta := S.data.delta_pos
  have hn : 1 ≤ nMax S := by unfold nMax; omega
  have humax : (Gr S).uMin ≤ (Gr S).uMax := (Gr S).uMin_lt_uMax.le
  have hterm := (compChainN prior score N tf Kc).terminal_law hn humax
  have hz : Measurable (fun x : RecHist S (nMax S) => (lastRec (nMax S) x).z) :=
    (measurable_recz S).comp (measurable_lastRec _)
  have hae : ∀ᵐ x ∂(compLaw prior score N tf Kc),
      outFun (S := S) (nMax S) x = Real.sqrt S.data.delta • (lastRec (nMax S) x).z := by
    filter_upwards [ae_dflt_false prior score N tf Kc] with x hx
    have : lastRec (nMax S) x = rr x (nMax S) := by
      have h := lastRec_restrict (le_refl (nMax S)) x
      rwa [frestrictLe₂_self'] at h
    unfold outFun
    rw [this, hx]
    simp
  rw [Measure.map_congr hae]
  have e : (fun x : RecHist S (nMax S) => Real.sqrt S.data.delta • (lastRec (nMax S) x).z) =
      (fun z : Pt S => Real.sqrt S.data.delta • z) ∘ (fun x : RecHist S (nMax S) => (lastRec (nMax S) x).z) := rfl
  rw [e, ← Measure.map_map (by fun_prop) hz]
  have hterm' : (compLaw prior score N tf Kc).map (fun x : RecHist S (nMax S) => (lastRec (nMax S) x).z) =
      Channel.outputLaw prior (Gr S).uMax := hterm
  rw [hterm']
  refine scaled_channel prior S.data.delta (Gr S).uMax ?_
  rw [uMax_Gr]
  exact sqrt_mul_exp_eq_of_uMax _ hδ

section Final

variable (T : EarlyChoiceV3) (data : ProblemData) (sched : ReferenceSchedule T.c data)

/-- **The exact transition family of the sampler**: the reverse diffusion with strength `η` on the root intervals
(`[u_min, termStart]`) and `η_b = 1/2` on the terminal region (`pwTransFamily`). -/
def v3TF (prior : Measure (Pt (T.S data sched))) [IsProbabilityMeasure prior]
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal (data.d : ℝ)) :
    TransFamily (Channel.outputLaw prior) (Gr (T.S data sched)).uMin (Gr (T.S data sched)).uMax :=
  pwTransFamily prior (D := (data.d : ℝ)) (Nat.cast_nonneg _) hm (η₁ := sched.eta) (η₂ := 1 / 2)
    sched.eta_pos.le (by norm_num) (Gr (T.S data sched)).uMin_le_termStart
    (Gr (T.S data sched)).termStart_lt_uMax.le

theorem lintegral_sq_le {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E] (μ : Measure E)
    (hmem : MemLp id 2 μ) (d : ℝ) (hm : ∫ x, ‖x‖ ^ 2 ∂μ ≤ d) :
    ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂μ ≤ ENNReal.ofReal d := by
  have hint : Integrable (fun x => ‖x‖ ^ 2) μ := by
    have := hmem.integrable_norm_pow (p := 2) (by norm_num)
    simpa using this
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun x => by positivity)]
  exact ENNReal.ofReal_le_ofReal hm

/-- **The hypotheses of the T5 layer for the table**: `ApproxLayer` from the data, the score and the table. -/
theorem approxLayer_table
    (prior : Measure (Pt (T.S data sched))) [IsProbabilityMeasure prior]
    (hmem : MemLp id 2 prior) (hm : ∫ x, ‖x‖ ^ 2 ∂prior ≤ (data.d : ℝ))
    (score : ℝ → Pt (T.S data sched) → Pt (T.S data sched)) [SamplerHyp (T.S data sched) prior score]
    (εsc : ℝ)
    (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) (-Real.log data.delta / 2) εsc)
    (hdim : Channel.intrinsicDimension (Fintype.card (Fin data.d)) data.delta prior.support ≤ data.dstar) :
    ApproxLayer (T.S data sched) prior score (Gr (T.S data sched)).uMax εsc := by
  have hm' := lintegral_sq_le prior hmem _ hm
  have hprior_ne : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hm'
  obtain ⟨hcal, -, hκ, hκlow, hκmix⟩ := T.admissible data sched
  have hcm : (T.S data sched).X.cm ≤ 1 / 32 := le_of_eq T.hcm
  have hCm : 512 * (T.S data sched).X.cm ≤ (T.S data sched).X.Cm := by
    have h1 := T.hCm
    have h2 := T.hcm
    show 512 * T.X.cm ≤ T.X.Cm
    rw [h1, h2]; norm_num
  have hass' : ScoreErrorAssumption prior (Oracle.normalizedField score) (Gr (T.S data sched)).uMax εsc := by
    rw [uMax_Gr]; exact hass
  exact ⟨hcal, hκ, hκmix, hκlow, hprior_ne, SamplerHyp.hscore (S := T.S data sched) (prior := prior) (score := score),
    hass', hdim, hcm, hCm⟩

/-- **`thm:main` for the concrete v3 sampler from Claims C and D** (see the module header). -/
theorem main_theorem_v3_of_claims
    (prior : Measure (Pt (T.S data sched))) [IsProbabilityMeasure prior]
    (hmem : MemLp id 2 prior) (hm : ∫ x, ‖x‖ ^ 2 ∂prior ≤ (data.d : ℝ))
    (score : ℝ → Pt (T.S data sched) → Pt (T.S data sched)) [SamplerHyp (T.S data sched) prior score]
    (εsc : ℝ) (hεsc : 0 ≤ εsc)
    (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) (-Real.log data.delta / 2) εsc)
    (hdim : Channel.intrinsicDimension (Fintype.card (Fin data.d)) data.delta prior.support ≤ data.dstar)
    (N : ℕ) (hN : 1 ≤ N)
    (Kc : Item → Kernel (Pt (T.S data sched) × Seeds (T.S data sched)) (Pt (T.S data sched)))
    [∀ c, IsMarkovKernel (Kc c)]
    (hA : ClaimAHyp prior score (v3TF T data sched prior (lintegral_sq_le prior hmem _ hm)) Kc T.P.CA sched.eta
      (aLocOf T data sched))
    (Qg : RecHist (T.S data sched) (nMax (T.S data sched)) → ℝ) (hQg : Measurable Qg)
    (hC : (compLaw prior score N (v3TF T data sched prior (lintegral_sq_le prior hmem _ hm)) Kc).real
      (ExcSet (nMax (T.S data sched))) ≤ LCof T data sched * εsc ^ 2 / sched.eta +
        data.xi ^ 2 / (T.P.Cx * (sched.common.W : ℝ)))
    (hrej : ∀ x : RecHist (T.S data sched) (nMax (T.S data sched)),
      IsChain prior score N (nMax (T.S data sched)) (rr x) → rr x 0 = default → x ∈ RejSet (nMax (T.S data sched)) →
      x ∈ ExcSet (nMax (T.S data sched)))
    (hexh : ∀ x : RecHist (T.S data sched) (nMax (T.S data sched)),
      IsChain prior score N (nMax (T.S data sched)) (rr x) → rr x 0 = default → x ∈ ExhSet (nMax (T.S data sched)) →
      x ∉ ExcSet (nMax (T.S data sched)) → (N : ℝ) < Qg x)
    (hmom : ∫⁻ x, ENNReal.ofReal ((Qg x - (T.G data sched).W0 sched.common.localAllowance) ^ 2)
      ∂(compLaw prior score N (v3TF T data sched prior (lintegral_sq_le prior hmem _ hm)) Kc) ≤
        ENNReal.ofReal (V0of T data sched)) :
    totalVariationDistance
      ((finiteHistoryLaw (X := fun _ : ℕ => Rec (T.S data sched)) (mu0 (T.S data sched))
        (kap (T.S data sched) prior score N (v3TF T data sched prior (lintegral_sq_le prior hmem _ hm)) Kc false)
        (nMax (T.S data sched))).map (outFun (nMax (T.S data sched))))
      ((prior.prod (stdGaussian (Pt (T.S data sched)))).map
        (fun q => q.1 + Real.sqrt data.delta • q.2)) ≤
      5 * data.xi + 4 * (Bof T data sched * εsc) + 3 * (sched.n0 * Lc T data sched) / N := by
  have hm' := lintegral_sq_le prior hmem _ hm
  have hprior_ne : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hm'
  have L := approxLayer_table T data sched prior hmem hm score εsc hass hdim
  have F := v3_arith T data sched
  have hW1 : (1 : ℝ) ≤ (sched.common.W : ℝ) := by exact_mod_cast sched.common.W_pos
  have hpot : (((Item.potential (T.S data sched)).card : ℕ) : ℝ) ≤ (sched.common.W : ℝ) := by
    have hA1 : 1 ≤ sched.common.localAllowance := by
      unfold Common.localAllowance
      exact one_le_pow₀ sched.common.one_lt_L1.le
    have h1 : sched.common.localAllowance * (((Gr (T.S data sched)).boundaryCount : ℝ) +
        ((Gr (T.S data sched)).coarse.card : ℝ)) < (sched.common.W : ℝ) :=
      V3GridSchedule.A_Ntot_lt_W sched (T.toEarlyChoice.schedData data sched).retained.1
    have h2 : ((Item.potential (T.S data sched)).card : ℝ) ≤
        ((Gr (T.S data sched)).boundaryCount : ℝ) + ((Gr (T.S data sched)).coarse.card : ℝ) := by
      have : (Item.potential (T.S data sched)).card ≤
          (Gr (T.S data sched)).coarse.card + (Gr (T.S data sched)).boundaryCount := by
        unfold Item.potential
        refine (Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le ?_)
        exact Finset.card_image_le.trans (by simp)
      exact_mod_cast (by omega : _ ≤ (Gr (T.S data sched)).boundaryCount + (Gr (T.S data sched)).coarse.card)
    have h3 : ((Gr (T.S data sched)).boundaryCount : ℝ) + ((Gr (T.S data sched)).coarse.card : ℝ) ≤
        sched.common.localAllowance * (((Gr (T.S data sched)).boundaryCount : ℝ) +
          ((Gr (T.S data sched)).coarse.card : ℝ)) := by
      have : 0 ≤ ((Gr (T.S data sched)).boundaryCount : ℝ) + ((Gr (T.S data sched)).coarse.card : ℝ) := by positivity
      nlinarith
    linarith
  have hinit : squaredHellinger (Channel.outputLaw prior (Gr (T.S data sched)).uMin)
      (stdGaussian (Pt (T.S data sched))) ≤ εinitOf T data sched :=
    @init_hellinger_le sched.common prior ‹_› hmem hm
  have claims := mkClaims prior score N (v3TF T data sched prior hm') Kc L sched.eta data.xi
    (sched.common.W : ℝ) ((T.G data sched).W0 sched.common.localAllowance) (V0of T data sched) sched.n0
    (Lc T data sched) T.P.CA (aLocOf T data sched) (εinitOf T data sched) (LCof T data sched) T.P.Cx hA hinit hpot hC
    Qg hQg hrej hexh F.W0_le hmom F.V0_nonneg F.V0_le
  exact v3_main_final claims (by unfold nMax; omega) (fun _ => default) measurable_flagDec F.aLoc_nonneg
    (by linarith) F.εinit_nonneg sched.eta_pos T.P.CA_nonneg (Gr (T.S data sched)).uMin_lt_uMax.le
    (outFun (nMax (T.S data sched))) (measurable_outFun _) _ (comp_output_law prior score N _ Kc) (Bof T data sched)
    F.B_nonneg hεsc data.xi_pos.le (by linarith [data.xi_lt_quarter]) (by exact_mod_cast hN) F.W0_nonneg F.LC_eta
    F.CA_eta F.init F.loc F.xW

end Final

end SqrtDiffusion.Algorithm.V3Sampler
