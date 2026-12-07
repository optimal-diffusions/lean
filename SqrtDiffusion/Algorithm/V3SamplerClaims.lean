import SqrtDiffusion.Algorithm.V3SamplerClaimB
import SqrtDiffusion.Algorithm.V3SamplerAssembly
import SqrtDiffusion.Algorithm.V3ComparisonInit
import SqrtDiffusion.Probability.HellingerContraction

/-! # The claims of `thm:main` for the concrete sampler: Claims A, B and the bookkeeping

`docs/implementation/V3-sampler.md`.  `mkClaims` builds `V3Claims` (the four claims in the form used by `v3_main_final`) for the concrete
sampler: Claim B (`certRec_of_chain`, from `predictor_certificate_approx_firstExc` and `boundary_step_approx`), the equality of the
kernels outside the corrector rounds (definitional), the initialization (`init_hellinger_le`), the reduction of Claim A to the
hypothesis `ClaimAHyp` on the corrector kernels, the count of corrector rounds, the flag.  The remaining fields (Claim C, Claim D and
their arithmetic) are inputs.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

noncomputable section
open MeasureTheory ProbabilityTheory Finset Preorder Set
open scoped ENNReal Classical

namespace SqrtDiffusion.Algorithm.V3Sampler

open SqrtDiffusion SqrtDiffusion.Algorithm SqrtDiffusion.Algorithm.DirectApprox SqrtDiffusion.Parameters
  SqrtDiffusion.Algorithm.V3Comparison

variable {S : DirApproxSchedData}

/-- The flag set of the decisions `flagDec`. -/
abbrev flagS (S : DirApproxSchedData) (n : ℕ) : Set (RecHist S n) :=
  flagSet (X := fun _ : ℕ => Rec S) (flagDec (S := S)) n

/-- The flag of the first-stop construction: some decision fired at a round `k ≤ n`. -/
theorem flagSet_iff {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (σ : (i : ℕ) → (Π j : Finset.Iic i, X j) → Bool) {n : ℕ} (x : Π j : Finset.Iic n, X j) :
    x ∈ flagSet σ n ↔ ∃ (k : ℕ) (hk : k ≤ n), σ k (frestrictLe₂ hk x) = true := by
  unfold flagSet
  simp only [Set.mem_setOf_eq, firstStopFlag_eq_true]
  constructor
  · intro h
    exact ⟨_, h, firstStop_is_stop _ x h⟩
  · rintro ⟨k, hk, hσ⟩
    by_contra hc
    have hlt : k < firstStop (prefixDecisions σ n) x := by omega
    exact firstStop_no_earlier (prefixDecisions σ n) x ⟨k, Nat.lt_succ_of_le hk⟩ hlt hσ

/-- The halting code of a chain is at most `2`. -/
theorem halt_le_two {prior : Measure (Pt S)} [IsProbabilityMeasure prior] {score : ℝ → Pt S → Pt S} {N n : ℕ}
    {r : ℕ → Rec S} (h : IsChain prior score N n r) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ n) : (r i).halt ≤ 2 := by
  induction i, h1 using Nat.le_induction with
  | base => rw [h.init]; show (0 : ℕ) ≤ 2; omega
  | succ k hk ih =>
    have ih := ih (by omega)
    rcases step_cases (h.step k hk (by omega)) with ⟨-, hb⟩ | ⟨-, hb⟩ | ⟨-, hb⟩ | ⟨-, -, -, hb⟩
    · rcases ready_cases (prior := prior) (score := score) (N := N) (r k) (r (k + 1)).sd hb with
        ⟨-, -, -, -, h4, -⟩ | ⟨-, -, -, -, -, h4, -⟩ | ⟨-, -, -, -, -, h4, -⟩ | ⟨-, -, -, -, -, -, -, h4, -⟩ |
        ⟨-, -, -, -, -, h4, -⟩ <;> omega
    · have := (corr_fields' (r k) (r (k + 1)).z).2.1
      rw [← hb] at this
      omega
    · have := (halt_fields (r k) (r (k + 1)).z).2.2.1
      rw [← hb] at this
      omega
    · rw [hb]; exact ih

theorem sqH_congr {α : Type*} [MeasurableSpace α] {P P' Q Q' : Measure α} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P'] [IsProbabilityMeasure Q'] (hP : P = P') (hQ : Q = Q') :
    squaredHellinger P Q = squaredHellinger P' Q' := by
  subst hP; subst hQ; rfl

section Builder

variable (prior : Measure (Pt S)) [IsProbabilityMeasure prior] (score : ℝ → Pt S → Pt S) (N : ℕ)
  (tf : TransFamily (Channel.outputLaw prior) (Gr S).uMin (Gr S).uMax)
  (Kc : Item → Kernel (Pt S × Seeds S) (Pt S)) [∀ c, IsMarkovKernel (Kc c)] [SamplerHyp S prior score]

theorem measurable_scoreCost : Measurable (Function.uncurry (scoreCost prior score)) := by
  have hs := SamplerHyp.hscore (S := S) (prior := prior) (score := score)
  have h1 := Oracle.measurable_normalizedField hs
  have h2 := Channel.measurable_posteriorMean prior
  have : Measurable (fun p : ℝ × Pt S => ‖Tests.meanHistoryScoreError prior (Oracle.normalizedField score) p.1 p.2‖ ^ 2) := by
    have := (h1.sub h2).norm.pow_const 2
    exact this
  exact this.ennreal_ofReal

theorem same_kernels_concrete (i : ℕ) (hi : 1 ≤ i) (y : RecHist S i) (hy : y ∉ compCorr i) :
    kap S prior score N tf Kc true i y = kap S prior score N tf Kc false i y := by
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  have hnc : ¬ (lastRec (i' + 1) y).IsCorr := by simpa [compCorr] using hy
  have h2 : (lastRec (i' + 1) y).phase ≠ 2 := fun h => hnc (Or.inl h)
  have h3 : (lastRec (i' + 1) y).phase ≠ 3 := fun h => hnc (Or.inr h)
  simp only [kap, Kernel.comap_apply, stepKernel, kernelOfCountable_apply]
  generalize (lastRec (i' + 1) y).phase = ph at h2 h3 ⊢
  match ph, h2, h3 with
  | 0, _, _ => rfl
  | 1, _, _ => rfl
  | 2, h, _ => exact absurd rfl h
  | 3, _, h => exact absurd rfl h
  | _ + 4, _, _ => rfl

theorem stepKernel_corr_apply_impl (r : Rec S) (hr : r.phase = 2) :
    stepKernel S prior score N tf Kc false r = (Limpl S Kc r.cur r).map (corrRec S r) := by
  have : stepKernel S prior score N tf Kc false r = corrImpl S Kc r := by
    simp only [stepKernel, kernelOfCountable_apply, stepFam, hr]
    simp
  rw [this]
  unfold corrImpl
  rw [kernelOfCountable_apply]
  exact drawThen_apply _ _ (measurable_corrRec S) r

/-- **Claim A for the concrete sampler** from the hypothesis `ClaimAHyp` on the corrector kernels. -/
theorem claimA_concrete (CA η aLoc : ℝ) (hA : ClaimAHyp prior score tf Kc CA η aLoc) (i : ℕ) (y : RecHist S i)
    (hy : y ∈ compCorr i) (hc : CertRec prior score (lastRec i y)) :
    ENNReal.ofReal (squaredHellinger (kap S prior score N tf Kc true i y) (kap S prior score N tf Kc false i y)) ≤
      ENNReal.ofReal aLoc + ENNReal.ofReal (CA / η) *
        (compChainN prior score N tf Kc).roundCost (scoreCost prior score) i y := by
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := by
    refine ⟨i - 1, ?_⟩
    by_contra h
    have : i = 0 := by omega
    subst this
    simp [compCorr] at hy
  set r := lastRec (i' + 1) y with hr
  obtain ⟨h2, hv, hcoarse, hbnd⟩ := hc
  have hP : kap S prior score N tf Kc true (i' + 1) y = (Lcomp S prior tf r.cur r).map (corrRec S r) := by
    rw [kap_succ_apply]; exact stepKernel_corr_apply prior score N tf Kc r h2
  have hQ : kap S prior score N tf Kc false (i' + 1) y = (Limpl S Kc r.cur r).map (corrRec S r) := by
    have : kap S prior score N tf Kc false (i' + 1) y = stepKernel S prior score N tf Kc false (lastRec (i' + 1) y) := rfl
    rw [this]; exact stepKernel_corr_apply_impl prior score N tf Kc r h2
  rw [sqH_congr hP hQ]
  have hA' := hA r.cur r.z r.sd hv hcoarse hbnd
  have hmap := squaredHellinger_map_le (Lcomp S prior tf r.cur r) (Limpl S Kc r.cur r) (corrRec S r)
    ((measurable_corrRec S).comp measurable_prodMk_left)
  refine (ENNReal.ofReal_le_ofReal hmap).trans ?_
  have e1 : Lcomp S prior tf r.cur r = tf.Tr (Item.start S r.cur) (Item.stop S r.cur, r.z) := rfl
  have e2 : Limpl S Kc r.cur r = Kc r.cur (r.z, r.sd) := rfl
  have e3 : (compChainN prior score N tf Kc).roundCost (scoreCost prior score) (i' + 1) y =
      ∫⁻ u in Set.Ioc (Item.start S r.cur) (Item.stop S r.cur),
        ∫⁻ w, scoreCost prior score u w ∂tf.Tr (Item.start S r.cur) (u, r.z) := by
    show ∫⁻ u in Set.Ioc (r.time) (r.time + r.len), ∫⁻ w, scoreCost prior score u w ∂tf.Tr r.time (u, r.z) = _
    rw [Rec.time_phase2 r h2, Rec.len_phase2 r h2]
    simp
  rw [e3]
  simpa only [e1, e2] using hA'

theorem kap_zero_apply_false (y : RecHist S 0) :
    kap S prior score N tf Kc false 0 y = (ProbabilityTheory.stdGaussian (Pt S)).map (initRec S) := by
  simp [kap, initKernel, Kernel.comap_apply]

/-- Almost surely the dummy coordinate is the default record. -/
theorem ae_zero_default : ∀ᵐ x ∂(compLaw prior score N tf Kc), rr x 0 = default := by
  have hmap := finiteHistoryLaw_map_frestrictLe₂ (X := fun _ : ℕ => Rec S) (mu0 S) (kap S prior score N tf Kc true)
    (Nat.zero_le (nMax S))
  rw [finiteHistoryLaw_zero] at hmap
  have hm : Measurable (frestrictLe₂ (π := fun _ : ℕ => Rec S) (Nat.zero_le (nMax S))) :=
    measurable_frestrictLe₂ _
  have hs : MeasurableSet {y : RecHist S 0 | y ⟨0, mem_Iic.2 le_rfl⟩ ≠ default} := by
    have : {y : RecHist S 0 | y ⟨0, mem_Iic.2 le_rfl⟩ ≠ default} = {y | y ⟨0, mem_Iic.2 le_rfl⟩ = default}ᶜ := rfl
    rw [this]
    exact (measurableSet_singleton (default : Rec S) |>.preimage
      (measurable_pi_apply (⟨0, mem_Iic.2 le_rfl⟩ : Finset.Iic 0))).compl
  rw [ae_iff]
  have h0 : (compLaw prior score N tf Kc) {x | ¬ rr x 0 = default} =
      ((compLaw prior score N tf Kc).map (frestrictLe₂ (π := fun _ : ℕ => Rec S) (Nat.zero_le (nMax S))))
        {y : RecHist S 0 | y ⟨0, mem_Iic.2 le_rfl⟩ ≠ default} := by
    rw [Measure.map_apply hm hs]
    congr 1
  rw [h0]
  show ((finiteHistoryLaw (X := fun _ : ℕ => Rec S) (mu0 S) (kap S prior score N tf Kc true) (nMax S)).map _) _ = 0
  rw [hmap, mu0, Measure.dirac_apply' _ hs]
  simp

/-- The histories that follow the rules of the loop. -/
def GoodSet : Set (RecHist S (nMax S)) :=
  {x | IsChain prior score N (nMax S) (rr x) ∧ rr x 0 = default}

theorem ae_goodSet : ∀ᵐ x ∂(compLaw prior score N tf Kc), x ∈ GoodSet prior score N := by
  filter_upwards [ae_isChain prior score N tf Kc, ae_zero_default prior score N tf Kc] with x h1 h2
  exact ⟨h1, h2⟩

theorem flagDec_rr {n : ℕ} (x : RecHist S n) {k : ℕ} (hk : k ≤ n) :
    flagDec k (frestrictLe₂ (π := fun _ : ℕ => Rec S) hk x) =
      (decide ((rr x k).halt ≠ 0) || (rr x k).exc) := by
  unfold flagDec
  rw [lastRec_restrict hk x]

theorem not_flag_rr {n : ℕ} (x : RecHist S n) {i : ℕ} (hi : i ≤ n)
    (h : frestrictLe₂ (π := fun _ : ℕ => Rec S) hi x ∉ flagS S i) :
    (rr x i).halt = 0 ∧ (rr x i).exc = false := by
  by_contra hc
  apply h
  rw [flagSet_iff]
  refine ⟨i, le_rfl, ?_⟩
  have := flagDec_rr x hi
  rw [frestrictLe₂_self'] at *
  rw [this]
  by_cases h1 : (rr x i).halt = 0
  · have h2 : (rr x i).exc = true := by
      by_contra h2
      exact hc ⟨h1, by simpa using h2⟩
    simp [h2]
  · simp [h1]

theorem certRec_of_good {εsc : ℝ} (L : ApproxLayer S prior score (Gr S).uMax εsc) {x : RecHist S (nMax S)}
    (hx : x ∈ GoodSet prior score N) {i : ℕ} (hi : i < nMax S) (hy : frestrictLe₂ (π := fun _ : ℕ => Rec S) hi.le x ∈ compCorr i)
    (hnf : frestrictLe₂ (π := fun _ : ℕ => Rec S) hi.le x ∉ flagS S i) :
    CertRec prior score (lastRec i (frestrictLe₂ (π := fun _ : ℕ => Rec S) hi.le x)) := by
  have hi0 : i ≠ 0 := by
    intro h; subst h; simp [compCorr] at hy
  have hcorr : (lastRec i (frestrictLe₂ (π := fun _ : ℕ => Rec S) hi.le x)).IsCorr := by
    simpa [compCorr, hi0] using hy
  rw [lastRec_restrict hi.le] at hcorr ⊢
  obtain ⟨h0, hexc⟩ := not_flag_rr x hi.le hnf
  have hr1 : (rr x 1).phase = 1 := by rw [hx.1.init]; rfl
  have hph : (rr x i).phase = 2 := by
    rcases hcorr with h | h
    · exact h
    · exact absurd h0 (halt_ne_of_phase3 prior score N hx.1 (Nat.one_le_iff_ne_zero.2 hi0) hi.le h)
  have h2 : 2 ≤ i := by
    by_contra hc
    have : i = 1 := by omega
    rw [this] at hph; omega
  exact certRec_of_chain prior score N L hx.1 h2 hi.le hph hexc

theorem corr_count_good (W : ℝ) (hW : ((Item.potential S).card : ℝ) ≤ W) {x : RecHist S (nMax S)}
    (hx : x ∈ GoodSet prior score N) :
    ((Finset.univ.filter (fun i : Fin (nMax S) =>
      frestrictLe₂ (π := fun _ : ℕ => Rec S) (Nat.le_of_lt i.isLt) x ∈ compCorr (i : ℕ) ∧
        frestrictLe₂ (π := fun _ : ℕ => Rec S) (Nat.le_of_lt i.isLt) x ∉ flagS S (i : ℕ))).card : ℝ) ≤ W := by
  refine le_trans ?_ hW
  have hcard : (Finset.univ.filter (fun i : Fin (nMax S) =>
      frestrictLe₂ (π := fun _ : ℕ => Rec S) (Nat.le_of_lt i.isLt) x ∈ compCorr (i : ℕ) ∧
        frestrictLe₂ (π := fun _ : ℕ => Rec S) (Nat.le_of_lt i.isLt) x ∉ flagS S (i : ℕ))).card ≤
      (Item.potential S).card := by
    refine le_trans ?_ hx.1.card_corr_le
    refine Finset.card_le_card_of_injOn (fun i : Fin (nMax S) => (i : ℕ)) ?_ ?_
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      obtain ⟨hy, hnf⟩ := hi
      have hi0 : (i : ℕ) ≠ 0 := by
        intro h; simp [compCorr, h] at hy
      have hcorr : (lastRec (i : ℕ) (frestrictLe₂ (π := fun _ : ℕ => Rec S) (Nat.le_of_lt i.isLt) x)).IsCorr := by
        simpa [compCorr, hi0] using hy
      rw [lastRec_restrict (Nat.le_of_lt i.isLt)] at hcorr
      obtain ⟨h0, -⟩ := not_flag_rr x (Nat.le_of_lt i.isLt) hnf
      have hph : (rr x i).phase = 2 := by
        rcases hcorr with h | h
        · exact h
        · exact absurd h0 (halt_ne_of_phase3 prior score N hx.1 (Nat.one_le_iff_ne_zero.2 hi0) (Nat.le_of_lt i.isLt) h)
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨Nat.one_le_iff_ne_zero.2 hi0, i.isLt⟩, hph⟩
    · intro i _ j _ hij
      exact Fin.ext hij
  exact_mod_cast hcard

theorem flag_sub_good {x : RecHist S (nMax S)} (hx : x ∈ GoodSet prior score N)
    (hf : x ∈ flagS S (nMax S)) : x ∈ ExcSet (nMax S) ∪ RejSet (nMax S) ∪ ExhSet (nMax S) := by
  rw [flagSet_iff] at hf
  obtain ⟨k, hk, hk'⟩ := hf
  rw [flagDec_rr] at hk'
  have hxk : x ⟨k, mem_Iic.2 hk⟩ = rr x k := by simp [rr, hk]
  by_cases hex : (rr x k).exc = true
  · left; left
    exact ⟨k, hk, by rw [hxk]; exact hex⟩
  · have hh : (rr x k).halt ≠ 0 := by
      by_contra h0
      simp [h0] at hk'
      exact hex hk'
    have hk0 : k ≠ 0 := by
      intro h
      subst h
      apply hh
      rw [hx.2]
      rfl
    have hle := halt_le_two hx.1 (Nat.one_le_iff_ne_zero.2 hk0) hk
    by_cases h2 : (rr x k).halt = 2
    · left; right
      exact ⟨k, hk, by rw [hxk]; exact h2⟩
    · right
      exact ⟨k, hk, by rw [hxk]; omega⟩

/-- **The four claims for the concrete sampler** (Claims A and B proved from the T5 layer and `ClaimAHyp`; the Claims C and D are
inputs, proved in `V3SamplerClaimC` and `V3SamplerClaimD`). -/
def mkClaims {εsc : ℝ} (L : ApproxLayer S prior score (Gr S).uMax εsc)
    (η ξ W W0 V0 n0 Lc CA aLoc εinit LC Cx : ℝ) (hA : ClaimAHyp prior score tf Kc CA η aLoc)
    (hinit : squaredHellinger (Channel.outputLaw prior (Gr S).uMin) (ProbabilityTheory.stdGaussian (Pt S)) ≤ εinit)
    (hW : ((Item.potential S).card : ℝ) ≤ W)
    (hC : (compLaw prior score N tf Kc).real (ExcSet (nMax S)) ≤ LC * εsc ^ 2 / η + ξ ^ 2 / (Cx * W))
    (Qg : RecHist S (nMax S) → ℝ) (hQg : Measurable Qg)
    (hrej : ∀ x : RecHist S (nMax S), IsChain prior score N (nMax S) (rr x) → rr x 0 = default → x ∈ RejSet (nMax S) →
      x ∈ ExcSet (nMax S))
    (hexh : ∀ x : RecHist S (nMax S), IsChain prior score N (nMax S) (rr x) → rr x 0 = default → x ∈ ExhSet (nMax S) →
      x ∉ ExcSet (nMax S) → (N : ℝ) < Qg x)
    (hW0 : W0 ≤ n0 * Lc)
    (hmom : ∫⁻ x, ENNReal.ofReal ((Qg x - W0) ^ 2) ∂(compLaw prior score N tf Kc) ≤ ENNReal.ofReal V0)
    (hV0 : 0 ≤ V0) (hV0' : V0 ≤ (n0 * Lc) ^ 2) :
    V3Claims (compChainN prior score N tf Kc) (kap S prior score N tf Kc false) (flagDec (S := S))
      (scoreCost prior score) η ξ εsc W (N : ℝ) W0 V0 n0 Lc CA aLoc εinit LC Cx where
  Cert i y := CertRec prior score (lastRec i y)
  measurable_φ := measurable_scoreCost prior score
  score_error u hu := by
    have := L.hass u hu.2
    simpa [scoreCost] using this
  init y := by
    have h0 : kap S prior score N tf Kc true 0 y = (Channel.outputLaw prior (Gr S).uMin).map (initRec S) :=
      kap_zero_apply prior score N tf Kc y
    have h1 : kap S prior score N tf Kc false 0 y = (ProbabilityTheory.stdGaussian (Pt S)).map (initRec S) :=
      kap_zero_apply_false prior score N tf Kc y
    rw [sqH_congr h0 h1]
    exact (squaredHellinger_map_le _ _ (initRec S) (measurable_initRec S)).trans hinit
  same_kernels i hi y hy := same_kernels_concrete prior score N tf Kc i hi y hy
  Good := GoodSet prior score N
  ae_good := ae_goodSet prior score N tf Kc
  claimB x hx i hi hy hnf := certRec_of_good prior score N L hx hi hy hnf
  claimA i y hy hc := claimA_concrete prior score N tf Kc CA η aLoc hA i y hy hc
  corr_count x hx := corr_count_good prior score N W hW hx
  Exc := ExcSet (nMax S)
  Rej := RejSet (nMax S)
  Exh := ExhSet (nMax S)
  Qgood := Qg
  measurable_Qgood := hQg
  flag_sub x hx hf := flag_sub_good prior score N hx hf
  claimC := hC
  rej_sub x hx h := hrej x hx.1 hx.2 h
  exh_sub x hx h h' := hexh x hx.1 hx.2 h h'
  W0_le := hW0
  V0_moment := hmom
  V0_nonneg := hV0
  V0_le := hV0'


end Builder

end SqrtDiffusion.Algorithm.V3Sampler
