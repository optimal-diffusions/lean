import DiffusionLower.Revision20261203.PreprocessingWrappedJointScalar

/-! The exact original full all-time (A.19) event is Borel, not merely
a sufficient finite-mesh subset used to estimate its probability. -/

open MeasureTheory ProbabilityTheory Real Set TopologicalSpace
open DiffusionLower.SquareRoot.ImportanceCutoff
open scoped ENNReal NNReal

namespace DiffusionLower.Revision20261203
noncomputable section
variable {m n : ℕ}
set_option maxHeartbeats 1500000

abbrev WrappedPositiveQuery (m : ℕ) := Set.Ioi (0:ℝ) × Euc m

def wrappedA19Envelope (ell v t : ℝ) (U : Fin n → Fin m → ℝ) (x : Euc m) : ℝ :=
  |empiricalWrappedReal (wrappedPhaseCloud U) ell v 0-1|+
    |wrappedPayloadRatioReal (wrappedPhaseCloud U) ell v t x-1|+
    sqrt t*‖fderiv ℝ (wrappedPayloadRatioReal (wrappedPhaseCloud U) ell v t) x‖

def originalWrappedRetentionEvent (ell v start threshold : ℝ) (m n : ℕ) :
    Set (Fin n → Fin m → ℝ) :=
  {U | ∀ t, start ≤ t → ∀ x, wrappedA19Envelope ell v t U x ≤ threshold}

theorem wrapped_empirical_real_pos {ell t : ℝ} (hL : 0 < ell) (ht : 0 < t)
    (hn : 0 < n) (p : Euc m) (U : Fin n → Fin m → ℝ) :
    0 < empiricalWrappedReal (wrappedPhaseCloud U) ell t p := by
  let s := Real.toNNReal t
  have heq : (s:ℝ)=t := Real.coe_toNNReal _ ht.le
  have hs : 0 < s := by exact_mod_cast heq ▸ ht
  rw [← heq,empirical_wrapped_average_real hL hs hn]
  apply mul_pos (inv_pos.2 (Nat.cast_pos.2 hn))
  exact Finset.sum_pos (fun i _ => wrappedWordReal_pos hL hs p (U i))
    (Finset.univ_nonempty_iff.mpr ⟨⟨0,hn⟩⟩)

theorem wrapped_empirical_measurable_at {ell t : ℝ} (hL : 0 < ell) (ht : 0 < t)
    (hn : 0 < n) (p : Euc m) :
    Measurable (fun U : Fin n → Fin m → ℝ => empiricalWrappedReal (wrappedPhaseCloud U) ell t p) := by
  let s := Real.toNNReal t
  have heq : (s:ℝ)=t := Real.coe_toNNReal _ ht.le
  have hs : 0 < s := by exact_mod_cast heq ▸ ht
  simp_rw [← heq]
  have H (U : Fin n → Fin m → ℝ) := empirical_wrapped_average_real hL hs (U:=wrappedPhaseCloud U) hn p
  simp_rw [H]
  exact measurable_const.mul (Finset.measurable_sum _ (fun i _ =>
    (wrappedWordReal_measurable ell s p).comp (measurable_pi_apply i)))

theorem wrappedA19Envelope_measurable_at {ell v t : ℝ} (hL : 0 < ell) (hv : 0 < v)
    (ht : 0 < t) (hn : 0 < n) (x : Euc m) :
    Measurable (fun U : Fin n → Fin m → ℝ => wrappedA19Envelope ell v t U x) := by
  let s := Real.toNNReal (wrappedBridgeVariance v t)
  let p := wrappedBridgeCenter v t x
  let W := wrappedWordReal ell s p
  let G := wrappedLogGradient ell s p
  let Z := fun U : Fin n → Fin m → ℝ => empiricalWrappedReal (wrappedPhaseCloud U) ell v 0
  have hZ := wrapped_empirical_measurable_at hL hv hn (0:Euc m)
  have hData := wrapped_empirical_measurable_at hL (wrappedBridgeVariance_pos hv ht) hn p
  have hD : Measurable (fun U : Fin n → Fin m → ℝ =>
      wrappedPayloadRatioReal (wrappedPhaseCloud U) ell v t x) := hData.div hZ
  have hG : Measurable (fun U : Fin n → Fin m → ℝ => weightedAverage W G n U) := by
    unfold weightedAverage
    exact (Finset.measurable_sum _ (fun i _ =>
      ((wrappedWordReal_measurable ell s p).comp (measurable_pi_apply i)).smul
      ((wrappedLogGradient_measurable ell s p).comp (measurable_pi_apply i)))).const_smul ((n:ℝ)⁻¹)
  have hN (U : Fin n → Fin m → ℝ) :
      ‖fderiv ℝ (wrappedPayloadRatioReal (wrappedPhaseCloud U) ell v t) x‖ =
        (v/(v+t))/Z U * ‖weightedAverage W G n U‖ :=
    wrapped_ratio_phaseDerivative_norm_exact hL hv ht hn U x (wrapped_empirical_real_pos hL hv hn _ U)
  unfold wrappedA19Envelope
  simp_rw [hN]
  have hZA := continuous_abs.measurable.comp (hZ.sub_const 1)
  have hDA := continuous_abs.measurable.comp (hD.sub_const 1)
  exact (hZA.add hDA).add (measurable_const.mul ((measurable_const.div hZ).mul hG.norm))

theorem wrappedA19Envelope_joint_continuous {ell v : ℝ} (hL : 0 < ell) (hv : 0 < v)
    (hn : 0 < n) (U : Fin n → Fin m → ℝ) :
    Continuous (fun q : WrappedPositiveQuery m => wrappedA19Envelope ell v q.1.1 U q.2) := by
  let T := fun q : WrappedPositiveQuery m => q.1.1
  let S := fun q : WrappedPositiveQuery m => wrappedBridgeVariance v (T q)
  let c := fun q : WrappedPositiveQuery m => v/(v+T q)
  let P := fun q : WrappedPositiveQuery m => wrappedBridgeCenter v (T q) q.2
  let Z := empiricalWrappedReal (wrappedPhaseCloud U) ell v 0
  have hZP : 0 < Z := wrapped_empirical_real_pos hL hv hn _ U
  have ht (q : WrappedPositiveQuery m) : 0 < T q := q.1.2
  have htC : Continuous T := continuous_subtype_val.comp continuous_fst
  have hS (q : WrappedPositiveQuery m) : 0 < S q := wrappedBridgeVariance_pos hv (ht q)
  have hSC : Continuous S :=
    (continuous_const.mul htC).div (continuous_const.add htC) (fun q => (add_pos hv (ht q)).ne')
  have hcC : Continuous c := continuous_const.div (continuous_const.add htC) (fun q => (add_pos hv (ht q)).ne')
  have hPC : Continuous P := hcC.smul continuous_snd
  let W (i : Fin n) (q : WrappedPositiveQuery m) := wrappedWordReal ell (Real.toNNReal (S q)) (P q) (U i)
  let G (i : Fin n) (q : WrappedPositiveQuery m) := wrappedLogGradient ell (Real.toNNReal (S q)) (P q) (U i)
  have hFac (i : Fin n) (j : Fin m) : Continuous (fun q : WrappedPositiveQuery m =>
      realWrappedGaussian ell (Real.toNNReal (S q)) (U i j-(P q) j)) := by
    have heval : Continuous (fun q : WrappedPositiveQuery m => (P q) j) :=
      (PiLp.proj (p:=2) (𝕜:=ℝ) (β:=fun _ : Fin m => ℝ) j).continuous.comp hPC
    exact (wrapped_k_joint_continuousOn hL).comp_continuous
      (hSC.prodMk (continuous_const.sub heval)) (fun q => hS q)
  have hDfac (i : Fin n) (j : Fin m) : Continuous (fun q : WrappedPositiveQuery m =>
      deriv (realWrappedGaussian ell (Real.toNNReal (S q))) (U i j-(P q) j)) := by
    have heval : Continuous (fun q : WrappedPositiveQuery m => (P q) j) :=
      (PiLp.proj (p:=2) (𝕜:=ℝ) (β:=fun _ : Fin m => ℝ) j).continuous.comp hPC
    exact (wrapped_k_deriv_joint_continuousOn hL).comp_continuous
      (hSC.prodMk (continuous_const.sub heval)) (fun q => hS q)
  have hPosK (q : WrappedPositiveQuery m) (y : ℝ) :
      0 < realWrappedGaussian ell (Real.toNNReal (S q)) y := by
    have hs : 0 < Real.toNNReal (S q) := by exact_mod_cast (Real.coe_toNNReal _ (hS q).le) ▸ hS q
    exact (wrappedScalarLower_pos hL hs).trans_le (wrappedScalarLower_le hL hs y)
  have hW (i : Fin n) : Continuous (W i) := by
    have heq (q : WrappedPositiveQuery m) : W i q =
        ∏ j, realWrappedGaussian ell (Real.toNNReal (S q)) (U i j-(P q) j) := by
      have hs : 0 < Real.toNNReal (S q) := by exact_mod_cast (Real.coe_toNNReal _ (hS q).le) ▸ hS q
      exact wrappedWordReal_as_product hL hs (P q) (U i)
    rw [show W i = _ from funext heq]
    exact continuous_finsetProd _ (fun j _ => hFac i j)
  have hG (i : Fin n) : Continuous (G i) := by
    unfold G wrappedLogGradient
    apply (PiLp.continuous_toLp 2 _).comp
    exact continuous_pi (fun j => (hDfac i j).neg.div (hFac i j) (fun q => (hPosK q _).ne'))
  have hRat (q : WrappedPositiveQuery m) :
      wrappedPayloadRatioReal (wrappedPhaseCloud U) ell v (T q) q.2 =
        ((n:ℝ)⁻¹*∑ i, W i q)/Z := by
    have hs : 0 < Real.toNNReal (S q) := by exact_mod_cast (Real.coe_toNNReal _ (hS q).le) ▸ hS q
    change empiricalWrappedReal (wrappedPhaseCloud U) ell (S q) (P q)/Z = _
    rw [← Real.coe_toNNReal _ (hS q).le,empirical_wrapped_average_real hL hs hn]
    rfl
  have hGrad (q : WrappedPositiveQuery m) :
      ‖fderiv ℝ (wrappedPayloadRatioReal (wrappedPhaseCloud U) ell v (T q)) q.2‖ =
        (c q/Z)*‖(n:ℝ)⁻¹ • ∑ i, W i q • G i q‖ :=
    wrapped_ratio_phaseDerivative_norm_exact hL hv (ht q) hn U q.2 hZP
  unfold wrappedA19Envelope
  change Continuous (fun q : WrappedPositiveQuery m =>
    |Z-1|+|wrappedPayloadRatioReal (wrappedPhaseCloud U) ell v (T q) q.2-1|+
      sqrt (T q)*‖fderiv ℝ (wrappedPayloadRatioReal (wrappedPhaseCloud U) ell v (T q)) q.2‖)
  simp_rw [hRat,hGrad]
  have hRC : Continuous (fun q : WrappedPositiveQuery m => ((n:ℝ)⁻¹*∑ i, W i q)/Z) :=
    (continuous_const.mul (continuous_finsetSum _ (fun i _ => hW i))).div_const _
  have hGC : Continuous (fun q : WrappedPositiveQuery m => (n:ℝ)⁻¹ • ∑ i, W i q • G i q) := by
    change Continuous ((n:ℝ)⁻¹ • (fun q : WrappedPositiveQuery m => ∑ i, W i q • G i q))
    have hsC : Continuous (fun q : WrappedPositiveQuery m => ∑ i, W i q • G i q) :=
      continuous_finsetSum Finset.univ (fun i _ => (hW i).smul (hG i))
    exact hsC.const_smul ((n:ℝ)⁻¹)
  exact (continuous_const.add (hRC.sub continuous_const).abs).add
    (htC.sqrt.mul ((hcC.div_const _).mul hGC.norm))

private theorem measurable_forall_dense_closed {X Q : Type*} [MeasurableSpace X] [TopologicalSpace Q]
    [SeparableSpace Q] (F : X → Q → ℝ) (hM : ∀ q, Measurable (fun x => F x q))
    (hC : ∀ x, Continuous (F x)) (b : ℝ) :
    MeasurableSet {x | ∀ q, F x q ≤ b} := by
  obtain ⟨D,hCount,hDense⟩ := TopologicalSpace.exists_countable_dense Q
  have hEq : {x | ∀ q, F x q ≤ b} = ⋂ q ∈ D, {x | F x q ≤ b} := by
    ext x
    constructor
    · intro H
      simp only [mem_iInter]
      exact fun q _ => H q
    · intro H
      simp only [mem_iInter] at H
      have hClosed : IsClosed {q | F x q ≤ b} := isClosed_le (hC x) continuous_const
      have hSub : closure D ⊆ {q | F x q ≤ b} :=
        closure_minimal (fun q hq => H q hq) hClosed
      rw [hDense.closure_eq] at hSub
      exact fun q => hSub (mem_univ q)
  rw [hEq]
  exact MeasurableSet.biInter hCount (fun q _ => measurableSet_le (hM q) measurable_const)

theorem originalWrappedRetentionEvent_measurable {ell v start threshold : ℝ}
    (hL : 0 < ell) (hv : 0 < v) (ht : 0 < start) (hn : 0 < n) :
    MeasurableSet (originalWrappedRetentionEvent ell v start threshold m n) := by
  let Q := Set.Ici start × Euc m
  let _ : SecondCountableTopology (Set.Ici start) := Subtype.secondCountableTopology _
  let _ : SecondCountableTopology (Euc m) := PiLp.secondCountableTopology (p:=2) (β:=fun _ : Fin m => ℝ)
  let _ : SecondCountableTopology Q := by
    change SecondCountableTopology (Set.Ici start × Euc m)
    infer_instance
  let hSep : SeparableSpace Q := SecondCountableTopology.to_separableSpace
  let j : Q → WrappedPositiveQuery m := fun q => (⟨q.1.1,ht.trans_le q.1.2⟩,q.2)
  let F (U : Fin n → Fin m → ℝ) (q : Q) := wrappedA19Envelope ell v q.1.1 U q.2
  have hj : Continuous j := (continuous_subtype_val.comp continuous_fst).subtype_mk
    (fun q => ht.trans_le q.1.2) |>.prodMk continuous_snd
  have hM (q : Q) : Measurable (fun U => F U q) :=
    wrappedA19Envelope_measurable_at hL hv (ht.trans_le q.1.2) hn q.2
  have hC (U : Fin n → Fin m → ℝ) : Continuous (F U) := by
    have hcomp := (wrappedA19Envelope_joint_continuous hL hv hn U).comp hj
    unfold F
    simpa [Function.comp_def,j] using hcomp
  have H := @measurable_forall_dense_closed (Fin n → Fin m → ℝ) Q inferInstance inferInstance
    hSep F hM hC threshold
  have hSet : originalWrappedRetentionEvent ell v start threshold m n = {U | ∀ q, F U q ≤ threshold} := by
    ext U
    change (∀ t, start ≤ t → ∀ x, wrappedA19Envelope ell v t U x ≤ threshold) ↔ (∀ q : Q, F U q ≤ threshold)
    exact ⟨fun H q => H q.1.1 q.1.2 q.2, fun H t ht' x => H (⟨t,ht'⟩,x)⟩
  exact hSet.symm ▸ H

theorem original_wrapped_retention_failure {ell eta v start gap : ℝ}
    (hL : 0 < ell) (he0 : 0 ≤ eta) (he1 : eta < 1)
    {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b)
    (hv : 0 < v) (hstart : 0 < start) (hg : 0 < gap)
    (hV : (a:ℝ)+(b:ℝ) < v)
    (hS : (a:ℝ)+(b:ℝ)+gap ≤ wrappedBridgeVariance v start)
    (hn : 0 < n) {N : ℕ} (hN : 0 < N)
    (hRes : (((wrappedScalarUpper ell a)^m+1)/sqrt (b:ℝ))*
      (sqrt (m:ℝ)*(ell/(N:ℝ))) ≤ eta/2) :
    let mu := Measure.pi (fun _ : Fin m => wrappedPhaseLaw ell)
    let B := (wrappedScalarUpper ell (a+b))^m
    (iidLaw mu n).real
      (originalWrappedRetentionEvent ell v start (eta+(2*eta+sqrt v*eta/sqrt gap)/(1-eta)) m n)ᶜ ≤
        ((N^m : ℕ):ℝ) * (2*exp (-((n:ℝ)*(eta/2))^2 /
          (2*(n:ℝ)*((‖B-0‖₊/2)^2:ℝ≥0)))) := by
  intro mu B
  have E : (originalWrappedRetentionEvent ell v start (eta+(2*eta+sqrt v*eta/sqrt gap)/(1-eta)) m n)ᶜ =
      {p | ∃ t, start ≤ t ∧ ∃ x,
        eta+(2*eta+sqrt v*eta/sqrt gap)/(1-eta) < wrappedA19Envelope ell v t p x} := by
    ext U
    simp only [originalWrappedRetentionEvent,mem_compl_iff,Set.mem_ofPred_eq]
    push Not
    rfl
  rw [E]
  exact actual_wrapped_A19_failure_probability hL he0 he1 ha hb hv hstart hg hV hS hn hN hRes

theorem original_wrapped_retention_normalizer {ell v start threshold : ℝ} (_ht : 0 ≤ start)
    (U : Fin n → Fin m → ℝ) (hU : U ∈ originalWrappedRetentionEvent ell v start threshold m n) :
    |empiricalWrappedReal (wrappedPhaseCloud U) ell v 0-1| ≤ threshold := by
  have H := hU start le_rfl 0
  unfold wrappedA19Envelope at H
  linarith [abs_nonneg (wrappedPayloadRatioReal (wrappedPhaseCloud U) ell v start 0-1),
    mul_nonneg (sqrt_nonneg start) (norm_nonneg (fderiv ℝ (wrappedPayloadRatioReal (wrappedPhaseCloud U) ell v start) 0))]

end
end DiffusionLower.Revision20261203
