import DiffusionLower.CurrentManuscript.WrappedCalibratedFinite
import DiffusionLower.CurrentManuscript.WrappedSharedAverage
import DiffusionLower.CurrentManuscript.WrappedLabelSignal
import DiffusionLower.CurrentManuscript.WrappedExposureCalibration
import DiffusionLower.CurrentManuscript.WrappedLogAdmissibility
import DiffusionLower.CurrentManuscript.WrappedRateCalibration
import DiffusionLower.CurrentManuscript.PreprocessingPointwiseGuarantees
import DiffusionLower.Revision20261203.PreprocessingWrappedGeometricScales

/-! Actual clean-data preprocessing lower bound on the informative current-logarithm branch. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter SqrtDiffusion
open scoped ENNReal NNReal BigOperators Topology
namespace DiffusionLower.CurrentManuscript
open Revision20261203 SquareRoot.ImportanceCutoff
set_option maxHeartbeats 2400000
private theorem wrapped_cloud_activation_spatial :
    ∃ L : ℝ,0≤L ∧ ∀ x y,|wrappedCloudActivation x-wrappedCloudActivation y|≤L*|x-y| := by
  obtain ⟨L,hL,hD⟩ := Dense.exists_bound_deriv_cutoff
  refine ⟨L,hL,fun x y => ?_⟩
  have G := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (f:=Dense.cutoff) (fun z _ => Dense.contDiff_cutoff.differentiable (by simp) z)
    (fun z _ => hD z) (mem_univ (1+y)) (mem_univ (1+x))
  simpa [wrappedCloudActivation,Real.norm_eq_abs,add_sub_add_left_eq_sub] using G

private theorem wrapped_finite_label_nonempty_others {l : ℕ} (h : 2≤l) :
    ∀ i : Fin l, Nonempty {j : Fin l // j≠i} := by
  intro i
  let a : Fin l := ⟨0,by omega⟩
  let b : Fin l := ⟨1,by omega⟩
  by_cases ha : a=i
  · refine ⟨⟨b,?_⟩⟩
    intro hb
    have H : b.val=a.val := congrArg Fin.val (hb.trans ha.symm)
    exact Nat.one_ne_zero H
  · exact ⟨⟨a,ha⟩⟩

private theorem wrapped_eventual_exp_large (c : ℝ) (hc : 0<c) (K : ℝ) :
    ∀ᶠ n : ℕ in atTop,K≤exp (c*n) :=
  (tendsto_exp_atTop.comp (((tendsto_const_mul_atTop_of_pos hc).2 tendsto_id).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ)))).eventually (eventually_ge_atTop K)

theorem current_wrapped_uniform_window :
    ∃ d₀ : ℕ, ∃ C c cpre c₃ : ℝ, 1≤C ∧ 0<c ∧ 0<cpre ∧ 0<c₃ ∧
      ∀ {Ω Λ S : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace S],
      ∀ d N, d₀≤d → ∀ (pre : OriginalPrep d N Ω S) (freshProg : OriginalFresh d N S Λ)
      (off : Measure Ω) (fresh : Measure Λ) [IsProbabilityMeasure off] [IsProbabilityMeasure fresh],
      ∀ eps risk : ℝ, 0<eps → eps≤1 → risk≤49/100 → ∀ q : ℝ≥0∞,
      (N:ℝ)≤exp (cpre*d) → currentScoreLog eps≤c₃*d →
      CurrentPointwiseGuarantees d N eps C pre freshProg .clean off fresh risk q →
      ENNReal.ofReal (c*sqrt ((d:ℝ)/currentScoreLog eps))≤q := by
  let β : ℝ := 1
  let ell := exp (2*β+4+log (2*π)/2)
  have hβ : 0<β := by norm_num [β]
  have hβ1 : β≤1 := le_rfl
  have hell : 0<ell := exp_pos _
  have hellLog : 2*β+4+log (2*π)/2≤log ell := by unfold ell; rw [log_exp]
  obtain ⟨v,T,hv,hT,hAllLocal⟩ := current_wrapped_finite_shared_average hell hβ
  have hv0 : 0<v := zero_lt_one.trans hv
  have hT0 : 0<T := zero_lt_one.trans hT
  let ζ := min 1 (1/(56*sqrt (2*T)))
  have hζ : 0<ζ := lt_min (by norm_num) (by positivity)
  have hζ1 : ζ≤1 := min_le_left _ _
  have hζBudget : 28*ζ*sqrt (2*T)≤1 := by
    have hh := min_le_right (1:ℝ) (1/(56*sqrt (2*T)))
    change ζ≤1/(56*sqrt (2*T)) at hh
    have h := (le_div_iff₀ (show 0<56*sqrt (2*T) by positivity)).1 hh
    nlinarith
  obtain ⟨Clocal,m₀,hClocal,hm₀,hLocalAll⟩ := hAllLocal ζ hζ hζ1
  obtain ⟨L,hL,hLip⟩ := wrapped_cloud_activation_spatial
  obtain ⟨C,hC,hEnvelope⟩ := wrapped_payload_scalar_envelope_exponential hell hv0
  obtain ⟨Cprior,hCprior,hPrior⟩ := wrapped_true_prior_uniform_moment hell hv0
  obtain ⟨K,hK,hScore⟩ := wrapped_true_book_spatial_uniform hell hv0
  obtain ⟨α₀,γ₀,hα₀,hα₁,hγ₀,hEarly⟩ := wrapped_label_oracle_scale_budgets hT hL hC hβ
  obtain ⟨D,hD,hWidth⟩ := current_wrapped_threshold_width hL hζ hζ1
  let s := wrappedGateGeometryRate T
  have hs : 0<s := wrapped_gate_geometry_rate_pos hT0
  let α := min α₀ (min (1/(1+Cprior)) ((1/(64*(1+2*T)))/(β/32)))
  have hα : 0<α := lt_min hα₀ (lt_min (by positivity) (by positivity))
  have hαsmall : α≤α₀ := min_le_left _ _
  have hα1 : α≤1 := hαsmall.trans hα₁
  have hαprior : Cprior*α≤1 := by
    have H : α≤1/(1+Cprior) := (min_le_right α₀ _).trans (min_le_left _ _)
    have h := (le_div_iff₀ (by positivity : 0<1+Cprior)).1 H
    nlinarith only [h,hα]
  have hαβ : β/32*α≤1/(64*(1+2*T)) := by
    have H : α≤(1/(64*(1+2*T)))/(β/32) := (min_le_right α₀ _).trans (min_le_right _ _)
    have h := (le_div_iff₀ (by positivity : 0<β/32)).1 H
    simpa only [mul_comm] using h
  let γ := min γ₀ (min (log (41/40:ℝ)) (min s (min (1/768) (s^2/16))))
  have hγ : 0<γ := lt_min hγ₀
    (lt_min (log_pos (by norm_num)) (lt_min hs (lt_min (by norm_num) (by positivity))))
  have hγ₀' : γ≤γ₀ := min_le_left _ _
  have hγpack : γ≤log (41/40:ℝ) := (min_le_right γ₀ _).trans (min_le_left _ _)
  have hγs : γ≤s := (min_le_right γ₀ _).trans ((min_le_right (log (41/40:ℝ)) _).trans (min_le_left _ _))
  have hγgeom : γ≤min (1/768) (s^2/16) := (min_le_right γ₀ _).trans
    ((min_le_right (log (41/40:ℝ)) _).trans (min_le_right s _))
  have hγsep : 2*γ≤1/384 := by linarith only [hγgeom.trans (min_le_left ..)]
  have hγgate : 2*γ≤s^2/8 := by linarith only [hγgeom.trans (min_le_right ..)]
  let V₀ := 2*(D+3)/s+Clocal
  have hV₀ : 0<V₀ := by unfold V₀; positivity
  let c := sqrt (α/128)/(1200*V₀)
  have hc : 0<c := by unfold c; positivity
  let cutoff := β*α/8192
  have hcut : 0<cutoff := by unfold cutoff; positivity
  let dR := fun d : ℕ => d/32
  let dM := fun d : ℕ => ⌊α*(dR d:ℝ)⌋₊
  have tR : Tendsto dR atTop atTop := Nat.tendsto_div_const_atTop (by norm_num)
  have tM : Tendsto dM atTop atTop := tendsto_nat_floor_atTop.comp
    (((tendsto_const_mul_atTop_of_pos hα).2 tendsto_id).comp (tendsto_natCast_atTop_atTop.comp tR))
  have e0 := current_wrapped_dimension_budget hα hα1 hCprior.le hαprior
  have e1 := tR.eventually hEarly
  have e2 := tR.eventually (wrapped_gate_geometry_eventual hT0)
  have e3 := tR.eventually (wrapped_global_labelCount_budgets hγ)
  have e4 := tR.eventually (wrapped_eventual_exp_large γ hγ 2000)
  have e5 := tR.eventually (wrapped_global_public_weight_budget hT0 hζ hβ hα hγs hαβ)
  have e6 := tM.eventually (eventually_ge_atTop m₀)
  have e7 := tM.eventually (wrapped_global_late_weight_budget hβ hL)
  have e8 := tM.eventually current_wrapped_payload_recognition_eventual
  have e9 := tM.eventually (wrapped_eventual_exp_large 2 (by norm_num) 2000)
  have e10 := tM.eventually (wrapped_eventual_exp_large (β/16) (by positivity) 2)
  have e11 := current_wrapped_exposure_budget hγ (by norm_num : (0:ℝ)<1/1000)
  have e12 := eventually_ge_atTop (64:ℕ)
  have e13 := current_wrapped_log_admissibility hα hβ
  have hEvt := e0.and (e1.and (e2.and (e3.and (e4.and (e5.and (e6.and
    (e7.and (e8.and (e9.and (e10.and (e11.and (e12.and e13))))))))))))
  obtain ⟨d₀,hd₀⟩ := eventually_atTop.1 hEvt
  refine ⟨d₀,1+K,c,γ/256,cutoff,by linarith,hc,by positivity,hcut,?_⟩
  intro Ω Λ S _ _ _ d N hd pre freshProg off fresh hOff hFresh eps risk he he1 hrisk q hPre hLog HG
  obtain ⟨hDim,hEarlyd,hu,hCard,hLarge,hWeight,hLocalM,hLated,hPay,hBlindLarge,hθLarge,hPreD,hBig,hLogD⟩ := hd₀ d hd
  let r := dR d
  let m := dM d
  let p := d-r-m
  change 0<r ∧ 0<m ∧ r+m+p=d ∧ (d:ℝ)/64≤r ∧ (r:ℝ)≤d/32 ∧
    α*(d:ℝ)/128≤m ∧ (m:ℝ)≤α*r ∧ Cprior*m≤r at hDim
  obtain ⟨hr,hm,hSum,hrLo,hrHi,hmLo,hmHi,hmBudget⟩ := hDim
  have hd2 : (2:ℝ)≤d := by exact_mod_cast (show 2≤d by omega)
  have hd0 : 0<(d:ℝ) := by linarith
  have hr0 : 0<(r:ℝ) := Nat.cast_pos.2 hr
  have hm0 : 0<(m:ℝ) := Nat.cast_pos.2 hm
  have hmle : (m:ℝ)≤r := hmHi.trans (mul_le_of_le_one_left hr0.le hα1)
  have hmd : (m:ℝ)≤d := hmle.trans (by linarith only [hrHi,hd0])
  have hLog' : log ((d:ℝ)/eps)≤β*m/32 := hLogD m eps hmLo he hLog
  have hLm : currentScoreLog eps≤m := by
    have hh := hLog
    dsimp [cutoff,β] at hh
    nlinarith only [hh,hmLo]
  have hLs0 : 0<currentScoreLog eps := by
    dsimp [currentScoreLog]
    linarith [log_nonpos he.le he1]
  obtain ⟨cmap,_hHalf,_hNorm,hSq,hDiam,hSep⟩ := wrapped_global_halfcube hγpack hr
  let l := wrappedGlobalLabelCount γ r
  let I := Fin l
  let _ : Nonempty I := ⟨⟨0,(by have h : 2≤l := hCard.1; omega)⟩⟩
  let _ : ∀ i : I, Nonempty {j : I // j≠i} := wrapped_finite_label_nonempty_others hCard.1
  have hCardl : Fintype.card I=l := Fintype.card_fin l
  let b := (r:ℝ)/4
  let R := sqrt (r:ℝ)
  let a := s*sqrt (r:ℝ)
  let hi := 2*a
  let U := currentScoreLog eps
  let k := (currentWrappedDyadicBand (β*m)).card
  let n := currentWrappedBandSizes β m
  let θ := exp (-(β/16)*m)
  let ρ := ζ*eps
  let B := D*sqrt U
  let rate := V₀*sqrt (U/(m:ℝ))
  let blind := 2*exp (-2*(m:ℝ))
  obtain ⟨hk,hNs,hRet,hLocal⟩ := hLocalAll m hLocalM
  have hn (i : Fin k) : 0<n i := (hNs i).1
  have hE (i : Fin k) := (hRet i).1
  have hH (i : Fin k) := (hRet i).2
  have hρ0 : 0<ρ := mul_pos hζ he
  have hρ1 : ρ≤1 := (mul_le_mul hζ1 he1 he.le (by norm_num)).trans_eq (by norm_num)
  have ha : 0≤a := by unfold a; positivity
  have ha1 : 1≤a := by linarith only [hu]
  have hInterval : a<hi := by unfold hi; linarith only [ha1]
  have hθpos : 0<θ := exp_pos _
  have hθ1 : θ≤1/2 := by
    have H' := inv_anti₀ (show (0:ℝ)<2 by norm_num) hθLarge
    rw [← exp_neg] at H'
    simpa only [θ,one_div,neg_mul] using H'
  have hBoundOff : 2*(N:ℝ)≤(1/1000)*(Fintype.card I:ℝ) := by
    rw [hCardl]
    exact (mul_le_mul_of_nonneg_left hPre (by norm_num)).trans hPreD
  have hvis (t : ℝ) (ht : 1/2≤t) (htT : t≤2*T) :
      sqrt t*(7*ρ)≤eps/4 ∧ (L/(1+t))*exp (-B^2/(2*(π/2)^2))≤ρ ∧
      R*((Fintype.card I:ℝ)*exp (-b/(4*(1+t))))≤ρ := by
    have ht0 : 0<t := by linarith
    refine ⟨current_wrapped_seven_gradient_reserve hT0 he.le ht0.le htT hζ.le hζBudget,?_,?_⟩
    · exact (mul_le_mul_of_nonneg_right (div_le_self hL (by linarith)) (exp_nonneg _)).trans
        (hWidth eps he he1)
    · have hh := hWeight m d eps t l hm0.le hmHi hd0 he hLog' ht0 htT hCard.2.2
      have hDen : eps/(d:ℝ)≤eps := div_le_self he.le (by linarith)
      have hHbound : R*((Fintype.card I:ℝ)*exp (-b/(4*(1+t))))≤ζ*(eps/(d:ℝ)) := by
        simpa only [b,R,hCardl] using hh
      exact hHbound.trans (mul_le_mul_of_nonneg_left hDen hζ.le)
  have haEarly (t : ℝ) (ht : 1/2≤t) (htT : t≤2*T) :
      let s₁ := Real.toNNReal (wrappedBridgeVariance v t)
      let Kexp := exp (C*m)
      (Fintype.card I:ℝ)*exp (-b/(4*(1+t)))≤1/4 ∧
      (∀ i j : I,j≠i→hi+1+a≤‖cmap j-cmap i‖/(4*(1+t))) ∧
      (1+2*(wrappedScalarUpper ell s₁)^m*(1+wrappedLogGradientUpper m ell s₁)≤Kexp) ∧
      sqrt t*(exp (-a^2/2)*Kexp*(1+L+R)+2*exp (-a^2/2)*Kexp^2*(1+L+R))≤eps/4 := by
    have hrle : r≤d := by exact_mod_cast (show (r:ℝ)≤d by linarith only [hrHi,hd0])
    have H := hEarlyd m d eps (by omega) (by omega) hrle
      (hmHi.trans (mul_le_mul_of_nonneg_right hαsmall hr0.le)) he hLog' t ht htT
    have hLcard : (l:ℝ)≤exp (γ₀*r) := hCard.2.2.trans (exp_le_exp.2
      (mul_le_mul_of_nonneg_right hγ₀' hr0.le))
    have hCardBound : (Fintype.card I:ℝ)*exp (-b/(4*(1+t)))≤1/4 := by
      rw [hCardl]
      exact (mul_le_mul_of_nonneg_right hLcard (exp_nonneg _)).trans H.1
    exact ⟨hCardBound,
      fun i j hij => wrapped_gate_geometry_gap hT0 hr0.le (by linarith) htT ha1 (hSep j i hij).2,
      hEnvelope m (by omega) t ht, H.2⟩
  have hVisAvg (t : ℝ) (ht : 1/2≤t) (htT : t≤2*T) (x : Euc m) :
      ENNReal.ofReal (2*(B+3)/(hi-a))+(k:ℝ≥0∞)⁻¹*∑ j,
        (retainedBookLaw (iidLaw (Measure.pi (fun _ : Fin m => wrappedPhaseLaw ell)) (n j))
          (originalWrappedRetentionEvent ell v T θ m (n j))) (currentWrappedPayloadBad ell v t ρ x)≤ENNReal.ofReal rate := by
    have hThreshold := current_wrapped_threshold_probability hm0 hmle
      (show 1≤U by dsimp [U,currentScoreLog]; linarith [log_nonpos he.le he1]) hD.le hs
    have hLocal' := hLocal he he1 hLm t ht htT x
    have hThreshold' : 2*(B+3)/(hi-a)≤(2*(D+3)/s)*sqrt (U/(m:ℝ)) := by
      simpa only [B,hi,a,show 2*(s*sqrt (r:ℝ))-s*sqrt r=s*sqrt r by ring] using hThreshold
    refine (add_le_add (ENNReal.ofReal_le_ofReal hThreshold') hLocal').trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    dsimp [rate,V₀,U]
    ring
  have hSig : ENNReal.ofReal (499/1000) ≤ (1/2)*
      ((1-ENNReal.ofReal ((Fintype.card I:ℝ)*exp (-b/96)))-
        (Fintype.card I:ℝ≥0∞)*ENNReal.ofReal (exp (-(a-1)^2/2)))*
      ENNReal.ofReal (1-(2/exp 1)^((m:ℝ)/2)) := by
    have H := current_wrapped_label_failure_bounds (s:=s) hγ hs hr0.le (by positivity)
      hCard.2.2 hγsep hγgate hu hLarge
    have h₁ : (Fintype.card I:ℝ)*exp (-b/96)≤1/2000 := by
      rw [hCardl,show -b/96= -(r:ℝ)/384 by unfold b; ring]
      exact H.1
    have h₂ := current_wrapped_target_mass_numeric h₁ H.2 hPay
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg l),ENNReal.ofReal_natCast] at h₂
    simpa only [hCardl,a] using h₂
  have hBlind : blind≤1/1000 := by
    have H : exp (-2*(m:ℝ))≤1/2000 := by
      rw [neg_mul,exp_neg,one_div]
      exact inv_anti₀ (by norm_num) hBlindLarge
    unfold blind
    linarith only [H]
  have hLate := hLated d eps R (by linarith) he (by
    apply (sqrt_le_left (show (0:ℝ)≤d from hd0.le)).2
    have H : 0≤(d:ℝ)-1 := by linarith
    nlinarith only [hrHi,hd2,mul_nonneg hd0.le H]) hLog'
  have hDimsScore : (r:ℝ)+m+b≤d := by unfold b; linarith only [hmle,hrHi,hd0]
  let Mprior := 4*log 2*r+2*b+Cprior*m
  have hMprior : 0≤Mprior := by dsimp [Mprior,b]; positivity [log_pos (by norm_num : (1:ℝ)<2)]
  have hPriorActual (books : I → WrappedPrivateBook m n) :
      (∫⁻x,ENNReal.ofReal (‖x‖^2) ∂wrappedPrivateTruePrior cmap n ell v books)≤ENNReal.ofReal Mprior := by
    let M := wrappedPrivateTruePrior cmap n ell v books
    have H := hPrior I r m k cmap n hn books b (fun i => (hSq i).le)
    have HI : Integrable (fun x : Euc (r+m) => ‖x‖^2) M :=
      (memLp_two_iff_integrable_sq_norm (by fun_prop :
        AEStronglyMeasurable (id : Euc (r+m) → Euc (r+m)) M)).1 H.1
    rw [← ofReal_integral_eq_lintegral_ofReal HI (Eventually.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal H.2
  have hMomentBudget : 2*Mprior+4*log 2*(r+m:ℕ)≤d := by
    simpa only [Mprior,b,show 2*((r:ℝ)/4)=(r:ℝ)/2 by ring] using
      current_wrapped_smoothing_moment_budget hrHi hmle hmBudget
  have hSp (books : I → WrappedPrivateBook m n)
      (hQ : ∀ i,1/2≤empiricalWrappedReal (wrappedPhaseCloud (books i).2.2) ell v 0) :=
    hScore I r m k (by omega : 1≤m) cmap n hn books hQ b (fun i => (hSq i).le)
      T eps hT0 he Finset.univ
  have hrate : 0<rate := by dsimp [rate,U]; positivity
  have hFinalRate : c*sqrt ((d:ℝ)/currentScoreLog eps)≤(1/200)/(6*rate) :=
    current_wrapped_rate_inversion hα hd0.le hm0 hLs0 hV₀ hmLo
  have hLocalConclusion : ENNReal.ofReal ((1/200)/(6*rate))≤q := by
    let Ap : OriginalPrep ((r+m)+p) N Ω S := hSum.symm ▸ pre
    let Fp : OriginalFresh ((r+m)+p) N S Λ := hSum.symm ▸ freshProg
    have HGp : CurrentPointwiseGuarantees ((r+m)+p) N eps (1+K) Ap Fp .clean off fresh risk q :=
      current_pointwise_reindex hSum pre freshProg .clean off fresh HG
    have H := current_pointwise_padded_guarantees (m:=r+m) (p:=p) (by omega)
      Ap Fp .clean off fresh he.le hK.le HGp
    have hExact := current_original_pad_exact_count Ap HGp.offline_exact
    have hdP : 1≤r+m+p := by rw [hSum]; omega
    have hScoreP : (r:ℝ)+m+b≤(r+m+p:ℕ) := by rw [hSum]; exact hDimsScore
    have hMomentP : 2*Mprior+4*log 2*(r+m:ℕ)≤(r+m+p:ℕ) := by rw [hSum]; exact hMomentBudget
    exact current_wrapped_actual_finite_original_pointwise (originalPadNativePrep Ap) (originalPadNativeFresh Fp)
      cmap n hk hn ((originalPadExtraData .clean p N).prod off) fresh
      (C:=C) (ρ:=ρ) (B:=B) (β:=β) (Cen:=b) (Cscore:=K) (P:=(N:ℝ≥0∞))
      hell hv0 hT0 he hC (sqrt_nonneg _) hL (div_pos hr0 (by norm_num)) hθpos.le hθ1 ha hLip
      (fun i j => hDiam j i) (fun i j hij => (hSep i j hij).1) hInterval ha1 (by unfold B; positivity)
      hρ0.le hρ1 hH hE hLate haEarly hvis hVisAvg (by norm_num) hrate (by unfold blind; positivity)
      (by norm_num) (current_wrapped_recognition_gap hrisk hBlind) le_rfl hellLog
      (fun i => (hNs i).2.2) hSig hBoundOff hExact hdP hScoreP hMprior hPriorActual hMomentP hSp hK.le H
  exact (ENNReal.ofReal_le_ofReal hFinalRate).trans hLocalConclusion

end DiffusionLower.CurrentManuscript
