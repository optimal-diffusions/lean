import DiffusionLower.Revision20261203.PreprocessingWrappedVisibilityScale

/-! Actual retained payload visibility at a prescribed query.
The compact-window error and fixed initial retention share one choice
of Gaussian variances, dimension, inverse tolerance, and size grid. -/

open Real Set MeasureTheory Filter
open DiffusionLower.SquareRoot.ImportanceCutoff
open scoped ENNReal NNReal Topology

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 3500000

theorem actual_A20_retained_on_joint_paper_scales {ell beta c₂ : ℝ}
    (hl : 0<ell) (hb : 0<beta) (hb1 : beta≤1) (hc : 0<c₂) (hc1 : c₂≤1) :
    ∃ v T C₀ C₁ : ℝ, 1<v ∧ 1<T ∧ 0≤C₀ ∧ 0<C₁ ∧
      ∀ᶠ m : ℕ in atTop, ∀ d eps : ℝ, 2≤d → (m:ℝ)≤d → 0<eps → eps≤1 →
        log (d/eps)≤beta*m/32 →
      ∀ t : ℝ, 1/2≤t → t≤2*T → ∀ x : Euc m,
        let L := C₀+4*log (d/eps)
        let w := C₁*(sqrt ((m:ℝ)*L)+L)
        let k := wrappedSizeCount (beta*m) w
        let n := fun i : Fin k => wrappedRoundedSize (beta*m) w i
        let E := fun i : Fin k => originalWrappedRetentionEvent ell v T
          (exp (-(beta/16)*m)) m (n i)
        (beta/(40*C₁))*sqrt ((m:ℝ)/L)≤(k:ℝ) ∧
        (k:ℝ)⁻¹*∑ i : Fin k, (retainedBookLaw
          (iidLaw (Measure.pi (fun _ : Fin m => wrappedPhaseLaw ell)) (n i)) (E i)).real
          (wrappedA20Bad ell v t (c₂/(d/eps)) x) ≤ d⁻¹^2+1/(k:ℝ) := by
  obtain ⟨v,T,hv,hT,hRet⟩ := actual_A19_uniform_retention_on_paper_scale ell hl hb
  have hv' : 0<v := by linarith
  have hT' : 0<T := by linarith
  let lo := Real.toNNReal (wrappedBridgeVariance v (1/2))
  let hi := Real.toNNReal (wrappedBridgeVariance v (2*T))
  have hLo : 0<lo := by
    exact Real.toNNReal_pos.2 (wrappedBridgeVariance_pos hv' (by norm_num))
  obtain ⟨A,Q,hA0,hQ0,hAQ⟩ := wrapped_compact_information_constants hl (hi:=hi) hLo
  let C := 128*(1+Q)/c₂
  have hC1 : 1≤C := (le_div_iff₀ hc).2 (by simp only [one_mul]; nlinarith only [hQ0,hc1])
  let C₀ := log C
  let C₁ := 4*(1+A)
  have hC₀ : 0≤C₀ := log_nonneg hC1
  have hC₁ : 0<C₁ := by unfold C₁; positivity
  refine ⟨v,T,C₀,C₁,hv,hT,hC₀,hC₁,?_⟩
  have hm1 : Tendsto (fun m : ℕ => beta*(m:ℝ)) atTop atTop :=
    ((tendsto_const_mul_atTop_of_pos hb).2 tendsto_id).comp tendsto_natCast_atTop_atTop
  have hm2 : Tendsto (fun m : ℕ => (beta/32)*(m:ℝ)) atTop atTop :=
    ((tendsto_const_mul_atTop_of_pos (by positivity : 0<beta/32)).2 tendsto_id).comp
      tendsto_natCast_atTop_atTop
  have hm3 : Tendsto (fun m : ℕ => (m:ℝ)/2) atTop atTop := by
    have H : Tendsto (fun m : ℕ => (1/2:ℝ)*(m:ℝ)) atTop atTop :=
      ((tendsto_const_mul_atTop_of_pos (by norm_num : 0<(1/2:ℝ))).2 tendsto_id).comp
        tendsto_natCast_atTop_atTop
    exact H.congr (fun m => by ring)
  filter_upwards [hRet,hm1.eventually (eventually_ge_atTop 1),
    hm2.eventually (eventually_ge_atTop (log (4/c₂))),
    hm3.eventually (eventually_ge_atTop C₀),eventually_ge_atTop (1:ℕ)]
    with m hR hBase hScale hShift hm d eps hd hmd he0 he1 hLog t ht0 ht1 x
  let z := d/eps
  let L := C₀+4*log z
  let w := C₁*(sqrt ((m:ℝ)*L)+L)
  let k := wrappedSizeCount (beta*m) w
  let n := fun i : Fin k => wrappedRoundedSize (beta*m) w i
  let θ := exp (-(beta/16)*m)
  let E := fun i : Fin k => originalWrappedRetentionEvent ell v T θ m (n i)
  let s := Real.toNNReal (wrappedBridgeVariance v t)
  have ht : 0<t := by linarith
  have hs : 0<s := Real.toNNReal_pos.2 (wrappedBridgeVariance_pos hv' ht)
  have hm0 : 0<m := by omega
  have hd0 : 0<d := by linarith
  have hdz : d≤z := (le_div_iff₀ he0).2
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left he1 hd0.le)
  have hz : 2≤z := hd.trans hdz
  have hz0 : 0<z := by linarith
  have hρ0 : 0<c₂/z := div_pos hc hz0
  have hρ1 : c₂/z≤1 :=
    (div_le_iff₀ hz0).2 (by simp only [one_mul]; linarith)
  have hL1 : 1≤L := by
    have H := one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num)
    have H' := log_le_log (show (0:ℝ)<2 by norm_num) hz
    unfold L
    norm_num at H
    linarith only [H,H',hC₀]
  have hLm : L≤m := by
    have hbM : beta*m≤(m:ℝ) := mul_le_of_le_one_left (Nat.cast_nonneg _) hb1
    change log z≤beta*m/32 at hLog
    change C₀≤(m:ℝ)/2 at hShift
    unfold L
    linarith only [hLog,hShift,hbM,Nat.cast_nonneg (α:=ℝ) m]
  have hw : 1≤w := by
    unfold w C₁
    calc
      _ ≤ 4*(1+A)*L := by
        have H := mul_le_mul_of_nonneg_left hL1 (show 0≤4*(1+A) by positivity)
        nlinarith only [H,hA0]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (sqrt_nonneg _)) (by positivity)
  have hk : 0<k := wrappedSizeCount_pos _ _
  have hComp := hAQ s ⟨Real.toNNReal_mono (wrappedBridgeVariance_mono_time hv' (by norm_num) ht0),
    Real.toNNReal_mono (wrappedBridgeVariance_mono_time hv' ht ht1)⟩
  have hθ : θ≤(c₂/z)/4 := by
    have H : log (4/c₂)+log z≤(beta/16)*m := by
      change log (4/c₂)≤(beta/32)*m at hScale
      linarith only [hScale,hLog]
    have H' : (4/c₂)*z≤exp ((beta/16)*m) := by
      have K := exp_le_exp.2 H
      rwa [exp_add,exp_log (by positivity : 0<4/c₂),exp_log hz0] at K
    have K := (inv_le_inv₀ (exp_pos _) (show 0<(4/c₂)*z by positivity)).2 H'
    unfold θ
    rw [neg_mul,exp_neg]
    convert K using 1
    field_simp [hc.ne',hz0.ne']
  let mu := Measure.pi (fun _ : Fin m => wrappedPhaseLaw ell)
  let _ : IsProbabilityMeasure (wrappedPhaseLaw ell) := wrappedPhaseLaw_probability hl
  let _ : IsProbabilityMeasure mu := by unfold mu; infer_instance
  have hn (i : Fin k) : 0<n i :=
    (wrapped_rounded_log_size (by positivity) (by linarith : 0≤w) i).1
  have hE (i : Fin k) : MeasurableSet (E i) :=
    originalWrappedRetentionEvent_measurable hl hv' hT' (hn i)
  have hMass (i : Fin k) : (1/2:ℝ≥0∞) ≤ iidLaw mu (n i) (E i) := by
    let P := iidLaw mu (n i)
    let _ : IsProbabilityMeasure P := by unfold P iidLaw; infer_instance
    have H := (wrapped_rounded_size_within_public_range hBase hw i).1
    have H' : exp (beta*m)≤(n i:ℝ) := by
      have V := exp_le_exp.2 H
      rwa [exp_log (Nat.cast_pos.2 (hn i))] at V
    have HM : P.real (E i)ᶜ≤exp (-(m:ℝ)) := hR (n i) H'
    have hOne : (1:ℝ)≤(m:ℝ) := by exact_mod_cast hm
    have hSmall : exp (-(m:ℝ))≤1/2 := by
      rw [exp_neg,one_div]
      apply (inv_le_inv₀ (exp_pos _) (by norm_num : (0:ℝ)<2)).2
      linarith only [add_one_le_exp (m:ℝ),hOne]
    rw [probReal_compl_eq_one_sub (hE i)] at HM
    have H₀ : (1/2:ℝ)≤P.real (E i) := by linarith only [HM,hSmall]
    have H₁ := ENNReal.ofReal_le_ofReal H₀
    rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _),
      ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2),ENNReal.ofReal_one,ENNReal.ofReal_ofNat] at H₁
    exact H₁
  change (beta/(40*C₁))*sqrt ((m:ℝ)/L)≤(k:ℝ) ∧
    (k:ℝ)⁻¹*∑ i : Fin k, (retainedBookLaw (iidLaw mu (n i)) (E i)).real
      (wrappedA20Bad ell v t (c₂/z) x) ≤ d⁻¹^2+1/(k:ℝ)
  refine ⟨wrapped_size_count_paper_rate hb hC₁ (Nat.cast_pos.2 hm0) (by linarith) hLm,?_⟩
  have hProof := actual_wrapped_A20_uniform_size hl hv' ht hρ0 hρ1
    (by positivity : 0≤beta*(m:ℝ)) hw hk x E hE
    (fun i U hU => (original_wrapped_retention_normalizer hT'.le U hU).trans hθ) hMass
  exact hProof.trans (add_le_add_left
    (wrapped_payload_A20_numeric_inverse_dimension_squared hm0 hl hs (by linarith) hmd
      he0 he1 hc hc1 hQ0 hComp.1 hComp.2) _)

end
end DiffusionLower.Revision20261203
