import DiffusionLower.CurrentManuscript.WrappedLocalProbability

/-! Actual high-noise retention and uniform literal dyadic sizes give the current local rate. -/

noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators NNReal ENNReal Topology
namespace DiffusionLower.CurrentManuscript
open Revision20261203 SquareRoot.ImportanceCutoff
set_option maxHeartbeats 2000000

theorem current_wrapped_local_shared_variances {ell β : ℝ} (hl : 0<ell) (hβ : 0<β) :
    ∃ v T : ℝ, 1<v ∧ 1<T ∧ ∀ ζ : ℝ, 0<ζ → ζ≤1 →
    ∃ C : ℝ, ∃ m₀ : ℕ, 0<C ∧ 1≤m₀ ∧
      ∀ m≥m₀,
      let indices := currentWrappedDyadicBand (β*m)
      let θ := exp (-(β/16)*m)
      let μ := Measure.pi (fun _ : Fin m => wrappedPhaseLaw ell)
      let E := fun j : ℕ => originalWrappedRetentionEvent ell v T θ m (2^j)
      0 < indices.card ∧
      (∀j∈indices,MeasurableSet (E j) ∧ (1/2:ℝ≥0∞) ≤ iidLaw μ (2^j) (E j)) ∧
      ∀ {esc : ℝ}, 0<esc → esc≤1 → currentScoreLog esc≤m →
      ∀ t,1/2≤t → t≤2*T → ∀ x : Euc m,
      (indices.card:ℝ)⁻¹*(∑j∈indices,(retainedBookLaw (iidLaw μ (2^j)) (E j)).real
        (currentWrappedPayloadBad ell v t (ζ*esc) x))≤C*sqrt (currentScoreLog esc/(m:ℝ)) := by
  obtain ⟨v,T,hv,hT,hRet⟩ := actual_A19_uniform_retention_on_paper_scale ell hl hβ
  refine ⟨v,T,hv,hT,?_⟩
  intro ζ hζ hζ1
  have hv0 : 0<v := by linarith
  have hT0 : 0<T := by linarith
  let lo := Real.toNNReal (wrappedBridgeVariance v (1/2))
  let hi := Real.toNNReal (wrappedBridgeVariance v (2*T))
  have hlo : 0<lo := Real.toNNReal_pos.mpr (wrappedBridgeVariance_pos hv0 (by norm_num))
  obtain ⟨C,hC,hComp⟩ := current_wrapped_compact_retained_sum hl (hi:=hi) hlo hζ hζ1
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp hRet
  obtain ⟨a,ha⟩ := exists_nat_ge (2*log 2/β)
  obtain ⟨b,hb⟩ := exists_nat_ge (16*log (4:ℝ)/β)
  let m₀ := max 1 (max n₀ (max a b))
  let Cfinal := C*(2*log 2/β)
  refine ⟨Cfinal,m₀,by dsimp [Cfinal]; positivity [log_pos (by norm_num : (1:ℝ)<2)],le_max_left _ _,?_⟩
  intro m hm indices θ μ E
  have hm1 : 1≤m := (le_max_left _ _).trans hm
  have hm0 : 0<m := by omega
  have hmR : 0<(m:ℝ) := Nat.cast_pos.mpr hm0
  have hnM : n₀≤m := (le_max_left _ _).trans ((le_max_right 1 _).trans hm)
  have haM : a≤m := (le_max_left _ _).trans ((le_max_right n₀ _).trans ((le_max_right 1 _).trans hm))
  have hbM : b≤m := (le_max_right _ _).trans ((le_max_right n₀ _).trans ((le_max_right 1 _).trans hm))
  have hbase : 2*log 2≤β*(m:ℝ) := by
    have hh := (div_le_iff₀ hβ).mp (ha.trans (Nat.cast_le.mpr haM))
    nlinarith
  have hθ : θ≤1/4 := by
    have hh := (div_le_iff₀ hβ).mp (hb.trans (Nat.cast_le.mpr hbM))
    have hlog : log (4:ℝ)≤(β/16)*(m:ℝ) := by nlinarith
    have he := exp_le_exp.mpr (neg_le_neg hlog)
    rw [exp_neg (log (4:ℝ)),exp_log (by norm_num : (0:ℝ)<4)] at he
    simpa only [θ,neg_mul,one_div] using he
  let _ : IsProbabilityMeasure (wrappedPhaseLaw ell) := wrappedPhaseLaw_probability hl
  let _ : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have hBand := currentWrappedDyadicBand_card hbase
  have hCard : 0<(indices.card:ℝ) := (div_pos (mul_pos hβ hmR) (by positivity [log_pos (by norm_num : (1:ℝ)<2)])).trans_le hBand
  have hMass (j : ℕ) (hj : j∈indices) : MeasurableSet (E j) ∧ (1/2:ℝ≥0∞) ≤ iidLaw μ (2^j) (E j) := by
    have hn : 0<(2:ℕ)^j := by positivity
    have he := originalWrappedRetentionEvent_measurable hl hv0 hT0 hn (m:=m) (threshold:=θ)
    have hSize := (currentWrappedDyadicBand_size (mul_nonneg hβ.le hmR.le) hj).1
    have hErr := hn₀ m hnM (2^j) (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using hSize)
    have hHalf : exp (-(m:ℝ))≤1/2 := by
      have hm1R : (1:ℝ)≤m := by exact_mod_cast hm1
      apply le_trans (exp_le_exp.mpr (show -(m:ℝ)≤-1 by linarith))
      rw [exp_neg,one_div]
      exact (inv_le_inv₀ (exp_pos 1) (by norm_num : (0:ℝ)<2)).mpr (by linarith [add_one_le_exp (1:ℝ)])
    have hsum := measureReal_add_measureReal_compl (μ:=iidLaw μ (2^j)) he
    have hMassR : (1/2:ℝ)≤(iidLaw μ (2^j)).real (E j) := by
      simp only [probReal_univ] at hsum
      linarith [hErr.trans hHalf]
    refine ⟨he,?_⟩
    have hh := ENNReal.ofReal_le_ofReal hMassR
    simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _),ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2),ENNReal.ofReal_one,ENNReal.ofReal_ofNat] using hh
  refine ⟨by exact_mod_cast hCard,hMass,?_⟩
  intro esc he he1 hLm t ht htT x
  have ht0 : 0<t := by linarith
  have hs : Real.toNNReal (wrappedBridgeVariance v t)∈Icc lo hi :=
    ⟨Real.toNNReal_mono (wrappedBridgeVariance_mono_time hv0 (by norm_num) ht),
      Real.toNNReal_mono (wrappedBridgeVariance_mono_time hv0 ht0 htT)⟩
  have hsum := hComp hm1 hv0 ht0 hs he he1 hLm x indices (currentWrappedDyadicBand_subset (β*m)) E
    (fun j hj => (hMass j hj).1)
    (fun j _ U hU => (original_wrapped_retention_normalizer hT0.le U hU).trans hθ)
    (fun j hj => (hMass j hj).2)
  have hL0 : 0≤currentScoreLog esc := by dsimp [currentScoreLog]; linarith [log_nonpos he.le he1]
  have hRoot : sqrt ((m:ℝ)*currentScoreLog esc)=(m:ℝ)*sqrt (currentScoreLog esc/(m:ℝ)) := by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (mul_nonneg hmR.le (sqrt_nonneg _))).mp
    rw [mul_pow,sq_sqrt (mul_nonneg hmR.le hL0),sq_sqrt (div_nonneg hL0 hmR.le)]
    field_simp
  have hRatio : (m:ℝ)/(indices.card:ℝ)≤2*log 2/β := by
    apply (div_le_div_iff₀ hCard hβ).mpr
    have hh := (div_le_iff₀ (by positivity [log_pos (by norm_num : (1:ℝ)<2)] : 0<2*log 2)).mp hBand
    nlinarith
  calc
    _ ≤ (indices.card:ℝ)⁻¹*(C*sqrt ((m:ℝ)*currentScoreLog esc)) :=
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hCard.le)
    _ = C*((m:ℝ)/(indices.card:ℝ))*sqrt (currentScoreLog esc/(m:ℝ)) := by rw [hRoot]; ring
    _ ≤ C*(2*log 2/β)*sqrt (currentScoreLog esc/(m:ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRatio hC.le) (sqrt_nonneg _)
    _ = _ := rfl

end DiffusionLower.CurrentManuscript
