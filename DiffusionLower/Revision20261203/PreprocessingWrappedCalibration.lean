import DiffusionLower.Revision20261203.PreprocessingWrappedRetentionBorel

/-! Purely numerical A.20 calibration and use of the exact original
retention law without replacing its retained event by a mesh event. -/

open MeasureTheory ProbabilityTheory Real Set
open DiffusionLower.SquareRoot.ImportanceCutoff
open scoped ENNReal NNReal

namespace DiffusionLower.Revision20261203
noncomputable section
variable {m n : ℕ}

theorem wrappedA20_outside_bound_of_exponent {m : ℕ} {ell rho w L d : ℝ} {s : ℝ≥0}
    (hL : 0 < ell) (hs : 0 < s) (hR0 : 0 < rho) (hR1 : rho ≤ 1) (hd : 0 ≤ d)
    (hLog : 0 ≤ L) (hw : 4*L ≤ w)
    (hQ : L ≤ (w/2)^2 / (2*(m:ℝ)*
      ((‖log (wrappedScalarUpper ell s)-log (wrappedScalarLower ell s)‖₊/2)^2:ℝ≥0)))
    (hSmall : 32*exp (-L) ≤ d*wrappedA20Tolerance m ell s rho) :
    wrappedA20OutsideBound m ell s rho w ≤ d := by
  let e := wrappedA20Tolerance m ell s rho
  change 32*exp (-L) ≤ d*e at hSmall
  let Q := (w/2)^2 / (2*(m:ℝ)*
    ((‖log (wrappedScalarUpper ell s)-log (wrappedScalarLower ell s)‖₊/2)^2:ℝ≥0))
  have hC : 1 ≤ 1+wrappedLogGradientUpper m ell s :=
    le_add_of_nonneg_right (wrappedLogGradientUpper_nonneg hL hs)
  have hE0 : 0 < e := by
    unfold e wrappedA20Tolerance
    exact div_pos hR0 (mul_pos (by norm_num) (by linarith))
  have hE1 : e ≤ 1 := by
    unfold e wrappedA20Tolerance
    exact (div_le_one (by positivity : 0 < 4*(1+wrappedLogGradientUpper m ell s))).2 (by linarith)
  have hNeg : -w/4 ≤ -L := by linarith
  have hG0 : exp (-w/4) ≤ d*e/32 :=
    (exp_le_exp.2 hNeg).trans ((le_div_iff₀ (by norm_num : (0:ℝ)<32)).2 (by linarith [hSmall]))
  have hG1 : exp (-w/2) ≤ exp (-w/4) := exp_le_exp.2 (by linarith)
  have hT : wrappedA20Tail m ell s w ≤ d*e/16 := by
    unfold wrappedA20Tail
    rw [neg_div]
    change 2*exp (-Q) ≤ _
    have hR : exp (-Q) ≤ exp (-L) := exp_le_exp.2 (by linarith)
    have hR' := mul_le_mul_of_nonneg_left hR (show (0:ℝ)≤2 by norm_num)
    linarith [hSmall]
  change 2*max (exp (-w/2)+wrappedA20Tail m ell s w/e)
    (2*((exp (-w/4)+2*wrappedA20Tail m ell s w)/e)) ≤ d
  have hDe : d*e ≤ d := mul_le_of_le_one_right hd hE1
  have hDlow : wrappedA20Tail m ell s w/e ≤ d/16 := by
    refine (div_le_div_of_nonneg_right hT hE0.le).trans_eq ?_
    field_simp
  have hHi : (exp (-w/4)+2*wrappedA20Tail m ell s w)/e ≤ 5*d/32 := by
    have hM : exp (-w/4)+2*wrappedA20Tail m ell s w ≤ 5*(d*e)/32 := by linarith
    refine (div_le_div_of_nonneg_right hM hE0.le).trans_eq ?_
    field_simp
  have h1 : exp (-w/2)+wrappedA20Tail m ell s w/e ≤ d/2 := by
    linarith [hG1.trans hG0]
  have h2 : 2*((exp (-w/4)+2*wrappedA20Tail m ell s w)/e) ≤ d/2 := by
    linarith
  linarith [max_le h1 h2]

theorem original_wrapped_retention_mass {ell eta v start gap theta : ℝ}
    (hL : 0 < ell) (he0 : 0 ≤ eta) (he1 : eta < 1)
    {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b)
    (hv : 0 < v) (hstart : 0 < start) (hg : 0 < gap)
    (hV : (a:ℝ)+(b:ℝ) < v)
    (hS : (a:ℝ)+(b:ℝ)+gap ≤ wrappedBridgeVariance v start)
    (hn : 0 < n) {N : ℕ} (hN : 0 < N)
    (hRes : (((wrappedScalarUpper ell a)^m+1)/sqrt (b:ℝ))*
      (sqrt (m:ℝ)*(ell/(N:ℝ))) ≤ eta/2)
    (hTheta : eta+(2*eta+sqrt v*eta/sqrt gap)/(1-eta) ≤ theta)
    (hProb : ((N^m : ℕ):ℝ) * (2*exp (-((n:ℝ)*(eta/2))^2 /
        (2*(n:ℝ)*((‖(wrappedScalarUpper ell (a+b))^m-0‖₊/2)^2:ℝ≥0)))) ≤ 1/2) :
    (1/2:ℝ≥0∞) ≤ iidLaw (Measure.pi (fun _ : Fin m => wrappedPhaseLaw ell)) n
      (originalWrappedRetentionEvent ell v start theta m n) := by
  let mu := Measure.pi (fun _ : Fin m => wrappedPhaseLaw ell)
  let _ : IsProbabilityMeasure (wrappedPhaseLaw ell) := wrappedPhaseLaw_probability hL
  let _ : IsProbabilityMeasure mu := by unfold mu; infer_instance
  let P := iidLaw mu n
  let theta0 := eta+(2*eta+sqrt v*eta/sqrt gap)/(1-eta)
  let E := originalWrappedRetentionEvent ell v start theta m n
  let E0 := originalWrappedRetentionEvent ell v start theta0 m n
  have hMeas : MeasurableSet E := originalWrappedRetentionEvent_measurable hL hv hstart hn
  have hSub : E0⊆E := by
    intro U hU t ht x
    exact (hU t ht x).trans hTheta
  have hF : P.real Eᶜ ≤ 1/2 :=
    (measureReal_mono (μ:=P) (compl_subset_compl.2 hSub)).trans
      ((original_wrapped_retention_failure hL he0 he1 ha hb hv hstart hg hV hS hn hN hRes).trans hProb)
  rw [probReal_compl_eq_one_sub hMeas] at hF
  have hMass : (1/2:ℝ) ≤ P.real E := by linarith
  have H := ENNReal.ofReal_le_ofReal hMass
  change _ ≤ P E
  rwa [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _),ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2),
    ENNReal.ofReal_one,ENNReal.ofReal_ofNat] at H

theorem wrapped_information_logRange_pos {ell : ℝ} (hL : 0 < ell) {s : ℝ≥0} (hs : 0 < s) :
    0 < log (wrappedScalarUpper ell s)-log (wrappedScalarLower ell s) := by
  apply sub_pos.2
  apply log_lt_log (wrappedScalarLower_pos hL hs)
  unfold wrappedScalarUpper wrappedScalarLower
  let c := (sqrt (2*π*(s:ℝ)))⁻¹
  have hc : 0 ≤ c := by unfold c; positivity
  have he : exp (-ell^2/(2*(s:ℝ))) ≤ 1 := exp_le_one_iff.2
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  change ell*(c*exp (-ell^2/(2*(s:ℝ)))) < 1+2*(ell*c)
  have hE := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hc he) hL.le
  linarith [mul_nonneg hL.le hc]

theorem wrappedA20_paper_window_of_range {m : ℕ} (hm : 0 < m)
    {ell rho L A d : ℝ} {s : ℝ≥0} (hL : 0 < ell) (hs : 0 < s) (hR0 : 0 < rho) (hR1 : rho ≤ 1)
    (hLog : 0 ≤ L) (hd : 0 ≤ d)
    (hA : log (wrappedScalarUpper ell s)-log (wrappedScalarLower ell s) ≤ A)
    (hSmall : 32*exp (-L) ≤ d*wrappedA20Tolerance m ell s rho) :
    wrappedA20OutsideBound m ell s rho (4*(1+A)*(sqrt ((m:ℝ)*L)+L)) ≤ d := by
  let R := log (wrappedScalarUpper ell s)-log (wrappedScalarLower ell s)
  let w := 4*(1+A)*(sqrt ((m:ℝ)*L)+L)
  have hR : 0 < R := wrapped_information_logRange_pos hL hs
  have hA0 : 0 ≤ A := hR.le.trans hA
  have hP : 0 ≤ (m:ℝ)*L := mul_nonneg (Nat.cast_nonneg _) hLog
  have hK : 4*L ≤ w := by
    unfold w
    have H : 4*(1+A)*L ≤ 4*(1+A)*(sqrt ((m:ℝ)*L)+L) :=
      mul_le_mul_of_nonneg_left (by linarith [sqrt_nonneg ((m:ℝ)*L)]) (by positivity)
    exact (by nlinarith [mul_nonneg hA0 hLog] : 4*L≤4*(1+A)*L).trans H
  have hW : R*sqrt ((m:ℝ)*L) ≤ w/2 := by
    unfold w
    have hA' : R ≤ 2*(1+A) := by linarith
    calc
      _ ≤ (2*(1+A))*sqrt ((m:ℝ)*L) :=
        mul_le_mul_of_nonneg_right hA' (sqrt_nonneg _)
      _ ≤ (2*(1+A))*(sqrt ((m:ℝ)*L)+L) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  have hSqr := (sq_le_sq₀ (mul_nonneg hR.le (sqrt_nonneg _))
      (by unfold w; positivity)).2 hW
  rw [mul_pow,sq_sqrt hP] at hSqr
  have hQ : L ≤ (w/2)^2 / (2*(m:ℝ)*
      ((‖log (wrappedScalarUpper ell s)-log (wrappedScalarLower ell s)‖₊/2)^2:ℝ≥0)) := by
    change L ≤ (w/2)^2 / (2*(m:ℝ)*((‖R‖₊/2)^2:ℝ≥0))
    rw [NNReal.coe_pow,NNReal.coe_div,NNReal.coe_ofNat,coe_nnnorm,Real.norm_of_nonneg hR.le]
    apply (le_div_iff₀ (by positivity : 0 < 2*(m:ℝ)*(R/2)^2)).2
    have G : L*(2*(m:ℝ)*(R/2)^2) ≤ R^2*((m:ℝ)*L) := by
      have H : 0 ≤ R^2*((m:ℝ)*L) := mul_nonneg (sq_nonneg _) hP
      linarith only [H,show L*(2*(m:ℝ)*(R/2)^2)=R^2*((m:ℝ)*L)/2 by ring]
    exact G.trans hSqr
  exact wrappedA20_outside_bound_of_exponent hL hs hR0 hR1 hd hLog hK hQ hSmall

theorem actual_wrapped_A20_with_original_retention {ell v t start gap theta eta rho base w : ℝ}
    (hL : 0 < ell) (hv : 0 < v) (ht : 0 < t) (hstart : 0 < start)
    (hg : 0 < gap) (heta0 : 0 ≤ eta) (heta1 : eta < 1)
    (hR0 : 0 < rho) (hR1 : rho ≤ 1) (hbase : 0 ≤ base) (hw : 1 ≤ w)
    {k N : ℕ} (hk : 0 < k) (hN : 0 < N)
    {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b)
    (hV : (a:ℝ)+(b:ℝ) < v)
    (hS : (a:ℝ)+(b:ℝ)+gap ≤ wrappedBridgeVariance v start)
    (hRes : (((wrappedScalarUpper ell a)^m+1)/sqrt (b:ℝ))*
      (sqrt (m:ℝ)*(ell/(N:ℝ))) ≤ eta/2)
    (hTheta : eta+(2*eta+sqrt v*eta/sqrt gap)/(1-eta) ≤ theta)
    (hFloor : theta ≤ rho/4)
    (hProb : ∀ i : Fin k, ((N^m : ℕ):ℝ) * (2*exp (-((wrappedRoundedSize base w i:ℝ)*(eta/2))^2 /
        (2*(wrappedRoundedSize base w i:ℝ)*((‖(wrappedScalarUpper ell (a+b))^m-0‖₊/2)^2:ℝ≥0)))) ≤ 1/2)
    (x : Euc m) :
    (k:ℝ)⁻¹*∑ i : Fin k, (retainedBookLaw
      (iidLaw (Measure.pi (fun _ : Fin m => wrappedPhaseLaw ell)) (wrappedRoundedSize base w i))
      (originalWrappedRetentionEvent ell v start theta m (wrappedRoundedSize base w i))).real
      (wrappedA20Bad ell v t rho x) ≤
      wrappedA20OutsideBound m ell (Real.toNNReal (wrappedBridgeVariance v t)) rho w+1/(k:ℝ) := by
  let E (i : Fin k) := originalWrappedRetentionEvent ell v start theta m (wrappedRoundedSize base w i)
  have hn (i : Fin k) : 0 < wrappedRoundedSize base w i :=
    (wrapped_rounded_log_size hbase (by linarith) i).1
  apply actual_wrapped_A20_uniform_size hL hv ht hR0 hR1 hbase hw hk x E
  · exact fun i => originalWrappedRetentionEvent_measurable hL hv hstart (hn i)
  · intro i U hU
    exact (original_wrapped_retention_normalizer hstart.le U hU).trans hFloor
  · exact fun i => original_wrapped_retention_mass hL heta0 heta1 ha hb hv hstart hg hV hS
      (hn i) hN hRes hTheta (hProb i)

end
end DiffusionLower.Revision20261203
