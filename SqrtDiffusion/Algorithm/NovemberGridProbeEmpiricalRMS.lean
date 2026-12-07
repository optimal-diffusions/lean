import SqrtDiffusion.Tests.RootMeanSquare
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Probability.Moments.Basic

/-! With independent repetitions, linear growth of one-sample moments up to
order k implies an empirical RMS of order sqrt(k), not k. Truncate at the
maximum scale, apply the tail integral to the clipped exponential moment,
and use the product law for the empirical mean. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section

namespace SqrtDiffusion.Tests

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem exp_mgf_le_five_of_tail (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (hY : Measurable Y) (hY₀ : ∀ x, 0 ≤ Y x)
    (cap lam : ℝ) (hcap : ∀ x, Y x ≤ cap) (hlam : 0 < lam)
    (htail : ∀ t > 0, μ {x | t < Y x} ≤ ENNReal.ofReal (4*Real.exp (-(2*lam)*t))) :
    mgf Y μ lam ≤ 5 := by
  let g (t : ℝ) := lam*Real.exp (lam*t)
  have hg : Continuous g := by unfold g; fun_prop
  have hInt : Integrable (fun x => Real.exp (lam*Y x)) μ := by
    refine (integrable_const (Real.exp (lam*cap))).mono' (hY.const_mul lam).exp.aestronglyMeasurable ?_
    exact ae_of_all _ (fun x => by rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; gcongr; apply hcap)
  have hCake := lintegral_comp_eq_lintegral_meas_lt_mul μ (ae_of_all _ hY₀) hY.aemeasurable
    (g := g) (fun t _ => hg.intervalIntegrable _ _) (ae_of_all _ (fun _ => by unfold g; positivity))
  have hFund (y : ℝ) : (∫ t in 0..y, g t) = Real.exp (lam*y)-1 := by
    have hd (x : ℝ) : HasDerivAt (fun t => Real.exp (lam*t)) (g x) x := by
      convert (hasDerivAt_id x |>.const_mul lam).exp using 1 <;> simp [g,mul_comm]
    simpa only [mul_zero,Real.exp_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hd x) (hg.intervalIntegrable 0 y)
  simp_rw [hFund] at hCake
  have hFloor : ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (4*lam*Real.exp (-lam*t)) = ENNReal.ofReal 4 := by
    have hi := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0).const_mul (4*lam)
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun _ => by positivity)),
      integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0, mul_zero, Real.exp_zero]
    congr 1
    field_simp
  have hf : (∫⁻ x, ENNReal.ofReal (Real.exp (lam*Y x)-1) ∂μ) ≤ ENNReal.ofReal 4 := by
    rw [hCake,← hFloor]
    apply lintegral_mono_ae
    apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro t ht
    calc
      _ ≤ ENNReal.ofReal (4*Real.exp (-(2*lam)*t))*ENNReal.ofReal (g t) :=
        mul_le_mul' (htail t ht) le_rfl
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        unfold g
        calc
          _ = 4*lam*(Real.exp (-(2*lam)*t)*Real.exp (lam*t)) := by ring
          _ = _ := by rw [← Real.exp_add]; congr 2; ring
  have he : ENNReal.ofReal (∫ x, (Real.exp (lam*Y x)-1) ∂μ) =
      ∫⁻ x, ENNReal.ofReal (Real.exp (lam*Y x)-1) ∂μ := by
    simpa only [Pi.sub_apply] using ofReal_integral_eq_lintegral_ofReal
      (hInt.sub (integrable_const 1))
      (ae_of_all _ (fun x => sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hlam.le (hY₀ x)))))
  rw [← he] at hf
  have hb := (ENNReal.ofReal_le_ofReal_iff (by norm_num : 0 ≤ (4:ℝ))).1 hf
  rw [integral_sub hInt (integrable_const 1), integral_const, probReal_univ, one_smul] at hb
  unfold mgf
  linarith only [hb]

/-- From a bounded-range tail and a separate maximum-event tail, an
independent bank has RMS order `sqrt(cap)`. No upper bound on the number
of probes is needed for this finite estimate. -/
theorem empiricalRMS_tail_of_exp_tail_up_to
    (μ : Measure Ω) [IsProbabilityMeasure μ] {q : ℕ} (hq : 0 < q)
    (X : Ω → ℝ) (hX : Measurable X) (hX₀ : ∀ x, 0 ≤ X x)
    {cap lam : ℝ} (hcap : 0 ≤ cap) (hlam : 0 < lam)
    (ε : ℝ≥0∞)
    (htail : ∀ t ∈ Ioc 0 cap, μ {x | t < X x} ≤ ENNReal.ofReal (4*Real.exp (-(2*lam)*t)))
    (hmax : μ {x | cap < X x} ≤ ε) :
    let C := (Real.log 5+1)/lam
    (Measure.pi (fun _ : Fin q => μ))
      {b | Real.sqrt (cap*C) < Real.sqrt ((q : ℝ)⁻¹ * ∑ i, (X (b i))^2)} ≤
      (q : ℝ≥0∞)*ε + ENNReal.ofReal (Real.exp (-(q:ℝ))) := by
  dsimp only
  let C := (Real.log 5+1)/lam
  let P := Measure.pi (fun _ : Fin q => μ)
  let Y (x : Ω) := min (X x) cap
  let Yi (i : Fin q) (b : Fin q → Ω) := Y (b i)
  let S : (Fin q → Ω) → ℝ := ∑ i, Yi i
  have hY : Measurable Y := hX.min measurable_const
  have hY₀ (x : Ω) : 0 ≤ Y x := le_min (hX₀ x) hcap
  have hYcap (x : Ω) : Y x ≤ cap := min_le_right _ _
  have hYtail (t : ℝ) (ht : 0 < t) : μ {x | t < Y x} ≤
      ENNReal.ofReal (4*Real.exp (-(2*lam)*t)) := by
    by_cases htc : t ≤ cap
    · exact (measure_mono (fun x hx => hx.trans_le (min_le_left (X x) cap))).trans (htail t ⟨ht,htc⟩)
    · have he : {x | t < Y x} = ∅ := by
        ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; exact fun h => htc (h.le.trans (hYcap x))
      rw [he,measure_empty]; positivity
  have hMg := exp_mgf_le_five_of_tail μ Y hY hY₀ cap lam hYcap hlam hYtail
  have hYi (i : Fin q) : Measurable (Yi i) := hY.comp (measurable_pi_apply i)
  have hi : iIndepFun Yi P := iIndepFun_pi (X := fun _ => Y) (fun _ => hY.aemeasurable)
  have hInt (i : Fin q) : Integrable (fun b => Real.exp (lam*Yi i b)) P := by
    refine (integrable_const (Real.exp (lam*cap))).mono' ((hYi i).const_mul lam).exp.aestronglyMeasurable ?_
    exact ae_of_all _ (fun x => by rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; gcongr; apply hYcap)
  have hMgSum : mgf S P lam ≤ (5:ℝ)^q := by
    rw [show S = ∑ i, Yi i from rfl, hi.mgf_sum hYi Finset.univ]
    have hE (i : Fin q) : mgf (Yi i) P lam = mgf Y μ lam := by
      unfold mgf
      have hh := integral_map (μ := P) (measurable_pi_apply i).aemeasurable
        ((hY.const_mul lam).exp.aestronglyMeasurable)
      rw [(measurePreserving_eval (fun _ : Fin q => μ) i).map_eq] at hh
      exact hh.symm
    calc
      _ ≤ ∏ _ : Fin q, (5:ℝ) := Finset.prod_le_prod₀ (fun _ _ => mgf_nonneg)
        (fun i _ => (hE i).trans_le hMg)
      _ = _ := by simp
  have hR : P {b | (q:ℝ)*C ≤ S b} ≤ ENNReal.ofReal (Real.exp (-(q:ℝ))) := by
    have hiS := hi.integrable_exp_mul_sum hYi (s := Finset.univ) (fun i _ => hInt i)
    have hm := measure_ge_le_exp_mul_mgf (μ := P) (X := S) (t := lam) ((q:ℝ)*C) hlam.le hiS
    have hb : Real.exp (-(lam*((q:ℝ)*C)))*(5:ℝ)^q = Real.exp (-(q:ℝ)) := by
      rw [← Real.exp_log (by norm_num : (0:ℝ) < 5), ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      unfold C
      field_simp
      ring
    have hr : P.real {b | (q:ℝ)*C ≤ S b} ≤ Real.exp (-(q:ℝ)) := by
      refine hm.trans ?_
      rw [← hb]
      have hEq : -(lam*((q:ℝ)*C)) = -lam*((q:ℝ)*C) := by ring
      rw [hEq]
      exact mul_le_mul_of_nonneg_left hMgSum (Real.exp_nonneg _)
    have hr' := ENNReal.ofReal_le_ofReal hr
    rwa [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at hr'
  let U : Set (Fin q → Ω) := {b | ∃ i, cap < X (b i)}
  have hU : P U ≤ (q:ℝ≥0∞)*ε := by
    rw [show U = ⋃ i : Fin q, (fun b : Fin q → Ω => b i) ⁻¹' {x | cap < X x} by ext b; simp [U]]
    refine (measure_iUnion_le _).trans ?_
    rw [tsum_fintype]
    calc
      _ ≤ ∑ _ : Fin q, ε := Finset.sum_le_sum (fun i _ => by
        rw [← Measure.map_apply (measurable_pi_apply i) (measurableSet_lt measurable_const hX),
          (measurePreserving_eval (fun _ : Fin q => μ) i).map_eq]
        exact hmax)
      _ = _ := by simp [nsmul_eq_mul]
  have hh : {b : Fin q → Ω | Real.sqrt (cap*C) <
      Real.sqrt ((q:ℝ)⁻¹ * ∑ i, (X (b i))^2)} ⊆ U ∪ {b | (q:ℝ)*C ≤ S b} := by
    intro b hv
    by_cases hx : b ∈ U
    · exact Or.inl hx
    · apply Or.inr
      by_contra! hs
      have hxb (i : Fin q) : X (b i) ≤ cap := le_of_not_gt (fun h => hx ⟨i,h⟩)
      have hE (i : Fin q) : Y (b i) = X (b i) := min_eq_left (hxb i)
      have hSum : (∑ i, (X (b i))^2) ≤ cap * S b := by
        simp only [S, Finset.sum_apply, Finset.mul_sum, Yi, hE]
        exact Finset.sum_le_sum fun i _ => by
          simpa only [pow_two] using mul_le_mul_of_nonneg_right (hxb i) (hX₀ (b i))
      have hq₀ : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
      have h := mul_le_mul_of_nonneg_left hSum (inv_nonneg.mpr hq₀.le)
      change ¬ (q:ℝ)*C ≤ S b at hs
      have hb : (q:ℝ)⁻¹*(cap*S b) ≤ cap*C := by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left ((inv_mul_le_iff₀ hq₀).2 (lt_of_not_ge hs).le) hcap
      exact (not_lt_of_ge (Real.sqrt_le_sqrt (h.trans hb))) hv
  exact (measure_mono hh).trans ((measure_union_le _ _).trans (add_le_add hU hR))

/-- Real-order (L^p) bounds through (k), linear in (p), give the
independent RMS tail at order (sqrt k). The only probe-count factor is
on the maximum-event tail, not on the empirical-mean tail. -/
theorem empiricalRMS_tail_of_linear_lp {F : Type*} [NormedAddCommGroup F]
    [MeasurableSpace F] [BorelSpace F]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {q : ℕ} (hq : 0 < q)
    (f : Ω → F) (hf : Measurable f) {k B : ℝ} (hk : 2 ≤ k) (hB : 0 < B)
    (hLp : ∀ p ∈ Icc 2 k, eLpNorm f (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (B*p)) :
    let C := (Real.log 5+1)/(Real.log 2/4)
    (Measure.pi (fun _ : Fin q => μ))
      {b | B*Real.sqrt (2*k*C) <
        rootMeanSquare q (fun j (v : Fin q → Ω) => f (v j)) b} ≤
      (q:ℝ≥0∞)*ENNReal.ofReal ((1/2:ℝ)^k)+ENNReal.ofReal (Real.exp (-(q:ℝ))) := by
  dsimp only
  let C := (Real.log 5+1)/(Real.log 2/4)
  let lam := Real.log 2/4
  let X (x : Ω) := ‖f x‖/B
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlam : 0 < lam := by unfold lam; positivity
  have hX : Measurable X := hf.norm.div_const B
  have hX₀ (x : Ω) : 0 ≤ X x := div_nonneg (norm_nonneg _) hB.le
  have hnorm (t p : ℝ) (ht : 0 < t) (hp : p ∈ Icc 2 k) :
      μ {x | t < X x} ≤ ENNReal.ofReal ((p/t)^p) := by
    have h := measure_norm_gt_le_of_lp_bound μ p (B*p) (B*t)
      (by linarith only [hp.1]) (by have hp2 := hp.1; positivity)
      (mul_pos hB ht) f (hLp p hp)
    have he : {x | t < X x} = {x | B*t < ‖f x‖} := by
      ext x
      simp only [X,mem_ofPred_eq,lt_div_iff₀ hB,mul_comm]
    have hratio : (B*p)/(B*t) = p/t := by rw [mul_div_mul_left _ _ hB.ne']
    rwa [he, ← hratio]
  have hHalf (p : ℝ) : (1/2:ℝ)^p = Real.exp (-(Real.log 2)*p) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 1/2),
      Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub, neg_mul]
  have hMag : μ {x | 2*k < X x} ≤ ENNReal.ofReal ((1/2:ℝ)^k) := by
    have h := hnorm (2*k) k (by positivity) ⟨hk,le_rfl⟩
    have hke : k/(2*k) = 1/2 := by field_simp
    rwa [hke] at h
  have hT (t : ℝ) (ht : t ∈ Ioc 0 (2*k)) : μ {x | t < X x} ≤
      ENNReal.ofReal (4*Real.exp (-(2*lam)*t)) := by
    have ht₀ := ht.1
    have htK := ht.2
    by_cases h4 : 4 ≤ t
    · have h := hnorm t (t/2) ht₀ ⟨by linarith only [h4],by linarith only [htK]⟩
      have hRatio : (t/2)/t = 1/2 := by field_simp
      rw [hRatio,hHalf] at h
      refine h.trans (ENNReal.ofReal_le_ofReal ?_)
      have hEq : -(2*lam)*t = -(Real.log 2)*(t/2) := by unfold lam; ring
      rw [hEq]
      linarith only [Real.exp_nonneg (-(Real.log 2)*(t/2))]
    · have h4' : t ≤ 4 := le_of_lt (lt_of_not_ge h4)
      have h4e : 4*Real.exp (-(2*lam)*4) = 1 := by
        rw [show -(2*lam)*4 = -((2:ℝ)*Real.log 2) by unfold lam; ring,Real.exp_neg,
          show (2:ℝ)*Real.log 2 = (2:ℕ)*Real.log 2 by norm_num,
          Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 2)]
        norm_num
      have hmono : Real.exp (-(2*lam)*4) ≤ Real.exp (-(2*lam)*t) := by
        apply Real.exp_le_exp.mpr
        nlinarith only [mul_le_mul_of_nonneg_left h4' hlam.le]
      apply ((measure_mono (subset_univ _)).trans_eq (measure_univ)).trans
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (h4e.ge.trans (mul_le_mul_of_nonneg_left hmono (by norm_num)))
  have h := empiricalRMS_tail_of_exp_tail_up_to μ hq X hX hX₀
    (show 0 ≤ 2*k by positivity) hlam (ENNReal.ofReal ((1/2:ℝ)^k)) hT hMag
  have he (b : Fin q → Ω) :
      rootMeanSquare q (fun j (v : Fin q → Ω) => f (v j)) b =
        B*Real.sqrt ((q:ℝ)⁻¹ * ∑ j, (X (b j))^2) := by
    have hnode (j : Fin q) : ‖f (b j)‖ = B*X (b j) := by unfold X; field_simp
    unfold rootMeanSquare
    simp_rw [hnode,mul_pow]
    rw [← Finset.mul_sum]
    rw [show (q:ℝ)⁻¹*(B^2*∑ j, X (b j)^2) = B^2*((q:ℝ)⁻¹*∑ j, X (b j)^2) by ring,
      Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hB.le]
  have hset : {b : Fin q → Ω | B*Real.sqrt (2*k*C) <
      rootMeanSquare q (fun j (v : Fin q → Ω) => f (v j)) b} =
      {b | Real.sqrt (2*k*C) < Real.sqrt ((q:ℝ)⁻¹ * ∑ j, (X (b j))^2)} := by
    ext b
    exact (by simp only [Set.mem_ofPred_eq, he, mul_lt_mul_iff_right₀ hB])
  change (Measure.pi (fun _ : Fin q => μ))
    {b | B*Real.sqrt (2*k*C) < rootMeanSquare q (fun j (v : Fin q → Ω) => f (v j)) b} ≤ _
  rw [hset]
  exact h

end SqrtDiffusion.Tests
