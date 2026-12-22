import DiffusionLower.Revision20261203.PreprocessingWrappedCalibration
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Concrete simultaneous scale choice for (A.19). The spatial mesh,
deviation and final literal retention thresholds are fixed functions
of dimension, uniformly for all sample sizes n≥e^(beta*m). -/

open Real Set MeasureTheory Filter
open DiffusionLower.SquareRoot.ImportanceCutoff
open scoped ENNReal NNReal Topology

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 3000000

private theorem wrapped_exp_eventually_beats_polynomial (c : ℝ) (hc : 0<c) (k : ℕ) (C : ℝ) :
    ∀ᶠ m : ℕ in atTop, C*(m:ℝ)^k ≤ exp (c*m) := by
  have hT := (tendsto_exp_mul_div_rpow_atTop (k:ℝ) c hc).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hE := hT.eventually (eventually_ge_atTop C)
  refine (hE.and (eventually_ge_atTop (1:ℕ))).mono ?_
  intro m ⟨hm,hm'⟩
  have hp : 0<(m:ℝ) := by exact_mod_cast (show 0<m by omega)
  change C≤exp (c*m)/(m:ℝ)^(k:ℝ) at hm
  rw [Real.rpow_natCast] at hm
  exact (le_div_iff₀ (pow_pos hp _)).1 hm

theorem wrappedScalarUpper_eventually_close (ell : ℝ) (hl : 0<ell) {beta : ℝ}
    (hb : 0<beta) :
    ∃ a : ℝ≥0, 0<a ∧ ∀ s : ℝ≥0, a≤s →
      wrappedScalarUpper ell s ≤ exp (beta/16) := by
  let C := 32*ell/beta
  let aa := 1+C^2/(2*π)
  have hC : 0<C := by unfold C; positivity
  have haa : 0<aa := by unfold aa; positivity
  refine ⟨Real.toNNReal aa,by exact_mod_cast (Real.coe_toNNReal _ haa.le).symm ▸ haa,?_⟩
  intro s hs
  have hsa : aa≤(s:ℝ) := by
    rw [← Real.coe_toNNReal _ haa.le]
    exact_mod_cast hs
  have hs' : 0<(s:ℝ) := haa.trans_le hsa
  have hR : C≤sqrt (2*π*(s:ℝ)) := by
    apply (le_sqrt hC.le (by positivity)).2
    calc
      C^2 ≤ 2*π*aa := by
        unfold aa
        field_simp [Real.pi_ne_zero]
        linarith only [Real.pi_pos]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsa (by positivity)
  have he := add_one_le_exp (beta/16)
  have hd : 2*ell/(sqrt (2*π*(s:ℝ))) ≤ beta/16 := by
    apply (div_le_iff₀ (sqrt_pos.2 (by positivity))).2
    have hh := mul_le_mul_of_nonneg_left hR (by positivity : 0≤beta/16)
    have hEq : beta/16*C=2*ell := by unfold C; field_simp; ring
    simpa only [hEq] using hh
  unfold wrappedScalarUpper
  rw [← div_eq_mul_inv,← mul_div_assoc]
  linarith only [hd,he]

private theorem wrapped_retention_resolution_eventually
    {ell beta : ℝ} (hl : 0<ell) (hb : 0<beta) {a b : ℝ≥0} (hb' : 0<b)
    (hAa : wrappedScalarUpper ell a≤exp (beta/16)) :
    ∀ᶠ m : ℕ in atTop,
      (((wrappedScalarUpper ell a)^m+1)/sqrt (b:ℝ))*
        sqrt ((m:ℝ)*(ell/(⌈exp (beta*m)⌉₊:ℕ))) ≤ exp (-(beta/8)*m)/2 := by
  let C := 4*sqrt ell/sqrt (b:ℝ)
  have hsB : 0<sqrt (b:ℝ) := sqrt_pos.2 (by exact_mod_cast hb')
  filter_upwards [wrapped_exp_eventually_beats_polynomial (5*beta/16) (by positivity) 1 C,
    eventually_ge_atTop (1:ℕ)] with m hm hm'
  let R := (m:ℝ)
  let N := ⌈exp (beta*R)⌉₊
  have hR : 1≤R := by change (1:ℝ)≤(m:ℝ); exact_mod_cast hm'
  have hN : exp (beta*R) ≤ (N:ℝ) := Nat.le_ceil _
  have hN' : 0<(N:ℝ) := (exp_pos _).trans_le hN
  have hBase : (wrappedScalarUpper ell a)^m ≤ exp ((beta/16)*R) := by
    rw [← show (m:ℝ)*(beta/16)=(beta/16)*R by unfold R; ring,exp_nat_mul]
    exact pow_le_pow_left₀ (wrappedScalarUpper_nonneg hl a) hAa m
  have hExp : 1≤exp ((beta/16)*R) := one_le_exp (by positivity)
  have hMesh : sqrt (R*(ell/(N:ℝ))) ≤ R*sqrt ell*exp (-(beta/2)*R) := by
    have hSqExp : exp (-(beta/2)*R)^2=(exp (beta*R))⁻¹ := by
      rw [← exp_nat_mul,← exp_neg]; congr 1; ring
    apply (sq_le_sq₀ (sqrt_nonneg _) (by positivity)).1
    rw [sq_sqrt (by positivity),mul_pow,mul_pow,sq_sqrt hl.le,hSqExp]
    calc
      _ ≤ R*(ell/exp (beta*R)) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left hl.le (exp_pos _) hN) (by positivity)
      _ ≤ _ := by
        rw [div_eq_mul_inv]
        have hR2 : R≤R^2 := by nlinarith only [hR,mul_nonneg (sub_nonneg.2 hR) (show 0≤R from by positivity)]
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hR2
          (mul_nonneg hl.le (inv_nonneg.2 (exp_nonneg _)))
  calc
    _ ≤ ((2*exp ((beta/16)*R))/sqrt (b:ℝ))*(R*sqrt ell*exp (-(beta/2)*R)) :=
      mul_le_mul (div_le_div_of_nonneg_right (by linarith only [hBase,hExp]) hsB.le)
        hMesh (sqrt_nonneg _) (by positivity)
    _ = (C*R)*(exp (-(7*beta/16)*R)/2) := by
      unfold C
      rw [div_eq_mul_inv,div_eq_mul_inv]
      have H : exp (beta/16*R)*exp (-(beta/2)*R)=exp (-(7*beta/16)*R) := by
        rw [← exp_add]; congr 1; ring
      rw [← H]
      ring
    _ ≤ exp (5*beta/16*R)*(exp (-(7*beta/16)*R)/2) :=
      mul_le_mul_of_nonneg_right (by simpa only [pow_one] using hm) (by positivity)
    _ = _ := by rw [← mul_div_assoc,← exp_add]; congr 2; ring

private theorem wrapped_retention_threshold_eventually {beta v : ℝ} (hb : 0<beta)
    (hv : 0<v) :
    ∀ᶠ m : ℕ in atTop,
      let eta := exp (-(beta/8)*m)
      eta<1 ∧ eta+(2*eta+sqrt v*eta/sqrt 1)/(1-eta) ≤ exp (-(beta/16)*m) := by
  let C := 5+2*sqrt v
  filter_upwards [wrapped_exp_eventually_beats_polynomial (beta/8) (by positivity) 0 2,
    wrapped_exp_eventually_beats_polynomial (beta/16) (by positivity) 0 C] with m hm hC
  simp only [pow_zero,mul_one] at hm hC
  let eta := exp (-(beta/8)*m)
  have hEta : eta≤1/2 := by
    unfold eta
    rw [neg_mul,exp_neg]
    simpa only [one_div] using (inv_le_inv₀ (exp_pos _) (by norm_num : 0<(2:ℝ))).2 hm
  constructor
  · linarith
  · change eta+(2*eta+sqrt v*eta/sqrt 1)/(1-eta)≤_
    have hBound : (2*eta+sqrt v*eta/sqrt 1)/(1-eta)≤2*(2*eta+sqrt v*eta) := by
      rw [sqrt_one,div_one]
      apply (div_le_iff₀ (show 0<1-eta by linarith)).2
      have hh := mul_le_mul_of_nonneg_right (show 1≤2*(1-eta) by linarith)
        (show 0≤2*eta+sqrt v*eta by unfold eta; positivity)
      linarith only [hh]
    calc
      _ ≤ C*eta := by unfold C; linarith only [hBound]
      _ ≤ exp ((beta/16)*m)*eta :=
        mul_le_mul_of_nonneg_right hC (exp_nonneg _)
      _ = _ := by unfold eta; rw [← exp_add]; congr 1; ring

private theorem wrapped_hoeffding_grid_eventually {ell beta : ℝ}
    (hl : 0<ell) (hb : 0<beta) {a b : ℝ≥0}
    (hAb : wrappedScalarUpper ell (a+b)≤exp (beta/16)) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, exp (beta*m)≤(n:ℝ) →
      let eta := exp (-(beta/8)*m)
      let N := ⌈exp (beta*m)⌉₊
      ((N^m : ℕ):ℝ) * (2*exp (-((n:ℝ)*(eta/2))^2 /
        (2*(n:ℝ)*((‖(wrappedScalarUpper ell (a+b))^m-0‖₊/2)^2:ℝ≥0)))) ≤ exp (-(m:ℝ)) := by
  filter_upwards [wrapped_exp_eventually_beats_polynomial (5*beta/8) (by positivity) 2 (2*(beta+4)),
    eventually_ge_atTop (1:ℕ)] with m hm hm' n hn
  let R := (m:ℝ)
  let eta := exp (-(beta/8)*R)
  let N := ⌈exp (beta*R)⌉₊
  let B := (wrappedScalarUpper ell (a+b))^m
  have hN : (N:ℝ)≤exp (beta*R+1) := by
    have H := (wrapped_ceil_log_mem (x:=beta*R) (by positivity))
    rw [← exp_log (Nat.cast_pos.2 H.1)]
    exact exp_le_exp.2 H.2.2
  have hR : 1≤R := by change (1:ℝ)≤(m:ℝ); exact_mod_cast hm'
  have hB : 0<B := by unfold B wrappedScalarUpper; positivity
  have hB' : B≤exp ((beta/16)*R) := by
    rw [← show (m:ℝ)*(beta/16)=(beta/16)*R by unfold R; ring,exp_nat_mul]
    exact pow_le_pow_left₀ (wrappedScalarUpper_nonneg hl _) hAb m
  have hn0 : 0<(n:ℝ) := (exp_pos _).trans_le hn
  have hh : ((n:ℝ)*(eta/2))^2/(2*(n:ℝ)*((‖B-0‖₊/2)^2:ℝ≥0))
      = (n:ℝ)*eta^2/(2*B^2) := by
    rw [sub_zero,NNReal.coe_pow,NNReal.coe_div,coe_nnnorm,Real.norm_eq_abs,abs_of_pos hB]
    norm_num
    field_simp [hn0.ne',hB.ne']
  have hMain : exp ((5*beta/8)*R)/2 ≤ (n:ℝ)*eta^2/(2*B^2) := by
    have hNη : exp ((3*beta/4)*R)≤(n:ℝ)*eta^2 := by
      have hE : exp (beta*R)*eta^2=exp ((3*beta/4)*R) := by
        unfold eta
        rw [← exp_nat_mul,← exp_add]
        congr 1
        ring
      rw [← hE]
      exact mul_le_mul_of_nonneg_right hn (sq_nonneg _)
    have hBSq : 2*B^2≤2*exp ((beta/8)*R) := by
      rw [show exp ((beta/8)*R)=exp ((beta/16)*R)^2 by rw [← exp_nat_mul]; congr 1; ring]
      exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ hB.le (exp_nonneg _)).2 hB') (by norm_num)
    have H := (div_le_div_of_nonneg_left (exp_nonneg ((3*beta/4)*R))
      (show 0<2*B^2 by positivity) hBSq).trans (div_le_div_of_nonneg_right hNη (by positivity))
    have hE : exp ((3*beta/4)*R)/(2*exp ((beta/8)*R))=exp ((5*beta/8)*R)/2 := by
      rw [mul_comm (2:ℝ),← div_div,← exp_sub,
        show (3*beta/4)*R-(beta/8)*R=(5*beta/8)*R by ring]
    rwa [hE] at H
  have hE : R*(beta*R+1)+R+1≤exp ((5*beta/8)*R)/2 := by
    have HM : (beta+4)*R^2≤exp ((5*beta/8)*R)/2 := by linarith only [hm]
    have hr2 : R≤R^2 := by nlinarith only [hR,mul_nonneg (sub_nonneg.2 hR) (show 0≤R from by positivity)]
    nlinarith only [HM,hr2,hR]
  change ((N^m : ℕ):ℝ)*(2*exp (-((n:ℝ)*(eta/2))^2/
    (2*(n:ℝ)*((‖B-0‖₊/2)^2:ℝ≥0))))≤_
  rw [neg_div, hh, Nat.cast_pow]
  calc
    _ ≤ exp (R*(beta*R+1))*(2*exp (-(exp ((5*beta/8)*R)/2))) := by
      rw [exp_nat_mul]
      exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hN _) (mul_le_mul_of_nonneg_left
        (exp_le_exp.2 (neg_le_neg hMain)) (by norm_num)) (by positivity) (by positivity)
    _ ≤ exp (R*(beta*R+1))*(exp 1*exp (-(exp ((5*beta/8)*R)/2))) := by
      have h2 : (2:ℝ)≤exp 1 := by linarith [add_one_le_exp (1:ℝ)]
      gcongr
    _ ≤ _ := by
      rw [← exp_add,← exp_add]
      apply exp_le_exp.2
      linarith only [hE]

/-- For every fixed positive period and size exponent there are fixed
v,T>1 such that for all sufficiently large payload dimensions the
exact all-time event (A.19) fails with probability at most e^(-m),
uniformly for every n≥e^(beta*m). -/
theorem actual_A19_uniform_retention_on_paper_scale (ell : ℝ) (hl : 0<ell)
    {beta : ℝ} (hb : 0<beta) :
    ∃ v T : ℝ, 1<v ∧ 1<T ∧
      ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, exp (beta*m)≤(n:ℝ) →
        let mu := Measure.pi (fun _ : Fin m => wrappedPhaseLaw ell)
        (iidLaw mu n).real
          (originalWrappedRetentionEvent ell v T (exp (-(beta/16)*m)) m n)ᶜ≤exp (-(m:ℝ)) := by
  obtain ⟨a,ha,hA⟩ := wrappedScalarUpper_eventually_close ell hl hb
  let v := 2*((a:ℝ)+(a:ℝ)+1)
  have haR : 0<(a:ℝ) := by exact_mod_cast ha
  have hv : 1<v := by unfold v; linarith
  refine ⟨v,v,hv,hv,?_⟩
  have hV : (a:ℝ)+(a:ℝ)<v := by unfold v; linarith
  have hv' : 0<v := by linarith
  have hS : (a:ℝ)+(a:ℝ)+1≤wrappedBridgeVariance v v := by
    have H : wrappedBridgeVariance v v=v/2 := by
      unfold wrappedBridgeVariance
      field_simp [hv'.ne']
      ring
    rw [H]
    unfold v
    linarith
  filter_upwards [wrapped_retention_resolution_eventually hl hb ha (hA a le_rfl),
    wrapped_retention_threshold_eventually hb hv',
    wrapped_hoeffding_grid_eventually hl hb (hAb:=hA (a+a) le_self_add),
    wrapped_exp_eventually_beats_polynomial beta hb 0 ell] with m hR hE hP hGrid n hn
  let eta := exp (-(beta/8)*m)
  let N := ⌈exp (beta*m)⌉₊
  have hn' : 0<n := Nat.cast_pos.1 ((exp_pos _).trans_le hn)
  have hN : 0<N := Nat.cast_pos.1 ((exp_pos _).trans_le (Nat.le_ceil _))
  have hNup : ell≤(N:ℝ) := by
    have H : ell≤exp (beta*m) := by simpa only [pow_zero,mul_one] using hGrid
    exact H.trans (Nat.le_ceil _)
  have hR' : (((wrappedScalarUpper ell a)^m+1)/sqrt (a:ℝ))*
      (sqrt (m:ℝ)*(ell/(N:ℝ))) ≤ eta/2 := by
    refine (mul_le_mul_of_nonneg_left ?_ ?_).trans hR
    · rw [sqrt_mul (Nat.cast_nonneg m)]
      apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
      have hρ0 : 0≤ell/(N:ℝ) := by positivity
      have hρ1 : ell/(N:ℝ)≤1 := (div_le_iff₀ (Nat.cast_pos.2 hN)).2 (by simpa using hNup)
      exact (le_sqrt hρ0 hρ0).2 (by nlinarith only [mul_nonneg hρ0 (sub_nonneg.2 hρ1)])
    · exact div_nonneg (add_nonneg (pow_nonneg (wrappedScalarUpper_nonneg hl _) _) zero_le_one)
        (sqrt_nonneg _)
  let mu := Measure.pi (fun _ : Fin m => wrappedPhaseLaw ell)
  let _ : IsProbabilityMeasure (wrappedPhaseLaw ell) := wrappedPhaseLaw_probability hl
  let _ : IsProbabilityMeasure mu := by unfold mu; infer_instance
  let P := iidLaw mu n
  let _ : IsProbabilityMeasure P := by unfold P iidLaw; infer_instance
  have hSub : (originalWrappedRetentionEvent ell v v (exp (-(beta/16)*m)) m n)ᶜ ⊆
      (originalWrappedRetentionEvent ell v v
        (eta+(2*eta+sqrt v*eta/sqrt 1)/(1-eta)) m n)ᶜ := by
    apply compl_subset_compl.2
    intro U hU t ht x
    exact (hU t ht x).trans hE.2
  exact (measureReal_mono (μ:=P) hSub).trans
    ((original_wrapped_retention_failure hl (exp_nonneg _) hE.1 ha ha hv' hv' zero_lt_one
      hV hS hn' (N:=N) hN hR').trans (hP n hn))

end
end DiffusionLower.Revision20261203
