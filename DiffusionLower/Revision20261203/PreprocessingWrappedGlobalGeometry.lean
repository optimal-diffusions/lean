import DiffusionLower.Revision20261203.PreprocessingLabeledCalibration

/-! Public label centers at an arbitrary sufficiently small exponential rate,
and simultaneous payload, padding, and exposed-label budgets for A.17. -/
open Real Filter
open scoped Topology

namespace DiffusionLower.Revision20261203

noncomputable section
set_option maxHeartbeats 3000000

def wrappedGlobalLabelCount (γ : ℝ) (r : ℕ) : ℕ := ⌊exp (γ*r)⌋₊

theorem wrapped_global_halfcube {γ : ℝ} (hγ : γ≤log (41/40:ℝ)) {r : ℕ} (hr : 0<r) :
    ∃ c : Fin (wrappedGlobalLabelCount γ r) → Euc r,
      (∀ j i, c j i = 1/2 ∨ c j i = -1/2) ∧
      (∀ j, ‖c j‖=sqrt r/2) ∧
      (∀ j, ‖c j‖^2=(r:ℝ)/4) ∧
      (∀ i j, ‖c i-c j‖≤sqrt r) ∧
      (∀ i j, i≠j → (r:ℝ)/4≤‖c i-c j‖^2 ∧ sqrt r/2≤‖c i-c j‖) := by
  unfold wrappedGlobalLabelCount
  have hExp : exp (γ*r)≤(41/40:ℝ)^r := by
    calc
      exp (γ*r) ≤ exp (log (41/40:ℝ)*r) :=
        exp_le_exp.2 (mul_le_mul_of_nonneg_right hγ (Nat.cast_nonneg r))
      _ = _ := by rw [mul_comm,exp_nat_mul,exp_log (by norm_num : (0:ℝ)<41/40)]
  obtain ⟨c,hcube,hn,hd,hs⟩ := labeled_half_cube_centers hr
    ((Nat.floor_le (exp_nonneg (γ*r))).trans hExp)
  refine ⟨c,hcube,hn,?_,hd,?_⟩
  · intro j
    rw [hn,div_pow,sq_sqrt (Nat.cast_nonneg r)]
    ring
  · intro i j hij
    refine ⟨hs i j hij,(sq_le_sq₀ (by positivity) (norm_nonneg _)).1 ?_⟩
    rw [div_pow,sq_sqrt (Nat.cast_nonneg r),show (2:ℝ)^2=4 by norm_num]
    exact hs i j hij

theorem wrapped_global_labelCount_budgets {γ : ℝ} (hγ : 0<γ) :
    ∀ᶠ r : ℕ in atTop, 2≤wrappedGlobalLabelCount γ r ∧
      exp (γ*r)/2≤(wrappedGlobalLabelCount γ r:ℝ) ∧
      (wrappedGlobalLabelCount γ r:ℝ)≤exp (γ*r) := by
  have hA : Tendsto (fun r : ℕ => exp (γ*(r:ℝ))) atTop atTop :=
    tendsto_exp_atTop.comp (((tendsto_const_mul_atTop_of_pos hγ).2 tendsto_id).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ)))
  filter_upwards [hA.eventually (eventually_ge_atTop (4:ℝ))] with r hR
  unfold wrappedGlobalLabelCount
  have hLo := Nat.lt_floor_add_one (exp (γ*(r:ℝ)))
  have h2 : (2:ℝ)≤(⌊exp (γ*(r:ℝ))⌋₊:ℝ) := by linarith
  refine ⟨by exact_mod_cast h2,by linarith,Nat.floor_le (exp_nonneg _)⟩

theorem wrapped_global_dimension_budget {α C : ℝ} (hα : 0<α) (hα1 : α≤1)
    (hC : 0≤C) (hCα : C*α≤1) :
    ∀ᶠ d : ℕ in atTop,
      let r := d/8
      let m := ⌊α*(r:ℝ)⌋₊
      let p := d-r-m
      0<r ∧ 0<m ∧ r+m+p=d ∧
      (d:ℝ)/16≤r ∧ (r:ℝ)≤d/8 ∧
      α*(d:ℝ)/32≤m ∧ (m:ℝ)≤α*r ∧ C*m≤r := by
  obtain ⟨D,hD⟩ := exists_nat_ge (max 16 (32/α))
  filter_upwards [eventually_ge_atTop D] with d hdd r m p
  have hDR : (D:ℝ)≤d := by exact_mod_cast hdd
  have hd16 : (16:ℝ)≤d := (le_max_left _ _).trans (hD.trans hDR)
  have hdα : 32/α≤(d:ℝ) := (le_max_right _ _).trans (hD.trans hDR)
  have hr8 : r*8≤d := by dsimp [r]; omega
  have hr8' : d≤r*8+7 := by dsimp [r]; omega
  have hr8R : (r:ℝ)*8≤d := by exact_mod_cast hr8
  have hr8R' : (d:ℝ)≤r*8+7 := by exact_mod_cast hr8'
  have hrlo : (d:ℝ)/16≤r := by linarith
  have hrhi : (r:ℝ)≤d/8 := by linarith
  have haD : 32≤α*(d:ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ hα).1 hdα
  have haR : 2≤α*(r:ℝ) := by
    have H := mul_le_mul_of_nonneg_left hrlo hα.le
    linarith only [haD,H]
  have hmlo : α*(r:ℝ)/2≤m := by
    have H := Nat.lt_floor_add_one (α*(r:ℝ))
    change α*(r:ℝ)/2≤(⌊α*(r:ℝ)⌋₊:ℝ)
    linarith only [H,haR]
  have hmhi : (m:ℝ)≤α*r := Nat.floor_le (by positivity)
  have hmR : (m:ℝ)≤r := hmhi.trans (by nlinarith [mul_le_mul_of_nonneg_right hα1 (Nat.cast_nonneg r)])
  have hmN : m≤r := by exact_mod_cast hmR
  have hr0 : 0<r := by
    have H : (0:ℝ)<r := by linarith
    exact_mod_cast H
  have hm0 : 0<m := by
    have H : (0:ℝ)<m := by linarith
    exact_mod_cast H
  have hsum : r+m+p=d := by dsimp [p]; omega
  refine ⟨hr0,hm0,hsum,hrlo,hrhi,?_,hmhi,?_⟩
  · have H := mul_le_mul_of_nonneg_left hrlo hα.le
    linarith only [H,hmlo]
  · calc
      C*(m:ℝ) ≤ C*(α*r) := mul_le_mul_of_nonneg_left hmhi hC
      _ = (C*α)*r := by ring
      _ ≤ r := by simpa using (mul_le_mul_of_nonneg_right hCα (Nat.cast_nonneg r))


theorem wrapped_global_prepay_bound {γ : ℝ} (hγ : 0<γ) :
    ∀ᶠ d : ℕ in atTop,
      let r := d/8
      exp (γ/64*d)≤(wrappedGlobalLabelCount γ r:ℝ)/4 := by
  have hExp : Tendsto (fun d : ℕ => exp (γ/64*(d:ℝ))) atTop atTop :=
    tendsto_exp_atTop.comp (((tendsto_const_mul_atTop_of_pos (by positivity : 0<γ/64)).2
      tendsto_id).comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  filter_upwards [hExp.eventually (eventually_ge_atTop (8:ℝ)),
    eventually_ge_atTop (16:ℕ)] with d hBig hD r
  have hDN : d ≤ r*8+7 := by dsimp [r]; omega
  have hDR : (d:ℝ) ≤ r*8+7 := by exact_mod_cast hDN
  have hD16 : (16:ℝ)≤d := by exact_mod_cast hD
  have hr : (d:ℝ)/16≤r := by linarith
  have hA : γ/64*(d:ℝ)+γ/64*d≤γ*r := by
    nlinarith [mul_le_mul_of_nonneg_left hr hγ.le]
  have hHalf : 2*exp (γ/64*d)≤exp (γ*r) := by
    calc
      2*exp (γ/64*d) ≤ exp (γ/64*d)*exp (γ/64*d) :=
        mul_le_mul_of_nonneg_right (by linarith) (exp_nonneg _)
      _ ≤ exp (γ*r) := by rw [←exp_add]; exact exp_le_exp.2 hA
  have hEight : 8*exp (γ/64*d)≤exp (γ*r) := by
    calc
      8*exp (γ/64*d) ≤ exp (γ/64*d)*exp (γ/64*d) :=
        mul_le_mul_of_nonneg_right hBig (exp_nonneg _)
      _ ≤ exp (γ*r) := by rw [←exp_add]; exact exp_le_exp.2 hA
  have hFloor := Nat.lt_floor_add_one (exp (γ*(r:ℝ)))
  unfold wrappedGlobalLabelCount
  nlinarith [exp_pos (γ/64*d)]

theorem wrapped_global_log_branch {α β d m L : ℝ}
    (hα : 0<α) (hβ : 0<β) (hL : 0<L) (_hd : 0≤d)
    (hm : α*d/32≤m) (hBranch : β*m/32≤L) :
    sqrt (d/L)≤sqrt (1024/(α*β)) := by
  have h := mul_le_mul_of_nonneg_left hm hβ.le
  have h' : α*β*d≤1024*L := by nlinarith only [h,hBranch]
  apply sqrt_le_sqrt
  apply (div_le_div_iff₀ hL (mul_pos hα hβ)).2
  nlinarith only [h']

theorem wrapped_global_label_failure_bounds {γ s r ell : ℝ}
    (hγ : 0<γ) (_hs : 0<s) (hr : 0≤r) (_hell : 0≤ell)
    (hSep : ell≤exp (γ*r)) (hγsep : 2*γ≤1/256) (hγgate : 2*γ≤s^2/8)
    (hu : 2≤s*sqrt r) (hLarge : 16≤exp (γ*r)) :
    ell*exp (-r/256)≤1/16 ∧
      ell*exp (-(s*sqrt r-1)^2/2)≤1/16 := by
  have hOne : exp (-(γ*r))≤1/16 := by
    rw [exp_neg]
    exact (inv_le_comm₀ (exp_pos _) (by norm_num : (0:ℝ)<1/16)).2 (by norm_num at *; exact hLarge)
  have hsS : (s*sqrt r)^2=s^2*r := by rw [mul_pow,sq_sqrt hr]
  have hG : s^2*r/8≤(s*sqrt r-1)^2/2 := by
    have h := mul_nonneg (by linarith : 0≤s*sqrt r-2)
      (by linarith : 0≤3*(s*sqrt r)-2)
    nlinarith only [h,hsS]
  constructor
  · calc
      _ ≤ exp (γ*r)*exp (-r/256) := mul_le_mul_of_nonneg_right hSep (exp_nonneg _)
      _ ≤ exp (-(γ*r)) := by
        rw [←exp_add]
        apply exp_le_exp.2
        nlinarith [mul_le_mul_of_nonneg_right hγsep hr]
      _ ≤ _ := hOne
  · calc
      _ ≤ exp (γ*r)*exp (-(s*sqrt r-1)^2/2) :=
        mul_le_mul_of_nonneg_right hSep (exp_nonneg _)
      _ ≤ exp (-(γ*r)) := by
        rw [←exp_add]
        apply exp_le_exp.2
        nlinarith [mul_le_mul_of_nonneg_right hγgate hr]
      _ ≤ _ := hOne

end
end DiffusionLower.Revision20261203
