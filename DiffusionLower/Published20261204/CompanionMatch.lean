import SqrtDiffusion.Published20261204.AppendixLLiteralUniform

/-! The two numerical regimes in the published lower Corollary 6.2, using the
pinned upper paper's actual raw samplers. This is a counted-program certificate;
the positive-query optimum uses a separate, pre-existing transcript proof. -/

noncomputable section

open MeasureTheory InformationTheory
open SqrtDiffusion.Digestion SqrtDiffusion.Algorithm.Execution ScoreProgram
open SqrtDiffusion.Published20261204
open SqrtDiffusion.NovemberGridPadding.SinglePath
open scoped ENNReal

namespace DiffusionLower.Published20261204
local notation "V[" d "]" => EuclideanSpace ℝ (Fin d)
set_option maxRecDepth 4000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 2000000

private theorem accuracyLog_ge_one {d : ℕ} {δ ε : ℝ}
    (hd : 1 ≤ d) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1/16) :
    1 ≤ Real.log (d/(Real.sqrt δ*ε)) := by
  have hdR : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hs : Real.sqrt δ ≤ 1 := (Real.sqrt_le_left zero_le_one).2 (by simpa using hδ1)
  have hden : 0 < Real.sqrt δ*ε := by positivity
  have h : (16:ℝ) ≤ (d:ℝ)/(Real.sqrt δ*ε) := by
    apply (le_div_iff₀ hden).2
    have hprod := (mul_le_mul_of_nonneg_right hs hε.le).trans_eq (one_mul ε)
    linarith only [hprod,hε1,hdR]
  have hl := Real.log_le_log (Real.exp_pos (1:ℝ))
    ((Real.exp_one_lt_three.le.trans (by norm_num : (3:ℝ) ≤ 16)).trans h)
  simpa using hl

private theorem match_base_log_le {d : ℕ} {s δ ε M η : ℝ}
    (hd : 1 ≤ d) (hs : 1 ≤ s) (hsd : s ≤ d) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hε : 0 < ε) (hε1 : ε ≤ 1/16) (hM : 1 ≤ M)
    (hη : 0 < η) (hηlo : (Real.sqrt s)⁻¹ ≤ η) :
    let L := Real.log (d/(Real.sqrt δ*ε))
    Real.log (2*d/(η*δ*(ε/(M*Real.sqrt L)))) ≤ (M+4)*L := by
  intro L
  have hL : 1 ≤ L := accuracyLog_ge_one hd hδ hδ1 hε hε1
  have hdR : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : 0 < (d:ℝ) := zero_lt_one.trans_le hdR
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  have hδs : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
  have hLs : 0 < Real.sqrt L := Real.sqrt_pos.2 (zero_lt_one.trans_le hL)
  have hss : 0 < Real.sqrt s := Real.sqrt_pos.2 (zero_lt_one.trans_le hs)
  let x := (d:ℝ)/(Real.sqrt δ*ε)
  have hx : 0 < x := by dsimp [x]; positivity
  have hdX : (d:ℝ) ≤ x := by
    have hds := (Real.sqrt_le_left zero_le_one).2 (by simpa using hδ1)
    apply (le_div_iff₀ (mul_pos hδs hε)).2
    exact mul_le_of_le_one_right hd0.le
      ((mul_le_mul_of_nonneg_right hds hε.le).trans (by linarith))
  have hx1 : 1 ≤ x := hdR.trans hdX
  have hinvδ : (Real.sqrt δ)⁻¹ ≤ x := by
    apply (le_div_iff₀ (show 0 < Real.sqrt δ*ε from mul_pos hδs hε)).2
    rw [← mul_assoc,inv_mul_cancel₀ hδs.ne',one_mul]
    linarith only [hε1,hdR]
  have hLx : L ≤ x := (Real.log_le_sub_one_of_pos hx).trans (by linarith)
  have hLsX : Real.sqrt L ≤ x := by
    refine (Real.sqrt_le_left (zero_le_one.trans hx1)).2 ?_
    nlinarith only [hLx,hx1,mul_nonneg (sub_nonneg.mpr hx1) hx.le]
  have hsX : Real.sqrt s ≤ x := by
    refine (Real.sqrt_le_left (zero_le_one.trans hx1)).2 ?_
    nlinarith only [hsd,hdX,hx1,mul_nonneg (sub_nonneg.mpr hx1) hx.le]
  have hηX : η⁻¹ ≤ x := by
    exact ((inv_anti₀ (inv_pos.mpr hss) hηlo).trans_eq (inv_inv _)).trans hsX
  have harg : 2*(d:ℝ)/(η*δ*(ε/(M*Real.sqrt L))) ≤ (2*M)*x^4 := by
    have hh : 2*(d:ℝ)/(η*δ*(ε/(M*Real.sqrt L))) =
        (2*M)*((η⁻¹*(Real.sqrt δ)⁻¹)*(Real.sqrt L*x)) := by
      unfold x
      field_simp [hη.ne',hδ.ne',hε.ne',hM0.ne',hδs.ne',hLs.ne']
      nlinarith only [Real.sq_sqrt hδ.le]
    rw [hh]
    have h := mul_le_mul
      (mul_le_mul hηX hinvδ (inv_nonneg.mpr hδs.le) hx.le)
      (mul_le_mul_of_nonneg_right hLsX hx.le)
      (mul_nonneg hLs.le hx.le) (mul_nonneg hx.le hx.le)
    convert mul_le_mul_of_nonneg_left h (show 0 ≤ 2*M by positivity) using 1; ring
  have hlog := Real.log_le_log (by positivity : 0 < 2*(d:ℝ)/(η*δ*(ε/(M*Real.sqrt L)))) harg
  rw [Real.log_mul (by positivity : (2*M) ≠ 0) (pow_ne_zero _ hx.ne'),Real.log_pow,
    Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hM0.ne'] at hlog
  norm_num at hlog
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have hMLog := Real.log_le_sub_one_of_pos hM0
  have hML : M ≤ M*L := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hL hM0.le
  change Real.log (2*(d:ℝ)/(η*δ*(ε/(M*Real.sqrt L)))) ≤ (M+4)*L
  change Real.log (2*(d:ℝ)/(η*δ*(ε/(M*Real.sqrt L)))) ≤ Real.log 2 + Real.log M + 4*L at hlog
  nlinarith only [hlog,h2,hMLog,hML]


private theorem scale_init_adaptive {K C M L ε : ℝ} (_hK : 0 ≤ K) (_hC : 0 ≤ C)
    (hM : 16 ≤ M) (hMdom : 16*(K*C) ≤ M) (hL : 1 ≤ L) :
    K*(C*((M+4)*L))*(ε/(M*Real.sqrt L))^2 ≤ ε^2/2 := by
  have hM0 : 0 < M := by linarith
  have hL0 : 0 < L := by linarith
  rw [div_pow,mul_pow,Real.sq_sqrt hL0.le]
  have hfac : K*C*(M+4) ≤ M^2/2 := by
    have h := mul_le_mul_of_nonneg_right hMdom (show 0 ≤ M+4 by positivity)
    have h4 : M+4 ≤ 2*M := by linarith
    have hm := mul_le_mul_of_nonneg_left h4 hM0.le
    nlinarith only [h,hm,sq_nonneg M]
  have hf := mul_le_mul_of_nonneg_right hfac (sq_nonneg ε)
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (mul_pos (sq_pos_of_pos hM0) hL0)).2
  have h := mul_le_mul_of_nonneg_right hf hL0.le
  calc
    _ = K*C*(M+4)*ε^2*L := by ring
    _ ≤ M^2/2*ε^2*L := h
    _ = _ := by ring

private theorem scale_init_backup {K M ε : ℝ} (hM : 16 ≤ M) (hMdom : 16*K ≤ M) :
    K*(ε/M)^2 ≤ ε^2/2 := by
  have hM0 : 0 < M := by linarith
  have hfac : K ≤ M^2/2 := by
    nlinarith only [hMdom,mul_nonneg hM0.le (sub_nonneg.mpr hM)]
  rw [div_pow,← mul_div_assoc]
  apply (div_le_iff₀ (sq_pos_of_pos hM0)).2
  calc
    K*ε^2 ≤ M^2/2*ε^2 := mul_le_mul_of_nonneg_right hfac (sq_nonneg _)
    _ = ε^2/2*M^2 := by ring

private theorem scale_adaptive_score {K C M L ε esc η J : ℝ}
    (_hK : 0 ≤ K) (_hC : 0 ≤ C) (_hM : 16 ≤ M) (hL : 1 ≤ L) (hε : 0 < ε)
    (hη : 0 < η) (hJ : 2*K*(C*(M+4))^7 ≤ J)
    (hηreg : J*L^7*(esc^2/ε^2) ≤ η) :
    K*(C*((M+4)*L))^7/η*esc^2 ≤ ε^2/2 := by
  have hP : 0 ≤ L^7*(esc^2/ε^2) := by positivity
  have h : (2*K*(C*(M+4))^7*L^7*esc^2)/ε^2 ≤ η := calc
    _ = (2*K*(C*(M+4))^7)*(L^7*(esc^2/ε^2)) := by ring
    _ ≤ J*(L^7*(esc^2/ε^2)) := mul_le_mul_of_nonneg_right hJ hP
    _ = J*L^7*(esc^2/ε^2) := by ring
    _ ≤ _ := hηreg
  have h2 := (div_le_iff₀ (sq_pos_of_pos hε)).1 h
  rw [show C*((M+4)*L) = (C*(M+4))*L by ring,mul_pow]
  rw [show K*((C*(M+4))^7*L^7)/η*esc^2 =
    (K*((C*(M+4))^7*L^7)*esc^2)/η by ring]
  apply (div_le_iff₀ hη).2
  nlinarith only [h2]

private theorem scale_backup_score {K M L ε esc : ℝ}
    (hK : 0 ≤ K) (hM : 16 ≤ M) (hL : 1 ≤ L)
    (hε : 0 < ε) (he : 0 ≤ esc)
    (hgate : esc ≤ ((Real.sqrt (2*K*(M+4)+1))⁻¹)*ε/Real.sqrt L) :
    K*((M+4)*L)*esc^2 ≤ ε^2/2 := by
  have hM4 : 0 < M+4 := by linarith
  have hL0 : 0 < L := by linarith
  have hs : 0 < Real.sqrt L := Real.sqrt_pos.2 hL0
  have hV : 0 < 2*K*(M+4)+1 := by positivity
  have hVs := Real.sqrt_pos.2 hV
  have hArg : 0 ≤ (Real.sqrt (2*K*(M+4)+1))⁻¹*ε/Real.sqrt L := by positivity
  have hsq := (sq_le_sq₀ he hArg).2 hgate
  rw [div_pow,Real.sq_sqrt hL0.le,mul_pow,inv_pow,Real.sq_sqrt hV.le,
    inv_mul_eq_div,div_div] at hsq
  have h := (le_div_iff₀ (mul_pos hV hL0)).1 hsq
  have hpos := mul_nonneg (sq_nonneg esc) hL0.le
  nlinarith only [h,hpos]

private theorem scale_adaptive_cost {K C M L s ε esc J η : ℝ}
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hM : 16 ≤ M) (hL : 1 ≤ L) (hs : 1 ≤ s)
    (hJ : 0 ≤ J) (hε : 0 < ε)
    (hη : η = max (Real.sqrt s)⁻¹ (J*L^7*(esc^2/ε^2))) :
    let X := max (Real.sqrt s) (s*esc^2/ε^2)
    K*((Real.sqrt s+η*s)*(C*((M+4)*L))^6) ≤
      (K*(C*(M+4))^6*(2+J))*L^13*X := by
  intro X
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hss : 0 < Real.sqrt s := Real.sqrt_pos.2 hs0
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hX0 : 0 ≤ X := hss.le.trans (le_max_left _ _)
  have hL7 : 1 ≤ L^7 := (one_le_pow₀ hL : 1 ≤ L^7)
  have hB : 0 ≤ J*L^7*(esc^2/ε^2) := by positivity
  have hA : 0 ≤ (Real.sqrt s)⁻¹ := inv_nonneg.mpr hss.le
  have hsum : η ≤ (Real.sqrt s)⁻¹+J*L^7*(esc^2/ε^2) := by
    rw [hη]
    exact max_le (le_add_of_nonneg_right hB) (le_add_of_nonneg_left hA)
  have hsdiv : (Real.sqrt s)⁻¹*s = Real.sqrt s := by
    calc
      _ = (Real.sqrt s)⁻¹*(Real.sqrt s)^2 :=
        congrArg (fun z : ℝ => (Real.sqrt s)⁻¹*z) (Real.sq_sqrt hs0.le).symm
      _ = _ := by rw [pow_two,←mul_assoc,inv_mul_cancel₀ hss.ne',one_mul]
  have hfirst : Real.sqrt s ≤ L^7*X :=
    (le_max_left _ _).trans (le_mul_of_one_le_left hX0 hL7)
  have hx : J*L^7*(s*esc^2/ε^2) ≤ J*L^7*X :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  have hfac : Real.sqrt s+η*s ≤ (2+J)*L^7*X := by
    have h := mul_le_mul_of_nonneg_right hsum hs0.le
    rw [add_mul,hsdiv] at h
    calc
      _ ≤ Real.sqrt s + (Real.sqrt s + J*L^7*(esc^2/ε^2)*s) :=
        add_le_add_right h _
      _ = 2*Real.sqrt s + J*L^7*(s*esc^2/ε^2) := by ring
      _ ≤ 2*(L^7*X) + J*L^7*X :=
        add_le_add (mul_le_mul_of_nonneg_left hfirst (by norm_num)) hx
      _ = _ := by ring
  have hmul := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hfac (pow_nonneg (show 0 ≤ C*((M+4)*L) by positivity) 6)) hK
  convert hmul using 1; ring

private theorem scale_backup_cost {K M L s ε esc J : ℝ}
    (hK : 0 ≤ K) (hM : 16 ≤ M) (hL : 1 ≤ L) (hs : 1 ≤ s)
    (hJ : 0 ≤ J) (_hε : 0 < ε) (hreg : 1 < J*L^7*(esc^2/ε^2)) :
    let X := max (Real.sqrt s) (s*esc^2/ε^2)
    K*(s*((M+4)*L)^2+((M+4)*L)^3) ≤
      (K*(M+4)^3*(J+1))*L^13*X := by
  intro X
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  have hss : 1 ≤ Real.sqrt s := by simpa using Real.sqrt_le_sqrt hs
  have hX1 : 1 ≤ X := hss.trans (le_max_left _ _)
  have hX0 : 0 ≤ X := zero_le_one.trans hX1
  have hM4 : 1 ≤ M+4 := by linarith
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hD : s ≤ J*L^7*X := by
    have h := mul_le_mul_of_nonneg_right hreg.le hs0
    have h' := mul_le_mul_of_nonneg_left (le_max_right (Real.sqrt s) (s*esc^2/ε^2))
      (show 0 ≤ J*L^7 by positivity)
    calc
      s = 1*s := by ring
      _ ≤ J*L^7*(esc^2/ε^2)*s := h
      _ = J*L^7*(s*esc^2/ε^2) := by ring
      _ ≤ _ := h'
  have hpow9 : L^9 ≤ L^13 := pow_le_pow_right₀ hL (by decide)
  have hpow3 : L^3 ≤ L^13 := pow_le_pow_right₀ hL (by decide)
  have hD2 : s*L^2 ≤ J*L^13*X := calc
    _ ≤ (J*L^7*X)*L^2 := mul_le_mul_of_nonneg_right hD (sq_nonneg _)
    _ = (J*X)*L^9 := by ring
    _ ≤ (J*X)*L^13 := mul_le_mul_of_nonneg_left hpow9 (mul_nonneg hJ hX0)
    _ = _ := by ring
  have hL3 : L^3 ≤ L^13*X :=
    hpow3.trans (le_mul_of_one_le_right (pow_nonneg hL0 _) hX1)
  have hMmult : (M+4)^2 ≤ (M+4)^3 := pow_le_pow_right₀ hM4 (by decide)
  calc
    _ = K*((M+4)^2*(s*L^2)+(M+4)^3*L^3) := by ring
    _ ≤ K*((M+4)^3*(s*L^2)+(M+4)^3*L^3) := by
      gcongr
    _ ≤ K*((M+4)^3*(J*L^13*X)+(M+4)^3*(L^13*X)) := by
      gcongr
    _ = _ := by ring


/-- The actual published L.1/L.2 algorithms, chosen from the numerical data
before any oracle evaluations, realize the upper rate in lower Corollary 6.2.
The query expectation is the ordinary expectation of the exact paid trace. -/
theorem published_corollary_6_2_companion_sampler :
    ∃ g C : ℝ, 0 < g ∧ 0 < C ∧
      ∀ (d : ℕ), 1 ≤ d →
      ∀ (s δ ε esc : ℝ), 1 ≤ s → s ≤ d → 0 < δ → δ ≤ 1 →
        0 < ε → ε ≤ 1/16 → 0 ≤ esc →
        let L := Real.log (d/(Real.sqrt δ*ε))
        esc ≤ g*ε/Real.sqrt L →
        ∃ A : CountedSampler d,
          ∀ (π : Measure (V[d])) [IsProbabilityMeasure π],
            (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂π) ≤ ENNReal.ofReal (d:ℝ) →
            intrinsic π δ ≤ s →
          ∀ (score : ℝ → V[d] → V[d]), Measurable (Function.uncurry score) →
          HeatScoreRisk π δ score esc →
          (∀ w y tr, Replies (A.program w) y tr → ∀ e ∈ tr, δ ≤ e.1.variance) ∧
          klDiv (gaussianVarianceTarget π δ) (A.outputLaw score) ≤ ENNReal.ofReal (ε^2) ∧
          (let : MeasurableSpace A.Tape := A.tapeMeasurable
           let N := fun w : A.Tape => (ScoreProgram.run score (A.program w)).2.length
           Measurable N ∧ Integrable (fun w => (N w:ℝ)) A.tapeLaw ∧
           (∫ w, (N w:ℝ) ∂A.tapeLaw) ≤ C*L^13*max (Real.sqrt s) (s*esc^2/ε^2)) := by
  obtain ⟨Cstar,K,hCstar,hK,hMain⟩ := published_theorem_L1_literal_uniform
  obtain ⟨K₀,hK₀,hAux⟩ := exists_published_theorem_L2_literal
  let M := 16*(1+K*Cstar+K₀)
  have hM : 16 ≤ M := by dsimp [M]; nlinarith [mul_pos hK hCstar]
  have hM0 : 0 < M := by linarith
  have hMK : 16*(K*Cstar) ≤ M := by dsimp [M]; linarith
  have hMK₀ : 16*K₀ ≤ M := by dsimp [M]; nlinarith [mul_pos hK hCstar]
  let B := M+4
  have hB : 1 ≤ B := by dsimp [B]; linarith
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  let J := 2*K*(Cstar*B)^7+1
  have hJ : 0 < J := by dsimp [J]; positivity
  let g := (Real.sqrt (2*K₀*B+1))⁻¹
  have hg : 0 < g := by dsimp [g]; positivity
  let C₁ := K*(Cstar*B)^6*(2+J)
  let C₂ := K₀*B^3*(J+1)
  let C := max C₁ C₂
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
  have hC : 0 < C := hC₁.trans_le (le_max_left _ _)
  refine ⟨g,C,hg,hC,?_⟩
  intro d hd s δ ε esc hs hsd hδ hδ1 hε hε1 he L hgate
  have hL : 1 ≤ L := accuracyLog_ge_one hd hδ hδ1 hε hε1
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hLs : 1 ≤ Real.sqrt L := by simpa using Real.sqrt_le_sqrt hL
  have hss : 1 ≤ Real.sqrt s := by simpa using Real.sqrt_le_sqrt hs
  have hηfloor : (Real.sqrt s)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ hss
  have hηfloor0 : 0 < (Real.sqrt s)⁻¹ := by
    exact inv_pos.mpr (zero_lt_one.trans_le hss)
  have hDaux : 1 ≤ B*L := hB.trans (le_mul_of_one_le_right hB0.le hL)
  let W := J*L^7*(esc^2/ε^2)
  let η := max (Real.sqrt s)⁻¹ W
  have hη0 : 0 < η := hηfloor0.trans_le (le_max_left _ _)
  have hX0 : 0 ≤ max (Real.sqrt s) (s*esc^2/ε^2) :=
    (Real.sqrt_nonneg _).trans (le_max_left _ _)
  by_cases hW : W ≤ 1
  · have hη1 : η ≤ 1 := max_le hηfloor hW
    let ξ := ε/(M*Real.sqrt L)
    have hξ : 0 < ξ := by dsimp [ξ]; positivity
    have hξle : ξ ≤ ε := by
      apply div_le_self hε.le
      have hm : 1 ≤ M := by linarith
      exact hm.trans (le_mul_of_one_le_right hM0.le hLs)
    have hξ1 : ξ < 1 := hξle.trans_lt (hε1.trans_lt (by norm_num))
    have hLog : Real.log (2*(d:ℝ)/(η*δ*ξ)) ≤ B*L :=
      match_base_log_le hd hs hsd hδ hδ1 hε hε1 (by linarith) hη0 (le_max_left _ _)
    let L' := Cstar*Real.log (2*(d:ℝ)/(η*δ*ξ))
    have hdR : (1:ℝ) ≤ d := by exact_mod_cast hd
    have hden : η*δ*ξ ≤ 1 := by
      calc
        _ ≤ 1*1*1 := mul_le_mul (mul_le_mul hη1 hδ1 hδ.le zero_le_one)
          hξ1.le hξ.le (by norm_num)
        _ = 1 := by norm_num
    have hLog0 : 0 ≤ Real.log (2*(d:ℝ)/(η*δ*ξ)) :=
      Real.log_nonneg ((le_div_iff₀ (by positivity)).2 (by linarith))
    have hL'0 : 0 ≤ L' := mul_nonneg hCstar.le hLog0
    have hL'le : L' ≤ Cstar*(B*L) := mul_le_mul_of_nonneg_left hLog hCstar.le
    obtain ⟨A,hA⟩ := hMain d hd s hs hsd ξ δ η hξ hξ1 hδ hδ1 hη0 hη1
    refine ⟨A,?_⟩
    intro π _ hMom hD score hscore hRisk
    obtain ⟨hDomain,hKL,_,hMeas,hIntegr,hMean,_,_⟩ :=
      hA π hMom hD esc he score hscore hRisk
    refine ⟨hDomain,hKL.trans (ENNReal.ofReal_le_ofReal ?_),hMeas,hIntegr,hMean.trans ?_⟩
    · have hInit := scale_init_adaptive hK.le hCstar.le hM hMK hL (ε:=ε)
      have hSto := scale_adaptive_score hK.le hCstar.le hM hL hε hη0
        (show 2*K*(Cstar*(M+4))^7 ≤ J by dsimp [J,B]; linarith)
        (show W ≤ η from le_max_right _ _)
      have haa : K*L'*ξ^2 ≤ ε^2/2 :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL'le hK.le) (sq_nonneg ξ)).trans hInit
      have hbb : K*L'^7/η*esc^2 ≤ ε^2/2 := by
        refine (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL'0 hL'le 7) hK.le) hη0.le)
          (sq_nonneg esc)).trans hSto
      change K*L'*(ξ^2+L'^6/η*esc^2) ≤ ε^2
      calc
        _ = K*L'*ξ^2+K*L'^7/η*esc^2 := by ring
        _ ≤ _ := by linarith only [haa,hbb]
    · change K*((Real.sqrt s+η*s)*L'^6) ≤ _
      have hf : 0 ≤ Real.sqrt s+η*s := by positivity
      have hpre := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL'0 hL'le 6) hf) hK.le
      refine hpre.trans ((scale_adaptive_cost hK.le hCstar.le hM hL hs hJ.le hε rfl).trans ?_)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (pow_nonneg hL0.le _)) hX0
  · let ξ := ε/M
    have hξ : 0 < ξ := by dsimp [ξ]; positivity
    have hξle : ξ ≤ ε := div_le_self hε.le (by linarith)
    have hξ1 : ξ ≤ 1 := hξle.trans (by linarith)
    have hξlo : ε/(M*Real.sqrt L) ≤ ξ :=
      div_le_div_of_nonneg_left hε.le hM0 (le_mul_of_one_le_right hM0.le hLs)
    have hLog : Real.log (2*(d:ℝ)/(1*δ*ξ)) ≤ B*L := by
      refine (Real.log_le_log (by positivity) ?_).trans
        (match_base_log_le hd hs hsd hδ hδ1 hε hε1 (by linarith) zero_lt_one hηfloor)
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hξlo (by positivity))
    have hT := (appendixLHeatLog_bounds hd zero_lt_one (le_refl _) hδ hδ1 hξ hξ1 hLog).1
    obtain ⟨A,_,_,_,_,hDomain,hA⟩ :=
      hAux d hd s 1 δ ξ (B*L) hs hsd zero_lt_one (le_refl _) hδ hδ1 hξ hξ1 hDaux hLog
    refine ⟨A,?_⟩
    intro π _ hMom hD score hscore hRisk
    obtain ⟨hKL,⟨hMeas,hIntegr,hMean⟩,_⟩ := hA π hMom hD score hscore esc hRisk
    refine ⟨hDomain,hKL.trans (ENNReal.ofReal_le_ofReal ?_),hMeas,hIntegr,hMean.trans ?_⟩
    · have hInit := scale_init_backup hM hMK₀ (ε:=ε)
      have hSto := scale_backup_score hK₀.le hM hL hε he hgate
      change K₀*(ξ^2+appendixLHeatWidth d δ ξ*esc^2) ≤ ε^2
      have hh := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hT (sq_nonneg esc)) hK₀.le
      nlinarith only [hInit,hSto,hh]
    · refine (scale_backup_cost hK₀.le hM hL hs hJ.le hε (lt_of_not_ge hW)).trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (pow_nonneg hL0.le _)) hX0

end DiffusionLower.Published20261204
