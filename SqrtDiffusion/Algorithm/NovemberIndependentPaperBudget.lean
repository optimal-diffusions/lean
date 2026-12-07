import SqrtDiffusion.Algorithm.NovemberPaperExceptionEnvelope
import SqrtDiffusion.Algorithm.NovemberCappedQuerySchedule
import SqrtDiffusion.Predictor.NovemberPaperGridScalars
import SqrtDiffusion.Predictor.NovemberCausalFullHorizon

/-! The common exceptional budget for the November source sampler (numerical
terms only).  The theorem instantiates the *actual* rounded grid, predictor
mesh, bank size, and Picard count. Its confidence is chosen before the
ambient or intrinsic dimension, dissipation parameter, and tolerance. The
source step is permitted to depend polynomially on that same confidence. -/
noncomputable section
open SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Predictor.NovemberCausal.SelectedMargins
open scoped ENNReal
namespace SqrtDiffusion.NovemberGridPadding.SinglePath

/-- Literal causal polynomial order, number of cells in one block, and
number of blocks in the computation of the recorded predictor tape. -/
def paperPaidDepth (CJ η : ℝ) : ℕ := Nat.ceil (CJ*Real.log (Real.exp 1/η))
def paperPaidRows (Cr Cm η : ℝ) : ℕ :=
  Nat.ceil (Cm * ((Nat.ceil (Cr * Real.log (Real.exp 1 / η)) : ℝ)^2))

theorem paperPaidCount_le_cubic {CJ Cr Cm η L : ℝ} (hJ : 0 ≤ CJ) (hr : 0 ≤ Cr) (hm : 0 ≤ Cm)
    (hX : 1 ≤ Real.log (Real.exp 1 / η)) (hXL : Real.log (Real.exp 1 / η) ≤ 2*L) :
    (fullHorizonPaidCount (paperPaidRows Cr Cm η) (paperPaidDepth CJ η):ℝ) ≤
      paperPredictorCubic CJ Cr Cm * L^3 := by
  have hp : fullHorizonPaidCount (paperPaidRows Cr Cm η) (paperPaidDepth CJ η) ≤
      paperPredictorCells CJ Cr Cm η := Nat.sub_le _ _
  exact (Nat.cast_le.mpr hp).trans (paper_predictor_cells_le_cubic hJ hr hm hX hXL)

/-- The exact ENNReal selector, retention and on-tape predictor summands in
the site/candidate failure ledger, with the actual moment and precision
parameters k=L₁, tail=L₁ and prec=2*c*L₁.  Score-error terms are not counted. -/
def paperNumericalCount (N J K q p : ℕ) (D Csp x c : ℝ) : ℝ≥0∞ :=
  let sel := 2*ENNReal.ofReal (Real.exp (-x))+ENNReal.ofReal (2*Real.exp (-(q:ℝ)/256))+
    (q:ℝ≥0∞)*ENNReal.ofReal ((1/2:ℝ)^x)+ENNReal.ofReal (Real.exp (-(q:ℝ)))+
    (q:ℝ≥0∞)*ENNReal.ofReal (Real.exp (-(2*c*x)/(2*c)))
  let ret := ((K+1:ℕ):ℝ≥0∞)*ENNReal.ofReal D*ENNReal.ofReal (Real.exp (-(Csp*x)/2))
  let pred := (p:ℝ≥0∞)*(ENNReal.ofReal 2 ^ (-x)+ENNReal.ofReal (Real.exp (-x/2)))
  (N:ℝ≥0∞)*(sel+(J+1:ℕ)*(ret+pred))

/-- The per-active-visit simulation and clipping loss in
`paperExecuted_hellinger_with_timeout` with the actual source tolerances. -/
def paperCorrectorNumerical (m : ℕ) (x : ℝ) : ℝ :=
  (m:ℝ)*(180*Real.exp 1*(16:ℝ)^(-(2+x))+4*Real.exp (-x))

private theorem corrector_cell_exp (x : ℝ) (hx : 0 ≤ x) :
    180*Real.exp 1*(16:ℝ)^(-(2+x))+4*Real.exp (-x) ≤
      (180*Real.exp 1+4)*Real.exp (-((1/512:ℝ)*x)) := by
  have hlog : 1 ≤ Real.log 16 := (Real.le_log_iff_exp_le (by norm_num)).mpr
    (by linarith only [Real.exp_one_lt_three])
  have hmul := mul_le_mul_of_nonneg_right hlog (show 0 ≤ 2+x by positivity)
  have hw : (16:ℝ)^(-(2+x)) ≤ Real.exp (-((1/512:ℝ)*x)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<16)]
    apply Real.exp_le_exp.mpr
    nlinarith only [hmul,hx]
  have he : Real.exp (-x) ≤ Real.exp (-((1/512:ℝ)*x)) :=
    Real.exp_le_exp.mpr (by linarith only [hx])
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hw (by positivity)) (mul_le_mul_of_nonneg_left he (by norm_num))

private theorem scheduled_count_exp (N J K q p : ℕ)
    {D Csp x c : ℝ} (hD : 0 ≤ D) (hx : 0 ≤ x) (hc : 0 < c)
    (hsp : 1 ≤ Csp) (hq : x ≤ (q:ℝ)) :
    paperNumericalCount N J K q p D Csp x c ≤
      ENNReal.ofReal (((N:ℝ)*(5+2*q+((J:ℝ)+1)*(((K:ℝ)+1)*D+2*p)))*
         Real.exp (-((1/512:ℝ)*x))) := by
  apply paper_exception_count_le_exponential_ennreal (n := N) (j := J) (K := K) (p := p)
      (q := q) (ell := x) (tail := x) (k := x) (L := 2*c*x) (c := c) (Csp := Csp) hx hD
  · linarith only [hx]
  · linarith only [hx,hq]
  · have hh : (1/512:ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    exact mul_le_mul_of_nonneg_right hh hx
  · linarith only [hx,hq]
  · rw [mul_div_cancel_left₀ _ (by positivity : (2:ℝ)*c ≠ 0)]
    linarith only [hx]
  · linarith only [Real.log_two_gt_d9]
  · norm_num
  · linarith only [hsp]

private theorem paperLog_neg_log_error {d η δ ξ : ℝ}
    (hd : 1 ≤ d) (hη : 0 < η) (hη1 : η ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hξ : 0 < ξ) :
    -Real.log ξ ≤ paperQueryLog d η δ ξ := by
  have hd0 : 0 < d := zero_lt_one.trans_le hd
  have hs0 := Real.sqrt_pos.mpr hδ
  have hs1 : Real.sqrt δ ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hδ1
  unfold paperQueryLog
  rw [Real.log_div hd0.ne' (by positivity), Real.log_mul (by positivity : η*Real.sqrt δ ≠ 0) hξ.ne',
      Real.log_mul hη.ne' hs0.ne']
  linarith only [Real.log_nonneg hd, Real.log_nonpos hη.le hη1, Real.log_nonpos hs0.le hs1]

/-- Choose a single confidence such that the *sum* of the actual rounded
site/candidate failure count and the active-step corrector error is ≤ ξ².
There are no assumptions about N, J, p, q, K, or the size of a numerical
failure probability. The only source-schedule premise beyond positivity is
the certified inverse-step envelope `1/ch ≤ I*C^3`.  An arbitrary larger
confidence works too. Clamping a visit budget at N cannot affect any active
visit; the conclusion actually holds for every m ≤ N. -/
theorem paper_actual_numerical_budget
    {I Cq CPic CJ Cr Cm Csp c : ℝ}
    (hI : 0 ≤ I) (hQ : 1 ≤ Cq) (hPic : 0 ≤ CPic) (hJ : 0 ≤ CJ) (hr : 0 ≤ Cr) (hm : 0 ≤ Cm)
    (hsp : 1 ≤ Csp) (hc : 0 < c) :
    ∃ Cstar : ℝ, 1 ≤ Cstar ∧ ∀ {C d dstar η δ ξ ch : ℝ},
      Cstar ≤ C → 1 ≤ d → 0 ≤ dstar → dstar ≤ d →
      0 < η → η ≤ 1 → 0 < δ → δ ≤ 1 → 0 < ξ → ξ < 1/4 →
      0 < ch → ch ≤ 1 → 1/ch ≤ I*C^3 →
      let L := paperQueryLog d η δ ξ
      let T := paperQueryHorizon d δ ξ
      let D := dstar+L
      let x := C*L
      let σ := ch/(4*x)
      let N := paperGridCount T D σ
      let J := paperGridDepth T D σ η
      let K := Nat.ceil (CPic*x)
      let q := Nat.ceil (Cq*x)
      let p := fullHorizonPaidCount (paperPaidRows Cr Cm η) (paperPaidDepth CJ η)
      ∀ m : ℕ, m ≤ N →
        paperNumericalCount N J K q p D Csp x c + ENNReal.ofReal (paperCorrectorNumerical m x)
          ≤ ENNReal.ofReal (ξ^2) := by
  let A := 180*Real.exp 1+4
  let P := paperPredictorCubic CJ Cr Cm
  let G := 3+1/Real.log 2
  let W := (1+2*I)*(5+2*(Cq+1)+2*G*((CPic+2)+P))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hP : 0 ≤ P := by dsimp [P,paperPredictorCubic]; positivity
  have hG : 0 ≤ G := by dsimp [G]; have := Real.log_pos (by norm_num : (1:ℝ)<2); positivity
  have hQ0 : 0 ≤ Cq := zero_le_one.trans hQ
  have hW : 0 ≤ W := by dsimp [W]; positivity
  obtain ⟨Cs,hs,habs⟩ := paper_joint_confidence_for_exception_envelope (α := 1/512) (W := (1+A)*W)
    (by norm_num) (by positivity) 3
  refine ⟨Cs,hs,?_⟩
  intro C d e η δ ξ ch hCs hd he hed hη hη1 hδ hδ1 hξ hξ4 hch hch1 hinv L T D x σ N J K q p m hmN
  have hC : 1 ≤ C := hs.trans hCs
  have hξ1 : ξ ≤ 1 := by linarith only [hξ4]
  have hLC := paper_query_log_bounds hd hη hη1 hδ hδ1 hξ hξ4
  have hL : 1 ≤ L := hLC.1
  have heE : e ≤ Real.exp L := hed.trans hLC.2.1
  have hDE : D ≤ 2*Real.exp L := by dsimp only [D]; linarith only [heE,Real.add_one_le_exp L]
  have hD : 1 ≤ D := by dsimp only [D]; linarith only [he,hL]
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  have hDpos := zero_lt_one.trans_le hD
  have hT := paper_query_horizon_bounds hd hη hη1 hδ hδ1 hξ hξ1
  have hTL : T ≤ L := hT.2
  have hT1 : 1 ≤ T := by
    have hh : Real.exp 2 ≤ d/(δ*ξ^2) := by
      have h16 : (16:ℝ) ≤ d/(δ*ξ^2) := by
        apply (le_div_iff₀ (by positivity)).mpr
        have hδξ := mul_le_mul_of_nonneg_right hδ1 (sq_nonneg ξ)
        have hξsq := pow_le_pow_left₀ hξ.le hξ4.le 2
        linarith only [hδξ,hξsq,hd]
      rw [show (2:ℝ)=1+1 by norm_num, Real.exp_add]
      exact (mul_le_mul (Real.exp_one_lt_three.le) (Real.exp_one_lt_three.le) (Real.exp_pos _).le
        (by norm_num : (0:ℝ) ≤ 3)).trans (by norm_num; linarith only [h16])
    have hh' := (Real.le_log_iff_exp_le (by positivity : 0 < d/(δ*ξ^2))).mpr hh
    change 1 ≤ Real.log (d/(δ*ξ^2))/2
    linarith only [hh']
  have hx : 1 ≤ x := one_le_mul_of_one_le_of_one_le hC hL
  have hxp := zero_lt_one.trans_le hx
  have hx0 := hxp.le
  have hσ : 0 < σ := div_pos hch (by positivity)
  have hEq : 4*σ = ch/x := by dsimp only [σ]; field_simp
  have hcount : 1 ≤ T*D/(4*σ) := by
    rw [hEq,div_div_eq_mul_div]
    apply (le_div_iff₀ hch).mpr
    simpa only [one_mul] using hch1.trans (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hT1 hD) hx)
  have hTpos := zero_lt_one.trans_le hT1
  have hNbd := (fine_step_rounding hTpos hDpos hσ hcount).2.2.2
  rw [hEq,div_div_eq_mul_div] at hNbd
  have hPow := (coarse_step_rounding hTpos hD hσ hη hη1 hcount).2.2.2
  have hPow' : (2:ℝ)^J ≤ 2*Real.sqrt (e+L) :=
    hPow.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
  have hJbd := paper_grid_depth_le he hL heE hPow'
  have hJ1 : (J:ℝ)+1 ≤ G*L := by dsimp only [G]; linarith only [hJbd,hL]
  have hKbd : (K:ℝ)+1 ≤ (CPic+2)*x := by
    have h := (Nat.ceil_lt_add_one (mul_nonneg hPic hx0)).le
    dsimp only [K]
    linarith only [h,hx]
  have hqbd : (q:ℝ) ≤ (Cq+1)*x := by
    have h := (Nat.ceil_lt_add_one (mul_nonneg hQ0 hx0)).le
    dsimp only [q]
    linarith only [h,hx]
  have hqx : x ≤ (q:ℝ) := (le_mul_of_one_le_left hx0 hQ).trans (Nat.le_ceil _)
  have hpbd : (p:ℝ) ≤ P*L^3 := paperPaidCount_le_cubic hJ hr hm hLC.2.2.1 hLC.2.2.2
  let X := (N:ℝ)*(5+2*q+((J:ℝ)+1)*(((K:ℝ)+1)*D+2*p))
  have henv : X ≤ W*C^(3+2)*L^6*Real.exp (2*L) :=
    paper_exception_prefactor_envelope (n := (N:ℝ)) (D := D) (q := (q:ℝ)) (j := (J:ℝ))
      (K := (K:ℝ)) (p := (p:ℝ)) 3 hC hL hTL hD0 hDE hch hI hinv hNbd
      (by positivity) hJ1 (by positivity) hpbd (by positivity) hKbd (by positivity)
      (by positivity) hG hP (by positivity) hqbd
  have hsum : (1+A)*X ≤ ((1+A)*W)*C^(3+2)*L^6*Real.exp (2*L) := by
    convert mul_le_mul_of_nonneg_left henv (by positivity : 0 ≤ 1+A) using 1; ring
  have hfin := habs (C := C) hCs hL hξ (paperLog_neg_log_error hd hη hη1 hδ hδ1 hξ) hsum
  let E := Real.exp (-((1/512:ℝ)*x))
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hnX : (N:ℝ) ≤ X := by
    apply le_mul_of_one_le_right (Nat.cast_nonneg N)
    have hpos : 0 ≤ ((J:ℝ)+1)*(((K:ℝ)+1)*D+2*p) := by positivity
    linarith only [hpos, Nat.cast_nonneg q (α := ℝ)]
  have hCor : paperCorrectorNumerical m x ≤ A*X*E := by
    calc
      _ ≤ (m:ℝ)*(A*E) := mul_le_mul_of_nonneg_left (corrector_cell_exp x hx0) (Nat.cast_nonneg _)
      _ ≤ X*(A*E) := mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hmN).trans hnX) (mul_nonneg hA hE)
      _ = _ := by ring
  have hFail : paperNumericalCount N J K q p D Csp x c ≤ ENNReal.ofReal (X*E) :=
    scheduled_count_exp N J K q p hD0 hx0 hc hsp hqx
  refine (add_le_add hFail (ENNReal.ofReal_le_ofReal hCor)).trans ?_
  rw [← ENNReal.ofReal_add (by dsimp only [X]; positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = (1+A)*X*E := by ring
    _ ≤ _ := hfin

end SqrtDiffusion.NovemberGridPadding.SinglePath
