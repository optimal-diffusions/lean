import SqrtDiffusion.Algorithm.NovemberPaperLiteralOutput

/-! The increasing physical-variance schedule for the variance-exploding
specialization of Chen--Chewi--Daskalakis--Rakhlin, arXiv:2602.01338v2,
Algorithm 2 / Theorem 4.3. There are K heat transitions, hence K+1
noised marginals. The source's conditional variance parameter is the
difference between successive heat variances (not the main sampler's η).
The two score terms of its Proposition F.2 are both explicitly charged. -/
noncomputable section
open MeasureTheory Set SqrtDiffusion.Diffusion
open scoped ENNReal
namespace SqrtDiffusion.NovemberGridPadding.SinglePath.PaperPhysicalInput
variable {d : ℕ} (X : PaperPhysicalInput d)
local notation "V" => EuclideanSpace ℝ (Fin d)

def forsCount (G : ℝ) : ℕ := Nat.ceil (4*X.T*G)
def forsClock (K i : ℕ) : ℝ := X.b-(i:ℝ)/(K:ℝ)*X.T
def forsVariance (K i : ℕ) : ℝ := Oracle.noiseVariance (X.forsClock K i)
def forsIncrement (K i : ℕ) : ℝ := X.forsVariance K (i+1)-X.forsVariance K i
def forsLogStep (K : ℕ) : ℝ := 2*X.T/(K:ℝ)
def forsStepRatio (K : ℕ) : ℝ := Real.exp (X.forsLogStep K)-1

theorem fors_horizon_pos : 0 < X.T := by
  have h := paper_initialClock_lt_terminalClock X.hAmbient X.deltaPos X.deltaLe X.xiPos
    (X.xiLt.trans (by norm_num))
  have hab : X.a < X.b := by
    change -(1/2:ℝ)*Real.log ((d:ℝ)/X.ξ^2) < -Real.log X.δ/2
    linarith only [h]
  exact X.time_width ▸ sub_pos.mpr hab

theorem forsCount_pos {G : ℝ} (hG : 0 < G) : 0 < X.forsCount G :=
  Nat.ceil_pos.mpr (mul_pos (mul_pos (by norm_num) X.fors_horizon_pos) hG)

theorem forsClock_mem {K i : ℕ} (hK : 0 < K) (hi : i ≤ K) :
    X.forsClock K i ∈ Icc X.a X.b := by
  have hN : 0 < (K:ℝ) := by exact_mod_cast hK
  have h0 : 0 ≤ (i:ℝ)/(K:ℝ) := by positivity
  have h1 : (i:ℝ)/(K:ℝ) ≤ 1 := (div_le_one hN).mpr (by exact_mod_cast hi)
  have hp := X.fors_horizon_pos
  unfold forsClock
  constructor
  · have he := mul_le_mul_of_nonneg_right h1 hp.le
    linarith only [X.time_width,he]
  · exact sub_le_self _ (mul_nonneg h0 hp.le)

theorem forsVariance_zero (K : ℕ) : X.forsVariance K 0 = X.δ := by
  simp only [forsVariance,forsClock,Nat.cast_zero,zero_div,zero_mul,sub_zero,Oracle.noiseVariance,
    b,executedEnd]
  rw [show -2*(-Real.log X.δ/2) = Real.log X.δ by ring,Real.exp_log X.deltaPos]

theorem forsVariance_last {K : ℕ} (hK : 0 < K) : X.forsVariance K K = d/X.ξ^2 := by
  have hN : 0 < (K:ℝ) := by exact_mod_cast hK
  have he : X.b-X.T=X.a := by linarith only [X.time_width]
  simp only [forsVariance,forsClock,div_self hN.ne',one_mul,he,Oracle.noiseVariance,a,executedStart]
  rw [show -2*(-(1/2:ℝ)*Real.log (d/X.ξ^2)) = Real.log (d/X.ξ^2) by ring,
    Real.exp_log (div_pos (zero_lt_one.trans_le X.hAmbient) (sq_pos_of_pos X.xiPos))]

theorem forsVariance_pos (K i : ℕ) : 0 < X.forsVariance K i := Real.exp_pos _

theorem forsVariance_succ (K i : ℕ) : X.forsVariance K (i+1) =
    X.forsVariance K i * Real.exp (X.forsLogStep K) := by
  unfold forsVariance Oracle.noiseVariance forsClock forsLogStep
  rw [← Real.exp_add,Nat.cast_add,Nat.cast_one]
  congr 1
  ring

theorem forsIncrement_formula (K i : ℕ) :
    X.forsIncrement K i = X.forsVariance K i * X.forsStepRatio K := by
  rw [forsIncrement, X.forsVariance_succ, forsStepRatio, mul_sub, mul_one]

theorem forsIncrement_succ (K i : ℕ) : X.forsIncrement K (i+1) =
    X.forsIncrement K i * Real.exp (X.forsLogStep K) := by
  rw [X.forsIncrement_formula, X.forsIncrement_formula, X.forsVariance_succ]
  ring

theorem forsStepRatio_pos {K : ℕ} (hK : 0 < K) : 0 < X.forsStepRatio K := by
  have hN : 0 < (K:ℝ) := by exact_mod_cast hK
  unfold forsStepRatio
  exact sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos (mul_pos (by norm_num) X.fors_horizon_pos) hN))

/-- With this round-up, the geometric score-charge sum is at most
four times the normalized clock width, and every heat increment is at most
its current variance divided by G. -/
theorem forsStepRatio_budget {G : ℝ} (hG : 1 ≤ G) :
    let K := X.forsCount G
    G*X.forsStepRatio K ≤ 1 ∧ (K:ℝ)*X.forsStepRatio K ≤ 4*X.T := by
  intro K
  have hN : 0 < (K:ℝ) := by exact_mod_cast X.forsCount_pos (zero_lt_one.trans_le hG)
  have hceil : 4*X.T*G ≤ (K:ℝ) := Nat.le_ceil _
  have ht := X.fors_horizon_pos
  let z := X.forsLogStep K
  have hz : 0 < z := div_pos (by positivity) hN
  have hzle : z ≤ 1/2 := by
    unfold z forsLogStep
    apply (div_le_iff₀ hN).2
    nlinarith only [hceil,mul_nonneg ht.le (sub_nonneg.mpr hG)]
  have he := Real.exp_bound_div_one_sub_of_interval hz.le (hzle.trans_lt (by norm_num))
  have hden : 0 < 1-z := by linarith
  have hr : X.forsStepRatio K ≤ 2*z := by
    change Real.exp z - 1 ≤ 2*z
    have hrat : 1/(1-z) ≤ 1+2*z := (div_le_iff₀ hden).2 (by
      nlinarith only [mul_nonneg hz.le (sub_nonneg.mpr hzle)])
    linarith only [he,hrat]
  have heq : (K:ℝ)*z = 2*X.T := by
    unfold z forsLogStep
    field_simp
  constructor
  · have hGN : G*(2*z) ≤ 1 := by
      unfold z forsLogStep
      field_simp
      nlinarith only [hceil]
    exact (mul_le_mul_of_nonneg_left hr (zero_le_one.trans hG)).trans hGN
  · have hl := mul_le_mul_of_nonneg_left hr hN.le
    nlinarith only [hl,heq]

theorem forsVariance_mesh_reserve {G : ℝ} (hG : 1 ≤ G) (i : ℕ) :
    G * X.forsIncrement (X.forsCount G) i ≤ X.forsVariance (X.forsCount G) i := by
  have hb := (X.forsStepRatio_budget hG).1
  have hv := (X.forsVariance_pos (X.forsCount G) i).le
  rw [X.forsIncrement_formula]
  nlinarith only [mul_nonneg hv (sub_nonneg.mpr hb)]

/-- Physical two-neighbor score contract of CCDR v2, Eq. (40).
Both evaluations use the actual physical laws at their own heat variance. -/
theorem fors_two_neighbor_score_charge {G : ℝ} (hG : 1 ≤ G)
    (loss : ℝ → ℝ) {e : ℝ}
    (hmse : ∀ u ∈ Icc X.a X.b, Oracle.noiseVariance u * loss u ≤ e^2) :
    let K := X.forsCount G
    (∑ i : Fin K,
      ((X.forsIncrement K i * (X.forsVariance K (i.val+1)/X.forsVariance K i)) *
          loss (X.forsClock K (i.val+1)) +
        X.forsIncrement K i * loss (X.forsClock K i))) ≤ 8*X.T*e^2 := by
  intro K
  have hK : 0 < K := X.forsCount_pos (zero_lt_one.trans_le hG)
  have hr := (X.forsStepRatio_pos hK).le
  have one (i : Fin K) :
      (X.forsIncrement K i * (X.forsVariance K (i.val+1)/X.forsVariance K i)) *
          loss (X.forsClock K (i.val+1)) +
          X.forsIncrement K i * loss (X.forsClock K i) ≤ 2*(X.forsStepRatio K*e^2) := by
    have h0 := hmse _ (X.forsClock_mem hK i.isLt.le)
    have h1 := hmse _ (X.forsClock_mem hK i.isLt)
    change X.forsVariance K i * _ ≤ _ at h0
    change X.forsVariance K (i.val+1) * _ ≤ _ at h1
    rw [X.forsIncrement_formula]
    have hv := (X.forsVariance_pos K i).ne'
    calc
      _ = X.forsStepRatio K*(X.forsVariance K (i.val+1)*loss (X.forsClock K (i.val+1))) +
        X.forsStepRatio K*(X.forsVariance K i*loss (X.forsClock K i)) := by field_simp
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left h0 hr,mul_le_mul_of_nonneg_left h1 hr]
  calc
    _ ≤ ∑ _i : Fin K, 2*(X.forsStepRatio K*e^2) := Finset.sum_le_sum fun i _ => one i
    _ = 2*((K:ℝ)*X.forsStepRatio K)*e^2 := by simp; ring
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right (X.forsStepRatio_budget hG).2 (sq_nonneg e)]


def forsRawLoss (prior : Measure V) [IsProbabilityMeasure prior]
    (score : ℝ → V → V) (u : ℝ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (‖score (Oracle.noiseVariance u) z - Oracle.physicalScore prior u z‖^2)
    ∂Oracle.physicalOutputLaw prior u

/-- No finite-error assumption is lost by the use of real-valued row losses:
we first prove finiteness from the actual variance-weighted score hypothesis. -/
theorem fors_raw_score_contract (prior : Measure V) [IsProbabilityMeasure prior]
    (score : ℝ → V → V) (e : ℝ)
    (hraw : ∀ u ∈ Icc X.a X.b, ENNReal.ofReal (Oracle.noiseVariance u) *
      forsRawLoss prior score u ≤ ENNReal.ofReal (e^2)) :
    ∀ u ∈ Icc X.a X.b, forsRawLoss prior score u ≠ ∞ ∧
      Oracle.noiseVariance u * (forsRawLoss prior score u).toReal ≤ e^2 := by
  intro u hu
  have hv : 0 < Oracle.noiseVariance u := Real.exp_pos _
  have h := hraw u hu
  constructor
  · intro htop
    have hbad := h.trans_lt ENNReal.ofReal_lt_top
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hv)] at hbad
    exact lt_irrefl _ hbad
  · have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hv.le,
      ENNReal.toReal_ofReal (sq_nonneg e)] using ht

theorem fors_target_law (prior : Measure V) (K i : ℕ) :
    Oracle.physicalOutputLaw prior (X.forsClock K i) =
      gaussianVarianceTarget prior (X.forsVariance K i) := by
  rw [Oracle.physicalOutputLaw_eq_gaussian_convolution,Oracle.noiseScale_eq_sqrt]
  rfl

theorem fors_count_query_shape {C : ℝ} (hC : 1 ≤ C) :
    (X.forsCount (C*(X.ds+X.L)*X.L) : ℝ) ≤
      (4*C+1)*(X.ds*X.L^2+X.L^3) := by
  have hL : 1 ≤ X.L := (paper_query_log_bounds X.hAmbient X.etaPos X.etaLe X.deltaPos
    X.deltaLe X.xiPos X.xiLt).1
  have hU : X.T ≤ X.L := (paper_query_horizon_bounds X.hAmbient X.etaPos X.etaLe
    X.deltaPos X.deltaLe X.xiPos (X.xiLt.le.trans (by norm_num))).2
  have h0 := X.fors_horizon_pos.le
  have hd : 0 ≤ X.ds := zero_le_one.trans X.intrinsicOne
  have hL0 := zero_le_one.trans hL
  have hc0 := zero_le_one.trans hC
  let G := C*(X.ds+X.L)*X.L
  have hg : 0 ≤ G := by dsimp [G]; positivity
  have hn : (X.forsCount G : ℝ) ≤ 4*X.T*G+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h1 : 1 ≤ X.ds*X.L^2+X.L^3 := by
    have hh := one_le_pow₀ hL (n:=3)
    linarith only [hh,mul_nonneg hd (sq_nonneg X.L)]
  calc
    _ ≤ 4*X.T*G+1 := hn
    _ ≤ 4*X.L*G+(X.ds*X.L^2+X.L^3) :=
      add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU (by norm_num)) hg) h1
    _ = _ := by dsimp [G]; ring

end SqrtDiffusion.NovemberGridPadding.SinglePath.PaperPhysicalInput
