import SqrtDiffusion.November.PersistenceSamplerBudget

set_option warningAsError true
open MeasureTheory ProbabilityTheory Real Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- One compatible absolute choice for the confidence, mesh, window reserve
and polynomial union budget when U≤8L₀. The constants are proof witnesses. -/
theorem persistence_literal_calibration {L₀ d : ℝ} (h₀ : 1≤L₀) (hd : 0≤d) (dim : d≤exp L₀) :
    let C := (1024:ℝ)
    let ch := (1/10^19:ℝ)
    let A := (4096000000:ℕ)
    let CM := (10^44:ℝ)
    C*ch≤(1/16200000:ℝ)^2 ∧ 4000000*C≤(A:ℝ) ∧
    194560000000000*(2*(A:ℝ)+3)≤CM*ch ∧
    log (52*(2*8*C/ch+1))≤C-5 ∧
    log (60000000*(C*(d+L₀))^2)≤C*L₀ := by
  intro C ch A CM
  refine ⟨by norm_num [C,ch],by norm_num [C,A],by norm_num [CM,A,ch],?_,?_⟩
  · apply (log_le_iff_le_exp (by norm_num [C,ch])).mpr
    have big := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) exp_one_gt_two.le 100
    rw [←exp_nat_mul] at big
    calc
      _ ≤ (2:ℝ)^100 := by norm_num [C,ch]
      _ ≤ _ := big
      _ ≤ _ := exp_le_exp.mpr (by norm_num [C])
  · have large : 64≤C*L₀ := by dsimp only [C];linarith
    have logC : log C≤10 := by
      rw [show C=(2:ℝ)^10 by norm_num [C],log_pow]
      have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
      norm_num at h ⊢
      linarith
    have hp := persistence_log_budget (n:=C*exp L₀) (d:=C*d) (p:=C*L₀) (by dsimp only [C];positivity)
      (by dsimp only [C];positivity) (mul_le_mul_of_nonneg_left dim (by norm_num [C])) large
      (by rw [log_mul (by norm_num [C]) (exp_pos _).ne',log_exp];dsimp only [C] at *;linarith)
    simpa only [mul_add] using hp

/-- The manuscript logarithm itself controls d, the target error budget,
and U when T=C_T n/ξ². No upper bound on d★ beyond d★≤n is needed. -/
theorem persistence_manuscript_clock {n d η δ ξ CT : ℝ}
    (hn : 1≤n) (hd : d≤n) (he : η∈Ioc 0 1) (hδ : δ∈Ioc 0 1) (hx : ξ∈Ioc 0 1)
    (CT1 : 1≤CT) :
    let L₀ := log (n/(η*sqrt δ*ξ))
    let T := CT*n/ξ^2
    let U := log (T/δ)/2
    d≤exp L₀ ∧ exp (-2*L₀)≤ξ^2 ∧ exp (-(4*U))≤ξ^2 ∧ U≤L₀+log CT/2 := by
  intro L₀ T U
  have np : 0<n := by linarith
  have cp : 0<CT := by linarith
  have sp := sqrt_pos.mpr hδ.1
  have s1 : sqrt δ≤1 := (sqrt_le_iff.mpr ⟨by norm_num,by nlinarith only [hδ.2]⟩)
  have es := mul_pos he.1 sp
  have ep := mul_pos es hx.1
  have e1 : η*sqrt δ≤1 := (mul_le_mul he.2 s1 sp.le zero_le_one).trans_eq (one_mul 1)
  have esx : η*sqrt δ*ξ≤1 := (mul_le_mul e1 hx.2 hx.1.le zero_le_one).trans_eq (one_mul 1)
  have L : exp L₀=n/(η*sqrt δ*ξ) := exp_log (div_pos np ep)
  have Tpos : 0<T := div_pos (mul_pos cp np) (sq_pos_of_pos hx.1)
  refine ⟨hd.trans (by rw [L];exact (le_div_iff₀ ep).mpr (by simpa only [mul_one] using mul_le_mul_of_nonneg_left esx np.le)),?_,?_,?_⟩
  · rw [show -2*L₀= -(L₀+L₀) by ring,exp_neg,exp_add,L]
    have z : η*sqrt δ*ξ/n≤ξ := (div_le_iff₀ np).mpr
      (by nlinarith only [mul_le_mul_of_nonneg_right (e1.trans hn) hx.1.le])
    calc
      _ = (η*sqrt δ*ξ/n)^2 := by field_simp
      _ ≤ _ := pow_le_pow_left₀ (div_nonneg ep.le np.le) z 2
  · apply persistence_horizon_failure hδ.1 hδ.2 Tpos hx.1 hx.2
    change 1≤CT*n/ξ^2*ξ^2
    rw [div_mul_cancel₀ _ (sq_pos_of_pos hx.1).ne']
    exact one_le_mul_of_one_le_of_one_le CT1 hn
  · have logs : 2*log (sqrt δ)=log δ := by
      rw [←sq_sqrt hδ.1.le] at ⊢
      simp only [sqrt_sq (sqrt_nonneg _),log_pow,Nat.cast_ofNat]
    have l : L₀=log n-log η-log (sqrt δ)-log ξ := by
      dsimp only [L₀];rw [log_div np.ne' ep.ne',log_mul es.ne' hx.1.ne',log_mul he.1.ne' sp.ne'];ring
    dsimp only [U,T]
    rw [log_div Tpos.ne' hδ.1.ne',log_div (mul_pos cp np).ne' (sq_pos_of_pos hx.1).ne',
      log_mul cp.ne' np.ne',log_pow,l]
    nlinarith only [logs,log_nonneg hn,log_nonpos he.1.le he.2]

end SqrtDiffusion.November
