import SqrtDiffusion.November.CorrectedDriverPhysicalSkeleton

set_option warningAsError true
set_option maxHeartbeats 800000
open MeasureTheory ProbabilityTheory Real Set Filter
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November.CorrectedDriver
variable {ι : Type*} [Fintype ι] {a b : ℝ}
local notation "E" => EuclideanSpace ℝ ι
variable (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]

def logSkeleton (q : E→ℝ) (g : ℕ→E→E) (s : ℝ) (k : ℕ) (x : Fin (k+1) → E) :=
  log (q (x 0)) + ∑ i : Fin k, log (noiseDensity s (x i.succ-g i (x i.castSucc)))

theorem skeletonDensity_log {q : E→ℝ} (hq : ∀ x, 0<q x) (g : ℕ→E→E) {s : ℝ}
    (hs : s≠0) (k : ℕ) (x : Fin (k+1)→E) :
    skeletonDensity q g s k x = ENNReal.ofReal (exp (logSkeleton q g s k x)) := by
  unfold skeletonDensity logSkeleton
  rw [exp_add,exp_log (hq _),exp_sum,ENNReal.ofReal_mul (hq _).le,
    ENNReal.ofReal_prod_of_nonneg]
  · congr 1
    apply Finset.prod_congr rfl;intro i _;rw [exp_log (noiseDensity_pos hs _)]
  · intro i _;exact (exp_pos _).le

private theorem logNoiseEuler {η h : ℝ} (ep : 0<η) (hp : 0<h) (x y F : E) :
    let c := sqrt (2*η)*sqrt h
    log (noiseDensity c (y-(x+h • F))) =
      log (|(c^Module.finrank ℝ E)⁻¹| *gaussianConstant ι) - ‖(y-x)-h • F‖^2/(4*η*h) := by
  intro c
  have cpos : 0<c := mul_pos (sqrt_pos.mpr (by positivity)) (sqrt_pos.mpr hp)
  have c2 : c^2=(2*η)*h := by dsimp [c];rw [mul_pow,sq_sqrt (by positivity),sq_sqrt hp.le]
  unfold noiseDensity
  rw [←mul_assoc,log_mul (mul_pos (abs_pos.mpr (inv_ne_zero (pow_ne_zero _ cpos.ne'))) gaussianConstant_pos).ne' (exp_ne_zero _),log_exp,norm_smul,
    Real.norm_eq_abs,mul_pow (|c⁻¹|) ‖y-(x+h • F)‖,sq_abs,inv_pow,c2,show y-(x+h • F)=(y-x)-h • F by abel]
  field_simp;ring

theorem cell_log_transition {η h : ℝ} (ep : 0<η) (hp : 0<h) (u : ℝ) (x y : E) :
    let c := sqrt (2*η)*sqrt h
    log (cellRatio π₀ η u h x y) =
      log (outputDensity π₀ u x)-log (outputDensity π₀ (u+h) y) +
      log (noiseDensity c (y-(x+h • reverseDrift π₀ η u x))) -
      log (noiseDensity c (x-(y+h • backwardDrift π₀ η (u+h) y))) := by
  intro c
  rw [logNoiseEuler ep hp,logNoiseEuler ep hp]
  rw [cellRatio,log_div (mul_pos (outputDensity_pos _ _ _) (exp_pos _)).ne' (mul_pos (outputDensity_pos _ _ _) (exp_pos _)).ne',
    log_mul (outputDensity_pos _ _ _).ne' (exp_ne_zero _),log_mul (outputDensity_pos _ _ _).ne' (exp_ne_zero _),log_exp,log_exp]
  ring

private theorem telescoping {k : ℕ} (p : Fin (k+1)→ℝ) :
    (∑ i : Fin k, (p i.castSucc-p i.succ))=p 0-p (Fin.last k) := by
  rw [Finset.sum_sub_distrib]
  linarith [Fin.sum_univ_castSucc p,Fin.sum_univ_succ p]

def forwardMean (η : ℝ) (hab : a≤b) (n j : ℕ) (x : E) :=
  x+dyadicMeshWidth a b n • reverseDrift π₀ η (node hab n j) x

def backwardMean (η : ℝ) (hab : a≤b) (n j : ℕ) (x : E) :=
  x+dyadicMeshWidth a b n • backwardDrift π₀ η (node hab n (2^n-j)) x

/-- Exact density quotient on every ordered nodal array, with the backward
chain read in the opposite order. Both endpoint channel densities are included. -/
theorem ordered_log_ratio {η : ℝ} (ep : 0<η) (hab : a<b) (n : ℕ) (x : Fin (2^n+1)→E) :
    let h := dyadicMeshWidth a b n
    let c := sqrt (2*η)*sqrt h
    let f := forwardMean π₀ η hab.le n
    let g := backwardMean π₀ η hab.le n
    logSkeleton (outputDensity π₀ a) f c (2^n) x-
      logSkeleton (outputDensity π₀ b) g c (2^n) (fun i => x i.rev) =
      ∑ i : Fin (2^n), log (cellRatio π₀ η (node hab.le n i) h (x i.castSucc) (x i.succ)) := by
  intro h c f g
  let N := 2^n
  let u := node hab.le n
  let q := fun i : Fin (N+1) => log (outputDensity π₀ (u i) (x i))
  let A := fun i : Fin N => log (noiseDensity c (x i.succ-f i (x i.castSucc)))
  let B := fun i : Fin N => log (noiseDensity c (x i.castSucc-(x i.succ+h • backwardDrift π₀ η (u (i.val+1)) (x i.succ))))
  have hp : 0<h := div_pos (sub_pos.mpr hab) (by positivity)
  have width (i : Fin N) : (u i).val+h=(u (i.val+1)).val := by linarith [node_width hab.le n i i.isLt]
  have cells (i : Fin N) :
      log (cellRatio π₀ η (u i) h (x i.castSucc) (x i.succ)) =
        (q i.castSucc-q i.succ)+A i-B i := by
    rw [cell_log_transition π₀ ep hp,width i]
    rfl
  have other (i : Fin N) :
      log (noiseDensity c (x i.succ.rev-g i (x i.castSucc.rev)))=B i.rev := by
    rw [Fin.rev_succ,Fin.rev_castSucc]
    have sub : 2^n-i.val=i.rev.val+1 := by change N-i.val=N-(i.val+1)+1;omega
    dsimp only [B,g,backwardMean];rw [sub]
  have revSum : (∑ i : Fin N, log (noiseDensity c (x i.succ.rev-g i (x i.castSucc.rev))))=∑ i : Fin N,B i := by
    simp_rw [other]
    exact Equiv.sum_comp (Fin.revPerm (n:=N)) B
  have q0 : q 0=log (outputDensity π₀ a (x 0)) := by simp [q,u,node]
  have qN : q (Fin.last N)=log (outputDensity π₀ b (x (Fin.last N))) := by simp [q,u,node,N]
  unfold logSkeleton
  simp only [Fin.rev_zero]
  rw [revSum]
  have total := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => cells i)
  rw [total,Finset.sum_sub_distrib,Finset.sum_add_distrib,telescoping,q0,qN]
  dsimp only [A];ring

end SqrtDiffusion.November.CorrectedDriver
