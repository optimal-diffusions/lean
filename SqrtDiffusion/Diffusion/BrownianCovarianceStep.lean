import SqrtDiffusion.Diffusion.BrownianPartialMoments

/-! # Exact covariance recursion, including every old–new cross term -/
noncomputable section
namespace SqrtDiffusion.Diffusion.Brownian
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

private theorem cov_add_left {X Y Z : Seed → ℝ}
    (hX : MemLp X 2 seedMeasure) (hY : MemLp Y 2 seedMeasure) (hZ : MemLp Z 2 seedMeasure) :
    cov[fun ω => X ω+Y ω,Z;seedMeasure] = cov[X,Z;seedMeasure]+cov[Y,Z;seedMeasure] :=
  covariance_add_left hX hY hZ

private theorem cov_add_right {X Y Z : Seed → ℝ}
    (hX : MemLp X 2 seedMeasure) (hY : MemLp Y 2 seedMeasure) (hZ : MemLp Z 2 seedMeasure) :
    cov[X,fun ω => Y ω+Z ω;seedMeasure] = cov[X,Y;seedMeasure]+cov[X,Z;seedMeasure] :=
  covariance_add_right hX hY hZ

private theorem memLp_average {X Y : Seed → ℝ}
    (hX : MemLp X 2 seedMeasure) (hY : MemLp Y 2 seedMeasure) :
    MemLp (fun ω => (X ω+Y ω)/2) 2 seedMeasure := by
  simpa only [div_eq_mul_inv,Pi.add_apply] using (hX.add hY).mul_const (2:ℝ)⁻¹

private theorem cov_add_add {X Y Z V : Seed → ℝ}
    (hX : MemLp X 2 seedMeasure) (hY : MemLp Y 2 seedMeasure)
    (hZ : MemLp Z 2 seedMeasure) (hV : MemLp V 2 seedMeasure) :
    cov[fun ω => X ω+Y ω,fun ω => Z ω+V ω;seedMeasure] =
      (cov[X,Z;seedMeasure]+cov[X,V;seedMeasure]) +
      (cov[Y,Z;seedMeasure]+cov[Y,V;seedMeasure]) := by
  change cov[X+Y,Z+V;seedMeasure] = _
  rw [covariance_add_left hX hY (hZ.add hV),
    covariance_add_right hX hZ hV,covariance_add_right hY hZ hV]

abbrev dyadicCov (m r s : ℕ) : ℝ :=
  cov[fun ω => dyadicValue m ω r,fun ω => dyadicValue m ω s;seedMeasure]

theorem dyadicCov_comm (m r s : ℕ) : dyadicCov m r s = dyadicCov m s r := covariance_comm _ _

theorem dyadicCov_zero (r s : ℕ) : dyadicCov 0 r s = (r:ℝ)*(s:ℝ) := by
  simp only [dyadicCov,dyadicValue_zero,covariance_const_mul_left,covariance_const_mul_right,
    seed_covariance,ite_true,mul_one]
  ring

theorem dyadicCov_even_even (m r s : ℕ) :
    dyadicCov (m+1) (2*r) (2*s) = dyadicCov m r s := by
  simp only [dyadicCov,dyadicValue_even]

theorem dyadicCov_even_odd (m r : ℕ) {s : ℕ} (hs : s < 2^m) :
    dyadicCov (m+1) (2*r) (2*s+1) = (dyadicCov m r s+dyadicCov m r (s+1))/2 := by
  simp only [dyadicCov,dyadicValue_even,dyadicValue_odd m _ hs]
  rw [cov_add_right (dyadicValue_memLp m r 2)
    (memLp_average (dyadicValue_memLp m s 2) (dyadicValue_memLp m (s+1) 2))
    ((seed_eval_memLp (2^m+s) 2).const_mul (amplitude m)),
    covariance_fun_div_right,cov_add_right (dyadicValue_memLp m r 2)
      (dyadicValue_memLp m s 2) (dyadicValue_memLp m (s+1) 2),
    covariance_const_mul_right,dyadicValue_covariance_future (by omega),mul_zero,add_zero]

theorem dyadicCov_odd_odd (m : ℕ) {r s : ℕ} (hr : r < 2^m) (hs : s < 2^m) :
    dyadicCov (m+1) (2*r+1) (2*s+1) =
      (dyadicCov m r s+dyadicCov m r (s+1)+
        dyadicCov m (r+1) s+dyadicCov m (r+1) (s+1))/4 +
      amplitude m ^ 2 * (if r=s then 1 else 0) := by
  let X : Seed → ℝ := fun ω => (dyadicValue m ω r+dyadicValue m ω (r+1))/2
  let Y : Seed → ℝ := fun ω => (dyadicValue m ω s+dyadicValue m ω (s+1))/2
  let M : Seed → ℝ := fun ω => amplitude m*ω (2^m+r)
  let N : Seed → ℝ := fun ω => amplitude m*ω (2^m+s)
  have hX : MemLp X 2 seedMeasure :=
    memLp_average (dyadicValue_memLp m r 2) (dyadicValue_memLp m (r+1) 2)
  have hY : MemLp Y 2 seedMeasure :=
    memLp_average (dyadicValue_memLp m s 2) (dyadicValue_memLp m (s+1) 2)
  have hM : MemLp M 2 seedMeasure := (seed_eval_memLp (2^m+r) 2).const_mul _
  have hN : MemLp N 2 seedMeasure := (seed_eval_memLp (2^m+s) 2).const_mul _
  have hXN : cov[X,N;seedMeasure] = 0 := by
    unfold X N
    rw [covariance_const_mul_right,covariance_fun_div_left,
      cov_add_left (dyadicValue_memLp m r 2) (dyadicValue_memLp m (r+1) 2)
        (seed_eval_memLp (2^m+s) 2),
      dyadicValue_covariance_future (by omega),dyadicValue_covariance_future (by omega)]
    ring
  have hMY : cov[M,Y;seedMeasure] = 0 := by
    rw [covariance_comm]
    unfold Y M
    rw [covariance_const_mul_right,covariance_fun_div_left,
      cov_add_left (dyadicValue_memLp m s 2) (dyadicValue_memLp m (s+1) 2)
        (seed_eval_memLp (2^m+r) 2),
      dyadicValue_covariance_future (by omega),dyadicValue_covariance_future (by omega)]
    ring
  have hMN : cov[M,N;seedMeasure] = amplitude m ^ 2 * (if r=s then 1 else 0) := by
    simp only [M,N,covariance_const_mul_left,covariance_const_mul_right,seed_covariance,
      Nat.add_left_cancel_iff]
    ring
  have hXY : cov[X,Y;seedMeasure] =
      (dyadicCov m r s+dyadicCov m r (s+1)+
        dyadicCov m (r+1) s+dyadicCov m (r+1) (s+1))/4 := by
    unfold X Y
    rw [covariance_fun_div_left,covariance_fun_div_right,
      cov_add_add (dyadicValue_memLp m r 2) (dyadicValue_memLp m (r+1) 2)
        (dyadicValue_memLp m s 2) (dyadicValue_memLp m (s+1) 2)]
    dsimp only [dyadicCov]
    ring
  simp only [dyadicCov,dyadicValue_odd m _ hr,dyadicValue_odd m _ hs]
  change cov[fun ω => X ω+M ω,fun ω => Y ω+N ω;seedMeasure] = _
  rw [cov_add_add hX hM hY hN,hXN,hMY,hMN,hXY]
  ring

end SqrtDiffusion.Diffusion.Brownian
