import SqrtDiffusion.November.CorrectedDriverLocalBalance
import SqrtDiffusion.November.CorrectedDriverEuler
import SqrtDiffusion.November.CorrectedDriverVariation

set_option warningAsError true
set_option maxHeartbeats 1300000
open MeasureTheory ProbabilityTheory Real Set Filter Metric
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped Topology InnerProductSpace ENNReal
noncomputable section
namespace SqrtDiffusion.November.CorrectedDriver
variable {ι : Type*} [Fintype ι] {a b : ℝ}
local notation "E" => EuclideanSpace ℝ ι
local notation "Ω" => E × VectorPath a b ι

private theorem quad_compare (C : E →L[ℝ] E) (d z : E) :
    |⟪d,C d⟫_ℝ-⟪z,C z⟫_ℝ|≤‖C‖*‖d-z‖*(‖d‖+‖z‖) := by
  have eq : ⟪d,C d⟫_ℝ-⟪z,C z⟫_ℝ = ⟪d-z,C d⟫_ℝ+⟪z,C (d-z)⟫_ℝ := by
    rw [map_sub,inner_sub_left,inner_sub_right];ring
  rw [eq]
  calc
    _ ≤ |⟪d-z,C d⟫_ℝ|+|⟪z,C (d-z)⟫_ℝ| := abs_add_le .. 
    _ ≤ ‖d-z‖*(‖C‖*‖d‖)+‖z‖*(‖C‖*‖d-z‖) := by
      exact add_le_add ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (C.le_opNorm _) (norm_nonneg _)))
        ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (C.le_opNorm _) (norm_nonneg _)))
    _ = _ := by ring

private theorem shift_error (C : E →L[ℝ] E) {η h B M U V : ℝ} (hη : 0<η) (hh : 0≤h)
    (d z F : E) (step : d = h • F + sqrt (2*η) • z) (cB : ‖C‖≤B) (dM : ‖F‖≤M)
    (bd : ‖d‖≤U) (bz : ‖z‖≤V) :
    |⟪d,C d⟫_ℝ/(2*η) - ⟪C z,z⟫_ℝ|≤ h * ((B*M)/(2*η)*(U+sqrt (2*η)*V)) := by
  let s := sqrt (2*η)
  have hs : 0≤s := sqrt_nonneg _
  have s2 : s*s=2*η := Real.mul_self_sqrt (by positivity)
  have ds : ‖d-s • z‖≤h*M := by rw [step,add_sub_cancel_right,norm_smul,Real.norm_of_nonneg hh];gcongr
  have sz : ‖s • z‖≤s*V := by rw [norm_smul,Real.norm_of_nonneg hs];gcongr
  have inner : ⟪s • z,C (s • z)⟫_ℝ=(2*η)*⟪C z,z⟫_ℝ := by
    rw [map_smul,real_inner_smul_left,real_inner_smul_right,←mul_assoc,s2,real_inner_comm z (C z)]
  have ep : 0<2*η := by positivity
  have dcomp := quad_compare C d (s • z)
  rw [inner] at dcomp
  rw [show ⟪d,C d⟫_ℝ/(2*η)-⟪C z,z⟫_ℝ=(⟪d,C d⟫_ℝ-(2*η)*⟪C z,z⟫_ℝ)/(2*η) by field_simp,abs_div,abs_of_pos ep]
  calc
    _ ≤ (‖C‖*‖d-s • z‖*(‖d‖+‖s • z‖))/(2*η) := by gcongr
    _ ≤ (B*(h*M)*(U+s*V))/(2*η) := by
      apply div_le_div_of_nonneg_right _ ep.le
      exact mul_le_mul (mul_le_mul cB ds (norm_nonneg _) ((norm_nonneg C).trans cB))
        (add_le_add bd sz) (by positivity) (by have := (norm_nonneg C).trans cB;have := (norm_nonneg F).trans dM;positivity)
    _ = _ := by ring


private theorem sum_bound_normalize (G : Finset ℕ) (z : ℕ → ℝ) (K h U s M J T : ℝ)
    (ht : (G.card:ℝ)*h=T) :
    (∑ j∈G, (K*(h^2+h*U+U*(2*(h^2*M^2+s^2*z j)))+h*J)) =
      K*(T*h+T*U+U*(2*(T*h*M^2+s^2*(∑ j∈G,z j))))+T*J := by
  let c := K*(h^2+h*U+U*(2*(h^2*M^2)))+h*J
  let e := K*U*2*s^2
  have ex (j : ℕ) : K*(h^2+h*U+U*(2*(h^2*M^2+s^2*z j)))+h*J=c+e*z j := by dsimp [c,e];ring
  simp_rw [ex]
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum,←ht]
  dsimp [c,e];ring

/-- The full forward/reversed Euler log-density ratio tends to zero along the
coupled Euler arrays under the physical channel start and independent Wiener path. -/
theorem sum_log_cellRatio_ae (π₀ : Measure E) [IsProbabilityMeasure π₀] {D η : ℝ} (hD : 0≤D)
    (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D) (hη : 0<η) (hab : a<b) :
    let P := (outputLaw π₀ a).prod (vectorPathLaw hab.le ι)
    let X := eulerState π₀ η hab.le
    ∀ᵐ w ∂P,Tendsto (fun n => ∑ j∈Finset.range (2^n),
      log (cellRatio π₀ η (node hab.le n j) (dyadicMeshWidth a b n) (X n j w) (X n (j+1) w))) atTop (𝓝 0) := by
  intro P X
  let u := node hab.le
  let h := dyadicMeshWidth a b
  let s := sqrt (2*η)
  let C := fun n j w => posteriorCovariance π₀ (u n j) (X n j w)
  have hs : 0≤s := sqrt_nonneg _
  have h₂ := memLp_prior_of_nn_moment π₀ hm
  filter_upwards [euler_covariance_ae π₀ hD hm hη.le hab.le,brownian_squares_ae (ι:=ι) hab.le (outputLaw π₀ a)] with w q v
  let W := fun n j => brownianVectorIncrement (u n j) (u n (j+1)) w
  let V := incrementMax hab.le w
  let Q := fun n j => quadratic (C n j) (u n j) (u n (j+1)) w
  let L := fun n j => log (cellRatio π₀ η (u n j) (h n) (X n j w) (X n (j+1) w))
  let d := fun n j => X n (j+1) w-X n j w
  let F := fun n j => reverseDrift π₀ η (u n j) (X n j w)
  let Z := fun n => ∑ j∈Finset.range (2^n), ‖W n j‖^2
  obtain ⟨R,hR⟩ := euler_compact_containment π₀ hD hm hη.le hab.le w
  obtain ⟨K,kpos,localBound⟩ := local_detailed_balance π₀ h₂ a b R hη
  let cov : ℝ×E → E →L[ℝ] E := fun p => posteriorCovariance π₀ p.1 p.2
  let drift : ℝ×E → E := fun p => reverseDrift π₀ η p.1 p.2
  have comp : IsCompact (Icc a b ×ˢ closedBall (0:E) R) := isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨B,bB⟩ := comp.exists_bound_of_continuousOn (f:=cov) (continuous_posteriorCovariance_joint π₀ h₂).continuousOn
  obtain ⟨M,bM⟩ := comp.exists_bound_of_continuousOn (f:=drift) (continuous_reverseDrift_joint π₀ h₂ η).continuousOn
  have xm n j (hj : j≤2^n) : (X n j w)∈closedBall (0:E) R := by simpa using hR n j hj
  have pb n j (hj : j≤2^n) : ((u n j).val,X n j w)∈Icc a b ×ˢ closedBall (0:E) R := ⟨(u n j).2,xm n j hj⟩
  have fbound n j (hj : j≤2^n) : ‖F n j‖≤M := bM ((u n j).val,X n j w) (pb n j hj)
  have cbound n j (hj : j≤2^n) : ‖C n j w‖≤B := bB ((u n j).val,X n j w) (pb n j hj)
  have mp : 0≤M := (norm_nonneg _).trans (bM _ (pb 0 0 (by decide)))
  let U := fun n => h n*M+s*V n
  have ht := tendsto_dyadicMeshWidth a b
  have vt := incrementMax_tendsto hab.le w
  have ut : Tendsto U atTop (𝓝 0) := by
    simpa only [zero_mul,mul_zero,add_zero] using ((ht.mul_const M).add (vt.const_mul s))
  let Ebound := fun n => K*((b-a)*h n+(b-a)*U n+U n*(2*((b-a)*h n*M^2+s^2*Z n)))+
    (b-a)*((B*M)/(2*η)*(U n+s*V n))
  have endlim : Tendsto Ebound atTop (𝓝 0) := by
    change Tendsto Z atTop _ at v
    have zlim := (((ht.const_mul (b-a)).mul_const (M^2)).add (v.const_mul (s^2))).const_mul 2
    simpa only [zero_mul,mul_zero,add_zero] using ((((ht.const_mul (b-a)).add (ut.const_mul (b-a))).add (ut.mul zlim)).const_mul K).add
      (((ut.add (vt.const_mul s)).const_mul ((B*M)/(2*η))).const_mul (b-a))
  have sumerr n : |∑ j∈Finset.range (2^n),(L n j-Q n j)|≤Ebound n := by
    have hpos : 0<h n := div_pos (sub_pos.mpr hab) (by positivity)
    let G := (Finset.range (2^n))
    have vp : 0≤V n := (norm_nonneg _).trans (increment_le_max hab.le w n 0 (by positivity))
    have up : 0≤U n := add_nonneg (mul_nonneg hpos.le mp) (mul_nonneg hs vp)
    have width (j) (hj : j∈G) := node_width hab.le n j (Finset.mem_range.mp hj)
    have st j : d n j=h n • F n j+s • W n j := euler_step π₀ η hab.le n j w
    have inc (j) (hj : j∈G) : ‖d n j‖≤h n*M+s*‖W n j‖ := by
      rw [st];apply (norm_add_le ..).trans
      rw [norm_smul,norm_smul,Real.norm_of_nonneg hpos.le,Real.norm_of_nonneg hs]
      exact add_le_add (mul_le_mul_of_nonneg_left (fbound n j (Finset.mem_range.mp hj).le) hpos.le) le_rfl
    have maxd (j) (hj : j∈G) : ‖d n j‖≤U n := (inc j hj).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (increment_le_max hab.le w n j (Finset.mem_range.mp hj)) hs))
    have bound (j) (hj : j∈G) :
        |L n j-Q n j|≤K*((h n)^2+h n*U n+U n*(2*((h n)^2*M^2+s^2*‖W n j‖^2)))+
          h n*((B*M)/(2*η)*(U n+s*V n)) := by
      have hj' := Finset.mem_range.mp hj
      have nb : (u n j).val+h n≤b := by linarith [width j hj,(u n (j+1)).2.2]
      have loc := localBound (u n j) (h n) hpos (u n j).2.1 nb (X n j w) (xm n j hj'.le) (X n (j+1) w) (xm n (j+1) (Nat.succ_le_of_lt hj'))
      let A := C n j w
      let dc := ⟪d n j,A (d n j)⟫_ℝ/(2*η)
      let wc := ⟪A (W n j), W n j⟫_ℝ
      change |L n j-(h n*operatorTrace A-dc)|≤K*((h n)^2+h n*‖d n j‖+‖d n j‖^3) at loc
      have shift : |dc-wc|≤_ := shift_error A hη hpos.le (d n j) (W n j) (F n j) (st j)
        (cbound n j hj'.le) (fbound n j hj'.le) (maxd j hj) (increment_le_max hab.le w n j hj')
      have qe : Q n j=h n*operatorTrace A-wc := by dsimp only [Q,quadratic,A,wc,W];rw [width j hj]
      have dsq : ‖d n j‖^2≤2*((h n)^2*M^2+s^2*‖W n j‖^2) := by
        have sq := pow_le_pow_left₀ (norm_nonneg _) (inc j hj) 2
        nlinarith only [sq,sq_nonneg (h n*M-s*‖W n j‖)]
      have cub : ‖d n j‖^3≤U n*(2*((h n)^2*M^2+s^2*‖W n j‖^2)) := by
        rw [pow_succ, mul_comm];exact mul_le_mul (maxd j hj) dsq (sq_nonneg _) up
      have tri := abs_sub_le (L n j) (h n*operatorTrace A-dc) (Q n j)
      rw [qe,show h n*operatorTrace A-dc-(h n*operatorTrace A-wc)= -(dc-wc) by ring, abs_neg] at tri
      rw [qe]
      exact tri.trans (add_le_add (loc.trans (mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (maxd j hj) hpos.le)) cub) kpos)) shift)
    apply (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum bound).trans_eq _)
    have total : (↑G.card : ℝ)*h n=b-a := by simpa [G,h] using (width_total (a:=a) (b:=b) n)
    exact sum_bound_normalize G (fun j => ‖W n j‖^2) K (h n) (U n) s M ((B*M)/(2*η)*(U n+s*V n)) (b-a) total
  have err := squeeze_zero (fun n => abs_nonneg _) sumerr endlim
  have err' : Tendsto (fun n => ∑ j∈Finset.range (2^n),(L n j-Q n j)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr err
  have both := err'.add q
  simp only [add_zero] at both
  apply both.congr'
  filter_upwards with n
  change (∑ j∈Finset.range (2^n),(L n j-Q n j))+(∑ j∈Finset.range (2^n),Q n j)=_
  rw [Finset.sum_sub_distrib,sub_add_cancel]

end SqrtDiffusion.November.CorrectedDriver
