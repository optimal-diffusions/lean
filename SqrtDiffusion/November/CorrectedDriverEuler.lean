import SqrtDiffusion.November.CorrectedDriverDyadic
import SqrtDiffusion.November.OccupationPotentialSmooth
import SqrtDiffusion.Diffusion.ReverseDriftGrowth

set_option warningAsError true
set_option maxHeartbeats 800000
open MeasureTheory ProbabilityTheory Real Set Filter
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped Topology ENNReal
noncomputable section
namespace SqrtDiffusion.November.CorrectedDriver
variable {ι : Type*} [Fintype ι] {a b : ℝ}
local notation "E" => EuclideanSpace ℝ ι
local notation "Ω" => E × VectorPath a b ι
variable (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]

def forcedNoise (η : ℝ) (hab : a≤b) (n j : ℕ) (w : Ω) : E :=
  sqrt (2*η) • (w.2 (node hab n j) - w.2 (node hab n 0))

def finiteVariation (η : ℝ) (hab : a≤b) (n : ℕ) (w : Ω) : ℕ → E
  | 0 => w.1
  | j+1 => finiteVariation η hab n w j + dyadicMeshWidth a b n • reverseDrift π₀ η (node hab n j)
      (finiteVariation η hab n w j + forcedNoise η hab n j w)

def eulerState (η : ℝ) (hab : a≤b) (n j : ℕ) (w : Ω) : E :=
  finiteVariation π₀ η hab n w j + forcedNoise η hab n j w

theorem euler_step (η : ℝ) (hab : a≤b) (n j : ℕ) (w : Ω) :
    eulerState π₀ η hab n (j+1) w - eulerState π₀ η hab n j w =
      dyadicMeshWidth a b n • reverseDrift π₀ η (node hab n j) (eulerState π₀ η hab n j w) +
      sqrt (2*η) • brownianVectorIncrement (node hab n j) (node hab n (j+1)) w := by
  simp only [eulerState,finiteVariation,forcedNoise,brownianVectorIncrement,brownianValue,smul_sub]
  abel

private theorem measurable_slice_euler {W Z Y : Type*} [MeasurableSpace W] [MeasurableSpace Z] [MeasurableSpace Y]
    (K : ℝ × Z → Y) (k : Measurable K) (t : ℝ) (X : W → Z) (mx : Measurable X) :
    Measurable (fun w => K (t,X w)) := k.comp (measurable_const.prodMk mx)

theorem euler_adapted (h₂ : MemLp id 2 π₀) (η : ℝ) (hab : a≤b) (n j : ℕ) :
    Measurable[brownianHistoryFiltration hab (node hab n j)] (eulerState π₀ η hab n j) := by
  let r := node hab n
  let F := brownianHistoryFiltration (H:=E) (ι:=ι) hab
  have mono : Monotone r := fun _ _ h => monotone_dyadicMeshPoint hab n (min_le_min_right _ h)
  have mw k : Measurable[F (r k)] (forcedNoise η hab n k (ι:=ι)) := by
    change Measurable[F (r k)] (fun w : Ω => sqrt (2*η) • (brownianValue (r k) w - brownianValue (r 0) w))
    exact ((measurable_brownianValue_at (H:=E) (ι:=ι) hab (le_refl (r k))).sub (measurable_brownianValue_at (H:=E) (ι:=ι) hab (mono (Nat.zero_le k)))).const_smul (sqrt (2*η))
  have mv k : Measurable[F (r k)] (fun w => finiteVariation π₀ η hab n w k) := by
    induction k with
    | zero => exact measurable_label_at hab _ id measurable_id
    | succ k ih =>
      let K : ℝ × E → E := fun p => reverseDrift π₀ η p.1 p.2
      have mK : Measurable K := measurable_reverseDrift_joint π₀ h₂ η
      have d := @measurable_slice_euler _ _ _ (F (r k)) _ _ K mK (r k).val
        (fun w => finiteVariation π₀ η hab n w k + forcedNoise η hab n k w) (ih.add (mw k))
      exact (ih.add (d.const_smul (dyadicMeshWidth a b n))).mono (F.mono (mono (Nat.le_succ k))) le_rfl
  exact (mv j).add (mw j)

theorem euler_compact_containment {D η : ℝ} (hD : 0≤D)
    (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D) (hη : 0≤η)
    (hab : a≤b) (w : Ω) :
    ∃ R : ℝ, ∀ n j, j≤2^n → ‖eulerState π₀ η hab n j w‖≤R := by
  let K := (6+7*η)*(signalGrowthRadius b D+1)
  let B := sqrt (2*η)*(2*‖w.2‖)
  have k0 : 0≤K := mul_nonneg (by linarith) (by linarith [signalGrowthRadius_pos b hD])
  have b0 : 0≤B := by dsimp [B];positivity
  have noise n j : ‖forcedNoise η hab n j w‖≤B := by
    rw [forcedNoise,norm_smul,Real.norm_of_nonneg (sqrt_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
    exact (norm_sub_le _ _).trans (by linarith [ContinuousMap.norm_coe_le_norm w.2 (node hab n j),ContinuousMap.norm_coe_le_norm w.2 (node hab n 0)])
  let L := 1+B+‖w.1‖
  have l0 : 0≤L := by dsimp [L];positivity
  refine ⟨exp (K*(b-a))*L,?_⟩
  intro n j hj
  let h := dyadicMeshWidth a b n
  let V := finiteVariation π₀ η hab n w
  have h0 : 0≤h := dyadicMeshWidth_nonneg hab n
  have eqN : (2^n:ℝ)*h=b-a := by dsimp [h,dyadicMeshWidth];field_simp
  have st j : 1+B+‖V j‖≤exp (K*((j:ℝ)*h))*L := by
    induction j with
    | zero => simp [V,finiteVariation,L]
    | succ k ih =>
      have p : ‖eulerState π₀ η hab n k w‖≤‖V k‖+B := (norm_add_le _ _).trans (add_le_add le_rfl (noise n k))
      have drift := reverseDrift_linear_growth π₀ hD hm hη b (node hab n k).property.2 (eulerState π₀ η hab n k w)
      change ‖reverseDrift π₀ η (node hab n k) (eulerState π₀ η hab n k w)‖ ≤ K*(1+_) at drift
      have grow : ‖V (k+1)‖≤‖V k‖+h*(K*(1+(‖V k‖+B))) := by
        apply (norm_add_le _ _).trans
        rw [norm_smul,Real.norm_of_nonneg h0]
        gcongr
        exact drift.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl p) k0)
      have e := add_one_le_exp (K*h)
      have pos : 0≤1+h*K := by positivity
      rw [Nat.cast_succ,show K*(((k:ℝ)+1)*h)=K*h+K*((k:ℝ)*h) by ring,exp_add,mul_assoc]
      nlinarith only [grow,mul_le_mul_of_nonneg_left ih pos,
        mul_le_mul_of_nonneg_right e (mul_nonneg (exp_pos (K*((k:ℝ)*h))).le l0)]
  have time : (j:ℝ)*h≤b-a := by
    rw [←eqN];gcongr;exact_mod_cast hj
  calc
    ‖eulerState π₀ η hab n j w‖ ≤ ‖V j‖+B := (norm_add_le _ _).trans (add_le_add le_rfl (noise n j))
    _ ≤ exp (K*((j:ℝ)*h))*L := by linarith only [st j]
    _ ≤ _ := by gcongr

/-- The true posterior covariance at the forward Euler states has a centered
quadratic variation limit on q_a × Wiener, without a global derivative bound. -/
theorem euler_covariance_ae {D η : ℝ} (hD : 0≤D)
    (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D) (hη : 0≤η) (hab : a≤b) :
    let P := (outputLaw π₀ a).prod (vectorPathLaw hab ι)
    let C := fun n j w => posteriorCovariance π₀ (node hab n j) (eulerState π₀ η hab n j w)
    ∀ᵐ w ∂P,Tendsto (fun n => ∑ j∈Finset.range (2^n),
      quadratic (C n j) (node hab n j) (node hab n (j+1)) w) atTop (𝓝 0) := by
  intro P C
  have h₂ := memLp_prior_of_nn_moment π₀ hm
  let F := brownianHistoryFiltration (H:=E) (ι:=ι) hab
  let cov : ℝ×E → E →L[ℝ] E := fun p => posteriorCovariance π₀ p.1 p.2
  have trans (n j : ℕ) : Measurable[F (node hab n j)] (C n j) := by
    let m := F (node hab n j)
    let X := eulerState π₀ η hab n j
    have mx : Measurable[m] X := euler_adapted π₀ h₂ η hab n j
    have mc : Measurable cov := measurable_posteriorCovariance π₀
    exact @measurable_slice_euler _ _ _ m _ _ cov mc (node hab n j).val X mx
  have each (M : ℕ) := dyadic_quadratic_ae hab (outputLaw π₀ a)
    (fun n j w => clipOp (M:ℝ) (C n j w)) (fun n j => (measurable_clipOp (ι:=ι) M).comp (trans n j))
    (Nat.cast_nonneg M) (fun n j w => clipOp_bound (Nat.cast_nonneg M) (C n j w))
  filter_upwards [ae_all_iff.mpr each] with w hw
  obtain ⟨R,r⟩ := euler_compact_containment π₀ hD hm hη hab w
  have cc : Continuous cov := (occupation_contDiff_covariance π₀ h₂).continuous
  obtain ⟨B,bnd⟩ := (isCompact_Icc.prod (isCompact_closedBall (0:E) R)).exists_bound_of_continuousOn
    cc.continuousOn
  obtain ⟨M,hM⟩ := exists_nat_ge B
  apply (hw M).congr'
  filter_upwards with n
  apply Finset.sum_congr rfl
  intro j hj
  have keep : ‖C n j w‖≤M := (bnd ((node hab n j).val,eulerState π₀ η hab n j w)
    ⟨(node hab n j).2,by simpa using r n j (Finset.mem_range.mp hj).le⟩).trans hM
  simp [quadratic,clipOp,keep]

end SqrtDiffusion.November.CorrectedDriver
