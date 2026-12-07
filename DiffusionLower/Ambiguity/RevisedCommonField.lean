import DiffusionLower.Ambiguity.RevisedTwoAtom
import DiffusionLower.Ambiguity.RevisedTwoAtomParameters
import DiffusionLower.Dense.Grid
import DiffusionLower.Smoothness.SmoothClass

/-! The literal common smooth field in Construction 5.3. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace BigOperators ContDiff
namespace DiffusionLower.Ambiguity.Revised

def theta (v : ℝ) : ℝ := Dense.cutoff (2*v+1/2)

def reconstruct (a₀ x : ℝ) : ℝ := x * theta (x/a₀)

theorem theta_eq_zero {v : ℝ} (hv : v ≤ 1/4) : theta v = 0 :=
  Dense.cutoff_of_le_one (by linarith)

theorem theta_eq_one {v : ℝ} (hv : 3/4 ≤ v) : theta v = 1 :=
  Dense.cutoff_of_two_le (by linarith)

theorem construct_zero {a₀ x : ℝ} (ha₀ : 0 < a₀) (hx : x ≤ a₀/4) :
    reconstruct a₀ x = 0 := by
  unfold reconstruct
  rw [theta_eq_zero ((div_le_iff₀ ha₀).2 (by linarith)),mul_zero]

theorem construct_fixes_rare {a₀ a : ℝ} (ha₀ : 0 < a₀) (ha : a₀ ≤ a) :
    reconstruct a₀ a = a := by
  unfold reconstruct
  rw [theta_eq_one ((le_div_iff₀ ha₀).2 (by linarith)),mul_one]

theorem abs_reconstruct_le (a₀ x : ℝ) : |reconstruct a₀ x| ≤ |x| := by
  unfold reconstruct theta
  rw [abs_mul,abs_of_nonneg (Dense.cutoff_nonneg _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (Dense.cutoff_le_one _)

@[fun_prop] theorem contDiff_reconstruct (a₀ : ℝ) : ContDiff ℝ ∞ (reconstruct a₀) := by
  unfold reconstruct theta
  apply contDiff_id.mul
  exact Dense.contDiff_cutoff.comp ((contDiff_const.mul (contDiff_id.div_const _)).add contDiff_const)

@[fun_prop] theorem measurable_reconstruct (a₀ : ℝ) : Measurable (reconstruct a₀) :=
  (contDiff_reconstruct a₀).continuous.measurable

private theorem cutoff_deriv_times_argument {M r : ℝ} (hM : 0 ≤ M)
    (hχ : ∀ z, |deriv Dense.cutoff z| ≤ M) :
    |r * (2*deriv Dense.cutoff (2*r+1/2))| ≤ 2*M := by
  by_cases hlo : 2*r+1/2 ≤ 1
  · rw [Dense.deriv_cutoff_of_le_one hlo,mul_zero,mul_zero,abs_zero]
    positivity
  by_cases hup : 2 ≤ 2*r+1/2
  · rw [Dense.deriv_cutoff_of_two_le hup,mul_zero,mul_zero,abs_zero]
    positivity
  have hr : |r| ≤ 1 := abs_le.2 ⟨by linarith,by linarith⟩
  rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have hD := mul_le_mul_of_nonneg_left (hχ (2*r+1/2)) (by norm_num : (0:ℝ) ≤ 2)
  exact (mul_le_of_le_one_left (by positivity) hr).trans hD

theorem abs_deriv_reconstruct_le {a₀ : ℝ} (_ha₀ : 0 < a₀)
    {M : ℝ} (hM : 0 ≤ M) (hχ : ∀ z, |deriv Dense.cutoff z| ≤ M) (x : ℝ) :
    |deriv (reconstruct a₀) x| ≤ 1+2*M := by
  let r := x/a₀
  let u := 2*r+1/2
  have harg : HasDerivAt (fun z : ℝ => 2*(z/a₀)+1/2) (2/a₀) x := by
    simpa only [mul_one_div] using
      (((hasDerivAt_id' x).div_const a₀).const_mul 2).add_const (1/2:ℝ)
  have hcut : HasDerivAt Dense.cutoff (deriv Dense.cutoff u) u :=
    (Dense.contDiff_cutoff.differentiable (by simp) u).hasDerivAt
  have hp := (hasDerivAt_id' x).mul (hcut.comp x harg)
  have hD : HasDerivAt (reconstruct a₀)
      (1*Dense.cutoff u + x*(deriv Dense.cutoff u*(2/a₀))) x := hp
  rw [hD.deriv,one_mul,show x*(deriv Dense.cutoff u*(2/a₀))=
      r*(2*deriv Dense.cutoff u) by dsimp [r]; ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ (cutoff_deriv_times_argument hM hχ))
  rw [abs_of_nonneg (Dense.cutoff_nonneg _)]
  exact Dense.cutoff_le_one _

theorem reconstruct_spatial {a₀ : ℝ} (ha₀ : 0 < a₀) {M : ℝ} (hM : 0 ≤ M)
    (hχ : ∀ z, |deriv Dense.cutoff z| ≤ M) (x y : ℝ) :
    |reconstruct a₀ x-reconstruct a₀ y| ≤ (1+2*M)*|x-y| := by
  simpa only [Real.norm_eq_abs] using
    (Convex.norm_image_sub_le_of_norm_deriv_le (𝕜:=ℝ) (f:=reconstruct a₀)
      (fun z _ => (contDiff_reconstruct a₀).differentiable (by simp) z)
      (fun z _ => by simpa only [Real.norm_eq_abs] using abs_deriv_reconstruct_le ha₀ hM hχ z)
      convex_univ (Set.mem_univ y) (Set.mem_univ x))

variable {d : ℕ}

def reconstructField (hd : 0 < d) (a₀ : ℝ) : Field d :=
  fun t x => t⁻¹ • (line hd (reconstruct a₀ (axis hd x))-x)

def twoAtomCommonField (hd : 0 < d) {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1) : Field d :=
  fun t x => (1-Dense.cutoff (t/blendTime d β)) • reconstructField hd (anchor d β) t x +
    Dense.cutoff (t/blendTime d β) • (twoAtoms hd β (anchor d β) hβ hβ1).scoreField t x

theorem field_eq_reconstruction {β t : ℝ} (hd : 0 < d) (hβ : 0 < β)
    (hβcap : β ≤ betaCap) (hβ1 : β ≤ 1) (ht : t ≤ blendTime d β) (x : Euc d) :
    twoAtomCommonField hd hβ.le hβ1 t x = reconstructField hd (anchor d β) t x := by
  have h := Dense.cutoff_of_le_one ((div_le_one (blendTime_pos hd hβ hβcap)).2 ht)
  simp [twoAtomCommonField,h]

theorem field_eq_reference {β t : ℝ} (hd : 0 < d) (hβ : 0 < β)
    (hβcap : β ≤ betaCap) (hβ1 : β ≤ 1) (ht : 2*blendTime d β ≤ t) (x : Euc d) :
    twoAtomCommonField hd hβ.le hβ1 t x =
      (twoAtoms hd β (anchor d β) hβ.le hβ1).scoreField t x := by
  have h := Dense.cutoff_of_two_le ((le_div_iff₀ (blendTime_pos hd hβ hβcap)).2 ht)
  simp [twoAtomCommonField,h]

theorem line_eq_smul (hd : 0 < d) (a : ℝ) : line hd a = a • line hd 1 := by
  simpa only [mul_one] using line_smul hd a 1

theorem measurable_twoAtomCommonField (hd : 0 < d) {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1) :
    Measurable (twoAtomCommonField hd hβ hβ1).onQueries := by
  have hA : Measurable (fun p : Query d => reconstruct (anchor d β) (axis hd p.2)) :=
    (measurable_reconstruct _).comp ((measurable_axis hd).comp measurable_snd)
  have hL : Measurable (fun p : Query d => line hd (reconstruct (anchor d β) (axis hd p.2))) := by
    have hEq : (fun p : Query d => line hd (reconstruct (anchor d β) (axis hd p.2))) =
        fun p : Query d => reconstruct (anchor d β) (axis hd p.2) • line hd 1 :=
      funext (fun _ => line_eq_smul hd _)
    rw [hEq]
    exact hA.smul measurable_const
  have hD : Measurable (fun p : Query d => reconstructField hd (anchor d β) p.1 p.2) :=
    measurable_fst.inv.smul (hL.sub measurable_snd)
  have hF := (twoAtoms hd β (anchor d β) hβ hβ1).measurable_scoreField
  have hχ : Measurable (fun p : Query d => Dense.cutoff (p.1/blendTime d β)) :=
    Dense.contDiff_cutoff.continuous.measurable.comp (measurable_fst.div_const _)
  exact ((measurable_const.sub hχ).smul hD).add (hχ.smul hF)

end DiffusionLower.Ambiguity.Revised
