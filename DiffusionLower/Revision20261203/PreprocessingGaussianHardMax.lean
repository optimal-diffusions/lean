import DiffusionLower.Revision20261203.PreprocessingGaussianMax
import DiffusionLower.Revision20261203.PreprocessingGaussianChernoff

/-! Two-sided Gaussian concentration for the actual hard maximum of
the bridge's finitely many affine projections, up to an arbitrary
deterministic approximation margin. -/
open MeasureTheory ProbabilityTheory InnerProductSpace Real Set
open scoped ENNReal RealInnerProductSpace BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2100000

variable {m : ℕ} {I : Type*} [Fintype I] [Nonempty I]

def gaussianHardMaximum (u : I → Euc m) (v : I → ℝ) (x : Euc m) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => ⟪u i,x⟫+v i)

theorem gaussianHardMaximum_continuous (u : I → Euc m) (v : I → ℝ) :
    Continuous (gaussianHardMaximum u v) := by
  unfold gaussianHardMaximum
  exact Continuous.finset_sup'_apply Finset.univ_nonempty (fun i _ => by fun_prop)

theorem gaussianHardMaximum_eq_winner (u : I → Euc m) (v : I → ℝ) (x : Euc m) :
    ∃ i, gaussianHardMaximum u v x=⟪u i,x⟫+v i ∧ ∀ j, ⟪u j,x⟫+v j≤⟪u i,x⟫+v i := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => ⟪u i,x⟫+v i)
  refine ⟨i,hi,fun j => ?_⟩
  rw [← hi]
  exact Finset.le_sup' (f:=fun i => ⟪u i,x⟫+v i) (Finset.mem_univ j)

theorem gaussianHardMaximum_soft_bound {b : ℝ} (hb : 0<b) (u : I → Euc m) (v : I → ℝ)
    (x : Euc m) :
    gaussianHardMaximum u v x≤gaussianSoftMaximum b u v x ∧
    gaussianSoftMaximum b u v x≤gaussianHardMaximum u v x+log (Fintype.card I:ℝ)/b := by
  obtain ⟨i,hi,hMax⟩ := gaussianHardMaximum_eq_winner u v x
  rw [hi]
  exact gaussianSoft_bounds_from_winning_label hb u v x i hMax

theorem gaussian_hard_affine_max_chernoff {b K ℓ : ℝ} (hb : 0<b) (hK : 0<K) (hℓ : 0≤ℓ)
    (u : I → Euc m) (v : I → ℝ) (hU : ∀ i, ‖u i‖≤K) :
    let G := stdGaussian (Euc m)
    let F := gaussianHardMaximum u v
    let c := ∫ x, F x ∂G
    G {x | ℓ+log (Fintype.card I:ℝ)/b≤|F x-c|} ≤
      2*ENNReal.ofReal (exp (-ℓ^2/(2*(K*(π/2))^2))) := by
  intro G F c
  let g := gaussianSoftMaximum b u v
  let a := log (Fintype.card I:ℝ)/b
  let c' := ∫ x, g x ∂G
  let D := gaussianSoftMaximumGradient b u v
  let H := fun x : Euc m => ∑ i, |⟪u i,x⟫+v i|
  have ha : 0≤a := by
    unfold a
    apply div_nonneg _ hb.le
    exact log_nonneg (by exact_mod_cast Fintype.card_pos_iff.mpr ‹Nonempty I›)
  have hH : Integrable H G := by
    apply integrable_finsetSum
    intro i _
    have hID : Integrable (id : Euc m → Euc m) G := IsGaussian.integrable_id
    have hA : Integrable (fun x : Euc m => ⟪u i,x⟫) G :=
      (innerSL ℝ (u i)).integrable_comp hID
    exact (hA.add (integrable_const (v i))).abs
  have hFH (x : Euc m) : |F x|≤H x := by
    obtain ⟨i,hi,_⟩ := gaussianHardMaximum_eq_winner u v x
    unfold F H
    rw [hi]
    exact Finset.single_le_sum (f:=fun j => |⟪u j,x⟫+v j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have hF : Integrable F G := hH.mono' (gaussianHardMaximum_continuous u v).measurable.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun x => by rw [Real.norm_eq_abs]; exact hFH x))
  have hgDeriv : ∀ x, HasFDerivAt g (innerSL ℝ (D x)) x :=
    gaussianSoft_hasFDerivAt hb.ne' u v
  have hCont : Continuous g := continuous_iff_continuousAt.2 (fun x => (hgDeriv x).continuousAt)
  have hg : Integrable g G := by
    apply (hH.add (integrable_const a)).mono' hCont.measurable.aestronglyMeasurable
    filter_upwards [] with x
    have hB := gaussianHardMaximum_soft_bound hb u v x
    change F x≤g x ∧ g x≤F x+a at hB
    rw [Real.norm_eq_abs,abs_le]
    change -(H x+a)≤g x ∧ g x≤H x+a
    constructor <;> linarith only [hB.1,hB.2,(abs_le.1 (hFH x)).1,(abs_le.1 (hFH x)).2,ha]
  have hSh : c≤c' ∧ c'≤c+a := by
    constructor
    · exact integral_mono hF hg (fun x => (gaussianHardMaximum_soft_bound hb u v x).1)
    · have h := integral_mono hg (hF.add (integrable_const a))
        (fun x => (gaussianHardMaximum_soft_bound hb u v x).2)
      change (∫ x, g x ∂G)≤∫ x, F x+a ∂G at h
      simpa only [integral_add hF (integrable_const a),integral_const,probReal_univ,one_smul] using h
  have hS : {x : Euc m | ℓ+a≤|F x-c|} ⊆ {x | ℓ≤|g x-c'|} := by
    intro x hx
    change ℓ+a≤|F x-c| at hx
    change ℓ≤|g x-c'|
    have hB := gaussianHardMaximum_soft_bound hb u v x
    change F x≤g x ∧ g x≤F x+a at hB
    by_cases H : c≤F x
    · rw [abs_of_nonneg (sub_nonneg.2 H)] at hx
      exact (show ℓ≤g x-c' by linarith only [hB.1,hSh.2,hx]).trans (le_abs_self _)
    · rw [abs_of_neg (sub_neg.2 (lt_of_not_ge H))] at hx
      exact (show ℓ≤-(g x-c') by linarith only [hB.2,hSh.1,hx]).trans (neg_le_abs _)
  exact (measure_mono hS).trans (gaussian_centered_two_sided_chernoff D
    (gaussianSoft_gradient_continuous b u v) hgDeriv hg hK hℓ
    (fun x => gaussianSoft_gradient_norm_le b u v x hU))

end
end DiffusionLower.Revision20261203
