import SqrtDiffusion.CurrentMatching.ExactFiniteTesting

/-! The finite-alphabet TV/affinity comparison with explicit normalization.
Combined with the four-candidate decoder it amplifies a fixed TV gap. -/
noncomputable section
open MeasureTheory Real
open scoped BigOperators
namespace SqrtDiffusion.CurrentMatching.ExactFiniteTesting

def variation {A : Type*} [Fintype A] (p q : A → ℝ) : ℝ := (∑ a, |p a-q a|)/2

theorem variation_affinity {A : Type*} [Fintype A] (p q : A → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    (hP : ∑ a, p a = 1) (hQ : ∑ a, q a = 1) :
    (variation p q)^2 ≤ 2-2*affinity p q := by
  let f := fun a => |sqrt (p a)-sqrt (q a)|
  let g := fun a => sqrt (p a)+sqrt (q a)
  have hfg (a : A) : f a*g a = |p a-q a| := by
    dsimp only [f,g]
    rw [← abs_of_nonneg (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)),← abs_mul]
    congr 1
    nlinarith [sq_sqrt (hp a),sq_sqrt (hq a)]
  have hfpoint (a : A) : (f a)^2 = p a+q a-2*sqrt (p a*q a) := by
    dsimp only [f]
    rw [sq_abs,sqrt_mul (hp a)]
    nlinarith [sq_sqrt (hp a),sq_sqrt (hq a)]
  have hf : ∑ a, (f a)^2 = 2-2*affinity p q := by
    simp_rw [hfpoint]
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,hP,hQ]
    norm_num [affinity]
  have hgpoint (a : A) : (g a)^2 ≤ 2*(p a+q a) := by
    dsimp only [g]
    nlinarith [sq_sqrt (hp a),sq_sqrt (hq a),sq_nonneg (sqrt (p a)-sqrt (q a))]
  have hg : ∑ a, (g a)^2 ≤ 4 := by
    apply (Finset.sum_le_sum (fun a (_ : a∈Finset.univ) => hgpoint a)).trans_eq
    rw [← Finset.mul_sum,Finset.sum_add_distrib,hP,hQ]
    norm_num
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset A) f g
  simp_rw [hfg] at hc
  have hpos : 0 ≤ ∑ a, (f a)^2 := Finset.sum_nonneg (fun a _ => sq_nonneg _)
  have hbound := mul_le_mul_of_nonneg_left hg hpos
  rw [hf] at hc hbound
  unfold variation
  nlinarith

theorem affinity_of_variation_gap {A : Type*} [Fintype A] (p q : A → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    (hP : ∑ a, p a = 1) (hQ : ∑ a, q a = 1) {gap : ℝ}
    (hgap : 0 ≤ gap) (hTV : gap ≤ variation p q) :
    affinity p q ≤ 1-gap^2/2 := by
  have hv : 0 ≤ variation p q := div_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (by norm_num)
  have hs := (sq_le_sq₀ hgap hv).2 hTV
  have h := variation_affinity p q hp hq hP hQ
  linarith

end SqrtDiffusion.CurrentMatching.ExactFiniteTesting
