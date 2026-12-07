import SqrtDiffusion.Diffusion.BrownianNoiseLaw

/-! # Complete ordered increment vectors, including repeated adjacent times -/
noncomputable section
namespace SqrtDiffusion.Diffusion.Brownian
open MeasureTheory ProbabilityTheory Set

variable {ι : Type*} [Fintype ι] {a b : ℝ} (hab : a ≤ b) (σ : ℝ) {n : ℕ}

def incrementValues (t : Fin (n+1) → Icc a b) (w : VectorPath a b ι) (p : Fin n × ι) : ℝ :=
  w (t p.1.succ) p.2 - w (t p.1.castSucc) p.2

theorem incrementValues_hasGaussianLaw (t : Fin (n+1) → Icc a b) :
    HasGaussianLaw (incrementValues (ι := ι) t) (noisePathLaw hab ι σ) := by
  have hG := noise_values_hasGaussianLaw hab σ
    (fun p : Fin (n+1) × ι => t p.1) (fun p => p.2)
  let L : ((Fin (n+1) × ι) → ℝ) →L[ℝ] ((Fin n × ι) → ℝ) :=
    ContinuousLinearMap.pi (fun p => (ContinuousLinearMap.proj (p.1.succ,p.2) : ((Fin (n+1) × ι) → ℝ) →L[ℝ] ℝ) -
      (ContinuousLinearMap.proj (p.1.castSucc,p.2) : ((Fin (n+1) × ι) → ℝ) →L[ℝ] ℝ))
  exact hG.map_fun L

theorem incrementValues_mean (t : Fin (n+1) → Icc a b) (p : Fin n × ι) :
    (∫ w, incrementValues t w p ∂noisePathLaw hab ι σ) = 0 := by
  have hG := noise_values_hasGaussianLaw hab σ
    (fun q : Fin (n+1) × ι => t q.1) (fun q => q.2)
  unfold incrementValues
  rw [integral_sub (hG.eval (p.1.succ,p.2)).integrable
    (hG.eval (p.1.castSucc,p.2)).integrable,noise_eval_mean,noise_eval_mean,sub_self]

private theorem min_increment_disjoint {x₀ x₁ y₀ y₁ : ℝ}
    (hx : x₀ ≤ x₁) (hxy : x₁ ≤ y₀) (hy : y₀ ≤ y₁) :
    min x₁ y₁-min x₁ y₀-min x₀ y₁+min x₀ y₀ = 0 := by
  rw [min_eq_left (hxy.trans hy),min_eq_left hxy,
    min_eq_left (hx.trans (hxy.trans hy)),min_eq_left (hx.trans hxy)]
  ring

theorem incrementValues_covariance [DecidableEq ι] (t : Fin (n+1) → Icc a b)
    (ht : Monotone (fun k => (t k).val)) (p q : Fin n × ι) :
    cov[fun w => incrementValues t w p,fun w => incrementValues t w q;noisePathLaw hab ι σ] =
      if p=q then σ^2*((t p.1.succ).val-(t p.1.castSucc).val) else 0 := by
  have hG := noise_values_hasGaussianLaw hab σ
    (fun r : Fin (n+1) × ι => t r.1) (fun r => r.2)
  unfold incrementValues
  rw [covariance_fun_sub_fun_sub (hG.eval (p.1.succ,p.2)).memLp_two
    (hG.eval (p.1.castSucc,p.2)).memLp_two (hG.eval (q.1.succ,q.2)).memLp_two
    (hG.eval (q.1.castSucc,q.2)).memLp_two]
  simp only [noise_eval_covariance]
  by_cases hij : p.2=q.2
  · simp only [ite_eq_left hij]
    have hp : (t p.1.castSucc).val ≤ (t p.1.succ).val := ht (show p.1.castSucc ≤ p.1.succ from Nat.le_succ p.1.val)
    have hq : (t q.1.castSucc).val ≤ (t q.1.succ).val := ht (show q.1.castSucc ≤ q.1.succ from Nat.le_succ q.1.val)
    by_cases hidx : p.1=q.1
    · have he : p=q := Prod.ext hidx hij
      subst q
      rw [ite_eq_left rfl,min_self,min_self,min_eq_right (sub_le_sub_right hp a),
        min_eq_left (sub_le_sub_right hp a)]
      ring
    · have he : p≠q := fun h => hidx (congrArg Prod.fst h)
      rw [ite_eq_right he]
      rcases lt_or_gt_of_ne hidx with hlt | hgt
      · have hcross : (t p.1.succ).val ≤ (t q.1.castSucc).val := ht (by simpa using hlt)
        have h := min_increment_disjoint (sub_le_sub_right hp a) (sub_le_sub_right hcross a)
          (sub_le_sub_right hq a)
        nlinarith
      · have hcross : (t q.1.succ).val ≤ (t p.1.castSucc).val := ht (by simpa using hgt)
        have h := min_increment_disjoint (sub_le_sub_right hq a) (sub_le_sub_right hcross a)
          (sub_le_sub_right hp a)
        rw [min_comm ((t p.1.succ).val-a) ((t q.1.succ).val-a),
          min_comm ((t p.1.succ).val-a) ((t q.1.castSucc).val-a),
          min_comm ((t p.1.castSucc).val-a) ((t q.1.succ).val-a),
          min_comm ((t p.1.castSucc).val-a) ((t q.1.castSucc).val-a)]
        nlinarith
  · have he : p≠q := fun h => hij (congrArg Prod.snd h)
    simp only [ite_eq_right hij,ite_eq_right he,mul_zero,sub_zero,add_zero]

theorem incrementValues_independent (t : Fin (n+1) → Icc a b)
    (ht : Monotone (fun k => (t k).val)) :
    iIndepFun (fun p : Fin n × ι => fun w => incrementValues t w p) (noisePathLaw hab ι σ) := by
  classical
  apply (incrementValues_hasGaussianLaw hab σ t).iIndepFun_of_covariance_eq_zero
  intro p q hpq
  rw [incrementValues_covariance hab σ t ht,ite_eq_right hpq]

theorem incrementValues_law (t : Fin (n+1) → Icc a b)
    (ht : Monotone (fun k => (t k).val)) :
    (noisePathLaw hab ι σ).map (incrementValues t) =
      Measure.pi (fun p : Fin n × ι => gaussianReal 0
        ⟨σ^2*((t p.1.succ).val-(t p.1.castSucc).val),
          mul_nonneg (sq_nonneg σ) (sub_nonneg.mpr (ht (show p.1.castSucc ≤ p.1.succ from Nat.le_succ p.1.val)))⟩) := by
  classical
  have hG := incrementValues_hasGaussianLaw (ι := ι) hab σ t
  rw [(incrementValues_independent hab σ t ht).map_fun_eq_pi_map (fun p => (hG.eval p).aemeasurable)]
  congr 1
  funext p
  rw [(hG.eval p).map_eq_gaussianReal,incrementValues_mean,
    ← covariance_self (hG.eval p).aemeasurable,incrementValues_covariance hab σ t ht,ite_eq_left rfl]
  congr 1
  exact Real.toNNReal_of_nonneg _

end SqrtDiffusion.Diffusion.Brownian
