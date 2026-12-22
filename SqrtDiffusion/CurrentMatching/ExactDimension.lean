import SqrtDiffusion.CurrentMatching.ExactParameters
import SqrtDiffusion.CurrentMatching.ExactProductLaw

/-! One absolute preprocessing exponent works for every ambient dimension
once the repetition count has been fixed. Integer block rounding preserves
both the physical support budget and the scalar-measurement budget. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
namespace SqrtDiffusion.CurrentMatching.ExactParameters
open DiffusionLower DiffusionLower.Revision20261203 ExactProduct

theorem exists_ambient_scales {B : ℝ} (hB : 0<B) (J : ℕ) (hJ : 0<J) :
    ∃ c : ℝ, 0<c ∧ ∃ d₀ : ℕ, ∀ d N : ℕ, d₀≤d → (N:ℝ)≤exp (c*d) →
      let n := d/J
      let M := exactScoreFloorFamilySize n
      1≤n ∧ 1≤dim n J ∧ dim n J≤d ∧
      256≤M ∧ 4*(N*J*(n+2))≤M ∧
      (2*M:ℝ)≤(41/40:ℝ)^n ∧
      (4*M:ℝ)*exp (-(n:ℝ)/8)≤1/(256*B) ∧
      6*exp (-(M:ℝ)/32)≤1/11 := by
  obtain ⟨n₀,hn₀⟩ := exists_nat_gt (max (65536:ℝ)
    (max (17179869184*(2*B+1)) (2097152*((J:ℝ)+1))))
  let c := 1/(1024*(J:ℝ))
  have hJR : (0:ℝ)<J := Nat.cast_pos.mpr hJ
  refine ⟨c,by dsimp [c]; positivity,J*n₀,?_⟩
  intro d N hd hN n M
  have hn : n₀≤n := (Nat.le_div_iff_mul_le hJ).2 (by simpa only [Nat.mul_comm] using hd)
  have hnR : (n₀:ℝ)≤n := by exact_mod_cast hn
  have h65536 : (65536:ℝ)≤n := (le_max_left _ _).trans (hn₀.le.trans hnR)
  have hn65536 : 65536≤n := by exact_mod_cast h65536
  have hn1 : 1≤n := by omega
  have hDim : 17179869184*(2*B+1)≤(n:ℝ) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (hn₀.le.trans hnR))
  have hPoly : 2097152*((J:ℝ)+1)≤(n:ℝ) :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (hn₀.le.trans hnR))
  have hD : d≤2*J*n := by
    have ht := Nat.lt_mul_div_succ d hJ
    have hs : J*(n+1)≤2*J*n := by nlinarith
    exact Nat.le_trans ht.le hs
  have hDR : (d:ℝ)≤2*J*n := by exact_mod_cast hD
  have hcScale : c*d≤(n:ℝ)/512 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<512)).2
    have he : c*d*512=(d:ℝ)/(2*J) := by dsimp [c]; field_simp; ring
    rw [he]
    exact (div_le_iff₀ (by positivity : (0:ℝ)<2*J)).2 (by nlinarith)
  have hN' := hN.trans (exp_le_exp.2 hcScale)
  have hscales := repeated_scales hB hn65536 hDim hPoly hN'
  refine ⟨hn1,?_,?_,hscales⟩
  · rw [dim_eq]
    exact Nat.mul_pos hJ (by omega)
  · rw [dim_eq,Nat.mul_comm]
    simpa only [Nat.mul_comm] using (Nat.mul_div_le d J)

end SqrtDiffusion.CurrentMatching.ExactParameters
