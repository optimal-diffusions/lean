import DiffusionLower.Revision20261203.PreprocessingWrappedConvolution
import DiffusionLower.Revision20261203.PreprocessingWrappedHoeffding
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.MeasureTheory.Measure.Real

/-! A quantitative torus mesh and its simultaneous independent-sample
concentration.  The cover has literally N^m centers, not a supplied entropy bound. -/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal

namespace DiffusionLower.Revision20261203

noncomputable section

def wrappedMeshPoint {m N : ℕ} (ell : ℝ) (j : Fin m → Fin N) : Euc m :=
  WithLp.toLp 2 (fun i => (ell/(N:ℝ))*(j i : ℕ))

theorem exists_wrappedMeshPoint {m N : ℕ} (hN : 0 < N) {ell : ℝ} (hL : 0 < ell)
    (x : Euc m) :
    ∃ (j : Fin m → Fin N) (h : Fin m → ℤ),
      ‖x-(wrappedMeshPoint ell j+latticeShift ell h)‖ ≤ sqrt (m:ℝ) * (ell/(N:ℝ)) := by
  let h : Fin m → ℤ := fun i => ⌊x i/ell⌋
  let y : Fin m → ℝ := fun i => x i-ell*(h i)
  let r := ell/(N:ℝ)
  have hr : 0 < r := div_pos hL (Nat.cast_pos.mpr hN)
  have hy0 (i : Fin m) : 0 ≤ y i := by
    have H : (h i : ℝ)*ell ≤ x i := (le_div_iff₀ hL).1 (Int.floor_le (x i/ell))
    unfold y
    linarith
  have hy1 (i : Fin m) : y i < ell := by
    have H : x i < ((h i:ℝ)+1)*ell := (div_lt_iff₀ hL).1 (Int.lt_floor_add_one (x i/ell))
    unfold y
    linarith
  have hN' (i : Fin m) : ⌊y i/r⌋₊ < N := by
    apply (Nat.floor_lt (div_nonneg (hy0 i) hr.le)).2
    apply (div_lt_iff₀ hr).2
    have heq : (N:ℝ)*r=ell := by
      unfold r
      field_simp
    rw [heq]
    exact hy1 i
  let j : Fin m → Fin N := fun i => ⟨⌊y i/r⌋₊,hN' i⟩
  refine ⟨j,h,?_⟩
  have hCoord (i : Fin m) :
      |(x-(wrappedMeshPoint ell j+latticeShift ell h)) i| ≤ r := by
    change |x i-(r*(⌊y i/r⌋₊:ℕ)+ell*(h i))| ≤ r
    have hlo := (le_div_iff₀ hr).1 (Nat.floor_le (div_nonneg (hy0 i) hr.le))
    have hhi := (div_lt_iff₀ hr).1 (Nat.lt_floor_add_one (y i/r))
    have hRewrite : x i-(r*(⌊y i/r⌋₊:ℕ)+ell*(h i))=y i-r*(⌊y i/r⌋₊:ℕ) := by
      unfold y
      ring
    rw [hRewrite,abs_of_nonneg (by linarith)]
    linarith
  change ‖x-(wrappedMeshPoint ell j+latticeShift ell h)‖ ≤ sqrt (m:ℝ) * r
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (sqrt_nonneg _) hr.le),
    EuclideanSpace.real_norm_sq_eq,mul_pow,sq_sqrt (Nat.cast_nonneg m)]
  calc
    _ ≤ ∑ _i : Fin m, r^2 := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [sq_abs] using ((sq_le_sq₀ (abs_nonneg _) hr.le).2 (hCoord i))
    _ = _ := by simp

theorem wrappedMesh_card {m N : ℕ} :
    Fintype.card (Fin m → Fin N) = N^m := by simp

/-- Simultaneous normalized mean control on an actual finite indexed set.
Instantiating the indices by the literal torus grid costs exactly \(N^m\). -/
theorem iid_bounded_mean_finite_mesh {X J : Type*} [MeasurableSpace X] [Fintype J]
    (mu : Measure X) [IsProbabilityMeasure mu] (w : J → X → ℝ)
    (hw : ∀ j, Measurable (w j)) {B : ℝ}
    (hwB : ∀ j x, w j x ∈ Icc 0 B) (hw1 : ∀ j, ∫ x, w j x ∂mu = 1)
    {n : ℕ} (hn : 0 < n) {eta : ℝ} (heta : 0 ≤ eta) :
    (Measure.pi (fun _ : Fin n => mu)).real
      {p | ∃ j, eta ≤ |(n:ℝ)⁻¹ * (∑ i, w j (p i))-1|} ≤
        (Fintype.card J : ℝ) * (2*exp (-((n:ℝ)*eta)^2 /
          (2*(n:ℝ)*((‖B-0‖₊/2)^2:ℝ≥0)))) := by
  classical
  let nu := Measure.pi (fun _ : Fin n => mu)
  let U := fun j : J => {p : Fin n → X | eta ≤ |(n:ℝ)⁻¹ * (∑ i, w j (p i))-1|}
  have hID (j : J) : U j =
      {p : Fin n → X | (n:ℝ)*eta ≤ |∑ i, (w j (p i) - ∫ x, w j x ∂mu)|} := by
    ext p
    change eta ≤ |(n:ℝ)⁻¹ * (∑ i, w j (p i))-1| ↔ _
    have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
    have hSum : (∑ i : Fin n, (w j (p i) - ∫ x, w j x ∂mu)) =
          (n:ℝ) * ((n:ℝ)⁻¹ * (∑ i, w j (p i))-1) := by
      rw [hw1 j,Finset.sum_sub_distrib]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
      rw [mul_sub,← mul_assoc,mul_inv_cancel₀ hn'.ne',one_mul,mul_one]
    change _ ↔ (n:ℝ)*eta ≤ |∑ i, (w j (p i) - ∫ x, w j x ∂mu)|
    rw [hSum,abs_mul,abs_of_nonneg hn'.le,mul_le_mul_iff_right₀ hn']
  change nu.real _ ≤ _
  rw [show {p : Fin n → X | ∃ j, eta ≤ |(n:ℝ)⁻¹ * (∑ i, w j (p i))-1|} =
        ⋃ j, U j by ext p; simp [U]]
  refine (measureReal_iUnion_fintype_le (μ:=nu) U).trans ?_
  calc
    _ ≤ ∑ _j : J, 2*exp (-((n:ℝ)*eta)^2 /
          (2*(n:ℝ)*((‖B-0‖₊/2)^2:ℝ≥0))) := by
        apply Finset.sum_le_sum
        intro j _
        rw [hID]
        exact iid_bounded_hoeffding_two_sided mu (hw j) (hwB j) n
          (mul_nonneg (Nat.cast_nonneg n) heta)
    _ = _ := by simp

end
end DiffusionLower.Revision20261203
