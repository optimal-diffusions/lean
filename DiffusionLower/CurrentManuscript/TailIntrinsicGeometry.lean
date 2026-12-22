import DiffusionLower.CurrentManuscript.TailPriorProperties
import SqrtDiffusion.Channel.IntrinsicDimension

/-! The actual finite cover at physical radius sqrt δ includes the endpoint of the tail segment. -/

noncomputable section
open MeasureTheory Set SqrtDiffusion.Channel
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript

theorem tailLine_intrinsic_bound {d : ℕ} (hd : 1 ≤ d) {δ R k : ℝ}
    (hδ : 0 < δ) (hR : 0 ≤ R) (hk : 1 ≤ k)
    (hCover : 1+Real.log (1+R/Real.sqrt δ) ≤ k)
    (μ : Measure (Euc d)) [IsProbabilityMeasure μ]
    (hSupp : μ.support ⊆ tailLine hd '' Icc 0 R) :
    intrinsicDimension d δ μ.support ≤ k := by
  classical
  let s := Real.sqrt δ
  have hs : 0 < s := Real.sqrt_pos.mpr hδ
  let C := (Finset.range (⌊R/s⌋₊+1)).image (fun j : ℕ => tailLine hd (s*j))
  have hC : Metric.IsCover (Real.toNNReal s) μ.support (C : Set (Euc d)) := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall]
    intro x hx
    obtain ⟨y,hy,rfl⟩ := hSupp hx
    let j := ⌊y/s⌋₊
    have hj : j ∈ Finset.range (⌊R/s⌋₊+1) := by
      apply Finset.mem_range.mpr
      exact Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right hy.2 hs.le))
    have hjy : (j:ℝ)*s ≤ y :=
      (le_div_iff₀ hs).mp (Nat.floor_le (div_nonneg hy.1 hs.le))
    have hyj : y ≤ s*(j:ℝ)+s := by
      have hh := (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one (y/s))
      linarith
    apply Set.mem_iUnion.mpr
    refine ⟨tailLine hd (s*j),Set.mem_iUnion.mpr ⟨Finset.mem_image.mpr ⟨j,hj,rfl⟩,?_⟩⟩
    rw [Metric.mem_closedBall,(tailLine hd).dist_map,Real.dist_eq,
      Real.coe_toNNReal s hs.le,abs_of_nonneg (by linarith : 0 ≤ y-s*(j:ℝ))]
    linarith
  let v := Metric.externalCoveringNumber (Real.toNNReal s) μ.support
  have hv : v ≤ (C.card : ℕ∞) := by simpa using hC.externalCoveringNumber_le_encard
  have hvf : v ≠ ⊤ := ne_of_lt (hv.trans_lt (ENat.natCast_lt_top _))
  let n := v.toNat
  have hn : v=n := (ENat.natCast_toNat hvf).symm
  have hn1 : 1 ≤ n := by
    have hvP : 0 < v := Metric.externalCoveringNumber_pos_iff.mpr
      (Measure.nonempty_support (IsProbabilityMeasure.ne_zero μ))
    rw [hn] at hvP
    exact_mod_cast hvP
  have hNC : n ≤ C.card := by rw [hn] at hv; exact_mod_cast hv
  have hNr : (n:ℝ) ≤ 1+R/s := by
    have hN : n ≤ (Finset.range (⌊R/s⌋₊+1)).card := hNC.trans Finset.card_image_le
    simp only [Finset.card_range] at hN
    have hfloor := Nat.floor_le (div_nonneg hR hs.le)
    have hh : (n:ℝ) ≤ (⌊R/s⌋₊:ℝ)+1 := by exact_mod_cast hN
    linarith
  have hh := intrinsicDimension_le_cover_cost (d := d) δ hδ (Real.toNNReal s)
    (Real.toNNReal_pos.mpr hs) μ.support hn hn1
  have hs2 : s^2=δ := Real.sq_sqrt hδ.le
  rw [Real.coe_toNNReal s hs.le,hs2,div_self hδ.ne'] at hh
  apply hh.trans
  apply max_le hk
  have hLog := Real.log_le_log (show 0 < (n:ℝ) by exact_mod_cast hn1) hNr
  change 1+Real.log (1+R/s) ≤ k at hCover
  linarith

theorem currentTailPrior_intrinsic_admissible {d : ℕ} (hd : 1 ≤ d) {δ R β w k : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (haR : Real.sqrt δ/4 < R)
    (hβ : 0 < β) (hβ' : β ≤ 1/4) (hR : R ≤ Real.sqrt ((d:ℝ)/(4*β)))
    (hJ : 1 ≤ Real.log (R/(Real.sqrt δ/4))) (hw : 1 ≤ w) (hw' : w ≤ 2)
    (hk : 1 ≤ k) (hCover : 1+Real.log (1+R/Real.sqrt δ) ≤ k) :
    IsAdmissiblePrior d k δ (currentTailPrior hd δ R β w) := by
  let := isProbabilityMeasure_currentTailPrior hd hδ haR hβ.le hβ' hw hw'
  refine ⟨inferInstance,currentTailPrior_second_moment hd hδ hδ' haR hβ hβ' hR hJ hw hw',?_⟩
  apply tailLine_intrinsic_bound hd hδ ((by positivity : 0 ≤ Real.sqrt δ/4).trans haR.le) hk hCover
  rw [support_currentTailPrior hd hδ haR hβ.le hβ' hw hw']
  exact Set.image_mono (Set.Icc_subset_Icc (by positivity) le_rfl)

end DiffusionLower.CurrentManuscript
