import DiffusionLower.CurrentManuscript.DenseRange
import DiffusionLower.CurrentManuscript.TailShortSpan
import DiffusionLower.CurrentManuscript.CommonFieldAlgorithms

/-! The dense query rate throughout the accuracy range, retaining both spatial promises. -/

noncomputable section
open MeasureTheory SqrtDiffusion Set
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript

universe u

theorem allTimeBothScoresClass_mono {d : ℕ} {D δ esc C L : ℝ}
    (hδ : 0 ≤ δ) (hCL : C ≤ L) :
    allTimeBothScoresClass d D δ esc C ⊆ allTimeBothScoresClass d D δ esc L := by
  intro I hI
  refine ⟨hI.1,?_⟩
  intro t ht x y
  have hm : C*((d:ℝ)/t+(d:ℝ)*δ/t^2)*‖x-y‖ ≤ L*((d:ℝ)/t+(d:ℝ)*δ/t^2)*‖x-y‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCL (by positivity)) (norm_nonneg _)
  exact ⟨(hI.2 t ht x y).1.trans hm,(hI.2 t ht x y).2.trans hm⟩

theorem dense_unit_query_all_accuracy :
    ∃ d₀ : ℕ, ∃ c L : ℝ, 4 ≤ d₀ ∧ 0 < c ∧ 258 ≤ L ∧
      ∀ (d : ℕ), d₀ ≤ d → ∀ (esc eps : ℝ), 0 ≤ esc → 0 < eps → eps ≤ 1/10 →
        ∀ (Ω : Type u) [MeasurableSpace Ω]
          (Alg : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
          (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Set (Input d d 1 esc)),
          allTimeBothScoresClass d d 1 esc L ⊆ S → positiveTerminatesOn Alg μ S →
          positiveSquaredHellingerOn Alg μ S ≤ eps^2 →
          ENNReal.ofReal (c*((d:ℝ)*esc^2/eps^2)) ≤ positiveCountOn Alg μ S := by
  obtain ⟨r,c,c₀,L,hr,hc,hc₀,hL,hold⟩ := dense_unit_query_above_exponential.{u}
  let a := min c₀ 1
  have ha : 0 < a := lt_min hc₀ (by norm_num)
  have ha₀ : a ≤ c₀ := min_le_left _ _
  have ha1 : a ≤ 1 := min_le_right _ _
  obtain ⟨n,hn⟩ := exists_nat_ge (128/a)
  let d₀ := max r n
  let c' := min c (a/200000)
  let L' := max L 258
  have hc' : 0 < c' := lt_min hc (by positivity)
  refine ⟨d₀,c',L',hr.trans (le_max_left _ _),hc',le_max_right _ _,?_⟩
  intro d hd esc eps he hε hε' Ω _ Alg μ _ S hClass hTerm hAcc
  have hdr : r ≤ d := (le_max_left r n).trans hd
  have hnd : n ≤ d := (le_max_right r n).trans hd
  have hd4 : 4 ≤ d := hr.trans hdr
  have hdR : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have had : 128 ≤ a*d := by
    have hh := hn.trans (Nat.cast_le.mpr hnd)
    exact (div_le_iff₀ ha).mp hh |>.trans_eq (by ring)
  have hOld : allTimeBothScoresClass d d 1 esc L ⊆ S :=
    (allTimeBothScoresClass_mono (by norm_num) (le_max_left L 258)).trans hClass
  have hPair : allTimeBothScoresClass d d 1 esc 258 ⊆ S :=
    (allTimeBothScoresClass_mono (by norm_num) (le_max_right L 258)).trans hClass
  by_cases hs : Real.exp (-a*d) < eps
  · have hexp : Real.exp (-c₀*d) ≤ Real.exp (-a*d) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hb := hold d hdr esc eps he (hexp.trans_lt hs) hε' Ω Alg μ S hOld hTerm hAcc
    apply (ENNReal.ofReal_le_ofReal _).trans hb
    apply mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
  · let J := a*d/2
    have hJ : 64 ≤ J := by dsimp [J]; linarith
    have hJd : J ≤ d := by dsimp [J]; nlinarith
    have heps : eps ≤ Real.exp (-2*J) := by
      convert le_of_not_gt hs using 1
      dsimp [J]
      congr 1
      ring
    have hb := necessary_accuracy_paired_short_span (by omega : 1 ≤ d) hJ hJd hε heps S hPair
      (pairHellingerGuarantee_of_algorithm Alg μ S hAcc)
    have hfloor : ENNReal.ofReal (1/4) ≤ positiveCountOn Alg μ S := by
      apply constant_query_hellinger (by omega) (by exact_mod_cast (show 1 ≤ d by omega))
        (by norm_num : (0:ℝ)<1) (by norm_num) he (by dsimp [L']; linarith [le_max_right L (258:ℝ)])
        Alg μ S hClass hTerm
      have heps2 : eps^2 ≤ 1/100 := by nlinarith
      exact hAcc.trans (by linarith)
    apply (ENNReal.ofReal_le_ofReal _).trans hfloor
    have hratio : a*((d:ℝ)*esc^2/eps^2) ≤ 40960 := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (sq_pos_of_pos hε)).mpr
      dsimp [J] at hb
      nlinarith
    have hcoeff : c' ≤ a/200000 := min_le_right _ _
    have hnonneg : 0 ≤ (d:ℝ)*esc^2/eps^2 := by positivity
    calc
      _ ≤ (a/200000)*((d:ℝ)*esc^2/eps^2) := mul_le_mul_of_nonneg_right hcoeff hnonneg
      _ ≤ 1/4 := by nlinarith

end DiffusionLower.CurrentManuscript
