import DiffusionLower.Revision20261203.PreprocessingWrappedWord
import DiffusionLower.Revision20261203.PreprocessingWrappedMesh

/-! A concrete finite-grid probability bound for the first retained
wrapped envelope. The later all-time part uses true heat evolution
instead of sampling extra variances. -/

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace DiffusionLower.Revision20261203
noncomputable section
variable {m n : ℕ}

def wrappedPhaseCloud (p : Fin n → Fin m → ℝ) : Fin n → Euc m :=
  fun i => WithLp.toLp 2 (p i)

theorem empirical_wrapped_real_bounds {ell : ℝ} (hL : 0 < ell) {s : ℝ≥0} (hs : 0 < s)
    {U : Fin n → Euc m} (hn : 0 < n) (x : Euc m) :
    empiricalWrappedReal U ell (s:ℝ) x ∈ Icc 0 ((wrappedScalarUpper ell s)^m) := by
  rw [empirical_wrapped_average_real hL hs hn]
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.2 hn
  constructor
  · exact mul_nonneg (inv_nonneg.2 hn'.le)
        (Finset.sum_nonneg (fun i _ => (wrappedWordReal_mem_Icc hL hs x _).1))
  · calc
      _ ≤ (n:ℝ)⁻¹*∑ _i : Fin n, (wrappedScalarUpper ell s)^m := by
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ =>
          (wrappedWordReal_mem_Icc hL hs x _).2)) (inv_nonneg.2 hn'.le)
      _ = _ := by simp [← mul_assoc,inv_mul_cancel₀ hn'.ne']

theorem empirical_wrapped_from_grid {ell eta : ℝ} (hL : 0 < ell) (_he : 0 ≤ eta)
    {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b)
    {U : Fin n → Euc m} (hn : 0 < n) {N : ℕ} (hN : 0 < N)
    (hRes : (((wrappedScalarUpper ell a)^m+1)/sqrt (b:ℝ))*
      (sqrt (m:ℝ)*(ell/(N:ℝ))) ≤ eta/2)
    (hGrid : ∀ j : Fin m → Fin N,
      |empiricalWrappedReal U ell ((a+b:ℝ≥0):ℝ) (wrappedMeshPoint ell j)-1| ≤ eta/2)
    (x : Euc m) :
    |empiricalWrappedReal U ell ((a+b:ℝ≥0):ℝ) x-1| ≤ eta := by
  let C : ℝ := (wrappedScalarUpper ell a)^m+1
  have hC : 0 ≤ C := add_nonneg (pow_nonneg (wrappedScalarUpper_nonneg hL a) m) zero_le_one
  have hCoarse (y : Euc m) : |empiricalWrappedReal U ell (a:ℝ) y-1| ≤ C := by
    have h := empirical_wrapped_real_bounds hL ha (U:=U) hn y
    unfold C
    exact abs_le.2 ⟨by linarith [h.1,pow_nonneg (wrappedScalarUpper_nonneg hL a) m],by linarith [h.2]⟩
  have hLip := empirical_wrapped_later_lipschitz U ell (NNReal.coe_pos.2 ha) (NNReal.coe_pos.2 hb)
    hC (empirical_wrapped_ne_top hL ha hn) hCoarse
  obtain ⟨j,q,hq⟩ := exists_wrappedMeshPoint hN hL x
  let y := wrappedMeshPoint ell j+latticeShift ell q
  have hBound := hLip.norm_sub_le x y
  rw [Real.norm_eq_abs,Real.coe_toNNReal _ (by positivity),← NNReal.coe_add] at hBound
  have hD : |empiricalWrappedReal U ell ((a+b:ℝ≥0):ℝ) x -
      empiricalWrappedReal U ell ((a+b:ℝ≥0):ℝ) y| ≤ eta/2 :=
    hBound.trans ((mul_le_mul_of_nonneg_left hq (by positivity)).trans hRes)
  have hY : |empiricalWrappedReal U ell ((a+b:ℝ≥0):ℝ) y-1| ≤ eta/2 := by
    unfold y
    rw [empirical_wrapped_integer_period hL (add_pos ha hb) hn]
    exact hGrid j
  calc
    _ = |(empiricalWrappedReal U ell ((a+b:ℝ≥0):ℝ) x -
          empiricalWrappedReal U ell ((a+b:ℝ≥0):ℝ) y)+
          (empiricalWrappedReal U ell ((a+b:ℝ≥0):ℝ) y-1)| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (by linarith [hD,hY])

theorem empirical_wrapped_retention_probability {ell eta : ℝ} (hL : 0 < ell) (he : 0 ≤ eta)
    {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b)
    (hn : 0 < n) {N : ℕ} (hN : 0 < N)
    (hRes : (((wrappedScalarUpper ell a)^m+1)/sqrt (b:ℝ))*
      (sqrt (m:ℝ)*(ell/(N:ℝ))) ≤ eta/2) :
    let mu := Measure.pi (fun _ : Fin m => wrappedPhaseLaw ell)
    let B := (wrappedScalarUpper ell (a+b))^m
    (Measure.pi (fun _ : Fin n => mu)).real
      {U | ∃ x, eta < |empiricalWrappedReal (wrappedPhaseCloud U) ell ((a+b:ℝ≥0):ℝ) x-1|} ≤
        ((N^m : ℕ):ℝ) * (2*exp (-((n:ℝ)*(eta/2))^2 /
          (2*(n:ℝ)*((‖B-0‖₊/2)^2:ℝ≥0)))) := by
  classical
  intro mu B
  let _ : IsProbabilityMeasure (wrappedPhaseLaw ell) := wrappedPhaseLaw_probability hL
  let _ : IsProbabilityMeasure mu := by unfold mu; infer_instance
  let nu := Measure.pi (fun _ : Fin n => mu)
  let w := fun j : Fin m → Fin N => wrappedWordReal ell (a+b) (wrappedMeshPoint ell j)
  let goodTest := {U : Fin n → Fin m → ℝ | ∃ j, eta/2 ≤ |(n:ℝ)⁻¹*∑ i, w j (U i)-1|}
  have hr := iid_bounded_mean_finite_mesh mu w (fun j => wrappedWordReal_measurable ell _ _)
    (fun j u => wrappedWordReal_mem_Icc hL (add_pos ha hb) (wrappedMeshPoint ell j) u)
    (fun j => wrappedWordReal_phase_mean hL (add_pos ha hb) (wrappedMeshPoint ell j)) hn (by positivity : 0≤eta/2)
  have hSub :
      {U : Fin n → Fin m → ℝ | ∃ x, eta < |empiricalWrappedReal (wrappedPhaseCloud U) ell ((a+b:ℝ≥0):ℝ) x-1|}
      ⊆ goodTest := by
    intro U hU
    obtain ⟨x,hx⟩ := hU
    by_contra hbU
    have hGrid (j : Fin m → Fin N) :
        |empiricalWrappedReal (wrappedPhaseCloud U) ell ((a+b:ℝ≥0):ℝ) (wrappedMeshPoint ell j)-1| ≤ eta/2 := by
      rw [empirical_wrapped_average_real hL (add_pos ha hb) hn]
      exact le_of_lt (lt_of_not_ge (fun hj => hbU ⟨j,hj⟩))
    exact (not_lt_of_ge (empirical_wrapped_from_grid hL he ha hb hn hN hRes hGrid x)) hx
  have hMono := measureReal_mono (μ:=nu) hSub (measure_ne_top nu goodTest)
  refine hMono.trans ?_
  simpa only [nu,goodTest,wrappedMesh_card] using hr

end
end DiffusionLower.Revision20261203
