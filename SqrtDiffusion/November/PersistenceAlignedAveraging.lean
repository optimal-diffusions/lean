import SqrtDiffusion.November.VisitCapPhysicalWindowMeans

set_option warningAsError true
open MeasureTheory ProbabilityTheory Real Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

open Finset SqrtDiffusion.Algorithm.UniformDyadicSelector

/-- An aligned pair uses the exact manuscript substitutions. The full
comparison step fits even when the low time is the left window endpoint. -/
theorem persistence_aligned_mean {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : ℝ → Ω → ℝ)
    (N J A j : ℕ) {a hf σ ε s : ℝ} (hh : 0<hf) (hs : 0<σ) (hA : 16<(A:ℝ))
    (inset : s∈interiorStarts N J j a hf A) (hε : 0≤ε)
    (rows : TwoTimePersistence P F a (site a hf N) hf (step hf J) σ ((A:ℝ)/16) ε) :
    (∫ r in Icc (s-step hf j) s,P.real {ω | σ/(4*step hf j)<F s ω ∧
      F r ω≤(4*σ/A)/step hf j})≤step hf j*ε := by
  classical
  obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp inset
  obtain ⟨_,_,_,level,left,right⟩ := Finset.mem_filter.mp hi
  rw [eq] at left right
  let l := step hf j
  let c := step hf J
  let L := (4*σ/A)/l
  have lp : 0<l := step_pos hh j
  have cp : 0<c := step_pos hh J
  have ap : 0<(A:ℝ) := by linarith
  have Lp : 0<L := div_pos (div_pos (by positivity) ap) lp
  have stepid : 4*σ/L=(A:ℝ)*l := by dsimp only [L];field_simp
  have hlc : (A:ℝ)*l≤c := by
    simpa only [mul_comm] using (le_div_iff₀ ap).mp level
  have lf : hf≤l := by simpa only [step_zero] using
      (step_le_of_le (hf:=hf) hh.le (Nat.zero_le j))
  have la : l≤(A:ℝ)*l := le_mul_of_one_le_left lp.le (by linarith)
  have pL : L*((A:ℝ)*l)=4*σ := by dsimp only [L];field_simp
  have low : 4*σ/c≤L := (div_le_iff₀ cp).mpr (pL.symm.le.trans (mul_le_mul_of_nonneg_left hlc Lp.le))
  have up : L≤4*σ/hf := (le_div_iff₀ hh).mpr ((mul_le_mul_of_nonneg_left (lf.trans la) Lp.le).trans pL.le)
  have thr : ((A:ℝ)/16)*L=σ/(4*l) := by dsimp only [L];field_simp;ring
  let ν := volume.restrict (Icc (s-l) s)
  have ae : ∀ᵐ r∂ν,r∈Icc (s-l) s := ae_restrict_mem measurableSet_Icc
  have prob (r) (hr : r∈Icc (s-l) s) : P.real {ω | σ/(4*l)<F s ω ∧ F r ω≤L}≤ε := by
    rcases hr.2.lt_or_eq with hrs|rfl
    · have row := rows r s L low up (left.trans hr.1) hrs (by rw [stepid];linarith only [hr.1,la])
        (by rw [stepid];linarith only [right,hr.2])
      rw [thr] at row
      simpa only [and_comm] using row
    · have none : {ω | σ/(4*l)<F r ω ∧ F r ω≤L}=∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro ω hw
        have lo : L≤((A:ℝ)/16)*L := le_mul_of_one_le_left Lp.le (by linarith)
        exact (not_lt_of_ge (hw.2.trans (lo.trans_eq thr))) hw.1
      simpa only [none,measureReal_empty] using hε
  calc
    _ ≤ ∫ _r, ε ∂ν := integral_mono_of_nonneg (ae_of_all _ fun _ => measureReal_nonneg)
      (integrable_const _) (ae.mono prob)
    _ = _ := by
      change (∫ _r in Icc (s-l) s,ε)=l*ε
      rw [setIntegral_const,Real.volume_real_Icc_of_le (by linarith),smul_eq_mul]
      ring

end SqrtDiffusion.November
