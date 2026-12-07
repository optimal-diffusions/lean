import SqrtDiffusion.November.VisitCapWindowMean
import SqrtDiffusion.November.VisitCapCombinedReserves
import SqrtDiffusion.November.PersistenceVisitCap
import SqrtDiffusion.November.RebuiltReverseIdentities

open MeasureTheory ProbabilityTheory Set Real Finset
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Algorithm.UniformDyadicSelector
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Actual cap on the physical reverse path. No all-times persistence premise,
occupation tail, uncalibrated numerical reserve, or lower step-size premise. -/
theorem physical_visit_cap_of_window_means (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D η a hf ch p d δ CM ε : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D)
    (hη : 0≤η) (hη1 : η≤1) (N J A : ℕ)
    (hh : 0<hf) (hc : 0<ch) (hp : 0<p) (hA : 16<(A:ℝ))
    (hδ : 0<δ) (endTime : site a hf N ≤ -log δ/2)
    (hd : intrinsicDimension (Fintype.card ι) δ π₀.support≤d)
    (hconf : 2≤4*((N:ℝ)*hf)) (he : exp (-p)≤2*ε)
    (hbase : 2*(A:ℝ)+3≤CM) (hcal : 194560000000000*(2*(A:ℝ)+3)≤CM*ch)
    (est : (E × VectorPath a (site a hf N) ι) → ℕ → ℝ) (bad : Set (E × VectorPath a (site a hf N) ι)) :
    let b := site a hf N
    let U := (N:ℝ)*hf
    let hab : a≤b := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hh.le)
    let P := (outputLaw π₀ a).prod (vectorPathLaw hab ι)
    let Z := fun r ω ↦ forcingExtension hab (reverseSolutionPath π₀ hD hm hη hab ω) r
    let f := rebuiltPhysicalFields π₀ hD hm hη hab (sqrt (1-1/64))
    let F := visitCovariance π₀ hD hm hη hab
    let σ := ch/(4*p)
    let M := prescribedCap CM U (step hf J) J p d
    (∀ r∈Icc a b, P.map (Z r) = outputLaw π₀ r) →
    (∀ t∈Icc 0 U, f.PrefixIdentities P η (rebuiltRate U d (4*U)) (4*U) (4096*(d+4*U)) t) →
    (∀ j≤J, ∀ s∈interiorStarts N J j a hf A, σ/(4*step hf j)<32*(16*d+p) →
      (∫ r in Icc (s-step hf j) s, P.real {ω |
        σ/(4*step hf j)<F s ω ∧ F r ω≤(4*σ/A)/step hf j}) ≤ step hf j*ε) →
    (∀ ω∉bad, ∀ t (ht : t<fullVisits N J hf σ (est ω)),
      runLevel N J hf σ (est ω) t<capacity J _ (run_lt_before_full ht) →
      est ω t≤(5/4)*F (site a hf (run N J hf σ (est ω) t)) ω+
        3*σ/(16*step hf (runLevel N J hf σ (est ω) t))) →
    P.real {ω | M<fullVisits N J hf σ (est ω)} ≤
      P.real bad + ((N-N/cells J:ℕ):ℝ)*(2*ε) + exp (-(4*U)) := by
  intro b U hab P Z f F σ M laws ids means upper
  have len : b-a=U := by dsimp [b,U,site]; ring
  have ab : a<b := by linarith only [len,hconf]
  have dp := zero_le_one.trans ((one_le_intrinsicDimension (Fintype.card ι) δ π₀.support).trans hd)
  have tail := rebuilt_occupation_of_identities π₀ hD hm hη hη1 ab hδ endTime hd hconf laws
    (by simpa only [len] using ids)
  rw [len] at tail
  have short := sampler_occupation_threshold hconf dp
  have hs : 0<σ := div_pos hc (by positivity)
  have regular := visitCovariance_regular π₀ hD hm hη hab
  have high (j : ℕ) (_ : j≤J) (s : ℝ) (inset : s∈interiorStarts N J j a hf A)
      (_ : 32*(16*d+p)≤σ/(4*step hf j)) :
      P.real {ω | 32*(16*d+p)≤F s ω}≤2*ε := by
    have sp : 0<(2:ℝ)^j*hf := by positivity
    have tim := interior_windows_subset N J j a hf A hh inset (show s∈Ioc (s-2^j*hf) s from ⟨by linarith,le_rfl⟩)
    have law : visitStateLaw π₀ hD hm hη tim.1=outputLaw π₀ s := by
      rw [←physical_visit_state_law π₀ hD hm hη tim.1 tim.2]
      simpa only [Z,forcingExtension_of_mem hab _ tim] using laws s tim
    exact (physical_fixed_covariance_tail π₀ hD hm hη hab ⟨s,tim⟩ hδ (tim.2.trans endTime) hd law).trans he
  have epos : 0≤ε := by linarith only [he, exp_pos (-p)]
  have grid := visit_grid_mean_budget P F regular.1 N J A a hf σ (32*(16*d+p)) ε hh epos high means
  have count := (physical_step_occupation P F regular.1 N J A a hf σ 1 1 hh hs le_rfl (by simpa using hA)
    zero_le_one (fun ω ↦ (regular.2 ω).integrableOn_Icc) (fun _ _ _ ↦ sqrt_nonneg _)
    (fun _ _ _ _ _ _ _ _ _ ↦ measureReal_le_one)).2.2
  have reserve := visit_calibrated_reserve N J A (d := d) (B := 48640000000000) hh hp hc hbase (by linarith only [hcal])
  have main := cap_tail_interface P (fun ω ↦ fullVisits N J hf σ (est ω)) M bad (physicalGridBad F N J A a hf σ)
    a b F (C := 2*(A:ℝ)+3) (L := U) (hc := step hf J) (J := (J:ℝ)) (σ := σ)
    (threshold := 48640000000000*U*(sqrt d+U)) (by positivity)
    (fun ω hgood hg ↦ by
      apply (count ω (est ω) (lower_stepsize_of_rejected_upper hh (upper ω hgood)) hg).trans
      apply le_of_eq
      dsimp only [U]
      ring) reserve
  refine main.trans (add_le_add (add_le_add le_rfl grid) ((measureReal_mono (μ := P) ?_).trans tail))
  intro ω hω
  change 48640000000000*U*(sqrt d+U)<occupation a b F ω at hω
  have eq : occupation a b F ω = ∫ r in a..b, F r ω := by
    rw [occupation,intervalIntegral.integral_of_le hab,Measure.restrict_congr_set Ioc_ae_eq_Icc]
  rw [eq] at hω
  change 2560000000000*(sqrt (U*(4*U+U)*d)+U*sqrt (4*U)+(4*U)^2)≤∫ r in a..b,F r ω
  linarith only [short,hω]

end SqrtDiffusion.November
