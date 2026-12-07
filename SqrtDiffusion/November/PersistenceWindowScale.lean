import SqrtDiffusion.November.PersistenceScheduledJacobianCap

set_option warningAsError true
open MeasureTheory ProbabilityTheory Real Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- An auxiliary simultaneous rescaling of threshold and precision preserves
the comparison lag and never changes the selector threshold. -/
theorem persistence_window_scale {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : ℝ → Ω → ℝ} {a b hf hc σ C A B ε : ℝ}
    (hC : 1≤C) (hs : 0≤σ) (hc0 : 0<hc) (hA : A*C≤B)
    (rows : TwoTimePersistence P F a b hf hc (C*σ) A ε) :
    TwoTimePersistence P F a b hf hc σ B ε := by
  intro r s L low high ar rs lag fit
  have cp : 0<C := by linarith
  have l0 : 0≤L := (div_nonneg (by positivity) hc0.le).trans low
  have scale (k : ℝ) : 4*(C*σ)/k=C*(4*σ/k) := by ring
  have time : 4*(C*σ)/(C*L)=4*σ/L := by
    rw [show 4*(C*σ)=C*(4*σ) by ring,mul_div_mul_left _ _ cp.ne']
  have row := rows r s (C*L) ((scale hc).symm ▸ mul_le_mul_of_nonneg_left low cp.le)
    ((scale hf).symm ▸ mul_le_mul_of_nonneg_left high cp.le) ar rs (time.symm ▸ lag) (time.symm ▸ fit)
  apply (measureReal_mono (μ:=P) _).trans row
  rintro ω ⟨hlo,hhi⟩
  refine ⟨hlo.trans (le_mul_of_one_le_left l0 hC),lt_of_le_of_lt ?_ hhi⟩
  simpa only [←mul_assoc] using mul_le_mul_of_nonneg_right hA l0

/-- Supply physical persistence on d₁=d★+L₀ using confidence p=C L₀.
The enlarged dimension and precision occur solely in the auxiliary proof. -/
theorem persistence_manuscript_rows (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D a b η L₀ C ch d δ hf hc : ℝ} (hD : 0≤D)
    (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D)
    (h₀ : 1≤L₀) (hC : 1≤C) (he : η∈Ioc 0 1) (chp : 0<ch) (hd : 0≤d)
    (tiny : C*ch≤(1/16200000:ℝ)^2)
    (conf : log (60000000*(C*(d+L₀))^2)≤C*L₀)
    (hδ : 0<δ) (intr : intrinsicDimension (Fintype.card ι) δ π₀.support≤d)
    (hab : a≤b) (cutTime : b≤ -log δ/2) (hh : 0<hc) :
    let p := C*L₀
    let σ := ch/(4*p)
    let F := visitCovariance π₀ hD hm he.1.le hab
    let P := (outputLaw π₀ a).prod (vectorPathLaw hab ι)
    let Z := fun t ω => forcingExtension hab (reverseSolutionPath π₀ hD hm he.1.le hab ω) t
    η*(d+L₀)≤4*σ/hc → sqrt (d+L₀)≤4*σ/hc → 4*σ/hf≤2*(d+L₀) →
    (∀ t∈Icc a b,P.map (Z t)=outputLaw π₀ t) →
    TwoTimePersistence P F a b hf hc σ (4000000*C/16) ((2+6*(exp 1+1))*exp (-p)) := by
  intro p σ F P Z noise coarse fine laws
  have cp : 0<C := by linarith
  have dp : 0<d+L₀ := by linarith
  have hp : 1≤p := one_le_mul_of_one_le_of_one_le hC h₀
  have dim : d+p≤C*(d+L₀) := by dsimp only [p];nlinarith only [mul_nonneg hd (sub_nonneg.mpr hC)]
  have small := mul_pos cp chp
  obtain ⟨mesh,tune,clip,energy,nom,high⟩ := persistence_absolute_budgets small tiny (A:=4000000) le_rfl
  have bud := (log_le_iff_le_exp (by positivity : 0<60000000*(C*(d+L₀))^2)).mp conf
  have offset (x : ℝ) : 4*(C*ch/(4*p))/x=C*(4*σ/x) := by dsimp only [σ];ring
  have root : sqrt (C*(d+L₀))≤C*sqrt (d+L₀) := by
    rw [sqrt_mul cp.le]
    apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
    exact sqrt_le_iff.mpr ⟨cp.le,by nlinarith only [mul_nonneg cp.le (sub_nonneg.mpr hC)]⟩
  have rows := persistence_physical_two_time π₀ hD hm hp he small hd dim (by norm_num : (4:ℝ)≤4)
    (by norm_num : (0:ℝ)<1) le_rfl (by norm_num) mesh tune bud (by norm_num : (0:ℝ)<128)
    (by norm_num : (0:ℝ)≤100000) (by norm_num) clip energy nom high hδ intr hab cutTime
    (hf:=hf) (hc:=hc) (by rw [offset];nlinarith only [mul_le_mul_of_nonneg_left noise cp.le])
    (by rw [offset];exact root.trans (mul_le_mul_of_nonneg_left coarse cp.le))
    (by rw [offset];nlinarith only [mul_le_mul_of_nonneg_left fine cp.le]) laws
  apply persistence_window_scale hC (div_nonneg chp.le (by positivity)) hh (A:=4000000/16) (by ring_nf;exact le_rfl)
  simpa only [show C*ch/(4*p)=C*σ by dsimp only [σ];ring] using rows

end SqrtDiffusion.November
