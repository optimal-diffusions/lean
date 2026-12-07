import SqrtDiffusion.November.PrefixPhysicalGradient

open MeasureTheory ProbabilityTheory Real Set
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Diffusion.ProgressiveAverage
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November.SamePathPrefix
variable {ι : Type*} [Fintype ι] {a b : ℝ}
local notation "E" => EuclideanSpace ℝ ι

def prefixOccupationSpeed {Ω : Type*} (F : Icc a b → Ω → ℝ) (rate q : ℝ) (t : Icc a b) (ω : Ω) : ℝ :=
  let A := rate*progressiveOccupation F t ω
  if A < 2*q then exp A*(rate*F t ω) else 0

theorem progressive_prefixOccupationSpeed {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (ℱ : Filtration (Icc a b) mΩ) (F : Icc a b → Ω → ℝ) (hF : IsProgressive ℱ F) (rate q : ℝ) :
    IsProgressive ℱ (prefixOccupationSpeed F rate q) := by
  have prog := isProgressive_occupation ℱ F hF
  intro t
  let _ : MeasurableSpace Ω := ℱ t
  let A := fun p : Iic t × Ω ↦ rate*progressiveOccupation F p.1 p.2
  have ma : Measurable A := measurable_const.mul (prog t)
  exact (ma.exp.mul (measurable_const.mul (hF t))).ite (measurableSet_lt ma measurable_const) measurable_const

theorem memLp_prefixOccupationSpeed {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (ℱ : Filtration (Icc a b) mΩ) (hab : a≤b) (F : Icc a b → Ω → ℝ) (hF : IsProgressive ℱ F)
    (rate q : ℝ) :
    let σ := (volume.restrict (Icc a b)).prod P
    MemLp (fun p : ℝ × Ω ↦ intervalZero F p.1 p.2) 2 σ →
    MemLp (fun p : ℝ × Ω ↦ intervalZero (prefixOccupationSpeed F rate q) p.1 p.2) 2 σ := by
  intro σ iF
  have ms := measurable_intervalZero _ (measurable_process ℱ hab _ (progressive_prefixOccupationSpeed ℱ F hF rate q))
  apply (iF.norm.const_mul (exp (2*q)*‖rate‖)).mono' ms.aestronglyMeasurable
  filter_upwards with p
  by_cases hp : p.1 ∈ Icc a b
  · simp only [intervalZero,hp,dite_true,prefixOccupationSpeed]
    split
    next ht =>
      rw [norm_mul,norm_mul,Real.norm_of_nonneg (exp_pos _).le,←mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ht.le) (norm_nonneg rate)) (norm_nonneg _)
    next => simp only [norm_zero]; positivity
  · simp only [intervalZero,hp,dite_false,norm_zero,mul_zero,le_refl]

theorem reverse_occupation_speed_L2 (π₀ : Measure E) [IsProbabilityMeasure π₀] {D η : ℝ}
    (hD : 0≤D) (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂π₀) ≤ ENNReal.ofReal D)
    (hη : 0≤η) (hab : a≤b) (marg : ChannelMarginal π₀ hD hm hη hab) (rate q : ℝ) :
    let Z := reverseHistoryValue π₀ hD hm hη hab (id : E → E)
    let F := fun (u : Icc a b) ω ↦ sqrt (covarianceEnergy π₀ u (Z u ω))
    let P := (outputLaw π₀ a).prod (vectorPathLaw hab ι)
    let σ := (volume.restrict (Icc a b)).prod P
    IsProgressive (brownianHistoryFiltration hab) (prefixOccupationSpeed F rate q) ∧
    MemLp (fun p : ℝ × (E × VectorPath a b ι) ↦ intervalZero (prefixOccupationSpeed F rate q) p.1 p.2) 2 σ := by
  intro Z F P σ
  let ℱ := brownianHistoryFiltration (H := E) (ι := ι) hab
  let T := volume.restrict (Icc a b)
  have h₂ := memLp_prior_of_nn_moment π₀ hm
  have hZ : IsProgressive ℱ Z := isProgressive_reverseHistoryValue π₀ hD hm hη hab id measurable_id
  have hF : IsProgressive ℱ F := by
    intro t
    let _ : MeasurableSpace (E × VectorPath a b ι) := ℱ t
    let G := fun p : Iic t × (E × VectorPath a b ι) ↦ ((p.1.val : ℝ),Z p.1 p.2)
    have mg : Measurable G := ((measurable_subtype_coe.comp measurable_subtype_coe).comp measurable_fst).prodMk (hZ t)
    change Measurable ((fun p : ℝ × E ↦ sqrt (covarianceEnergy π₀ p.1 p.2)) ∘ G)
    exact (occupation_continuous_F π₀ h₂).measurable.comp mg
  refine ⟨progressive_prefixOccupationSpeed ℱ F hF rate q, memLp_prefixOccupationSpeed P ℱ hab F hF rate q ?_⟩
  let z := intervalZero Z
  have mz := measurable_intervalZero Z (measurable_process ℱ hab Z hZ)
  have mt : ∀ᵐ u ∂T, u ∈ Icc a b := ae_restrict_mem measurableSet_Icc
  have onT : ∀ᵐ p : ℝ × (E × VectorPath a b ι) ∂σ, p.1 ∈ Icc a b :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage measurable_fst)).mpr
      (mt.mono fun _ ht ↦ ae_of_all _ fun _ ↦ ht)
  have law : ∀ᵐ u ∂T, P.map (z u)=outputLaw π₀ u := by
    filter_upwards [mt] with u hu
    have eq : z u = Z ⟨u,hu⟩ := by funext ω; simp only [z,intervalZero,hu,dite_true]
    rw [eq]
    exact marg ⟨u,hu⟩
  have mf := measurable_intervalZero F (measurable_process ℱ hab F hF)
  apply (memLp_two_iff_integrable_sq mf.aestronglyMeasurable).mpr
  apply ((integrable_path_noisePower P T π₀ z mz law 4).const_mul ‖(operatorTrace : (E →L[ℝ] E) →L[ℝ] ℝ)‖).mono'
    (mf.pow_const 2).aestronglyMeasurable
  filter_upwards [onT] with p hp
  simp only [z,intervalZero,hp,dite_true,F,Real.sq_sqrt (covarianceEnergy_nonneg π₀ _ _)]
  refine (norm_covarianceEnergy_le π₀ _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg (operatorTrace (ι := ι))))
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_posteriorCovariance_le_trace π₀ _ _) 2).trans
    (trace_posteriorCovariance_sq_le_noise_fourth π₀ _ _)

/-- Physical rate agrees with the right derivative in the deterministic product
rule when the path is extended continuously outside the manuscript interval. -/
theorem prefixOccupationSpeed_elapsed {Ω : Type*} (F : Icc a b → Ω → ℝ) (ω : Ω)
    (f : ℝ → ℝ) (h : ∀ u : Icc a b, f u = F u ω) (rate q : ℝ) (t : Icc a b) :
    occupationSpeed (fun v ↦ f (a+v)) rate q (t.val-a) = prefixOccupationSpeed F rate q t ω := by
  have eq : (∫ u in a..t.val, f u) = progressiveOccupation F t ω := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le t.2.1] at hu
    have h' : u ∈ Icc a b := ⟨hu.1, hu.2.trans t.2.2⟩
    simp only [intervalZero,h',dite_true]
    exact h ⟨u,h'⟩
  simp only [occupationSpeed,intervalIntegral.integral_comp_add_left, add_zero,add_sub_cancel,
    eq,prefixOccupationSpeed,h]

theorem integrable_clock_martingale_products {Ω : Type*} [MeasurableSpace Ω]
    (T : Measure ℝ) [IsFiniteMeasure T] (P : Measure Ω) [IsFiniteMeasure P] (w m : ℝ × Ω → ℝ) (terminal : Ω → ℝ)
    (hw : MemLp w 2 (T.prod P)) (hm : MemLp m 2 (T.prod P)) (ht : MemLp terminal 2 P) :
    Integrable (fun p ↦ w p*m p) (T.prod P) ∧ Integrable (fun p ↦ w p*terminal p.2) (T.prod P) := by
  exact ⟨((hw.mul hm : MemLp _ 1 _)).integrable le_rfl,
    ((hw.mul (ht.comp_snd T) : MemLp _ 1 _)).integrable le_rfl⟩

end SqrtDiffusion.November.SamePathPrefix
