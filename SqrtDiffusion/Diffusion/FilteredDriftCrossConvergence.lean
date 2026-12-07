import SqrtDiffusion.Diffusion.FilteredFiniteDriverChange

/-! Ordinary cross-integral convergence from actual spacetime L2 convergence.
No terminal stochastic-integral identity is supplied or asserted here. -/
set_option maxHeartbeats 1600000
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian Filter ProgressiveAverage
open scoped RealInnerProductSpace Topology
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {a b K : ℝ}

/-- Polarization of genuine bounded section integrals. -/
theorem filteredFieldCross_polarization
    (A G : ℝ → Ω → EuclideanSpace ℝ ι)
    (hA : Measurable (fun p : ℝ × Ω => A p.1 p.2))
    (hG : Measurable (fun p : ℝ × Ω => G p.1 p.2))
    (hK : 0≤K) (hAb : ∀ u∈Icc a b,∀ omega,‖A u omega‖≤K)
    (hGb : ∀ u∈Icc a b,∀ omega,‖G u omega‖≤K) (omega : Ω) :
    (∫ u in Icc a b,⟪A u omega,G u omega⟫)=
      (filteredFieldEnergy (a := a) (b := b) A omega+
        filteredFieldEnergy (a := a) (b := b) G omega-
        filteredFieldEnergy (a := a) (b := b) (fun u omega => A u omega-G u omega) omega)/2 := by
  have hiA := integrableOn_filteredField_norm_sq A hA K hK hAb omega
  have hiG := integrableOn_filteredField_norm_sq G hG K hK hGb omega
  have hiD := integrableOn_filteredField_norm_sq (fun u omega => A u omega-G u omega)
    (hA.sub hG) (2*K) (by positivity)
    (fun u hu omega => (norm_sub_le _ _).trans (by linarith [hAb u hu omega,hGb u hu omega])) omega
  have he (u : ℝ) : ⟪A u omega,G u omega⟫=
      (‖A u omega‖^2+‖G u omega‖^2-‖A u omega-G u omega‖^2)/2 := by
    nlinarith [norm_sub_sq_real (A u omega) (G u omega)]
  simp_rw [he]
  have hiSum : Integrable (fun u => ‖A u omega‖^2+‖G u omega‖^2) (volume.restrict (Icc a b)) := by
    simpa only [Pi.add_apply] using! Integrable.add hiA hiG
  rw [integral_div,integral_sub (f := fun u => ‖A u omega‖^2+‖G u omega‖^2)
    (g := fun u => ‖A u omega-G u omega‖^2) hiSum hiD,
    integral_add (f := fun u => ‖A u omega‖^2) (g := fun u => ‖G u omega‖^2) hiA hiG]
  rfl

/-- The literal ordinary cross sums converge in L1 to the actual coefficient
energy. The only approximation premise is actual spacetime field convergence. -/
theorem tendsto_integral_abs_filteredPredictableDriftCross_sub
    (hab : a≤b) (mu : Measure Ω) [IsProbabilityMeasure mu]
    (F : Filtration (Icc a b) (inferInstance : MeasurableSpace Ω))
    (Theta : Icc a b → Ω → EuclideanSpace ℝ ι) (hTheta : IsProgressive F Theta)
    (hK : 0≤K) (hb : ∀ t omega,‖Theta t omega‖≤K)
    (N : ℕ → ℕ) (times : (n : ℕ) → Fin (N n+1) → Icc a b)
    (htimes : ∀ n,Monotone (times n))
    (coeff : (n : ℕ) → Fin (N n) → Ω → EuclideanSpace ℝ ι)
    (hc : ∀ n j,Measurable[F (times n j.castSucc)] (coeff n j))
    (hcb : ∀ n j omega,‖coeff n j omega‖≤K)
    (hL2 : Tendsto (fun n => ∫ p : ℝ × Ω,
      ‖filteredPredictableField (times n) (coeff n) p.1 p.2-intervalZero Theta p.1 p.2‖^2
        ∂((volume.restrict (Icc a b)).prod mu)) atTop (𝓝 (0:ℝ))) :
    Tendsto (fun n => ∫ omega,
      |filteredPredictableDriftCross (times n) (coeff n) (intervalZero Theta) (Fin.last (N n)) omega-
        filteredFieldEnergy (a := a) (b := b) (intervalZero Theta) omega| ∂mu) atTop (𝓝 (0:ℝ)) := by
  let G := intervalZero Theta
  let A := fun n => filteredPredictableField (times n) (coeff n)
  let D := fun n u omega => A n u omega-G u omega
  have hG : Measurable (fun p : ℝ × Ω => G p.1 p.2) :=
    measurable_intervalZero Theta (measurable_process F hab Theta hTheta)
  have hA n : Measurable (fun p : ℝ × Ω => A n p.1 p.2) :=
    measurable_filteredPredictableField (times n) (coeff n) (hc n)
  have hGb : ∀ u∈Icc a b,∀ omega,‖G u omega‖≤K :=
    fun u _ omega => intervalZero_norm_le Theta hK hb u omega
  have hAb : ∀ n u,u∈Icc a b → ∀ omega,‖A n u omega‖≤K :=
    fun n u _ omega => norm_filteredPredictableField_le (times n) (htimes n) (coeff n) K hK (hcb n) u omega
  have hDb : ∀ n u,u∈Icc a b → ∀ omega,‖D n u omega‖≤2*K := by
    intro n u hu omega
    exact (norm_sub_le _ _).trans (by linarith [hAb n u hu omega,hGb u hu omega])
  have hiD n := integrable_filteredField_norm_sq hab mu (D n) ((hA n).sub hG)
    (2*K) (by positivity) (hDb n)
  have hiED n := integrable_filteredFieldEnergy hab mu (D n) ((hA n).sub hG)
    (2*K) (by positivity) (hDb n)
  have he := tendsto_integral_abs_filteredFieldEnergy_sub hab mu G A hG hA K hK hGb hAb hL2
  have hd : Tendsto (fun n => ∫ omega,filteredFieldEnergy (a := a) (b := b) (D n) omega ∂mu)
      atTop (𝓝 (0:ℝ)) := by
    simpa only [filteredFieldEnergy,← integral_prod_symm _ (hiD _)] using hL2
  have hupper := (he.2.2.add hd).div_const 2
  simp only [zero_add,zero_div] at hupper
  apply squeeze_zero (fun _ => integral_nonneg (fun _ => abs_nonneg _)) _ hupper
  intro n
  have hp (omega : Ω) : filteredPredictableDriftCross (times n) (coeff n) G (Fin.last (N n)) omega-
      filteredFieldEnergy (a := a) (b := b) G omega =
      ((filteredFieldEnergy (a := a) (b := b) (A n) omega-
        filteredFieldEnergy (a := a) (b := b) G omega)-
        filteredFieldEnergy (a := a) (b := b) (D n) omega)/2 := by
    rw [filteredPredictableDriftCross_eq_integral (hab := hab) Theta hTheta hK hb (times n) (htimes n)]
    rw [filteredFieldCross_polarization (A n) G (hA n) hG hK (hAb n) hGb]
    ring
  have hbound (omega : Ω) :
      |filteredPredictableDriftCross (times n) (coeff n) G (Fin.last (N n)) omega-
        filteredFieldEnergy (a := a) (b := b) G omega| ≤
      (|filteredFieldEnergy (a := a) (b := b) (A n) omega-
        filteredFieldEnergy (a := a) (b := b) G omega|+
        filteredFieldEnergy (a := a) (b := b) (D n) omega)/2 := by
    rw [hp,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    have hn : 0≤filteredFieldEnergy (a := a) (b := b) (D n) omega := integral_nonneg (fun _ => sq_nonneg _)
    simpa only [abs_of_nonneg hn] using
      abs_sub (filteredFieldEnergy (a := a) (b := b) (A n) omega-
        filteredFieldEnergy (a := a) (b := b) G omega)
        (filteredFieldEnergy (a := a) (b := b) (D n) omega)
  have hiupper := (((he.2.1 n).sub he.1).abs.add (hiED n)).div_const 2
  have hilower : Integrable (fun omega =>
      |filteredPredictableDriftCross (times n) (coeff n) G (Fin.last (N n)) omega-
        filteredFieldEnergy (a := a) (b := b) G omega|) mu := by
    apply hiupper.mono' _ (Filter.Eventually.of_forall fun omega => by
      simpa only [Real.norm_eq_abs,abs_abs,Pi.add_apply,Pi.sub_apply] using hbound omega)
    simp_rw [hp]
    simpa only [Pi.sub_apply] using
      (((((he.2.1 n).sub he.1).sub (hiED n)).div_const 2).abs.aestronglyMeasurable)
  calc
    _ ≤ ∫ omega,(|filteredFieldEnergy (a := a) (b := b) (A n) omega-
        filteredFieldEnergy (a := a) (b := b) G omega|+
        filteredFieldEnergy (a := a) (b := b) (D n) omega)/2 ∂mu := integral_mono hilower hiupper hbound
    _ = _ := by
      have hiAbs : Integrable (fun omega => |filteredFieldEnergy (a := a) (b := b) (A n) omega-
          filteredFieldEnergy (a := a) (b := b) G omega|) mu := by
        simpa only [Pi.sub_apply] using ((he.2.1 n).sub he.1).abs
      rw [integral_div,integral_add (f := fun omega =>
        |filteredFieldEnergy (a := a) (b := b) (A n) omega-filteredFieldEnergy (a := a) (b := b) G omega|)
        (g := filteredFieldEnergy (a := a) (b := b) (D n)) hiAbs (hiED n)]

end SqrtDiffusion.Diffusion
