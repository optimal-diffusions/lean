import SqrtDiffusion.Algorithm.NovemberGridSelectorFailure
import SqrtDiffusion.Predictor.NovemberStartingCapsGoodSet

/-! The aligned selector's actual Gaussian comparison implies the Frobenius
part of the source starting gate. At the finest level the posterior moment
alone gives the required Frobenius cap, so probe success is unnecessary
there. The nominal probability of the Gaussian comparison itself is a
separate analytic estimate, not an assumption about a selected law. -/

open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Algorithm.UniformDyadicSelector
open SqrtDiffusion.Posterior SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Diffusion SqrtDiffusion.NovemberGridPadding.SinglePath
open scoped ENNReal
noncomputable section

namespace SqrtDiffusion.NovemberGridPadding.GaussianSelector

variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The paper's two-sided comparison before discarding the probe bank.
A forced finest site always passes. -/
def covarianceProbePass {N J i m : ℕ} (hi : i < N)
    (hf σa σh s : ℝ) (oracle : ℝ × E → E) (z : E) (g : Fin m → E) (C : ℝ) : Prop :=
  capacity J i hi ≠ 0 →
    let H := step hf (capacity J i hi)
    let F := estimate oracle s (σa*H) z g
    (3/4:ℝ)*C-σh/(8*H) ≤ F ∧ F ≤ (5/4:ℝ)*C+σh/(8*H)

/-- Concrete gate at the level returned by the actual selector: the coarse
estimate gives its covariance cap and the fine cap comes from P1 alone. -/
theorem sourceStartingSet_selectAt_of_moment_and_probe {N J i m : ℕ} (hi : i < N)
    (prior : Measure E) [IsProbabilityMeasure prior]
    {hf σa σh s K : ℝ} (hhf : 0 < hf) (hσ : 0 < σh) (hK : 1 ≤ K)
    (oracle : ℝ × E → E) (z : E) (g : Fin m → E)
    (F : Level J → ℝ) (hF0 : 32*K ≤ F 0)
    (hF : ∀ j : Level J, 0 < j.val → 4*σh/step hf j.val ≤ F j)
    (hP1 : Channel.posteriorThetaExponentialMoment prior s z ≤ Real.exp K)
    (hProbe : covarianceProbePass (J := J) hi hf σa σh s oracle z g
      (Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)))) :
    z ∈ picardSourceStartingSet prior s K (F (selectAt hi hf σa σh s oracle z g)) := by
  let j := selectAt (J := J) hi hf σa σh s oracle z g
  change Channel.posteriorThetaExponentialMoment prior s z ≤ Real.exp K ∧
    Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ F j
  refine ⟨hP1, ?_⟩
  by_cases hj : j = 0
  · rw [hj]
    have hFine : K/(1/32:ℝ) ≤ 32*K := by apply le_of_eq; ring
    have hLog : K ≤ 32*K := by linarith only [hK]
    have hFourth : 5*(K/(1/32:ℝ)) ≤ 160*K := by apply le_of_eq; ring
    have hcap := picardStartingCaps_of_sourceMoment_fine prior s z
      (by norm_num) hK (Channel.integrable_posterior_theta_exp prior s z) hP1
      hFine hLog hFine hFourth
    exact hcap.frob.trans hF0
  · have hCap : capacity J i hi ≠ 0 := fun hc =>
      hj (selectAt_forced hi hf σa σh s oracle z g hc)
    have hjpos : 0 < j.val := Nat.pos_of_ne_zero fun h => hj (Fin.ext h)
    have hjval : j.val = chooseLevel J i hi hf σh
        (estimate oracle s (σa*step hf (capacity J i hi)) z g) := by
      simp only [j, selectAt, ite_eq_right hCap]
    obtain ⟨hlo,hhi⟩ := hProbe hCap
    have h := covariance_bounds hi hhf hσ hlo hhi
    have hC : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) <
        4*σh/step hf j.val := by
      rw [hjval]
      exact (h.1 (by simpa only [hjval] using hjpos)).2
    exact hC.le.trans (hF j hjpos)

end SqrtDiffusion.NovemberGridPadding.GaussianSelector

namespace SqrtDiffusion.NovemberGridPadding.GaussianSelector

variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- At a live site the actual Gaussian-selector rounds fail the source
starting gate only on the P1 exception or the nominal covariance-probe
failure. Each is booked only once, after summing all realized levels. -/
theorem analyticPanel_gaussianSelector_sourceGate_exception
    {N J m : ℕ} {V A : Type} [MeasurableSpace V] [MeasurableSpace A]
    (prior : Measure E) [IsProbabilityMeasure prior]
    {C₀ eta a b δ tail K hf σa σh : ℝ} (hC : 0 ≤ C₀)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal C₀)
    (heta : 0 ≤ eta) (hab : a ≤ b) (hN : 0 < N)
    (hδ : 0 < δ) (hb : b ≤ -Real.log δ/2) (hhf : 0 < hf) (hσ : 0 < σh)
    (hK : 1 ≤ K)
    (hΘ : 16*Channel.intrinsicDimension (Fintype.card ι) δ prior.support+tail ≤ K)
    (oracle : ℝ × E → E) (hOracle : Measurable oracle)
    (ν : Measure V) [IsProbabilityMeasure ν]
    (predict : (State N E × Level J) × V → A) (hPredict : Measurable predict)
    (pad : Draw J A) (n : ℕ) (s : Site N) (hs : s.val < N)
    (F : Level J → ℝ) (hF0 : 32*K ≤ F 0)
    (hF : ∀ j : Level J, 0 < j.val → 4*σh/step hf j.val ≤ F j) :
    let clock := uniformClock a b s
    let μ := probeLaw (ι := ι) m
    let S := select (N := N) (J := J) (q := m) (uniformClock a b) hf σa σh oracle
    let draw := seededRound S predict
    let T := Measure.infinitePi (fun _ : ℕ => μ.prod ν)
    let P := analyticPanelGridLaw prior hC hm heta hab N
    let Vj (j : Level J) := ((rawVisitLaw draw pad P T n s).restrict
      {v : E × ((Fin m → E) × V) | (draw ((s,v.1),v.2)).1 = j}).map (fun v => (v.1,v.2.2))
    let bad (j : Level J) := (picardSourceStartingSet prior clock K (F j))ᶜ
    (∑ j, Vj j (bad j ×ˢ univ)) ≤ ENNReal.ofReal (Real.exp (-tail))+
      ((Channel.outputLaw prior clock).prod μ)
        {p | ¬ covarianceProbePass (J := J) hs hf σa σh clock oracle p.1 p.2
         (Real.sqrt (frobeniusSq (channelCovarianceMatrix prior clock p.1)))} := by
  dsimp only
  let clock := uniformClock a b s
  let μ := probeLaw (ι := ι) m
  let S := select (N := N) (J := J) (q := m) (uniformClock a b) hf σa σh oracle
  have hS : Measurable S := measurable_select _ _ _ _ oracle hOracle
  let draw := seededRound S predict
  let T := Measure.infinitePi (fun _ : ℕ => μ.prod ν)
  let P := analyticPanelGridLaw prior hC hm heta hab N
  let Vj (j : Level J) := ((rawVisitLaw draw pad P T n s).restrict
    {v : E × ((Fin m → E) × V) | (draw ((s,v.1),v.2)).1 = j}).map (fun v => (v.1,v.2.2))
  let bad (j : Level J) := (picardSourceStartingSet prior clock K (F j))ᶜ
  let Q := Channel.outputLaw prior clock
  let Cnorm (z : E) := Real.sqrt (frobeniusSq (channelCovarianceMatrix prior clock z))
  let U₁ : Set E := {z | ¬ Channel.posteriorThetaExponentialMoment prior clock z ≤ Real.exp K}
  let U₂ : Set (E × (Fin m → E)) := {p | ¬ covarianceProbePass (J := J) hs hf σa σh
    clock oracle p.1 p.2 (Cnorm p.1)}
  change (∑ j, Vj j (bad j ×ˢ univ)) ≤ ENNReal.ofReal (Real.exp (-tail))+(Q.prod μ) U₂
  have hNom : (∑ j, Vj j (bad j ×ˢ univ)) ≤
      (Q.prod μ) {p | p.1 ∈ bad (S ((s,p.1),p.2))} :=
    analyticPanel_sum_selected_bad_le_preSelector_nominal prior hC hm heta hab hN
      μ ν draw pad (measurable_seededRound S predict hS hPredict) S hS n s hs bad
      (fun j => (measurableSet_picardSourceStartingSet prior clock K (F j)).compl)
  have hSub : {p : E × (Fin m → E) | p.1 ∈ bad (S ((s,p.1),p.2))} ⊆
      (U₁ ×ˢ univ) ∪ U₂ := by
    rintro ⟨z,g⟩ hz
    by_cases h₁ : Channel.posteriorThetaExponentialMoment prior clock z ≤ Real.exp K
    · apply Or.inr
      intro h₂
      have hg := sourceStartingSet_selectAt_of_moment_and_probe hs prior hhf hσ hK oracle
        z g F hF0 hF h₁ h₂
      exact hz (by simpa only [S, select, dite_eq_left hs] using hg)
    · exact Or.inl ⟨h₁,mem_univ g⟩
  have hP1 : Q U₁ ≤ ENNReal.ofReal (Real.exp (-tail)) := by
    have h : Q.real U₁ ≤ Real.exp (-tail) := by
      apply (measureReal_mono ?_).trans
        (Channel.posteriorThetaExponentialMoment_markov prior hδ ((uniformClock_mem hN hab s).2.trans hb) tail)
      intro z hz
      exact (Real.exp_le_exp.mpr hΘ).trans (lt_of_not_ge hz).le
    have he := ENNReal.ofReal_le_ofReal h
    rwa [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at he
  refine hNom.trans ((measure_mono hSub).trans ((measure_union_le _ _).trans ?_))
  rw [Measure.prod_prod, measure_univ, mul_one]
  exact add_le_add hP1 le_rfl

end SqrtDiffusion.NovemberGridPadding.GaussianSelector
