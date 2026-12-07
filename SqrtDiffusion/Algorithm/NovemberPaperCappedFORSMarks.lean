import SqrtDiffusion.Algorithm.NovemberPaperCappedFORSMeasurable
import SqrtDiffusion.Algorithm.NovemberFORSSourceAttempt

/-! The factor program reads exactly the physical FORS clipping integrand;
its product is the literal finite prefix used by the Poisson acceptance test. -/
noncomputable section
open MeasureTheory Set SqrtDiffusion.Algorithm.Execution ScoreProgram
open scoped BigOperators
namespace SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

def physicalFORSWeight (B u τ : ℝ) (score : ℝ → V → V)
    (g D x : V) (w : FactorTape d) : ℝ :=
  let z := Real.sqrt (τ/2) • w.2.1
  let anchor := g+Real.sqrt (τ/2) • w.2.2
  let p := a w.1 • x + (1-a w.1) • anchor + b w.1 • z
  let v := adot w.1 • (x-anchor) + bdot w.1 • z
  let denoiser := p+Oracle.noiseVariance u • score (Oracle.noiseVariance u) p
  let weight := (Oracle.noiseVariance u)⁻¹ * inner ℝ v (denoiser-D)
  (B+max (-B) (min B weight))/(2*B)

theorem factorProgram_readout (B u τ : ℝ) (score : ℝ → V → V)
    (g D x : V) (w : FactorTape d) :
    (ScoreProgram.run score (factorProgram B u τ g x D (packFactor w))).1 =
      physicalFORSWeight B u τ score g D x w := by
  simp only [factorProgram,packFactor,ScoreProgram.run,physicalQuery_point]
  rfl

theorem physicalFORSWeight_mem (B u τ : ℝ) (hB : 0 < B) (score : ℝ → V → V)
    (g D x : V) (w : FactorTape d) :
    physicalFORSWeight B u τ score g D x w ∈ Icc 0 1 := by
  unfold physicalFORSWeight
  dsimp only
  set f : ℝ := max (-B) _
  have hlo : -B ≤ f := le_max_left _ _
  have hhi : f≤B := max_le (by linarith) (min_le_left _ _)
  exact ⟨div_nonneg (by linarith) (by positivity),
    (div_le_iff₀ (show 0<2*B by positivity)).2 (by linarith)⟩

theorem physicalFORSWeight_measurable (B u τ : ℝ) (score : ℝ → V → V)
    (hs : Measurable (Function.uncurry score)) (g D : V) :
    Measurable (Function.uncurry (physicalFORSWeight B u τ score g D)) := by
  simp_rw [Function.uncurry_def, ← factorProgram_readout]
  exact measurable_factor_run B u τ score hs (fun _ : V × FactorTape d => g) Prod.fst
    (fun _ => D) Prod.snd measurable_const measurable_fst measurable_const measurable_snd

theorem factorProduct_readout (B u τ : ℝ) (score : ℝ → V → V)
    (g D x : V) (ws : List (FactorTape d)) :
    (ScoreProgram.run score (factorProduct B u τ g x D (ws.map packFactor))).1 =
      (ws.map (physicalFORSWeight B u τ score g D x)).prod := by
  induction ws with
  | nil => rfl
  | cons z ws ih =>
    simp only [List.map_cons,factorProduct,ScoreProgram.run_bind,ScoreProgram.run,List.prod_cons,
      factorProgram_readout,ih]

theorem factorProduct_readout_onOfFn {j : ℕ} (B u τ : ℝ) (score : ℝ → V → V)
    (g D x : V) (ws : Fin j → FactorTape d) :
    (ScoreProgram.run score (factorProduct B u τ g x D (List.ofFn (fun i => packFactor (ws i))))).1 =
      ∏ i : Fin j, physicalFORSWeight B u τ score g D x (ws i) := by
  simpa only [List.map_ofFn,Function.comp_def,List.prod_ofFn] using
    factorProduct_readout B u τ score g D x (List.ofFn ws)

end SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
