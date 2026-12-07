import SqrtDiffusion.Simulation.PhysicalTimeRandomMoments

/-!
# Weighted consistency of deeper physical-time skeletons

The joint law of endpoint and literal prefix coefficient is unchanged by adding
unused deeper levels. This is stronger than the Gaussian endpoint marginal.
Frozen manuscript SHA256 491b4e56d0f62094942dc4a07a10b4c915a9d2d5e3ca0523de46ac04bc41248f.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace SqrtDiffusion.Simulation.PhysicalTime
open OneCoin

/-- Endpoint together with the actual reused prefix product, with a common coin stream. -/
def fixedCoefficientState (d m n : ℕ) (f : ℝ → E d → E d) (eta alpha t : ℝ)
    (gamma : ℝ → E d) (c : ℕ → GaussianCoinSeed) (g : FixedGaussianSeed d m) : E d × ℝ :=
  (fixedCoinProposal d m f eta alpha t gamma (fun i => c i.val) g,
   fixedCoinCoefficient d m n f eta alpha t gamma (fun i => c i.val) g)

lemma measurable_fixedCoefficientState (d m n : ℕ) (f : ℝ → E d → E d)
    (hf : Measurable (Function.uncurry f)) (eta alpha t : ℝ)
    (gamma : ℝ → E d) (hg : Measurable gamma) (c : ℕ → GaussianCoinSeed) :
    Measurable (fixedCoefficientState d m n f eta alpha t gamma c) :=
  (measurable_fixedCoinProposal d m f hf eta alpha t gamma hg _).prodMk
    (measurable_fixedCoinCoefficient d m n f hf eta alpha t gamma hg _)

/-- One outer physical step updates both endpoint and coefficient using the SAME Gaussian. -/
def coefficientStateStep (d : ℕ) (f : ℝ → E d → E d) (eta alpha t u : ℝ)
    (gamma : ℝ → E d) (q : (E d × ℝ) × E d) : E d × ℝ :=
  (referenceDraw d eta alpha gamma u t q.1.1 q.2,
    weightScale eta alpha t u * ⟪f u q.1.1,q.2⟫ * q.1.2)

lemma measurable_coefficientStateStep (d : ℕ) (f : ℝ → E d → E d)
    (hf : Measurable (Function.uncurry f)) (eta alpha t u : ℝ)
    (gamma : ℝ → E d) :
    Measurable (coefficientStateStep d f eta alpha t u gamma) := by
  have hf' : Measurable (fun q : (E d × ℝ) × E d => f u q.1.1) :=
    hf.comp (measurable_const.prodMk measurable_fst.fst)
  unfold coefficientStateStep referenceDraw referenceMean
  fun_prop

lemma fixedCoefficientState_cons (d m n : ℕ) (f : ℝ → E d → E d)
    (eta alpha t : ℝ) (gamma : ℝ → E d) (c : ℕ → GaussianCoinSeed)
    (g : FixedGaussianSeed d m) (G : E d) :
    fixedCoefficientState d (m+1) (n+1) f eta alpha t gamma c (Fin.cons G g.1,g.2) =
      coefficientStateStep d f eta alpha t (t*(1-(gaussianCoin (c 0))^2)) gamma
        (fixedCoefficientState d m n f eta alpha (t*(1-(gaussianCoin (c 0))^2))
          gamma (fun i => c (i+1)) g,G) := by
  simp only [fixedCoefficientState, fixedCoinProposal, fixedCoinCoefficient,
    List.ofFn_succ, skeleton, Fin.cons_zero, Fin.cons_succ, List.take_succ_cons,
    List.prod_cons, coefficientStateStep]
  rfl

lemma map_fixedCoefficientState_succ (d m n : ℕ) (f : ℝ → E d → E d)
    (hf : Measurable (Function.uncurry f)) (eta alpha t : ℝ)
    (gamma : ℝ → E d) (hg : Measurable gamma) (c : ℕ → GaussianCoinSeed) :
    (fixedGaussianLaw d (m+1)).map (fixedCoefficientState d (m+1) (n+1) f eta alpha t gamma c) =
    (((fixedGaussianLaw d m).map (fixedCoefficientState d m n f eta alpha
      (t*(1-(gaussianCoin (c 0))^2)) gamma (fun i => c (i+1)))).prod (stdGaussian (E d))).map
      (coefficientStateStep d f eta alpha t (t*(1-(gaussianCoin (c 0))^2)) gamma) := by
  have hs := measurable_fixedCoefficientState d m n f hf eta alpha
    (t*(1-(gaussianCoin (c 0))^2)) gamma hg (fun i => c (i+1))
  have hstep := measurable_coefficientStateStep d f hf eta alpha t
    (t*(1-(gaussianCoin (c 0))^2)) gamma
  have hp := fixedGaussian_cons_preserving d m
  rw [← hp.map_eq, Measure.map_map
    (measurable_fixedCoefficientState d (m+1) (n+1) f hf eta alpha t gamma hg c) hp.measurable]
  conv_rhs => rw [← (Measure.map_id (μ := stdGaussian (E d)))]
  rw [Measure.map_prod_map _ _ hs measurable_id, Measure.map_map hstep (hs.prodMap measurable_id)]
  congr 1
  funext q
  exact fixedCoefficientState_cons d m n f eta alpha t gamma c q.1 q.2

/-- Joint endpoint/coefficient law is independent of unused deeper levels.
The same outer coin stream and shared Gaussian coordinates are retained. -/
theorem map_fixedCoefficientState_depth (d m n : ℕ) (hn : n ≤ m)
    (f : ℝ → E d → E d) (hf : Measurable (Function.uncurry f))
    {eta alpha : ℝ} (heta : 0 < eta) (halpha : 0 ≤ alpha)
    (t : ℝ) (ht : 0 ≤ t) (gamma : ℝ → E d) (hg : Measurable gamma)
    (c : ℕ → GaussianCoinSeed) :
    (fixedGaussianLaw d m).map (fixedCoefficientState d m n f eta alpha t gamma c) =
    (fixedGaussianLaw d n).map (fixedCoefficientState d n n f eta alpha t gamma c) := by
  induction n generalizing m t c with
  | zero =>
    have he (k : ℕ) : (fixedGaussianLaw d k).map
        (fixedCoefficientState d k 0 f eta alpha t gamma c) =
        (referenceLaw d eta alpha gamma 0 t (gamma 0)).map (fun x => (x,(1:ℝ))) := by
      rw [← (fixedCoinProposal_preserving d k f hf heta halpha t ht gamma hg
        (fun i => c i.val)).map_eq, Measure.map_map (by fun_prop)
          (measurable_fixedCoinProposal d k f hf eta alpha t gamma hg _)]
      rfl
    rw [he m, he 0]
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [map_fixedCoefficientState_succ d m n f hf eta alpha t gamma hg c,
        map_fixedCoefficientState_succ d n n f hf eta alpha t gamma hg c]
      rw [ih m (by omega) _ (innerTime_mem ht (c 0)).1 (fun i => c (i+1))]

end SqrtDiffusion.Simulation.PhysicalTime
