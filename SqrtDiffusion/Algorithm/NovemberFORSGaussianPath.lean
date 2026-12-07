import SqrtDiffusion.Algorithm.NovemberFORSGaussianPathCoefficients
import SqrtDiffusion.Algorithm.NovemberFORSScoreTransferGaussian
import SqrtDiffusion.Simulation.GaussianBridgeLaw

/-! # The Gaussian path in the capped FORS execution (CCDR, Lemma F.1)

At each fixed parameter, the point and velocity have exactly a product Gaussian
law. The first source coordinate is the proposal, the second is the noise,
and the third is the anchor as in the paid tape. Both auxiliary draws have
physical covariance `τ / 2`; no additional Gaussian draws or law certificates
are assumed. -/

noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion.Simulation
open scoped RealInnerProductSpace
namespace SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

private def pathRow {n : ℕ} (c : Fin n → ℝ) : BridgeVectorSeed d n →L[ℝ] V :=
  ∑ i, c i • (ContinuousLinearMap.proj i : BridgeVectorSeed d n →L[ℝ] V)

private theorem pathRow_apply {n : ℕ} (c : Fin n → ℝ) (x : BridgeVectorSeed d n) :
    pathRow c x = ∑ i, c i • x i := by
  simp [pathRow]

private theorem pathRow_cov {n : ℕ} (c e : Fin n → ℝ) (u v : V) :
    cov[fun x => ⟪u,pathRow c x⟫,fun x => ⟪v,pathRow e x⟫; bridgeVectorLaw d n] =
      (∑ i, c i * e i) * ⟪u,v⟫ := by
  simp_rw [pathRow_apply, inner_sum, real_inner_smul_right]
  exact covariance_bridgeVector_sum d n c e u v

private theorem pathRow_eqLaw {n : ℕ} (c e : Fin n → ℝ)
    (h : (∑ i, c i * c i) = ∑ i, e i * e i) :
    (bridgeVectorLaw d n).map (pathRow c) = (bridgeVectorLaw d n).map (pathRow e) := by
  apply IsGaussian.ext
  · change (∫ x, x ∂(bridgeVectorLaw d n).map (pathRow c)) = ∫ x, x ∂(bridgeVectorLaw d n).map (pathRow e)
    rw [(pathRow c).integral_id_map IsGaussian.integrable_id, (pathRow e).integral_id_map IsGaussian.integrable_id,
      integral_bridgeVectorLaw, map_zero, map_zero]
  · ext u v
    rw [covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id, covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covariance_map_fun (by fun_prop) (by fun_prop) (pathRow c).measurable.aemeasurable,
      covariance_map_fun (by fun_prop) (by fun_prop) (pathRow e).measurable.aemeasurable,
      pathRow_cov, pathRow_cov, h]

private theorem pathRow_gaussian (c : Fin 3 → ℝ) {σ : ℝ} (hσ : 0 ≤ σ)
    (hc : (∑ i, c i * c i) = σ) :
    HasLaw (pathRow c : BridgeVectorSeed d 3 →L[ℝ] V) (CCDR.forsGaussian 0 σ) (bridgeVectorLaw d 3) := by
  let e : Fin 3 → ℝ := ![Real.sqrt σ, 0, 0]
  have h : (∑ i, c i * c i) = ∑ i, e i * e i := by
    rw [hc]
    simp [e, Fin.sum_univ_succ, ← sq, Real.sq_sqrt hσ]
  refine ⟨(pathRow c).measurable.aemeasurable, (pathRow_eqLaw c e h).trans ?_⟩
  have he : (pathRow e : BridgeVectorSeed d 3 → V) =
      (fun x => Real.sqrt σ • x) ∘ (fun x => x 0) := by
    funext x
    simp [e, pathRow_apply, Fin.sum_univ_succ]
  rw [he, ← Measure.map_map (show Measurable (fun x : V => Real.sqrt σ • x) by fun_prop)
    (show Measurable (fun x : BridgeVectorSeed d 3 => x 0) from measurable_pi_apply 0)]
  change ((Measure.pi fun _ : Fin 3 => stdGaussian V).map (fun x => x 0)).map _ = _
  rw [(measurePreserving_eval (fun _ : Fin 3 => stdGaussian V) 0).map_eq]
  simp [CCDR.forsGaussian]

private theorem pathRow_indep {n : ℕ} (c e : Fin n → ℝ) (h : (∑ i, c i * e i) = 0) :
    IndepFun (pathRow c) (pathRow e) (bridgeVectorLaw d n) := by
  apply HasGaussianLaw.indepFun_of_covariance_inner
  · exact (bridgeVectorLaw_gaussian d n).map_fun ((pathRow c).prod (pathRow e))
  · intro u v
    rw [pathRow_cov, h, zero_mul]

private def pRow (r τ : ℝ) : Fin 3 → ℝ :=
  ![a r * Real.sqrt τ, b r * Real.sqrt (τ/2), (1-a r) * Real.sqrt (τ/2)]

private def vRow (r τ : ℝ) : Fin 3 → ℝ :=
  ![adot r * Real.sqrt τ, bdot r * Real.sqrt (τ/2), (-adot r) * Real.sqrt (τ/2)]

private theorem vecThree_last (x y z : ℝ) : (![x,y,z] : Fin 3 → ℝ) 2 = z := rfl

private theorem pRow_pRow (r : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    (∑ i, pRow r τ i * pRow r τ i) = τ := by
  simp only [pRow, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, vecThree_last, ← sq, mul_pow, Real.sq_sqrt hτ,
    Real.sq_sqrt (show 0 ≤ τ/2 by positivity)]
  linear_combination τ * pathPoint_gram r

private theorem vRow_vRow (r : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    (∑ i, vRow r τ i * vRow r τ i) = 8*Real.pi^2/27*τ := by
  simp only [vRow, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, vecThree_last, ← sq, mul_pow, Real.sq_sqrt hτ,
    Real.sq_sqrt (show 0 ≤ τ/2 by positivity)]
  linear_combination τ * pathVelocity_gram r

private theorem pRow_vRow (r : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    (∑ i, pRow r τ i * vRow r τ i) = 0 := by
  have hmul (a b s : ℝ) : a*s*(b*s)=(a*b)*s^2 := by ring
  simp only [pRow, vRow, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, vecThree_last, hmul, Real.sq_sqrt hτ,
    Real.sq_sqrt (show 0 ≤ τ/2 by positivity)]
  linear_combination τ * pathPointVelocity_gram r

/-- The two expressions read by the score/weight instruction, in physical
coordinates `(candidate, noise, anchor)`. -/
def factorPathPair (r : ℝ) (p : V × V × V) : V × V :=
  (a r • p.1 + (1-a r) • p.2.2 + b r • p.2.1,
    adot r • (p.1-p.2.2) + bdot r • p.2.1)

/-- The three raw tape normals converted to proposal, independent noise, and anchor. -/
def drawPathInput (g : V) (τ : ℝ) (w : V × V × V) : V × V × V :=
  (g+Real.sqrt τ • w.1, Real.sqrt (τ/2) • w.2.1, g+Real.sqrt (τ/2) • w.2.2)

private theorem toPathInputs :
    MeasurePreserving (fun w : BridgeVectorSeed d 3 => (w 0, w 1, w 2))
      (bridgeVectorLaw d 3) ((stdGaussian V).prod ((stdGaussian V).prod (stdGaussian V))) := by
  exact ((MeasurePreserving.id (stdGaussian V)).prod (measurePreserving_finTwoArrow (stdGaussian V))).comp
    (bridgeVector_head_tail_preserving d 2)

private theorem pathRow_pair_eq (r τ : ℝ) (g : V) (w : BridgeVectorSeed d 3) :
    factorPathPair r (drawPathInput g τ (w 0,w 1,w 2)) =
      (g + pathRow (pRow r τ) w, pathRow (vRow r τ) w) := by
  simp only [factorPathPair, drawPathInput, pathRow_apply, pRow, vRow, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, vecThree_last]
  apply Prod.ext <;> dsimp <;> module

/-- The exact joint law on the three independent *raw* normal coordinates.
The output is a product, so the point and its velocity are independent. -/
theorem factorPathPair_raw_hasLaw (g : V) (r : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    HasLaw (fun w : V × V × V => factorPathPair r (drawPathInput g τ w))
      ((CCDR.forsGaussian g τ).prod (CCDR.forsGaussian 0 (8*Real.pi^2/27*τ)))
      ((stdGaussian V).prod ((stdGaussian V).prod (stdGaussian V))) := by
  let P := bridgeVectorLaw d 3
  have hp := pathRow_gaussian (d := d) (pRow r τ) hτ (pRow_pRow r hτ)
  have hv := pathRow_gaussian (d := d) (vRow r τ) (by positivity) (vRow_vRow r hτ)
  have hadd : HasLaw (fun x : V => g+x) (CCDR.forsGaussian g τ) (CCDR.forsGaussian 0 τ) := by
    refine ⟨by fun_prop, ?_⟩
    unfold CCDR.forsGaussian
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    simp [Function.comp_def]
  have hi : IndepFun (fun w => g+pathRow (pRow r τ) w) (pathRow (vRow r τ)) P :=
    (pathRow_indep (d := d) (pRow r τ) (vRow r τ) (pRow_vRow r hτ)).comp (measurable_const_add g) measurable_id
  have hj := hi.hasLaw_prod (hadd.fun_comp hp) hv
  have h : Measurable (fun w : V × V × V => factorPathPair r (drawPathInput g τ w)) := by
    unfold factorPathPair drawPathInput
    fun_prop
  refine ⟨h.aemeasurable, ?_⟩
  rw [← (toPathInputs (d := d)).map_eq, Measure.map_map h (toPathInputs (d := d)).measurable]
  simpa only [Function.comp_def, pathRow_pair_eq] using hj.map_eq

/-- The same product law stated directly on independent physical draws:
the proposal is `N(g,τI)`, noise is `N(0,(τ/2)I)`, anchor is `N(g,(τ/2)I)`. -/
theorem factorPathPair_hasLaw (g : V) (r : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    HasLaw (factorPathPair (d := d) r)
      ((CCDR.forsGaussian g τ).prod (CCDR.forsGaussian 0 (8*Real.pi^2/27*τ)))
      ((CCDR.forsGaussian g τ).prod
        ((CCDR.forsGaussian 0 (τ/2)).prod (CCDR.forsGaussian g (τ/2)))) := by
  have hA (m : V) (v : ℝ) : MeasurePreserving (fun z : V => m+Real.sqrt v • z)
      (stdGaussian V) (CCDR.forsGaussian m v) := ⟨by fun_prop, rfl⟩
  have hZ : MeasurePreserving (fun z : V => Real.sqrt (τ/2) • z)
      (stdGaussian V) (CCDR.forsGaussian 0 (τ/2)) := by
    simpa only [zero_add] using hA (0:V) (τ/2)
  have hi : MeasurePreserving (drawPathInput g τ) _ _ :=
    (hA g τ).prod (hZ.prod (hA g (τ/2)))
  have hf : Measurable (factorPathPair (d := d) r) := by
    unfold factorPathPair
    fun_prop
  refine ⟨hf.aemeasurable, ?_⟩
  rw [← hi.map_eq, Measure.map_map hf hi.measurable]
  exact (factorPathPair_raw_hasLaw g r hτ).map_eq

/-- On any probability space with independent physical inputs of the indicated
laws, the output point and velocity are independent with the stated marginals. -/
theorem factorPathPair_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (g : V) (r : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) {w : Ω → V × V × V}
    (hw : HasLaw w ((CCDR.forsGaussian g τ).prod
      ((CCDR.forsGaussian 0 (τ/2)).prod (CCDR.forsGaussian g (τ/2)))) P) :
    let p := fun ω => (factorPathPair r (w ω)).1
    let v := fun ω => (factorPathPair r (w ω)).2
    IndepFun p v P ∧ HasLaw p (CCDR.forsGaussian g τ) P ∧
      HasLaw v (CCDR.forsGaussian 0 (8*Real.pi^2/27*τ)) P := by
  let hj := (factorPathPair_hasLaw g r hτ).fun_comp hw
  have hp := measurePreserving_fst.fun_comp_hasLaw hj
  have hv := measurePreserving_snd.fun_comp_hasLaw hj
  exact ⟨(indepFun_iff_hasLaw_prodMk_prod hp hv).2 hj, hp, hv⟩

end SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
