import SqrtDiffusion.Algorithm.DigestionMaskedActualTape

/-! The whole guide, not just its terminal position, agrees with the
masked finite analytic tape. Every referenced node lies before the final
address. The retained anchor is the one already queried by the selector. -/
noncomputable section
open SqrtDiffusion.Algorithm.Execution ScoreProgram
open SqrtDiffusion.Predictor.NovemberCausal SqrtDiffusion.Corrector.November
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
namespace SqrtDiffusion.Algorithm.Digestion

variable {d N J : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

theorem actual_nodal_crop_agreement
    {r n : ℕ} (mesh : NodalMesh r) (hstart : 0 < mesh.startup)
    (s a : ℝ) (cache : V) (noise : ℕ → V) (score : ℝ → V → V)
    (k : ℕ) (hk : k < n+1) (x : V) :
    (run score (zeroStartupOracle mesh cache (paidGaussianNode mesh s a cache noise) k x)).1 =
      maskedFiniteNodal mesh s a cache (Oracle.normalizedField score) (cropLeft n noise) k x := by
  by_cases hi : k < mesh.startup
  · simp only [zeroStartupOracle,maskedFiniteNodal,hi,ite_true,ScoreProgram.run]
  · have hk0 : k ≠ 0 := fun e => hi (e ▸ hstart)
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    have hn : i < n := by omega
    rw [zeroStartupOracle_eq_real mesh cache (paidGaussianNode mesh s a cache noise)
      _ x (Nat.le_of_not_gt hi),paidGaussianNode_run]
    simp only [maskedFiniteNodal,hi,ite_false,finiteNodalValue,dite_eq_left hn,cropLeft]
    rfl

theorem computedGuides_prefix_congr
    {r : ℕ} (m : NodalMesh r) (w : CellWeights m) (z cache : V)
    (O O' : ℕ → V → V) (n : ℕ) (η : ℝ)
    (hn : ∀ k < n, ∀ x, O k x = O' k x) :
    computedGuideMean m w z cache O n η = computedGuideMean m w z cache O' n η ∧
    computedGuideForce m w z cache O n η = computedGuideForce m w z cache O' n η := by
  let table := fun k => datum m cache O (history m z cache O n) k
  have htable (k : ℕ) (hk : k < n) :
      table k = datum m cache O' (history m z cache O' n) k := by
    have hs := history_prefix_congr m z cache n hn
    unfold table
    rw [hs]
    unfold datum
    split
    · rfl
    · rw [hn k hk]
  obtain ⟨hm,hf⟩ := paidTable_represents_guides m w z cache O table n η (fun _ _ => rfl)
  obtain ⟨hm',hf'⟩ := paidTable_represents_guides m w z cache O' table n η htable
  exact ⟨hm.symm.trans hm',hf.symm.trans hf'⟩

set_option maxHeartbeats 450000 in
theorem ProgramConfig.readyAt_guide_is_actual_finite (c : ProgramConfig)
    (hm : 0 < c.m) (hr : 2*c.r^2 ≤ c.m)
    (score : ℝ → V → V) (addr : Addr N J) (z : V) (noise : ℕ → V) :
    let x := c.readyAt (d:=d) hm hr addr
    let data := c.predictorData hm hr score addr
    let l : VisitLabels d := (z,data.cache z,noise)
    let O := maskedFiniteNodal data.mesh data.time data.tilt (data.cache z) data.learned
      (cropLeft (fullHorizonPaidCount c.m c.Jp) noise)
    computedGuideMean x.mesh x.weights (x.z l) (x.cache l) (x.node score l) x.cells c.eta =
      computedGuideMean x.mesh x.weights (x.z l) (x.cache l) O x.cells c.eta ∧
    x.force score c.eta l =
      computedGuideForce x.mesh x.weights (x.z l) (x.cache l) O x.cells c.eta := by
  intro x data l O
  apply computedGuides_prefix_congr
  intro k hk y
  have he : data.tilt = x.precision l := by
    change c.Ca⁻¹*c.eta*c.stepAt N addr.2 = c.eta*c.stepAt N addr.2/c.Ca
    rw [div_eq_mul_inv]
    ring
  have hk' : k < fullHorizonPaidCount c.m c.Jp+1 := by
    have hkp : k < (c.Jp+1)*c.m := hk
    unfold fullHorizonPaidCount
    omega
  change (run score (zeroStartupOracle x.mesh (x.cache l)
    (paidGaussianNode x.mesh (x.s l) (x.precision l) (x.cache l) (x.noise l)) k y)).1 =
    maskedFiniteNodal x.mesh (x.s l) data.tilt (x.cache l) (Oracle.normalizedField score)
      (cropLeft (fullHorizonPaidCount c.m c.Jp) (x.noise l)) k y
  rw [he]
  exact actual_nodal_crop_agreement x.mesh hm (x.s l) (x.precision l) (x.cache l)
    (x.noise l) score k hk' y

end SqrtDiffusion.Algorithm.Digestion
