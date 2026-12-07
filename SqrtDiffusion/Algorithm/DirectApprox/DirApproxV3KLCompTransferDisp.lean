import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLAsmCert
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxDomLip

/-!
# Displacement of the computed auxiliary points of the v3 program from the exact-score ones

`docs/implementation/T5-v3-comp-transfer.md`, section 4.  `dirKL_auxPoint_displacement` is `dirDom_coarse_aux_displacement` read at the objects of the
executed v3 program (`dirKLRowField`, `dirKLPrev`, `dirApproxV3VAuxPoint`): the computed auxiliary point `(k, a)` of the program is within
`(6 + 10 C_* e^{c_ρ} J²) h ε` of the auxiliary point formed with the exact cache and the exact nodal data of the exact-score iterate
(`dirApproxAuxPoint … (m_s z) (dirApproxCoefficient (directCoarseSamples … (directCoarsePicard …)))`, which is `RhoJ.coarsePotentialPoint` by
`dirDom_exactAux_eq_potential`).  The inputs are the three outputs of the ordered induction for the rounds `≤ k`: the cache error, the nodal errors and
the posterior bounds along the iterates.  This is the `hdisp` of `DirKLExactComp`.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
noncomputable section
open MeasureTheory ProbabilityTheory Set Classical InformationTheory
open scoped RealInnerProductSpace ENNReal BigOperators

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Predictor SqrtDiffusion.DirRes
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.RetainedAssembly
universe u

/-- The auxiliary point of `dirApproxAuxPoint` is the point of `directComputedAuxPoint` for the cache `m`. -/
theorem dirApproxAuxPoint_eq_directComputedAuxPoint {ι : Type*} [Fintype ι] (J : ℕ) (s h Cstar ρ : ℝ)
    (z m : EuclideanSpace ℝ ι) (d : Fin J → Fin J → EuclideanSpace ℝ ι) (k : HullIndex J) :
    dirApproxAuxPoint J s h Cstar ρ z m d k = directComputedAuxPoint J h Cstar ρ z m d k := by
  unfold dirApproxAuxPoint directComputedAuxPoint directEulerCurve
  simp only [add_sub_cancel_left]

/-- **The computed auxiliary point of the v3 program**: the point `directComputedAuxPoint` with the coefficients of the round data
`directCoarseSamples` of the realized field `dirKLRowField` along the iterate `dirKLPrev k`. -/
theorem dirApproxV3VAuxPoint_eq_directComputed {ι : Type u} [Fintype ι] (P : DirApproxParams) (hJ : 2 ≤ P.J)
    {s h : ℝ} (hh : 0 < h) (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (z : EuclideanSpace ℝ ι)
    (sd : DirApproxV3KLSeeds P ι) (k : ℕ) (a : HullIndex P.J) :
    dirApproxV3VAuxPoint P hJ s h score z sd.toV3 k a =
      directComputedAuxPoint P.J h P.Cstar P.ρ z (dirApproxV3Cache score s z)
        (coarseCoefficient hJ (directCoarseSamples hJ s h (dirApproxV3Cache score s z)
          (dirKLRowField P hJ s h score z sd k) (dirKLPrev P hJ s h score z sd k))) a := by
  unfold dirApproxV3VAuxPoint
  rw [dirApproxAuxQueryPoint_eq_directComputed, dirKL_roundData_eq hh k]

/-- **The displacement of the computed auxiliary points of the program** (`lem:propagation`(a) for the auxiliary points; the hypothesis `hdisp` of
`DirKLExactComp`).  For every round `k < n` and every auxiliary index `a`, the computed auxiliary point of the program is within
`(6 + 10 C_* e^{c_ρ} J²) h ε` of the one formed with the exact cache and the exact nodal data of the exact-score iterate
(`directComputedAuxPoint` with the coefficients of `directCoarseSamples … (directCoarsePicard …)`, the point `RhoJ.coarsePotentialPoint` of the exact-score
comparison by `dirDom_exactAux_eq_potential`).  Hypotheses (outputs of the ordered induction for the rounds `≤ k`): the cache error `≤ ε` (`hm`), the nodal
errors `≤ ε` of the rounds `< n` (`hest`), the posterior bounds along the computed iterates `Z^{[k]}`, `k < n` (`hcert`), and the guards of `lem:shift`
at the displacement `(56/3) h ε`. -/
theorem dirKL_auxPoint_displacement {ι : Type u} [Fintype ι]
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    {N : ℕ} (hN : 0 < N) (P : DirApproxParams) (hPJ : P.J = N + 1) (hJ : 2 ≤ P.J)
    {s h cρ : ℝ} (hh : 0 < h) (hρ : P.ρ = rhoJ cρ P.J)
    (hC : 0 ≤ P.Cstar) (hc0 : 0 ≤ cρ)
    (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (z : EuclideanSpace ℝ ι) (sd : DirApproxV3KLSeeds P ι)
    {ε c K R Lacc : ℝ} (hε : 0 ≤ ε) (hh6 : h ≤ 1 / 6)
    (hm : ‖dirApproxV3Cache score s z - Channel.posteriorMean prior s z‖ ≤ ε) (n : ℕ)
    (hest : ∀ k < n, ∀ i j : Fin P.J,
      ‖dirKLRowField P hJ s h score z sd k (directCoarseNode hJ s h (i, j))
          (dirKLPrev P hJ s h score z sd k (directCoarseNode hJ s h (i, j))) -
        Channel.posteriorMean prior (directCoarseNode hJ s h (i, j))
          (dirKLPrev P hJ s h score z sd k (directCoarseNode hJ s h (i, j)))‖ ≤ ε)
    (hcert : ∀ k < n, ∀ u ∈ Icc s (s + h),
      PosteriorExpMoment prior u (dirKLPrev P hJ s h score z sd k u) c K ∧
      Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u (dirKLPrev P hJ s h score z sd k u))) ≤ Lacc)
    (hc : 0 < c) (hK : 1 ≤ K) (hR : 0 ≤ R) (hKR : K ≤ R ^ 2)
    (hradius : K + 1 + Real.log (4 / c) ≤ c * R ^ 2 / 2)
    (hD : 56 / 3 * h * ε * R ≤ min (Real.log 2) (eulerTiltCommonRadius c))
    (hDq : (56 / 3 * h * ε) ^ 2 / c ≤ 1)
    (hκ : 4 * h * (3 * max 1 Lacc) ≤ 1 / 4) :
    ∀ k < n, ∀ a : HullIndex P.J,
      ‖dirApproxV3VAuxPoint P hJ s h score z sd.toV3 k a -
          directComputedAuxPoint P.J h P.Cstar (rhoJ cρ P.J) z (Channel.posteriorMean prior s z)
            (coarseCoefficient hJ
              (directCoarseSamples hJ s h (Channel.posteriorMean prior s z) (Channel.posteriorMean prior)
                (directCoarsePicard hJ s h z (Channel.posteriorMean prior s z)
                  (Channel.posteriorMean prior) k))) a‖ ≤
        (6 + 10 * P.Cstar * Real.exp cρ * (P.J : ℝ) ^ 2) * h * ε := by
  intro k hk a
  rw [dirApproxV3VAuxPoint_eq_directComputed P hJ hh score z sd k a, hρ]
  obtain ⟨J0, Jc, Kp, Nv, a0, C, ρ0, L', κm, ℓ, κx, ε', κr⟩ := P
  dsimp only at hPJ hJ hρ hC ⊢
  subst hPJ
  have hpic : ∀ k, dirApproxCoarsePicard hJ s h z (dirApproxV3Cache score s z)
      (dirKLRowField _ hJ s h score z sd) k = dirKLPrev _ hJ s h score z sd k :=
    fun k => dirApproxCoarsePicard_eq_rowsCurve hJ s h z _ _ k
  have hest' : ∀ k < n, ∀ i j : Fin (N + 1),
      ‖dirKLRowField _ hJ s h score z sd k (directCoarseNode hJ s h (i, j))
          (dirApproxCoarsePicard hJ s h z (dirApproxV3Cache score s z) (dirKLRowField _ hJ s h score z sd) k
            (directCoarseNode hJ s h (i, j))) -
        Channel.posteriorMean prior (directCoarseNode hJ s h (i, j))
          (dirApproxCoarsePicard hJ s h z (dirApproxV3Cache score s z) (dirKLRowField _ hJ s h score z sd) k
            (directCoarseNode hJ s h (i, j)))‖ ≤ ε := by
    intro k hk i j
    rw [hpic k]
    exact hest k hk i j
  have hcert' : ∀ k < n, ∀ u ∈ Icc s (s + h),
      PosteriorExpMoment prior u (dirApproxCoarsePicard hJ s h z (dirApproxV3Cache score s z)
        (dirKLRowField _ hJ s h score z sd) k u) c K ∧
      Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u (dirApproxCoarsePicard hJ s h z
        (dirApproxV3Cache score s z) (dirKLRowField _ hJ s h score z sd) k u))) ≤ Lacc := by
    intro k hk u hu
    rw [hpic k]
    exact hcert k hk u hu
  have hd := dirDom_coarse_aux_displacement prior hN hJ s hh z (dirApproxV3Cache score s z)
    (dirKLRowField _ hJ s h score z sd) (Cstar := C) (cρ := cρ) hC hc0 hε hh6 hm n hest' hcert' hc hK hR hKR hradius hD
    hDq hκ k hk a
  rw [dirApproxAuxPoint_eq_directComputedAuxPoint, dirApproxAuxPoint_eq_directComputedAuxPoint] at hd
  have hcoef : ∀ (values : CoarseArray (N + 1) ι), dirApproxCoefficient values = coarseCoefficient hJ values := by
    intro values; funext i r; exact dirApproxCoefficient_eq_coarseCoefficient hJ values i r
  rw [hcoef, hcoef] at hd
  rw [hpic k] at hd
  exact hd

end SqrtDiffusion.Algorithm.DirectApprox
