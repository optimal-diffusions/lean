import SqrtDiffusion.Algorithm.DirectApprox.DirApproxDomCertify

/-!
# The critical factor `κ` of the second moment test, against the constants of `RhoGood` (task 1 of `T5-side-family.md`)

`dirDom_consts_le_hard` (`DirApproxDomCertify.lean`) reduces "the constants delivered by the accepted tests are at least
as good as the hard-wired ones of `RhoGood`" to scalar margins `hLcs, hLg, hMe, hj, hAa, hAb, hAm`.  The constants
delivered by the tests are

* `|A_{u,x}|_F ≤ 11 κ L` and squared mean offset `≤ 11 κ L` at the computed Euler/auxiliary points
  (`approxMom_certificates_of_soundness`), covariance `|C_u(x)|_F ≤ 44 κ L`, starting covariance `3 κ L`;

and the margin that binds is `hAa : 3 max(1, 44 κ L) + (2 (√(11 κ L) + ε) + …)² ≤ 3 L`, i.e. `176 κ L ≲ 3 L`,
`κ < 3/176`.  (The figure `κ ≤ 3/11` of the older notes is the *hull* constant `44 κ ≤ 12`, `κ ≤ 1/11` is `hLg`,
`κ ≤ 1/44` is `hAb`, both necessary and not sufficient.)

* `dirSideKappaMax = 1/64` is the explicit admissible value;
* `dirSide_margins_scalar` is the pure arithmetic: for `0 < κ ≤ 1/64`, `L ≥ 10⁴`, the lower-order terms `ε` and
  `L_g r` at most `√L/40` and `√L/20`, all seven margins hold;
* `dirSide_consts_le_hard` packages them as `(dirDomConsts …).LE (RhoGoodConsts.hard L b d1)`.

Everything is deterministic and uses no hypothesis about the schedule; the schedule instances of the lower-order
hypotheses are in `Parameters/DirApproxSideScales.lean`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
open Set
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.RhoJ

/-- **The explicit admissible critical factor** of the second moment test: `176 κ ≤ 11/4 < 3`. -/
def dirSideKappaMax : ℝ := 1 / 64

theorem dirSideKappaMax_pos : 0 < dirSideKappaMax := by unfold dirSideKappaMax; norm_num

/-- `176 κ_max = 11/4 < 3`: the binding margin `hAa` has room `L/4` at `κ = κ_max`. -/
theorem dirSideKappaMax_hAa : 176 * dirSideKappaMax < 3 := by unfold dirSideKappaMax; norm_num

/-- `κ ≤ 3/11` (the hull constant of `dirCert_positiveTested_of_scale`) follows. -/
theorem dirSideKappaMax_le_hull : dirSideKappaMax ≤ 3 / 11 := by unfold dirSideKappaMax; norm_num

/-- **Pure arithmetic of the margins.**  `Lacc` is the covariance bound `≤ 44 κ L` at an accepted tested point,
`B ≤ 11 κ L` the bound for the second moment target, `Lcs ≤ 3 κ L` the starting covariance bound, `ε ≥ 0`
the cache/nodal error allowance and `r ≥ 6 h ε` the displacement of the auxiliary points.  The lower-order
hypotheses `40 ε ≤ √L`, `20 · 3 max(1, L_acc) r ≤ √L` hold with an enormous margin under `eq:schedule`
(`ε ≤ √(L/𝔏₂)`, `3 L_g r ≲ √L 𝔏₂⁻³`). -/
theorem dirSide_margins_scalar {κ L Lacc B ε r h Lcs : ℝ}
    (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 64) (hL : 10 ^ 4 ≤ L)
    (hLcs : Lcs ≤ 3 * (κ * L)) (hLacc : Lacc ≤ 44 * (κ * L)) (hB0 : 0 ≤ B) (hB : B ≤ 11 * (κ * L))
    (hε0 : 0 ≤ ε) (hε : 40 * ε ≤ Real.sqrt L) (hh : 0 ≤ h)
    (hr6 : 6 * h * ε ≤ r) (hAr : 20 * (3 * max 1 Lacc * r) ≤ Real.sqrt L) :
    Lcs ≤ 12 * L ∧ 3 * max 1 Lacc ≤ 12 * L ∧
    (2 * (Real.sqrt B + ε) + 3 * max 1 Lacc * (6 * h * ε)) ^ 2 ≤ 3 * L ∧
    3 * max 1 Lacc + (2 * (Real.sqrt B + ε) + 3 * max 1 Lacc * r) ^ 2 ≤ 3 * L ∧
    3 * max 1 Lacc ≤ 3 * L ∧ (2 * (Real.sqrt B + ε) + 3 * max 1 Lacc * r) ^ 2 ≤ 3 * L := by
  have hL0 : 0 ≤ L := by linarith
  have hκL : 0 ≤ κ * L := by positivity
  have hκL1 : κ * L ≤ L / 64 := by nlinarith
  set s := Real.sqrt L with hs
  have hs2 : s ^ 2 = L := Real.sq_sqrt hL0
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs100 : 100 ≤ s := by
    rw [hs]; apply Real.le_sqrt_of_sq_le; nlinarith
  set A := 3 * max 1 Lacc with hA
  have hmax : max 1 Lacc ≤ 1 + 44 * (κ * L) :=
    max_le (by linarith) (by linarith)
  have hA0 : 0 ≤ A := by rw [hA]; have := le_max_left 1 Lacc; positivity
  have hAup : A ≤ 3 + 132 * (κ * L) := by rw [hA]; linarith
  have hAL : A ≤ 3 + 33 / 16 * L := by linarith
  -- √B
  have hsB : Real.sqrt B ≤ 0.415 * s := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith
  have hsB0 : 0 ≤ Real.sqrt B := Real.sqrt_nonneg _
  have hr0 : 0 ≤ r := le_trans (by positivity) hr6
  -- the common bound T ≤ 0.93 s
  have hT : 2 * (Real.sqrt B + ε) + A * r ≤ 0.93 * s := by nlinarith
  have hT0 : 0 ≤ 2 * (Real.sqrt B + ε) + A * r := by positivity
  have hTsq : (2 * (Real.sqrt B + ε) + A * r) ^ 2 ≤ 0.8649 * L := by
    have := pow_le_pow_left₀ hT0 hT 2
    nlinarith
  have hT' : 2 * (Real.sqrt B + ε) + A * (6 * h * ε) ≤ 2 * (Real.sqrt B + ε) + A * r := by
    have : A * (6 * h * ε) ≤ A * r := mul_le_mul_of_nonneg_left hr6 hA0
    linarith
  have hT'0 : 0 ≤ 2 * (Real.sqrt B + ε) + A * (6 * h * ε) := by positivity
  have hT'sq : (2 * (Real.sqrt B + ε) + A * (6 * h * ε)) ^ 2 ≤ 3 * L := by
    have := pow_le_pow_left₀ hT'0 hT' 2
    nlinarith
  refine ⟨by nlinarith, by linarith, hT'sq, by nlinarith, ?_, by nlinarith⟩
  have : max 1 Lacc ≤ L := max_le (by linarith) (by nlinarith)
  rw [hA]; linarith

/-- **`dirDomConsts` is at least as good as the hard-wired constants of `RhoGood`**, for every
`κ ≤ 1/64` and the lower-order hypotheses of `dirSide_margins_scalar`; the exponent `θ`, the level `K` and
the Jeffreys bound `jc` are the remaining margins of `dirDom_consts_le_hard`. -/
theorem dirSide_consts_le_hard {κ L Lacc B ε r h Lcs c K jc b d1 : ℝ}
    (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 64) (hL : 10 ^ 4 ≤ L)
    (hLcs : Lcs ≤ 3 * (κ * L)) (hLacc : Lacc ≤ 44 * (κ * L)) (hB0 : 0 ≤ B) (hB : B ≤ 11 * (κ * L))
    (hε0 : 0 ≤ ε) (hε : 40 * ε ≤ Real.sqrt L) (hh : 0 ≤ h)
    (hr6 : 6 * h * ε ≤ r) (hAr : 20 * (3 * max 1 Lacc * r) ≤ Real.sqrt L)
    (hθ : 1 / 32 ≤ c / 6) (hK : (17 + c) * K ≤ 16 * d1) (hj : jc ≤ 2 / b) :
    (dirDomConsts c K Lcs Lacc B ε h r jc).LE (RhoGoodConsts.hard L b d1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := dirSide_margins_scalar hκ0 hκ hL hLcs hLacc hB0 hB hε0 hε hh hr6 hAr
  exact dirDom_consts_le_hard hθ hK h1 h2 h3 hj h4 h5 h6

/-- A scalar witness at `κ = κ_max`, `L = 10⁴`, `ε = 0`, `r = 0` (`h = 0`): the margins are jointly satisfiable
with the extreme values `Lacc = 44 κ L`, `B = 11 κ L`, `Lcs = 3 κ L`. -/
theorem dirSide_consts_le_hard_example :
    (dirDomConsts (3 / 16) 1 (3 * (dirSideKappaMax * 10 ^ 4)) (44 * (dirSideKappaMax * 10 ^ 4))
      (11 * (dirSideKappaMax * 10 ^ 4)) 0 0 0 (2 / 3)).LE (RhoGoodConsts.hard (10 ^ 4) 3 2) := by
  refine dirSide_consts_le_hard (κ := dirSideKappaMax) (by norm_num [dirSideKappaMax])
    (by norm_num [dirSideKappaMax]) (by norm_num) le_rfl le_rfl (by norm_num [dirSideKappaMax])
    le_rfl le_rfl (by norm_num) le_rfl (by norm_num) ?_ (by norm_num) (by norm_num) (by norm_num)
  have : (100 : ℝ) ≤ Real.sqrt (10 ^ 4) := by
    apply Real.le_sqrt_of_sq_le; norm_num
  have h2 : max 1 (44 * (dirSideKappaMax * 10 ^ 4)) ≤ 44 * (dirSideKappaMax * 10 ^ 4) :=
    max_le (by norm_num [dirSideKappaMax]) le_rfl
  simp only [mul_zero]
  linarith

end SqrtDiffusion.Algorithm.DirectApprox
