import DiffusionLower.CurrentManuscript.PublicLower
import SqrtDiffusion.CurrentMatching.MinimaxLower
import SqrtDiffusion.CurrentMatching.PublicUpper
import SqrtDiffusion.CurrentMatching.Scalars

/-! Exact public minimax bounds and their matching range, with an actual feasible upper policy. -/

noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Set
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript.PublicPolicy

theorem ambient_queryComplexity_general :
    ∃ c : ℝ, 0 < c ∧
      ∀ (d : ℕ) (δ esc ε : ℝ), 1 ≤ d → 0 < δ → δ ≤ 1 → 0 < esc → esc ≤ 1 →
        0 < ε → ε ≤ 1/10 →
        ENNReal.ofReal (c*max 1 (max (Real.sqrt ((d:ℝ)/currentScoreLog esc))
          ((d:ℝ)*esc^2/ε^2))) ≤ ambientQueryComplexity d δ esc ε := by
  obtain ⟨c,hc,h⟩ := general_query
  refine ⟨c,hc,?_⟩
  intro d δ esc ε hd hδ hδ' he he' hε hε'
  let S := allTimeScoreClass d d δ esc
  let : Nonempty S := ⟨⟨literalSignInput (esc := esc) (by omega) (by exact_mod_cast hd) hδ hδ' false,
    allTimePointwise_implies_scoreError _ he.le
      (literalSignInput_allTimePointwise (by omega) (by exact_mod_cast hd) hδ hδ' he.le false)⟩⟩
  apply le_queryComplexity S
  intro K hK
  let : IsMarkovKernel K.val := K.property
  exact h d δ esc ε hd hδ hδ' he he' hε hε' K.val S (fun _ hI => hI) hK.terminates
    (feasible_squaredHellingerOn_le K hK hε.le)

theorem matchingLog_ge_one {d : ℕ} (hd : 1 ≤ d) {δ ε : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hε : 0 < ε) (hε' : ε ≤ 1/16) :
    1 ≤ Real.log ((d:ℝ)/(δ*ε)) := by
  have hdR : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hratio : (16:ℝ) ≤ (d:ℝ)/(δ*ε) := by
    apply (le_div_iff₀ (by positivity : 0 < δ*ε)).mpr
    have hδε : δ*ε ≤ 1/16 := (mul_le_mul_of_nonneg_right hδ' hε.le).trans (by simpa using hε')
    linarith
  have hexp : Real.exp 1 ≤ 16 := by linarith [Real.exp_one_lt_d9]
  have hh := Real.log_le_log (Real.exp_pos 1) (hexp.trans hratio)
  simpa only [Real.log_exp] using hh

theorem ambient_queryComplexity_matching :
    ∃ g c C : ℝ, 0 < g ∧ 0 < c ∧ 0 < C ∧
      ∀ (d : ℕ) (δ ε esc : ℝ), 1 ≤ d → 0 < δ → δ ≤ 1 → 0 < ε → ε ≤ 1/16 → 0 < esc →
        let L := Real.log ((d:ℝ)/(δ*ε))
        let Lsc := Real.log (Real.exp 1/esc)
        let B := max 1 (max (Real.sqrt ((d:ℝ)/Lsc)) ((d:ℝ)*esc^2/ε^2))
        esc ≤ g*ε/Real.sqrt L →
        ENNReal.ofReal (c*B) ≤ ambientQueryComplexity d δ esc ε ∧
        ambientQueryComplexity d δ esc ε ≤
          ENNReal.ofReal (C*L^12*max (Real.sqrt d) ((d:ℝ)*esc^2/ε^2)) ∧
        ∀ A : ℝ, 0 ≤ A → min (d:ℝ) Lsc ≤ L^A →
          ambientQueryComplexity d δ esc ε ≤ ENNReal.ofReal (C*L^(12+A/2)*B) := by
  obtain ⟨g,C,hg,hC,hupper⟩ := SqrtDiffusion.CurrentMatching.ambient_queryComplexity_upper
  obtain ⟨c,hc,hlower⟩ := ambient_queryComplexity_general
  refine ⟨min g 1,c,C,lt_min hg (by norm_num),hc,hC,?_⟩
  intro d δ ε esc hd hδ hδ' hε hε' he L Lsc B hgate
  have hL : 1 ≤ L := matchingLog_ge_one hd hδ hδ' hε hε'
  have hroot : 1 ≤ Real.sqrt L := Real.one_le_sqrt.mpr hL
  have heε : esc ≤ ε := by
    calc
      _ ≤ min g 1*ε/Real.sqrt L := hgate
      _ ≤ ε/Real.sqrt L := div_le_div_of_nonneg_right (mul_le_of_le_one_left hε.le (min_le_right _ _)) (Real.sqrt_nonneg _)
      _ ≤ ε := div_le_self hε.le hroot
  have he1 : esc ≤ 1 := heε.trans (hε'.trans (by norm_num))
  have hsc : 0 < Lsc := by
    change 0 < Real.log (Real.exp 1/esc)
    rw [← currentScoreLog_eq esc he]
    dsimp [currentScoreLog]
    linarith [Real.log_nonpos he.le he1]
  have hgate' : esc ≤ g*ε/Real.sqrt L := hgate.trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) hε.le) (Real.sqrt_nonneg _))
  have hlow := hlower d δ esc ε hd hδ hδ' he he1 hε (hε'.trans (by norm_num))
  rw [currentScoreLog_eq esc he] at hlow
  have hu := hupper d hd δ ε esc hδ hδ' hε hε' he.le hgate'
  refine ⟨hlow,hu,?_⟩
  intro A hA hmatch
  apply hu.trans
  apply ENNReal.ofReal_le_ofReal
  have hh := SqrtDiffusion.CurrentMatching.matching_factor_twelve (q := C*L^12*max (Real.sqrt d) ((d:ℝ)*esc^2/ε^2))
    (by positivity : 0 ≤ (d:ℝ)) hL hsc hA hC.le hmatch le_rfl
  exact hh

end DiffusionLower.CurrentManuscript.PublicPolicy
