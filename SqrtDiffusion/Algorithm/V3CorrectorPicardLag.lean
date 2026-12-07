import SqrtDiffusion.Algorithm.V3CorrectorMarkov
import SqrtDiffusion.Algorithm.Execution.CorrectorGuidePieces

/-!
# Step 5 of `prop:remaining-drift`: the Picard-correction derivative at the lagged time

The coarse predictor stores the correction `F = Z^P - Z^E` through the nodal values `values i` of its
derivative `Ḟ` on the dyadic interpolation subintervals `I_ι = [s + 2^ι τ₀, s + 2^{ι+1} τ₀]`
(`directCoarseEndpoint`), after the startup interval `[s, s+τ₀]` on which `Ḟ = 0`.  The selected
derivative `Ḟ(u) = coarseSelectedCorrection values u` is the right-hand panel at interior joins.

Statement: if `‖Ḟ‖ ≤ Ω` on every closed panel, and the two one-sided values of `Ḟ` at every join
differ by at most `2ε` (also at the end of the startup interval, where the left value is `0`), then for
elapsed times `0 < τ_u ≤ τ_v ≤ 2 τ_u`,

`‖Ḟ(v) - Ḟ(u)‖ ≤ 2 κ_J Ω (τ_v - τ_u)/τ_u + 2ε`,   `κ_J = 4e J(J+1)`.

This is the last display of the proof of `prop:remaining-drift` (Markov's inequality for the polynomial
`Ḟ` on at most two consecutive pieces plus the jump bound); with `τ_u = (1-η)τ_v` it gives
`‖Ḟ(τ) - Ḟ((1-η)τ)‖ ≲ ηJ²Ω + ε`.
-/

noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open Predictor Set

universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The Markov constant `4e J(J+1)` of the substitute for Markov's inequality. -/
def picardMarkovConst (J : ℕ) : ℝ := 4 * Real.exp 1 * ((J : ℝ) * ((J : ℝ) + 1))

theorem picardMarkovConst_pos (J : ℕ) (hJ : 2 ≤ J) : 0 < picardMarkovConst J := by
  unfold picardMarkovConst
  have : (0 : ℝ) < J := by exact_mod_cast (by omega : 0 < J)
  positivity

/-- `J(J+1) ≤ 3 J²/2` for `J ≥ 2`, so the constant is `≲ J²`. -/
theorem picardMarkovConst_le (J : ℕ) (hJ : 2 ≤ J) :
    picardMarkovConst J ≤ 6 * Real.exp 1 * (J : ℝ) ^ 2 := by
  unfold picardMarkovConst
  have hJ' : (2 : ℝ) ≤ J := by exact_mod_cast hJ
  have he := (Real.exp_pos 1).le
  nlinarith [mul_nonneg he (by nlinarith : (0 : ℝ) ≤ (J : ℝ) ^ 2 - 2 * (J : ℝ))]

variable {J : ℕ} (hJ : 2 ≤ J) (s h : ℝ)

/-- The polynomial piece of `Ḟ` on the closed panel `i`. -/
def picardPiece (values : CoarseArray J ι) (i : Fin J) (u : ℝ) : E :=
  lobattoInterpolate hJ (directCoarseEndpoint J s h i.castSucc)
    (directCoarseEndpoint J s h i.succ) (values i) u

theorem coarseSelectedCorrection_of_active {h : ℝ} (hh : 0 < h) (values : CoarseArray J ι) {i : Fin J}
    {u : ℝ} (hi : correctorPanelActive J s h i u) :
    coarseSelectedCorrection hJ s h values u = picardPiece hJ s h values i u := by
  unfold coarseSelectedCorrection
  rw [ite_eq_right (correctorPanelActive_ne_final s hh hi), correctorPanelSum_eq hJ s hh values hi]
  rfl

theorem coarseSelectedCorrection_of_lt_startup {h : ℝ} (hh : 0 < h) (values : CoarseArray J ι)
    {u : ℝ} (hu : u < s + directCoarseStartup J h) :
    coarseSelectedCorrection hJ s h values u = 0 := by
  have hf : u ≠ s + h := by
    have hle : directCoarseStartup J h ≤ h := by linarith [directCoarseStartup_le_half hJ hh]
    linarith
  unfold coarseSelectedCorrection
  rw [ite_eq_right hf]
  exact correctorPanelSum_before_startup hJ s hh values hu

theorem coarseSelectedCorrection_final (values : CoarseArray J ι) :
    coarseSelectedCorrection hJ s h values (s + h) =
      picardPiece hJ s h values ⟨J - 1, by omega⟩ (s + h) := by
  unfold coarseSelectedCorrection
  simp [picardPiece]

include hJ in
/-- Every point of `[s + τ₀, s + h)` lies in the half-open panel of some index. -/
theorem exists_correctorPanelActive {h : ℝ} (hh : 0 < h) {a : ℝ} (ha1 : s + directCoarseStartup J h ≤ a)
    (ha2 : a < s + h) : ∃ i : Fin J, correctorPanelActive J s h i a := by
  have hmem : a ∈ ⋃ i : Fin J, directCoarsePanel J s h i := by
    rw [iUnion_directCoarsePanel hJ s hh]
    exact ⟨ha1, ha2.le⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp hmem
  by_cases hlt : a < directCoarseEndpoint J s h i.succ
  · exact ⟨i, hi.1, hlt⟩
  · have heq : a = directCoarseEndpoint J s h i.succ := le_antisymm hi.2 (not_lt.mp hlt)
    have hi1 : (i : ℕ) + 1 < J := by
      by_contra hcon
      have : i.succ = Fin.last J := Fin.ext (by simp; omega)
      rw [this, directCoarseEndpoint_last] at heq
      linarith
    refine ⟨⟨(i : ℕ) + 1, hi1⟩, ?_, ?_⟩
    · exact (le_of_eq (directCoarsePanel_shared_endpoint J s h (i := i)
        (j := ⟨(i : ℕ) + 1, hi1⟩) rfl)).trans heq.ge
    · rw [heq]
      exact (directCoarseEndpoint_strictMono J s hh) (by
        exact_mod_cast (show (i : ℕ) + 1 < (i : ℕ) + 1 + 1 by omega))


section Lag

variable {h : ℝ} (hh : 0 < h) (values : CoarseArray J ι) {Ω ε : ℝ}

include hh in
/-- Markov-type Lipschitz bound of the piece `Ḟ|_{I_i}` on the closed panel `i`. -/
theorem picardPiece_dist_le {i : Fin J} (hΩ : ∀ y ∈ directCoarsePanel J s h i, ‖picardPiece hJ s h values i y‖ ≤ Ω)
    {x y : ℝ} (hx : x ∈ directCoarsePanel J s h i) (hy : y ∈ directCoarsePanel J s h i) :
    ‖picardPiece hJ s h values i y - picardPiece hJ s h values i x‖ ≤
      picardMarkovConst J * Ω /
        (directCoarseEndpoint J s h i.succ - directCoarseEndpoint J s h i.castSucc) * |y - x| := by
  have := lobattoInterpolate_dist_le_of_sup hJ (directCoarsePanel_width_pos J s hh i |> sub_pos.mp)
    (values i) (M := Ω) hΩ hx hy
  unfold picardMarkovConst
  exact this


omit [Fintype ι] in
theorem directCoarseEndpoint_succ_eq (i : Fin J) :
    directCoarseEndpoint J s h i.succ = s + 2 ^ ((i : ℕ) + 1) * directCoarseStartup J h := by
  simp [directCoarseEndpoint]

omit [Fintype ι] in
theorem directCoarseEndpoint_castSucc_eq (i : Fin J) :
    directCoarseEndpoint J s h i.castSucc = s + 2 ^ (i : ℕ) * directCoarseStartup J h := by
  simp [directCoarseEndpoint]

include hJ hh in
/-- **Step 5 of `prop:remaining-drift`.** Let `Ω` bound `‖Ḟ‖` on every closed panel and let the one-sided
values of `Ḟ` at every join differ by at most `2ε` (at the end of the startup interval the left value
is `0`).  Then for `0 < τ_u ≤ τ_v ≤ 2τ_u`, `τ_v ≤ h`,
`‖Ḟ(v) - Ḟ(u)‖ ≤ 2 κ_J Ω (τ_v-τ_u)/τ_u + 2ε`. -/
theorem coarseSelectedCorrection_lag_le
    (hΩ : ∀ i : Fin J, ∀ y ∈ directCoarsePanel J s h i, ‖picardPiece hJ s h values i y‖ ≤ Ω)
    (hjump : ∀ i j : Fin J, (j : ℕ) = (i : ℕ) + 1 →
      ‖picardPiece hJ s h values j (directCoarseEndpoint J s h j.castSucc) -
        picardPiece hJ s h values i (directCoarseEndpoint J s h i.succ)‖ ≤ 2 * ε)
    (hstart : ‖picardPiece hJ s h values ⟨0, by omega⟩
        (directCoarseEndpoint J s h (⟨0, by omega⟩ : Fin J).castSucc)‖ ≤ 2 * ε)
    {u v : ℝ} (hu0 : s < u) (huv : u ≤ v) (hvh : v ≤ s + h) (hv2 : v - s ≤ 2 * (u - s)) :
    ‖coarseSelectedCorrection hJ s h values v - coarseSelectedCorrection hJ s h values u‖ ≤
      2 * picardMarkovConst J * Ω * (v - u) / (u - s) + 2 * ε := by
  have hκ := picardMarkovConst_pos J hJ
  set τ0 := directCoarseStartup J h with hτ0def
  have hτ0pos : 0 < τ0 := directCoarseStartup_pos J hh
  have hτ0le : τ0 ≤ h / 4 := by
    rw [hτ0def, directCoarseStartup]
    calc h / 2 ^ J ≤ h / 2 ^ 2 := by
          apply div_le_div_of_nonneg_left hh.le (by positivity)
          exact pow_le_pow_right₀ (by norm_num) hJ
      _ = h / 4 := by norm_num
  obtain ⟨i0, hi0⟩ : ∃ i0 : Fin J, i0 = ⟨0, by omega⟩ := ⟨_, rfl⟩
  have hmem0 : directCoarseEndpoint J s h i0.castSucc ∈ directCoarsePanel J s h i0 :=
    ⟨le_rfl, (directCoarseEndpoint_strictMono J s hh).monotone (by exact Nat.le_succ _)⟩
  have hstart' : ‖picardPiece hJ s h values i0 (directCoarseEndpoint J s h i0.castSucc)‖ ≤ 2 * ε := by
    rw [hi0]; exact hstart
  have hΩ0 : 0 ≤ Ω := (norm_nonneg _).trans (hΩ i0 _ hmem0)
  have hε0 : 0 ≤ ε := by linarith [norm_nonneg (picardPiece hJ s h values i0
    (directCoarseEndpoint J s h i0.castSucc))]
  have hus : 0 < u - s := sub_pos.mpr hu0
  have hvu : 0 ≤ v - u := sub_nonneg.mpr huv
  have hR0 : 0 ≤ 2 * picardMarkovConst J * Ω * (v - u) / (u - s) := by positivity
  -- Lipschitz bound on a panel whose width is at least half of the elapsed time of `u`
  have lip : ∀ i : Fin J, u - s ≤ 2 * (directCoarseEndpoint J s h i.succ -
      directCoarseEndpoint J s h i.castSucc) → ∀ x y, x ∈ directCoarsePanel J s h i →
      y ∈ directCoarsePanel J s h i → x ≤ y →
      ‖picardPiece hJ s h values i y - picardPiece hJ s h values i x‖ ≤
        2 * picardMarkovConst J * Ω * (y - x) / (u - s) := by
    intro i hw x y hx hy hxy
    have hwpos := directCoarsePanel_width_pos J s hh i
    have h1 := picardPiece_dist_le hJ s hh values (hΩ i) hx hy
    rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at h1
    refine h1.trans ?_
    have : picardMarkovConst J * Ω / (directCoarseEndpoint J s h i.succ -
        directCoarseEndpoint J s h i.castSucc) ≤ 2 * picardMarkovConst J * Ω / (u - s) := by
      rw [div_le_div_iff₀ hwpos hus]
      nlinarith [mul_nonneg hκ.le hΩ0]
    calc _ ≤ 2 * picardMarkovConst J * Ω / (u - s) * (y - x) :=
          mul_le_mul_of_nonneg_right this (sub_nonneg.mpr hxy)
      _ = _ := by ring
  by_cases hstartup : u < s + τ0
  · -- `u` is in the startup interval, where `Ḟ = 0`
    rw [coarseSelectedCorrection_of_lt_startup hJ s hh values hstartup, sub_zero]
    by_cases hv : v < s + τ0
    · rw [coarseSelectedCorrection_of_lt_startup hJ s hh values hv, norm_zero]
      linarith
    · rw [not_lt] at hv
      have hv1 : v < s + 2 * τ0 := by linarith
      have hi0v : (i0 : ℕ) = 0 := by rw [hi0]
      have hact : correctorPanelActive J s h i0 v := by
        refine ⟨?_, ?_⟩
        · rw [directCoarseEndpoint_castSucc_eq, hi0v]; simpa using hv
        · rw [directCoarseEndpoint_succ_eq, hi0v]; simpa using hv1
      rw [coarseSelectedCorrection_of_active hJ s hh values hact]
      have hmemv : v ∈ directCoarsePanel J s h i0 := ⟨hact.1, hact.2.le⟩
      have hw : u - s ≤ 2 * (directCoarseEndpoint J s h i0.succ -
          directCoarseEndpoint J s h i0.castSucc) := by
        rw [directCoarseEndpoint_succ_eq, directCoarseEndpoint_castSucc_eq, hi0v]
        simp only [pow_zero, zero_add, pow_one]
        linarith
      have hl := lip i0 hw _ _ hmem0 hmemv hact.1
      have hdist : v - directCoarseEndpoint J s h i0.castSucc ≤ v - u := by
        rw [directCoarseEndpoint_castSucc_eq, hi0v]; simp only [pow_zero, one_mul]; linarith
      have hn := norm_sub_norm_le (picardPiece hJ s h values i0 v)
        (picardPiece hJ s h values i0 (directCoarseEndpoint J s h i0.castSucc))
      have hl2 : 2 * picardMarkovConst J * Ω * (v - directCoarseEndpoint J s h i0.castSucc) / (u - s) ≤
          2 * picardMarkovConst J * Ω * (v - u) / (u - s) := by gcongr
      linarith
  · rw [not_lt] at hstartup
    by_cases hvu' : v = u
    · subst hvu'; simp only [sub_self, norm_zero, mul_zero, zero_div, zero_add]; linarith
    have hlt : u < v := lt_of_le_of_ne huv (Ne.symm hvu')
    have hu1 : u < s + h := by linarith
    obtain ⟨i, hi⟩ := exists_correctorPanelActive hJ s hh hstartup hu1
    rw [coarseSelectedCorrection_of_active hJ s hh values hi]
    have hwi : directCoarseEndpoint J s h i.succ - directCoarseEndpoint J s h i.castSucc =
        directCoarseEndpoint J s h i.castSucc - s := by
      rw [directCoarseEndpoint_succ_eq, directCoarseEndpoint_castSucc_eq, pow_succ]; ring
    have hwi2 : u - s ≤ 2 * (directCoarseEndpoint J s h i.succ -
        directCoarseEndpoint J s h i.castSucc) := by
      have := hi.2; linarith [hwi]
    have hmemu : u ∈ directCoarsePanel J s h i := ⟨hi.1, hi.2.le⟩
    by_cases hv : v < directCoarseEndpoint J s h i.succ
    · have hact : correctorPanelActive J s h i v := ⟨hi.1.trans huv, hv⟩
      rw [coarseSelectedCorrection_of_active hJ s hh values hact]
      exact (lip i hwi2 u v hmemu ⟨hact.1, hact.2.le⟩ huv).trans (by linarith)
    · rw [not_lt] at hv
      by_cases hlast : (i : ℕ) + 1 = J
      · have hvend : v = s + h := by
          have : i.succ = Fin.last J := Fin.ext (by simp; omega)
          rw [this, directCoarseEndpoint_last] at hv
          linarith
        have hieq : i = ⟨J - 1, by omega⟩ := Fin.ext (by simp; omega)
        rw [hvend, coarseSelectedCorrection_final hJ s h values, ← hieq]
        have hmemv : s + h ∈ directCoarsePanel J s h i := by
          have hsucc : i.succ = Fin.last J := Fin.ext (by simp; omega)
          refine ⟨hi.1.trans (by linarith), ?_⟩
          rw [hsucc, directCoarseEndpoint_last]
        exact (lip i hwi2 u (s + h) hmemu hmemv (by linarith)).trans (by rw [← hvend]; linarith)
      · have hij : (i : ℕ) + 1 < J := by omega
        set j : Fin J := ⟨(i : ℕ) + 1, hij⟩ with hj
        have hjl : directCoarseEndpoint J s h j.castSucc = directCoarseEndpoint J s h i.succ :=
          (directCoarsePanel_shared_endpoint J s h (i := i) (j := j) rfl).symm
        have hwj : directCoarseEndpoint J s h j.succ - directCoarseEndpoint J s h j.castSucc =
            2 * (directCoarseEndpoint J s h i.succ - directCoarseEndpoint J s h i.castSucc) := by
          rw [directCoarseEndpoint_succ_eq, directCoarseEndpoint_castSucc_eq,
            directCoarseEndpoint_succ_eq, directCoarseEndpoint_castSucc_eq]
          simp only [hj, pow_succ]; ring
        have hv3 : v < directCoarseEndpoint J s h j.succ := by
          rw [directCoarseEndpoint_succ_eq]
          have h2 : directCoarseEndpoint J s h i.succ = s + 2 ^ ((i : ℕ) + 1) *
              directCoarseStartup J h := directCoarseEndpoint_succ_eq s i
          simp only [hj]
          have h3 : (2 : ℝ) ^ ((i : ℕ) + 1 + 1) * τ0 = 2 * (2 ^ ((i : ℕ) + 1) * τ0) := by
            rw [pow_succ]; ring
          have h4 : u < directCoarseEndpoint J s h i.succ := hi.2
          rw [h3]
          rw [h2] at h4
          linarith
        have hact : correctorPanelActive J s h j v := ⟨hjl ▸ hv, hv3⟩
        rw [coarseSelectedCorrection_of_active hJ s hh values hact]
        have hwj2 : u - s ≤ 2 * (directCoarseEndpoint J s h j.succ -
            directCoarseEndpoint J s h j.castSucc) := by
          rw [hwj]; linarith
        set t := directCoarseEndpoint J s h i.succ with ht
        have hmemti : t ∈ directCoarsePanel J s h i :=
          ⟨(sub_pos.mp (directCoarsePanel_width_pos J s hh i)).le, le_rfl⟩
        have hmemtj : t ∈ directCoarsePanel J s h j := ⟨hjl.ge, ?_⟩
        · have hmemvj : v ∈ directCoarsePanel J s h j := ⟨hact.1, hact.2.le⟩
          have hA := lip j hwj2 t v hmemtj hmemvj hv
          have hB := lip i hwi2 u t hmemu hmemti hi.2.le
          have hC := hjump i j rfl
          rw [hjl] at hC
          calc ‖picardPiece hJ s h values j v - picardPiece hJ s h values i u‖
              ≤ ‖picardPiece hJ s h values j v - picardPiece hJ s h values j t‖ +
                ‖picardPiece hJ s h values j t - picardPiece hJ s h values i t‖ +
                ‖picardPiece hJ s h values i t - picardPiece hJ s h values i u‖ := by
                have := norm_add₃_le (a := picardPiece hJ s h values j v - picardPiece hJ s h values j t)
                  (b := picardPiece hJ s h values j t - picardPiece hJ s h values i t)
                  (c := picardPiece hJ s h values i t - picardPiece hJ s h values i u)
                simpa [sub_add_sub_cancel] using this
            _ ≤ 2 * picardMarkovConst J * Ω * (v - t) / (u - s) + 2 * ε +
                2 * picardMarkovConst J * Ω * (t - u) / (u - s) := by linarith
            _ = 2 * picardMarkovConst J * Ω * (v - u) / (u - s) + 2 * ε := by ring
        · exact (directCoarseEndpoint_strictMono J s hh).monotone (by exact Nat.le_succ _)

end Lag

end SqrtDiffusion.Algorithm.Execution
