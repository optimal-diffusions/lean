import SqrtDiffusion.CurrentUpper.ParametrixProgramLaw

/-! The literal source program reads reference means only on its actual closed
panel, including all padded and zero-horizon branches. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open Set
open SqrtDiffusion.Simulation SqrtDiffusion.Simulation.PhysicalTime SqrtDiffusion.Simulation.OneCoin

/-- Exact skeleton congruence from guide values only on the source interval. -/
theorem parametrixSkeletonProgram_congr_interval (d : ℕ) (eta alpha H : ℝ)
    (gamma gamma' : ℝ → E d) (he : EqOn gamma gamma' (Icc (0:ℝ) H)) (leaf : E d)
    (t : ℝ) (ht : t∈Icc (0:ℝ) H) (qs : List (StepSeed d)) (hv : valid d t qs) :
    parametrixSkeletonProgram d eta alpha gamma leaf t qs=
      parametrixSkeletonProgram d eta alpha gamma' leaf t qs := by
  induction qs generalizing t with
  | nil => simp only [parametrixSkeletonProgram,he ht]
  | cons q qs ih =>
    let u:=t*(1-(gaussianCoin q.1)^2)
    have hu : u∈Icc (0:ℝ) H:=⟨hv.2.1.le,hv.2.2.1.le.trans ht.2⟩
    simp only [parametrixSkeletonProgram]
    rw [ih u hu hv.2.2.2]
    congr 1
    funext inner
    congr 1
    funext raw
    have heu : gamma (t*(1-(gaussianCoin q.1)^2))=gamma' (t*(1-(gaussianCoin q.1)^2)) := he hu
    simp only [referenceDraw,referenceMean,he ht,heu]

/-- Exact program identity, on every tape and every possible vector history.
No value of the guide outside [0,H] is used. -/
theorem parametrixProgram_congr_interval (d n : ℕ) (eta alpha H : ℝ) (hH : 0≤H)
    (gamma gamma' : ℝ → E d) (he : EqOn gamma gamma' (Icc (0:ℝ) H)) (q : Seed d n) :
    parametrixProgram d n eta alpha H gamma q=parametrixProgram d n eta alpha H gamma' q := by
  unfold parametrixProgram
  rw [he ⟨hH,le_rfl⟩,he ⟨le_rfl,hH⟩]
  split_ifs with hv
  · rw [parametrixSkeletonProgram_congr_interval d eta alpha H gamma gamma' he q.2.1 H ⟨hH,le_rfl⟩
      (List.ofFn q.1) hv.1]
  · rfl

end SqrtDiffusion.CurrentUpper
