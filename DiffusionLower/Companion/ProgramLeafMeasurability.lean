import DiffusionLower.Companion.ProgramMeasurability
import SqrtDiffusion.Algorithm.Execution.TraceMeasurable
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3ProgBase

/-!
# Actual physical score-instruction families on all raw prefixes

The existing natural query structure is the product of time and normalized
point. Physical variance/point and the normalized returned value are the
actual program's maps. All numerical parameters may vary measurably; no field
or execution law is fixed. Exact statement review: sec6_upper, PASS;
coordinator release: root, 2026-10-17.
-/

noncomputable section
open MeasureTheory
open SqrtDiffusion SqrtDiffusion.Algorithm.Execution

namespace DiffusionLower.Companion.ProgramMeasurability

universe u
variable {d : ℕ} {Ω : Type u} [MeasurableSpace Ω]

/-- The actual physical coordinates of a measurably selected query. -/
theorem physical_query {q : Ω → Oracle.ScoreEvaluation (ι := Fin d)} (hq : Measurable q) :
    Measurable (fun a => ((q a).variance, (q a).physicalPoint)) := by
  have hp : Measurable (fun a => ((q a).time, (q a).point)) := measurable_comap_iff.mp hq
  exact ((hp.fst.const_mul (-2)).exp).prodMk (hp.fst.neg.exp.smul hp.snd)

/-- A single physical instruction returns its raw answer unchanged. -/
theorem ask {q : Ω → Oracle.ScoreEvaluation (ι := Fin d)} (hq : Measurable q) :
    FamilyMeasurable (fun a => ScoreProgram.ask (q a)) 0 :=
  call 0 q (fun a : Ω × Euc d => .done a.2) (physical_query hq) (done 0 measurable_snd)

/-- The literal normalization of the physical raw answer is measurable. -/
theorem normalizedAsk {q : Ω → Oracle.ScoreEvaluation (ι := Fin d)} (hq : Measurable q) :
    FamilyMeasurable (fun a => ScoreProgram.normalizedAsk (q a)) 0 := by
  have hp : Measurable (fun a => ((q a).time, (q a).point)) := measurable_comap_iff.mp hq
  have hm : Measurable (fun a : Ω × Euc d =>
      (q a.1).point + Oracle.noiseScale (q a.1).time • a.2) :=
    (hp.snd.comp measurable_fst).add
      ((hp.fst.comp measurable_fst).neg.exp.smul measurable_snd)
  exact map _ _ 0 0 (ask hq) hm

/-- Cache construction uses its actual one physical instruction. -/
theorem cache {s : Ω → ℝ} {z : Ω → Euc d} (hs : Measurable s) (hz : Measurable z) :
    FamilyMeasurable (fun a => dirApproxV3CacheProgram (s a) (z a)) 0 :=
  normalizedAsk (measurable_scoreQuery hs hz)

/-- The actual forward estimate, jointly in all its numerical and vector
parameters, on every finite raw-reply prefix. All real precisions are allowed
by the original total query/normalization definitions. -/
theorem forward {time precision : Ω → ℝ} {x center g : Ω → Euc d}
    (ht : Measurable time) (ha : Measurable precision) (hx : Measurable x)
    (hc : Measurable center) (hg : Measurable g) :
    FamilyMeasurable (fun a => dirApproxV3ForwardProgram (time a) (precision a)
      (x a) (center a) (g a)) 0 := by
  have hb : Measurable (fun a => Oracle.queryScale (precision a)) := (measurable_const.add ha).sqrt
  have hpoint : Measurable (fun a => Oracle.estimateQuery (precision a) (x a) (center a) (g a)) :=
    hb.inv.smul ((hx.add (ha.smul hc)).add (ha.sqrt.smul hg))
  have hq : Measurable (fun a => approxProbeEvaluation (time a) (precision a)
      (x a) (center a) (g a)) := measurable_scoreQuery (ht.add hb.log) hpoint
  exact map _ (fun a : Ω × Euc d => (Oracle.queryScale (precision a.1))⁻¹ • a.2)
    0 0 (normalizedAsk hq) ((hb.comp measurable_fst).inv.smul measurable_snd)

end DiffusionLower.Companion.ProgramMeasurability
