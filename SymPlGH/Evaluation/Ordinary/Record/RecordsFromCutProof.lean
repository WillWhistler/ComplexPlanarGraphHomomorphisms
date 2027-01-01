module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutAssemblyProof

/-!
# The records input of the frontier from the inputs at the cut

See Lemma 17.27.

A presentation of the normal form with an odd moment has a reference residue (`exists_refResidue`); when it has record
tags with the inputs at the cut, the records assembly at the cut gives it a typed record evaluation. So the records
input of the frontier follows from the inputs at the cut when the coherent matrix-unit gauges exist and the assembly
holds on blocks of type Q and on balanced blocks of type M with odd matrix units (`recordsFromCut_of_gauge`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open PlanarCounting.Statement SymPlGH.GHStatement

/-- **The records input of the frontier from the inputs at the cut** (Lemma 17.27): with coherent matrix-unit gauges
(`Ribbon.CutGaugeMExists`), the assembly on blocks of type Q (`Ribbon.CutAssemblyQExists`) and on balanced blocks of
type M with odd matrix units (`Ribbon.CutAssemblyOddExists`), every presentation whose normal forms have record tags
with the inputs at the cut has a typed record evaluation (`Ribbon.cutAssemblyStatement_of_gauge`). -/
theorem recordsFromCut_of_gauge (hM : Ribbon.CutGaugeMExists) (hQ : Ribbon.CutAssemblyQExists)
    (hO : Ribbon.CutAssemblyOddExists) : RecordsFromCut := by
  intro hT q P L hs hd hrow hord hfrt hodd
  let Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y) :=
    L
  obtain ⟨r₀, hr₀, hrh₀, hW₀⟩ := exists_refResidue Lf hodd
  have : NeZero Lf.period := ⟨Lf.toPeriodicLift.period_pos.ne'⟩
  obtain ⟨T, ⟨I⟩⟩ := hT P Lf hd hs hfrt hr₀ hrh₀ hW₀ hrow hord
  exact Ribbon.cutAssemblyStatement_of_gauge hM hQ hO T I

end SymPlGH.Evaluation.Ordinary.TypedRecord
