module

public import SymPlGH.Evaluation.Ordinary.Record.PhysFrameEvaluation
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelledForget

/-!
# The record evaluation on the physical tables for the law of the propagation

See Lemma 17.27. The labelled references of the compiled expression carry the law of the propagation
of the labels: the label of a region is the exterior label moved by the transitions of the wires to its left. The
physical identity of the record evaluation on the physical record tables (`nonempty_evaluation_phys`) compares two
families of fibre blocks that see an atom only through its references, so the law drops out of it: forgetting the
label references (`lvalB_fibre_forget`) makes it the identity on the compiled expression with references, where the
fibre blocks of the maps with code legs at the points of the tags evaluate at the exterior label as the fibre blocks
of the family of label blocks of the atoms (`nonempty_evaluation_phys_law`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Record
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen
open SymPlGH.Evaluation.Summation SymPlGH.Evaluation.Odd.Record SymPlGH.Algorithm.BlockFrame SymPlGH.Geometry
open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Parity LabelProp CodeLegs
open Strand
open SymPlGH.Evaluation.Ordinary.Palette (RoleParity)
open scoped Matrix

namespace Ribbon

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}
  (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
