module

public import SymPlGH.Evaluation.Ordinary.Record.PhysFrameLaw
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreReadings

/-!
# The record evaluation on the physical tables from the fibre readings

See Section 17. On the physical record tables, the numerical family of the record
evaluation is the family of fibre readings of the code (`readingFamily`), with finitely many rays at every arity, and
the record at every input is a fibre reading (`nonempty_evaluation_phys_reading`): by the record identity of the
labelled template it is the labelled evaluation of the strand matrices of the atoms of the compiled expression at the
exterior label, and the labelled relation (E) of the atoms, read along the forgetting of the label references
(`AtomRelL.comap`), makes this evaluation a fibre reading at the exterior label (`value_mem_of_relL`).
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
