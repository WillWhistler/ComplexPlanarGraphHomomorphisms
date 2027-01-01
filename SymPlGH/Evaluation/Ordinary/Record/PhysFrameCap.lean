module

public import SymPlGH.Evaluation.Ordinary.Record.PhysFrameReading
public import SymPlGH.Evaluation.Ordinary.Record.PhysFrameProj
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelCapMembers

/-!
# The record evaluation on the physical tables with the prefix witness

The support is built from the unit: the root is one step, and each subsequent group is one step on consecutive
letters (Lemma 17.26). The typed parity record evaluation on the physical record tables from the fibre readings
(`nonempty_evaluation_phys_reading`) with the data of the cap rule of the prefix witness for the family of fibre
readings (`capWitnessDataReadings`): the frames of the atoms with reflections, the graded frames and the pure cups,
the family configured by the reader projectors at the tags of every atom from a family of label blocks of the atoms,
the label independence of the closed values of that family with its reflected copies and with the letter cups, and
its fibre record identity at every exterior label (`nonempty_evaluation_phys_cap`). The projectors are absorbed by the
readers, and the plain roles commute with them on their sort wires, at every exterior label
(`absorb_cfgFamily_atoms`), so the record is the value of the labelled template at every exterior label.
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

/-- The period of an ordinary lift is positive. -/
instance ordinaryLift_period_neZero {q : ℕ} {Dm : Fin q → Fin q → ℂ} (Lf : SymPlGH.Assembly.OrdinaryLift Dm) :
    NeZero Lf.period :=
  ⟨Lf.toPeriodicLift.period_pos.ne'⟩

namespace Ribbon

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}
  (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
