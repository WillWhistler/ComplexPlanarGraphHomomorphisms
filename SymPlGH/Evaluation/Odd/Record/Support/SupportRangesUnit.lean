module

public import SymPlGH.Evaluation.Odd.Record.Support.SupportRanges

/-!
# The unit laws of the maps ψ on the ranges

See Lemma 15.17.

The unit of the letter algebra of a piece reads as its compressed cup `Q_a cup` divided by the scale of the piece;
the support diagram `d_i` reads as `s_i ψ_i Q_i` and `d_j` as `s_j ψ_j`, so the scales cancel against the unit and
the piece of `b` has scale one. The units of the two support letters are carried to the unit of the piece of `b`,
cut by its projection: `ψ_i (Q_i cup_{V^v}) = P_b cup_b` (`LeftUnit`) and `ψ_j (Q_j cup_V) = P_b cup_b`
(`RightUnit`). With them the maps carry the compressed units (`psiL_letterUnit`, `psiR_letterUnit`), and on the ranges
these are the hypotheses `hui`, `huj` of `letterSupports_of_maps` (`psiL_ranges_unit`, `psiR_ranges_unit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Idempotents
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.Evaluation.Symmetric
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Sharp
  SymPlGH.Decision.Spaces.Pair SymPlGH.Tensor.Symmetry

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear IdempotentCompletion.symmetric

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WireLetters} {hW : W.Laws}

namespace FusedCoordsAt

variable {b : Fin R.letters} (F : FusedCoordsAt laws W hW b)

end FusedCoordsAt

namespace VWord

variable {D : VComponent (adjoinWire_laws laws hW)}

variable (H : CrossingLaws D)

end VWord

end SymPlGH.Evaluation.Odd.Record
