module

public import SymPlGH.Evaluation.Odd.Record.InsertStepFacts
public import SymPlGH.Evaluation.Odd.Record.JuxtaposeStep
public import SymPlGH.Evaluation.Odd.Record.Cap.CapStepFacts
/-!
# Block tables keyed by the pieces with their twists

Theorem 15.20 and Lemma 15.24 (the selected piece, its block labels and old slot range over fixed
finite sets), Lemma 13.27 (the slot line moves the reader slots by the slot permutation and is the
identity on the fibre).

A key of a tree vertex at an output is the piece there with the twist accumulated on its slot line
(`treeOutputKeys`); a key of a cap at an input is its piece with its twist (`capInputKeys`). The piece
before the twist is `pieceTw t⁻¹ p` at a tree output and `pieceTw t p` at a cap input (`untwistTree`,
`untwistCap`): it is unchanged when the outputs before an inserted state are moved (`twistKeys`) or the
inputs before a cap are moved (`twistKeysCap`). A block table whose block at every key with all
entries present lies on the pieces of the key, with the coordinates of the block of the untwisted key,
is exact across twists (`twistTableExact_of_keyed`, `twistTableCapExact_of_keyed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-- The piece before the twist at a tree output: `pieceTw t⁻¹ p` at the key `(p, t)`. -/
def untwistTree (pt : Fin V.pieces × R.Perms) : Fin V.pieces := V.pieceTw pt.2⁻¹ pt.1

/-- The piece before the twist at a cap input: `pieceTw t p` at the key `(p, t)`. -/
def untwistCap (pt : Fin V.pieces × R.Perms) : Fin V.pieces := V.pieceTw pt.2 pt.1

end VerificationData

end SymPlGH.Evaluation.Odd.Record
