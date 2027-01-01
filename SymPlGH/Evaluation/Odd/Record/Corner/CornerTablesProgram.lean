module

public import SymPlGH.Evaluation.Odd.Record.Corner.CornerTables
public import SymPlGH.Evaluation.Odd.Record.PhaseAssemblyRead

/-!
# The program of the compressed corner tables (statement)

See Section 15.

`CornerTablesProgram` is the statement of the compression of Steps 1–3 at the record: one program which,
from the tree input of a gated shaped input read at every position, prints two basis tuples `s_x`,
`s_y` of its word of pieces `U` (as lists of naturals) at which the two products of block spinors of
the realization condition do not vanish (when they do not vanish identically), and the compressed corner tables
(`CornerTablesAt`) for a class map `cls` over the letters of `U` refining the indices of `s_x` and `s_y`,
a corner projection `D` of `cls` (`D.ω` the class average of the graded place permutations), the cut
tree and cup densities, and the block components `1_α M_0`, `M_0 = (D u)(D Π v)^*` on the physical word
with `Π` the projection onto the selected pieces, for the central idempotents `1_α` of the blocks of `e R`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Odd.Phase (PhysTreeInput physTreeInputBits)
open RecordDatum
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {V : VerificationData R laws} {P : PhaseRecipe R laws} {E : TreeEncoding P}

/-- The block component `1_α M_0` with `M_0 = (D u)(D Π v)^*` on the physical word of the word of pieces
`U` over the word of a shaped input: the tree state `u` and the cap system `v^*` carried along
`U.map base = x.word`, the cap system read on the selected pieces (after the projection `Π` onto them, the
identity of `T` in Lemma 15.24), the action of the corner projection `D` on both sides, cut by the central
element `z`. -/
def cornerBlockComponent (x : ShapedInput R) (U : List (Fin V.pieces)) (hU : U.map V.base = x.word)
    (D : V.NMor [] U) (z : R.Reg → L.K) : R.OMap (U.map V.base) (U.map V.base) :=
  ocut R z (ocomp laws (act laws V.pass U D.1)
    (ocomp laws (ocomp laws (ocast R rfl hU.symm (termOf R laws x.tree x.treeLabels))
      (ocomp laws (ocast R hU.symm rfl (termOf R laws x.caps x.capLabels))
        (pieceProj laws V.reader V.comp U))) (act laws V.pass U D.1)))

/-- The bit encoding of the corner tables with the two checking tuples. -/
abbrev cornerTablesBits (P : PhaseRecipe R laws) :=
  prodBitEncoding
    (prodBitEncoding
      (prodBitEncoding (listBitEncoding (listBitEncoding P.L'.toValueCodecPresentation.bitEncoding))
        (listBitEncoding (listBitEncoding P.L'.toValueCodecPresentation.bitEncoding)))
      (prodBitEncoding (listBitEncoding P.L'.toValueCodecPresentation.bitEncoding)
        (listBitEncoding P.L'.toValueCodecPresentation.bitEncoding)))
    (prodBitEncoding (listBitEncoding natBitEncoding) (listBitEncoding natBitEncoding))

/-- **The compression of Lemma 15.24 at the record** (statement): a program from the tree input
of a gated shaped input read at every position to two checking tuples and the compressed corner tables
of its word of pieces, for a class map refining the letters and the two tuples, its corner projection,
the cut densities of the tree state and the cup system, and the block components for the central
idempotents `blockIdem`. -/
def CornerTablesProgram (Rl : P.Realizes V E) {C : Type} [Fintype C] [DecidableEq C]
    {letterOf : C → Fin V.pieces} (gens : List (V.ColouredGen C letterOf)) (bs : List (C → Bool))
    {a' : ℕ} (blockIdem : Fin (a' + 1) → R.Reg → L.K) : Prop :=
  ∃ program : Program (PhysTreeInput (F := E.frame) E.T P.spinors.size)
      (((List (List P.L'.K) × List (List P.L'.K)) × (List P.L'.K × List P.L'.K)) × (List ℕ × List ℕ))
      (physTreeInputBits (F := E.frame) E.T P.spinors.size) (cornerTablesBits P),
    ∀ x : ShapedInput R, x.gate → x.IsRead →
      let U := Rl.pieceWord x
      let ψP : WordIdx V.spin U → P.L'.K := fun s =>
        listProductValue P.spinors (P.overlapInput x).1 (P.overlapInput x).2.1 (wordIdxNats s)
      let ψQ : WordIdx V.spin U → P.L'.K := fun s =>
        listProductValue P.spinors (P.overlapInput x).1 (P.overlapInput x).2.2 (wordIdxNats s)
      ∃ (sx sy : WordIdx V.spin U) (cls : Fin U.length → C) (D : V.NMor [] U)
        (yP yQ : V.NMor [] U),
        (program.run (E.raw x)).2 = (wordIdxNats sx, wordIdxNats sy) ∧
        ((∃ s, ψP s ≠ 0) → ψP sx ≠ 0) ∧ ((∃ s, ψQ s ≠ 0) → ψQ sy ≠ 0) ∧
        (∀ i, letterOf (cls i) = U.get i) ∧
        (∀ i j, cls i = cls j →
          (wordIdxNats sx)[i]? = (wordIdxNats sx)[j]? ∧ (wordIdxNats sy)[i]? = (wordIdxNats sy)[j]?) ∧
        D.ω = V.opCoords U (V.classAverageOp U cls) ∧
        act laws V.pass U yP.1 =
          V.stateDensity U (ocast R rfl (Rl.pieceWord_base x).symm (termOf R laws x.tree x.treeLabels)) ∧
        act laws V.pass U yQ.1 =
          V.costateDensity U (ocast R (Rl.pieceWord_base x).symm rfl (termOf R laws x.caps x.capLabels)) ∧
        CornerTablesAt Rl.realization gens bs U cls D (V.cornerCut D yP).1 (V.cornerCut D yQ).1
          (fun α => cornerBlockComponent x U (Rl.pieceWord_base x) D (blockIdem α)) (program.run (E.raw x)).1

end SymPlGH.Evaluation.Odd.Record
