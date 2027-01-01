module

public import SymPlGH.Paper.Section14PlusC1TableProgram
public import SymPlGH.Paper.Section14PlusDiscFamilySafePieces
public import SymPlGH.Even.Direct.LabelledTextLiftsProgram

/-!
# The pieces of an entry of Rule 1 from its shape (proof of Lemma 14.36)

At an entry of Rule 1 of shape `s` (a member of a finite type, numbered by `c1CodeP`), the symbolic pieces are a fixed
table of the shape (`c1ShapeTable`); the pieces are those of the symbolic pieces at the index program of the local
labels and the index program of the direction relations of the holes, a piece using an index past the cutoff dropped
(`c1PiecesP`, `c1PiecesP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct
open SymPlGH.Record.Direct.CompileProg (NB)
open SymPlGH.Evaluation.Summation (FramePiece framePieceBits frameDefBits)

variable {C : Type} [Fintype C] {I : Type} {eI : BitEncoding I} (sP : Program I C eI (finTypeBits C))

/-- The number of a shape. -/
def c1CodeP : Program I ℕ eI NB :=
  (ofFiniteDomain (finTypeBits C) NB fun s => ((Fintype.equivFin C s : Fin _) : ℕ)).comp sP

theorem c1CodeP_run (x : I) : (c1CodeP sP).run x = (Fintype.equivFin C (sP.run x) : ℕ) := by
  simp [c1CodeP]

/-- A function of the shapes as a table of the numbers of the shapes. -/
def c1ShapeTable {α : Type} (f : C → α) : List α :=
  (List.finRange (Fintype.card C)).map fun i => f ((Fintype.equivFin C).symm i)

theorem c1ShapeTable_getD {α : Type} (f : C → α) (d : α) (s : C) :
    (c1ShapeTable f).getD (Fintype.equivFin C s : ℕ) d = f s := by
  unfold c1ShapeTable
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_finRange]
  simp

variable (cutP : Program I ℕ eI NB) (F : C → List C1SymPiece) (lP : Program (ℕ × I) ℕ (prodBitEncoding NB eI) NB)
  (dP : Program ((ℕ × ℕ × ℕ) × I) ℕ (prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB NB)) eI) NB)

/-- **The pieces of an entry of Rule 1**: the pieces of the symbolic pieces of its shape at the index programs of the
local labels and of the direction relations, a piece using an index past the cutoff dropped. -/
def c1PiecesP : Program I (Option (List FramePiece)) eI (optionBitEncoding frameDefBits) :=
  safeC1PiecesP cutP (c1TableP (c1CodeP sP) (Fintype.card C) (fun i => (c1ShapeTable F).getD i []) lP dP)

theorem c1PiecesP_run (x : I) :
    (c1PiecesP sP cutP F lP dP).run x =
      some (safeC1Pieces (cutP.run x)
        ((F (sP.run x)).map (c1SymPiece (fun l => lP.run (l, x)) (fun d => dP.run (d, x))))) := by
  rw [c1PiecesP, safeC1PiecesP_run, c1TableP_run _ _ _ _ _ x (by rw [c1CodeP_run]; exact (Fintype.equivFin C _).isLt),
    c1CodeP_run, c1ShapeTable_getD]
  rfl

end SymPlGH.Paper.Section14Record
