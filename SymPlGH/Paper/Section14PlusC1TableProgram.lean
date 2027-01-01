module

public import SymPlGH.Evaluation.Summation.FrameDefs
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListAttachRetained
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FramedListCons
public import SymPlGH.Complexity.Structured.OptionSome
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# The pieces of a key of Rule 1 from a finite table (proof of Lemma 14.36)

The pieces of a key of Rule 1 are a finite list indexed by the good local labels and directions; read symbolically,
with the code of the local label and, for every hole, its number, its station and its direction, they form a list of
pairs `(l, [(j, b, κ)])`. At a finite family of shapes this list is a fixed table of the code of the shape. One program
reads the code of the shape of an input, looks up the symbolic list in the table, and prints, for every pair, the piece
with no sign coordinates whose relations are the index of the local label and the indices of the directions
(`c1TableP`, `c1TableP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Summation

set_option quotPrecheck false
set_option hygiene false
local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "D3" => prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)
local notation "SE" => prodBitEncoding natBitEncoding (listBitEncoding D3)

/-- A symbolic piece of a key of Rule 1: the code of the local label and, for every hole, its number, its station and
its direction. -/
abbrev C1SymPiece := ℕ × List (ℕ × ℕ × ℕ)

/-- The piece of a symbolic piece at the index maps of the local labels and of the directions. -/
def c1SymPiece (idxL : ℕ → ℕ) (idxD : ℕ × ℕ × ℕ → ℕ) (s : C1SymPiece) : FramePiece :=
  ([], idxL s.1 :: s.2.map idxD)

variable {I : Type} {eI : BitEncoding I}

/-- The piece of a symbolic piece, with the index programs of the local labels and of the directions. -/
def c1SymPieceP (lP : Program (ℕ × I) ℕ (prodBitEncoding NB eI) NB)
    (dP : Program ((ℕ × ℕ × ℕ) × I) ℕ (prodBitEncoding D3 eI) NB) :
    Program (C1SymPiece × I) FramePiece (prodBitEncoding SE eI) framePieceBits :=
  let fst : Program (C1SymPiece × I) ℕ (prodBitEncoding SE eI) NB :=
    lP.comp (((projectFirst NB (listBitEncoding D3)).comp (projectFirst SE eI)).fanout (projectSecond SE eI))
  let rest : Program (C1SymPiece × I) (List ℕ) (prodBitEncoding SE eI) NL :=
    (mapFramedList dP).comp ((attachRetainedToFramedList D3 eI).comp
      (((projectSecond NB (listBitEncoding D3)).comp (projectFirst SE eI)).fanout (projectSecond SE eI)))
  (constant (prodBitEncoding SE eI) NL []).fanout ((consFramedList NB).comp (fst.fanout rest))

@[simp] theorem c1SymPieceP_run (lP : Program (ℕ × I) ℕ (prodBitEncoding NB eI) NB)
    (dP : Program ((ℕ × ℕ × ℕ) × I) ℕ (prodBitEncoding D3 eI) NB) (s : C1SymPiece) (x : I) :
    (c1SymPieceP lP dP).run (s, x) =
      c1SymPiece (fun l => lP.run (l, x)) (fun d => dP.run (d, x)) s := by
  simp [c1SymPieceP, c1SymPiece]

/-- The table of the symbolic pieces at the codes of shapes below `n`. -/
def c1Table (n : ℕ) (F : ℕ → List C1SymPiece) : List (List C1SymPiece) := (List.range n).map F

/-- **The pieces of a key of Rule 1 from a finite table**: the code of the shape of the input, the symbolic pieces of
the table at it, and their pieces at the index programs. -/
def c1TableP (sP : Program I ℕ eI NB) (n : ℕ) (F : ℕ → List C1SymPiece)
    (lP : Program (ℕ × I) ℕ (prodBitEncoding NB eI) NB)
    (dP : Program ((ℕ × ℕ × ℕ) × I) ℕ (prodBitEncoding D3 eI) NB) :
    Program I (Option (List FramePiece)) eI (optionBitEncoding frameDefBits) :=
  let symP : Program I (List C1SymPiece) eI (listBitEncoding SE) :=
    (selectFramedListGetD (listBitEncoding SE) []).comp
      (sP.fanout (constant eI (listBitEncoding (listBitEncoding SE)) (c1Table n F)))
  (optionSome frameDefBits).comp ((mapFramedList (c1SymPieceP lP dP)).comp
    ((attachRetainedToFramedList SE eI).comp (symP.fanout (Program.identity eI))))

/-- **The run of the table program**: at an input whose code of shape lies below `n`, the pieces of the symbolic
pieces of the table at that code. -/
theorem c1TableP_run (sP : Program I ℕ eI NB) (n : ℕ) (F : ℕ → List C1SymPiece)
    (lP : Program (ℕ × I) ℕ (prodBitEncoding NB eI) NB)
    (dP : Program ((ℕ × ℕ × ℕ) × I) ℕ (prodBitEncoding D3 eI) NB) (x : I) (hx : sP.run x < n) :
    (c1TableP sP n F lP dP).run x =
      some ((F (sP.run x)).map (c1SymPiece (fun l => lP.run (l, x)) (fun d => dP.run (d, x)))) := by
  simp [c1TableP, c1Table, hx, List.map_map, Function.comp_def]

end SymPlGH.Paper.Section14Record
