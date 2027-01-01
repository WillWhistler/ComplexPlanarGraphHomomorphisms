module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexEnds

/-!
# The occurrences in the atoms of a token (Theorem 14.10, Lemma 14.23)

The string of an item with its passage reads its node forwards or as its dual (`itemFlag`): the near side of a
crossing reads it as its dual when the crossing passes forwards, the far side when it passes the other way, a readout
leaf forwards. An atom with a stack reads a node of the program (`PAtom.port`): an old item its node by its flag, the
first half of a cup the node of its cup, the second half its dual. The occurrences of the node `q` in a list of atoms
(`atomOccs`) are the occurrences in each atom, read at its port, moved past the letters of the atoms before it.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-- **The string of an item with the passage `inv` reads its node as its dual.** -/
def itemFlag (it : RItem) (inv : Bool) : Bool :=
  match it.side with
  | some false => !inv
  | some true => inv
  | none => false

/-- **The node that an atom with a stack reads, and whether as its dual.** -/
def PAtom.port : PAtom → Option (ℕ × Bool)
  | .old it inv => some (it.node, itemFlag it inv)
  | .cupA P _ => some (P, false)
  | .cupB P _ => some (P, true)
  | _ => none

variable {Pd : PlusData} (Cat : PlusCatalogue Pd)

/-- **The occurrences of the node `q` in a list of atoms**, from the letter `off` on: those in each atom, at its port,
moved past the letters of the atoms before it. -/
def atomOccs (ws : WordProgram) (q : ℕ) : List PAtom → ℕ → List (ℕ × Bool)
  | [], _ => []
  | a :: A, off =>
    (match a.port with
      | some pb => (portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws pb.1, pb.2)).map
          fun kd => (off + kd.1, kd.2)
      | none => []) ++ atomOccs ws q A (off + a.flen Cat ws)

/-- **The node that an atom reads, and whether as its dual**: an old item its node by its flag. -/
def CAtom.port : CAtom → Option (ℕ × Bool)
  | .old it inv => some (it.node, itemFlag it inv)
  | _ => none

/-- **The occurrences of the node `q` in a list of atoms** (of a stack), from the letter `off` on. -/
def catomOccs (ws : WordProgram) (q : ℕ) : List CAtom → ℕ → List (ℕ × Bool)
  | [], _ => []
  | a :: A, off =>
    (match a.port with
      | some pb => (portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws pb.1, pb.2)).map
          fun kd => (off + kd.1, kd.2)
      | none => []) ++ catomOccs ws q A (off + a.flen Cat ws)

end SymPlGH.Paper.Section14Record
