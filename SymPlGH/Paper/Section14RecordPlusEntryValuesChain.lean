module

public import SymPlGH.Paper.Section14RecordPlusRunsChainEnds

/-!
# The products of the ribbons of `D⁺` (Section 14.10, Lemma 14.47; Lemma 14.37)

The ribbon of a flattened node `X` is kept by its pieces in order, each one occurrence or the ribbon of a parent seen
through a child slot, and its two ends (`Record.chainOfF`). The bijection that carries the names of the letters of `X`
from one end of a piece to the other is the same for all the letters (Lemma 14.47); it is a value of a group
`M` (the lists of the leaves with their changes of lift). From the value `step X B B'` of one step of a chain between
adjacent occurrences, the values of the ribbons are computed from the later nodes to the earlier ones
(`Record.ribbonValF`): the value of a piece is `1` at an occurrence and the value of the ribbon of the parent at a slot,
inverted when the piece is traversed reversed; the value of a ribbon is the product along its pieces, with the step at
every joint, the first applied first. `Record.prefixVal` is the value from the first end of the ribbon to the first
end of each of its pieces, and `Record.endVal` from the first end to the end of a piece where the first end of the
ribbon of a parent arrives through its slot.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) {M : Type} [Group M]
  (step : ℕ → OccBlock → OccBlock → M)

/-- **The values along the pieces of a ribbon**: from the first end of the ribbon, the value reached at the first end
and at the last end of every piece, given the value of every piece and the step at every joint (the first applied
first). `acc` is the value at the last end of the pieces before, `prev` that end. -/
def piecesVals (X : ℕ) (pv : Piece → M) (ends : Piece → OccBlock × OccBlock) :
    M → Option OccBlock → List Piece → List (M × M)
  | _, _, [] => []
  | acc, prev, p :: ps =>
      let a := match prev with
        | none => acc
        | some B => step X B (ends p).1 * acc
      (a, pv p * a) :: piecesVals X pv ends (pv p * a) (some (ends p).2) ps

/-- The value at the last end of the last piece: the value of the whole ribbon. -/
def piecesTotal (X : ℕ) (pv : Piece → M) (ends : Piece → OccBlock × OccBlock) (ps : List Piece) : M :=
  ((piecesVals step X pv ends 1 none ps).getLast?.map Prod.snd).getD 1

/-- **The value of the ribbon of a flattened node** (fuel: the later nodes still to read): the product along its
pieces, a slot reading the value of the ribbon of its parent, inverted when traversed reversed. -/
def Record.ribbonValF (r : Record) : ℕ → ℕ → M
  | 0, _ => 1
  | fuel + 1, X =>
      let pv : Piece → M := fun p => match p.src with
        | .root _ => 1
        | .slot i _ => if p.flip then (Record.ribbonValF r fuel i)⁻¹ else Record.ribbonValF r fuel i
      let ends : Piece → OccBlock × OccBlock := fun p => (Record.pieceEnds Cat K r X p).getD (⟨0, 0, 0, false⟩, ⟨0, 0, 0, false⟩)
      piecesTotal step X pv ends ((Record.chainOfF Cat K r X).map Prod.fst |>.getD [])

/-- **The value of the ribbon of a flattened node**, from its first end to its last. -/
def Record.ribbonVal (r : Record) (X : ℕ) : M := Record.ribbonValF Cat K step r (Cat.n0 r.program + 1) X

/-- **The value of a piece of the ribbon of `X`**: `1` at an occurrence; at a slot the value of the ribbon of the
parent, inverted when the piece is traversed reversed. -/
def Record.pieceVal (r : Record) (p : Piece) : M :=
  match p.src with
  | .root _ => 1
  | .slot i _ => if p.flip then (Record.ribbonVal Cat K step r i)⁻¹ else Record.ribbonVal Cat K step r i

/-- The ends of a piece of the ribbon of `X` (two placeholder blocks off the ribbon). -/
def Record.pieceEndsD (r : Record) (X : ℕ) (p : Piece) : OccBlock × OccBlock :=
  (Record.pieceEnds Cat K r X p).getD (⟨0, 0, 0, false⟩, ⟨0, 0, 0, false⟩)

/-- **The values at the ends of the pieces of the ribbon of `X`**, from its first end, in the order of the ribbon. -/
def Record.pieceVals (r : Record) (X : ℕ) : List (M × M) :=
  piecesVals step X (Record.pieceVal Cat K step r) (Record.pieceEndsD Cat K r X) 1 none
    ((Record.chainOfF Cat K r X).map Prod.fst |>.getD [])

/-- **The value from the first end of the ribbon of `X` to the first end of its piece `k`.** -/
def Record.prefixVal (r : Record) (X k : ℕ) : M := ((Record.pieceVals Cat K step r X).getD k (1, 1)).1

/-- **The value from the first end of the ribbon of `X` to the end of its piece `k` where the first end of the ribbon
of the parent of the slot arrives**: the first end of the piece, or its last end when it is traversed reversed. -/
def Record.endVal (r : Record) (X k : ℕ) : M :=
  let v := (Record.pieceVals Cat K step r X).getD k (1, 1)
  if (((Record.chainOfF Cat K r X).map Prod.fst |>.getD []).getD k ⟨.root ⟨0, 0, 0, false⟩, false⟩).flip then v.2
  else v.1

end SymPlGH.Paper.Section14Record
