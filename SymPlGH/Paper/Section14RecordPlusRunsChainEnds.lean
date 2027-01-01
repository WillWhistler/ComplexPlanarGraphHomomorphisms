module

public import SymPlGH.Paper.Section14RecordPlusRunsChainSpans

/-!
# The ends of the ribbons of `D⁺` (Lemma 14.40, (R3); Lemma 14.47)

The occurrences of a node of the flattened program in `D⁺` can be exponentially many; the ribbon of a node is kept by
two of its occurrences, its ends, computed from the later nodes to the earlier ones.

* `subBlock`: the occurrence of a child inside an occurrence of its parent.
* `flatRoots`: the maximal flattened nodes inside a node of the program of the expansion, with their offsets.
* `Record.directRoots`: the occurrences of a flattened node `X` in the ports of `D⁺` that no flattened parent of `X`
  contains: the pieces of one occurrence.
* `Record.flatSlots`: the child slots of a flattened node `X`, one for each flattened parent and each place of `X`
  in it; the piece of a slot is the ribbon of the parent seen through the slot.
* `Record.chainEndsF`: the ends of the ribbon of `X`, from its pieces by splicing two pieces at a time at adjacent
  ends (`spliceChains`); `Record.chainPieces` the pieces in the order of the ribbon; `Record.chainEnds` at an original
  node.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner

/-! ## Blocks of children -/

/-- **The block of a child** at the offset `d`, of `m` letters, read reversed when `b`, inside a block of `n` letters
of its parent. -/
def subBlock (n d m : ℕ) (b : Bool) (B : OccBlock) : OccBlock :=
  ⟨B.leaf, B.port, if B.rev then B.off + n - d - m else B.off + d, B.rev != b⟩

/-- **The source of a piece of a ribbon**: one occurrence, or the ribbon of a flattened parent `i` seen through its
child slot `c` (`0`: the first part of a concatenation or the node of a dual, `1`: the second part). -/
inductive PieceSrc
  | root (B : OccBlock)
  | slot (i c : ℕ)
  deriving DecidableEq

/-- **A piece of a ribbon in the order of the ribbon**: its source and whether it is traversed reversed. -/
structure Piece where
  src : PieceSrc
  flip : Bool
  deriving DecidableEq

/-! ## The maximal flattened nodes of a port -/

/-- **The maximal flattened nodes inside the node `P`** of the program of the expansion, the nodes below `n0`, each
with its offset in the word of `P` and `true` when read reversed. -/
def flatRoots (ws : WordProgram) (n0 : ℕ) : ℕ → ℕ → List (ℕ × ℕ × Bool)
  | 0, _ => []
  | fuel + 1, P =>
      if P < n0 then [(P, 0, false)] else
      match ws.getD P .empty with
      | .cat a b => (if a < P then flatRoots ws n0 fuel a else []) ++
          (if b < P then (flatRoots ws n0 fuel b).map fun x =>
            (x.1, x.2.1 + (if a < P then (ws.word a).length else 0), x.2.2) else [])
      | .dual a => if a < P then
          (flatRoots ws n0 fuel a).map fun x => (x.1, (ws.word a).length - x.2.1 - (ws.word x.1).length, !x.2.2)
          else []
      | _ => []

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)

/-- The program of the tagged expansion. -/
abbrev Record.tws (r : Record) : WordProgram := (Record.plusTagged Cat K r).1

/-- The number of letters of the flattened node `X`. -/
abbrev Record.flen (r : Record) (X : ℕ) : ℕ := ((Record.tws Cat K r).word X).length

/-- **The occurrences of the flattened node `X` that no flattened parent contains**: in a port of a leaf of `D⁺`
whose node reaches `X` through the nodes of the expansion only (a dual, a concatenation with a letter). -/
def Record.directRoots (r : Record) (X : ℕ) : List OccBlock :=
  (leavesFrom (Record.plusTagged Cat K r).2 0).flatMap fun e => (leafPorts (Record.tws Cat K r) e.2).flatMap fun bp =>
    ((flatRoots (Record.tws Cat K r) (Cat.n0 r.program) (bp.2.1 + 1) bp.2.1).filter fun x => x.1 = X).map fun x =>
      if bp.2.2 then
        ⟨e.1, bp.1, ((Record.tws Cat K r).word bp.2.1).length - x.2.1 - Record.flen Cat K r X, !x.2.2⟩
      else ⟨e.1, bp.1, x.2.1, x.2.2⟩

/-- **The place of the child slot `c` of the flattened node `i`**: its child, offset and reversal. -/
def Record.slotOf (r : Record) (i c : ℕ) : Option (ℕ × ℕ × Bool) :=
  match (Record.tws Cat K r).getD i .empty, c with
  | .cat a _, 0 => some (a, 0, false)
  | .cat a b, 1 => some (b, if a < i then Record.flen Cat K r a else 0, false)
  | .dual a, 0 => some (a, 0, true)
  | _, _ => none

/-- **The child slots of the flattened node `X`**: the flattened parents `i` (later than `X`) and the places `c` of
`X` in them. -/
def Record.flatSlots (r : Record) (X : ℕ) : List (ℕ × ℕ) :=
  ((List.range (Cat.n0 r.program)).filter fun i => X < i).flatMap fun i =>
    ([0, 1].filter fun c => decide ((Record.slotOf Cat K r i c).map Prod.fst = some X)).map fun c => (i, c)

/-- **The witness of a step between two occurrences of `X`**, in one direction or the other (`stepData`). -/
def Record.occStepData (r : Record) (X : ℕ) (B B' : OccBlock) : Option StepData :=
  stepData (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B B'

/-- **Two occurrences of `X` are adjacent**: a step of a chain joins them, in one direction or the other. -/
def Record.occAdj (r : Record) (X : ℕ) (B B' : OccBlock) : Bool := (Record.occStepData Cat K r X B B').isSome

/-! ## Splicing -/

/-- A chain: its pieces in order, and its two ends. -/
abbrev Chain := List Piece × OccBlock × OccBlock

/-- A chain traversed the other way. -/
def Chain.rev (C : Chain) : Chain := ((C.1.map fun p => ⟨p.src, !p.flip⟩).reverse, C.2.2, C.2.1)

/-- **The splice of two chains at adjacent ends**, the first chain oriented to end at the joint. -/
def spliceTwo (adj : OccBlock → OccBlock → Bool) (C D : Chain) : Option Chain :=
  if adj C.2.2 D.2.1 then some (C.1 ++ D.1, C.2.1, D.2.2)
  else if adj C.2.2 D.2.2 then some (C.1 ++ D.rev.1, C.2.1, D.2.1)
  else if adj C.2.1 D.2.1 then some (C.rev.1 ++ D.1, C.2.2, D.2.2)
  else if adj C.2.1 D.2.2 then some (C.rev.1 ++ D.rev.1, C.2.2, D.2.1)
  else none

/-- One splice of the first chain with the first later chain that has an end adjacent to one of its ends. -/
def spliceFirst (adj : OccBlock → OccBlock → Bool) (C : Chain) : List Chain → Option (List Chain)
  | [] => none
  | D :: rest => match spliceTwo adj C D with
    | some E => some (E :: rest)
    | none => (spliceFirst adj C rest).map (D :: ·)

/-- **Greedy splicing**: splice the first chain with an adjacent one as long as there is one; then the next chain. -/
def spliceChains (adj : OccBlock → OccBlock → Bool) : ℕ → List Chain → List Chain
  | 0, cs => cs
  | _ + 1, [] => []
  | fuel + 1, C :: rest => match spliceFirst adj C rest with
    | some cs => spliceChains adj fuel cs
    | none => C :: spliceChains adj fuel rest

/-! ## The descending pass -/

/-- **The ends of the ribbon of the flattened node `X`**, with its pieces in order (fuel: the later nodes still to
read): the pieces of the direct roots of `X` and of the child slots of `X` in parents with a ribbon, spliced. -/
def Record.chainF (r : Record) : ℕ → ℕ → Option Chain
  | 0, _ => none
  | fuel + 1, X =>
      let roots : List Chain := (Record.directRoots Cat K r X).map fun B => ([⟨.root B, false⟩], B, B)
      let slots : List Chain := (Record.flatSlots Cat K r X).filterMap fun ic =>
        (Record.chainF r fuel ic.1).bind fun Ci => (Record.slotOf Cat K r ic.1 ic.2).map fun s =>
          ([⟨.slot ic.1 ic.2, false⟩],
            subBlock (Record.flen Cat K r ic.1) s.2.1 (Record.flen Cat K r X) s.2.2 Ci.2.1,
            subBlock (Record.flen Cat K r ic.1) s.2.1 (Record.flen Cat K r X) s.2.2 Ci.2.2)
      match spliceChains (Record.occAdj Cat K r X) (roots ++ slots).length (roots ++ slots) with
      | [C] => some C
      | _ => none

/-- **The chain of the flattened node `X`** (its pieces in the order of the ribbon and its two ends). -/
def Record.chainOfF (r : Record) (X : ℕ) : Option Chain := Record.chainF Cat K r (Cat.n0 r.program + 1) X

/-- **The pieces of the ribbon of the original node `q`**, in the order of the ribbon. -/
def Record.chainPieces (r : Record) (q : ℕ) : List Piece :=
  ((Record.chainOfF Cat K r (Cat.flatAddr r.program q)).map Prod.fst).getD []

/-- **The ends of the ribbon of the original node `q`** (`none` for an unused node). -/
def Record.chainEnds (r : Record) (q : ℕ) : Option (OccBlock × OccBlock) :=
  (Record.chainOfF Cat K r (Cat.flatAddr r.program q)).map Prod.snd

/-- **The ends of a piece of the ribbon of the flattened node `X`**: the occurrence of a root, or the ends of the
ribbon of the parent seen through the slot; exchanged when the piece is traversed reversed. -/
def Record.pieceEnds (r : Record) (X : ℕ) (p : Piece) : Option (OccBlock × OccBlock) :=
  let e : Option (OccBlock × OccBlock) := match p.src with
    | .root B => some (B, B)
    | .slot i c => (Record.chainOfF Cat K r i).bind fun Ci => (Record.slotOf Cat K r i c).map
        fun (s : ℕ × ℕ × Bool) =>
        (subBlock (Record.flen Cat K r i) s.2.1 (Record.flen Cat K r X) s.2.2 Ci.2.1,
          subBlock (Record.flen Cat K r i) s.2.1 (Record.flen Cat K r X) s.2.2 Ci.2.2)
  e.map fun ends => if p.flip then (ends.2, ends.1) else ends

end SymPlGH.Paper.Section14Record
