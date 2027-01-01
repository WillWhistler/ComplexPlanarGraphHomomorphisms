module

public import SymPlGH.Paper.Section14RecordPlusRunsChainSplice

/-!
# The paths of the ribbons of `D⁺` (Lemma 14.40, (R3); Lemma 14.47)

The chain of a flattened node `X` (`Record.chainOfF`) keeps its pieces and its two ends only; the path of occurrences
that it stands for is read off its pieces: a root is one occurrence, a slot is the path of the parent seen through the
slot (`Record.pieceBase`, `Record.pathOf`).

* `PlusCatalogue.FlatTops`: the shape of the flattened program that the descending pass reads: every address of a
  node is a flattened node, an address of positive length is the address of a node of the program, and a flattened node
  of positive length that is no such address has at most one child slot in a later flattened node.
* `Record.ChainSpec`: the chain is a path of adjacent occurrences through every occurrence of `X`, once each, with
  the ends of its pieces and a step between consecutive pieces.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner

/-! ## The shape of the flattened program -/

/-- **The child at the slot `c` of the node `i`** of a program: the first (`0`) or second (`1`) part of a
concatenation, the node of a dual (`0`). -/
def childAt (w : WordProgram) (i c : ℕ) : Option ℕ :=
  match w.getD i .empty, c with
  | .cat a _, 0 => some a
  | .cat _ b, 1 => some b
  | .dual a, 0 => some a
  | _, _ => none

variable {P : PlusData} (Cat : PlusCatalogue P)

/-- **The shape of the flattened program of `ws`**: every address of a node is a flattened node; an address of positive
length is the address of a node of `ws`; a flattened node of positive length that is the address of no node is the
child of at most one slot of a later flattened node. -/
def PlusCatalogue.FlatTops (ws : WordProgram) : Prop :=
  (∀ i, Cat.flatAddr ws i < (Cat.flat ws).length) ∧
  (∀ i, 0 < ((Cat.flat ws).word (Cat.flatAddr ws i)).length → i < ws.length) ∧
  ∀ X, 0 < ((Cat.flat ws).word X).length → (∀ i, Cat.flatAddr ws i ≠ X) →
    ∀ i c i' c', X < i → i < (Cat.flat ws).length → X < i' → i' < (Cat.flat ws).length →
      childAt (Cat.flat ws) i c = some X → childAt (Cat.flat ws) i' c' = some X → i = i' ∧ c = c'

variable (K : RecordKit) (r : Record)

/-! ## The paths of the chains -/

/-- **The path of the chain of `X`** (fuel: the later nodes still to read): the paths of its pieces in order. -/
def Record.pathF : ℕ → ℕ → List OccBlock
  | 0, _ => []
  | fuel + 1, X => ((Record.chainF Cat K r (fuel + 1) X).map fun C => C.1.flatMap fun p =>
      let l : List OccBlock := match p.src with
        | .root B => [B]
        | .slot i c => match Record.slotOf Cat K r i c with
          | some s => (Record.pathF fuel i).map
              (subBlock (Record.flen Cat K r i) s.2.1 (Record.flen Cat K r X) s.2.2)
          | none => []
      if p.flip then l.reverse else l).getD []

/-- **The path of occurrences of the chain of the flattened node `X`.** -/
def Record.pathOf (X : ℕ) : List OccBlock := Record.pathF Cat K r (Cat.n0 r.program + 1) X

/-- **The path of the source of a piece of the chain of `X`**: one occurrence, or the path of the parent seen through
the slot. -/
def Record.pieceBase (X : ℕ) : PieceSrc → List OccBlock
  | .root B => [B]
  | .slot i c => match Record.slotOf Cat K r i c with
    | some s => (Record.pathOf Cat K r i).map (subBlock (Record.flen Cat K r i) s.2.1 (Record.flen Cat K r X) s.2.2)
    | none => []

/-- **The chain `C` of the flattened node `X` is its ribbon**: a path of adjacent occurrences from its first end to its
second, through every occurrence of `X` exactly once; each piece has its ends at the ends of its path, and the second
end of a piece and the first end of the next are adjacent occurrences. -/
structure Record.ChainSpec (X : ℕ) (C : Chain) : Prop where
  path : ChainOK (Record.occAdj Cat K r X) (Record.pieceBase Cat K r X) C
  nodup : (chainPath (Record.pieceBase Cat K r X) C).Nodup
  cover : ∀ B, OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B ↔
    B ∈ chainPath (Record.pieceBase Cat K r X) C
  ends : ∀ p ∈ C.1, ∃ e : OccBlock × OccBlock, Record.pieceEnds Cat K r X p = some e ∧
    (piecePath (Record.pieceBase Cat K r X) p).head? = some e.1 ∧
    (piecePath (Record.pieceBase Cat K r X) p).getLast? = some e.2
  joints : ∀ k (hk : k + 1 < C.1.length), ∃ e e' : OccBlock × OccBlock,
    Record.pieceEnds Cat K r X C.1[k] = some e ∧ Record.pieceEnds Cat K r X C.1[k + 1] = some e' ∧
    OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X e.2 ∧
    OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X e'.1 ∧
    (Record.occStepData Cat K r X e.2 e'.1).isSome

end SymPlGH.Paper.Section14Record
