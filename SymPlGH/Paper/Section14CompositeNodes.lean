module

public import SymPlGH.Paper.Section14CompositeExpansion
public import SymPlGH.Paper.Section14CompositeDetachedDisc
public import SymPlGH.Paper.Section14CompositeInsertBlocks
public import SymPlGH.Paper.Section14RecordPlusValueItems
public import SymPlGH.Paper.Section14CompositeRotationDisc

/-!
# The family of discs of the nodes of the expressions (Section 14.10, Lemma 14.43, the proof)

For every node of the expressions of a record the construction of the printed proof of Lemma 14.43 gives
its parts in the expansion (`NodeParts`): the disc of the node (`disc`), the discs and legs that it puts
into a construction (C1) when it is the map applied after a local tensor (`body`; an identity is a leg, a
tensor product of maps the discs and legs of both), and the local tensor in its port when it is applied
first (`port`; a box, a base vector, a fixed map, an identity, the identity with a cup beside it).

* a box of the entrance, a base vector and a fixed map: (C1) with `m = 0`, the local tensor with its legs
  in the front;
* the cup of a node: the disc of the bend;
* a juxtaposition of two contents and a tensor product of two maps: (C1) without local tensor, `m = 2`;
* a cup placed at given items: the cups of the blocks of its string, nested, pushed into the family
  (`Disc.insertCups`, `A cup in a front`);
* a rotation by `Y`: the wraps (C2) by the factors of `Y^∨`, from the innermost outwards, then the pairing
  (C3) of `Y^∨` with the first part of the front;
* a closing: the pairing (C3);
* a bending of the first source letters of a map into the front: (C1), the cup of the dual of those letters beside
  the identity in its port, the dual letters a leg in the front before the disc of the map;
* a map applied to a node, a composite of two maps: (C1), the local tensor in its port being the first;
* a fixed scalar times a node: the node;
* a map `φ_ψ` of a detached tree: the disc of the tree (`detachedDisc`), its last local tensor the inclusion of the
  wire with the two equality tensors of the loop;
* the map of a rotated form: the inclusions of the wires of its sides, the wraps by the ports of `Y^∨` crossing their
  colour wires, the adjoints of the inclusions, the disc of the map of the form, and the pairing (`rotMapDisc`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

variable {W A : Type}

/-- The discs and legs of one construction (C1) followed by those of another. -/
def Body.append : Body W A → Body W A → Body W A
  | .nil, b => b
  | .disc d r, b => .disc d (r.append b)
  | .leg w r, b => .leg w (r.append b)

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **The parts of a node in the family of discs.** -/
structure NodeParts (P : PlusData) where
  disc : Option (Disc Letter (Piece P))
  body : Option (Body Letter (Piece P))
  port : Option (Term Letter (Piece P))

/-- The letters of the datum of a list of items. -/
def discLetters (l : List Item) : Word := Cat.pws ws (Cat.ports ws l)

/-- **The wraps of a content by the duals of the factors of a list of items**, from the innermost outwards. -/
def wrapItems : Disc Letter (Piece P) → List Item → Disc Letter (Piece P)
  | Δ, [] => Δ
  | Δ, it :: rest =>
      wrapItems (.wrap [] (WordNode.dualWord (discLetters Cat ws [it])) (.ident (WordNode.dualWord (discLetters Cat ws [it]))) Δ)
        rest

/-- A local tensor as a part. -/
def localPiece (x : CExpr P.R.signature) (U V : Word) : Piece P := ⟨.local, x, U, V⟩

/-- The parts of a local tensor: (C1) with `m = 0`, its legs in the front. -/
def localParts (x : CExpr P.R.signature) (U V : Word) : NodeParts P :=
  let a := localPiece x U V
  ⟨some (.local U (some (.atom a)) (.leg V .nil)), some (.disc (.local U (some (.atom a)) (.leg V .nil)) .nil),
    some (.atom a)⟩

/-- The parts of a disc that is no local tensor in a port. -/
def discParts (d : Disc Letter (Piece P)) : NodeParts P := ⟨some d, some (.disc d .nil), none⟩

/-- **A local tensor followed by a cup placed at `n` in its target**: one local tensor, the local tensor followed by the
identities beside the cup of `X`. -/
def cupPiece (a : Piece P) (n : ℕ) (X : Word) : Piece P :=
  ⟨.local, .comp a.expr (.tensor (Cat.idPorts ws (leafPorts Cat ws (a.tgt.take n)))
      (.tensor (Cat.cupPorts ws (leafPorts Cat ws X)) (Cat.idPorts ws (leafPorts Cat ws (a.tgt.drop n))))),
    a.src, a.tgt.take n ++ ((X ++ WordNode.dualWord X) ++ a.tgt.drop n)⟩

/-- The local tensor in its port of an identity with a cup placed at `n`. -/
def portCup (t : Term Letter (Piece P)) (n : ℕ) (X : Word) : Option (Term Letter (Piece P)) :=
  match t with
  | .ident w => some (.tensor (.ident (w.take n)) (.tensor (.atom ((plusKinds Cat ws).cup X)) (.ident (w.drop n))))
  | _ => none

/-- **A composite of two nodes**, the local tensor of the first in its port followed by the discs and legs of the
second (C1). -/
def compParts (na nm : NodeParts P) : NodeParts P :=
  match na.port, nm.body with
  | some l, some b => if 0 < l.atoms then discParts (.local (l.src (plusKinds Cat ws)) (some l) b)
      else ⟨none, none, none⟩
  | _, _ => ⟨none, none, none⟩

/-- **A cup can be placed in the front of a disc at every gap of a list of items.** -/
def GapsOK (Δ : Disc Letter (Piece P)) (T : List Item) : Prop :=
  ∀ c₁ c₂, T = c₁ ++ c₂ → Δ.Placeable (plusKinds Cat ws) (discLetters Cat ws c₁).length

open Classical in
/-- **A disc followed by a regrouping of its front**: the disc of the first node is kept when the second is a
juxtaposition of identities (its local tensor in its port has no part) and a cup can be placed in that disc at every gap
of the target items of the second; otherwise the composite of the two nodes. -/
noncomputable def regroupParts (na nb : NodeParts P) (T : Option (List Item)) : NodeParts P :=
  match na.disc, nb.port, T with
  | some Δ, some t, some T => if t.atoms = 0 ∧ GapsOK Cat ws Δ T then discParts Δ else compParts Cat ws na nb
  | _, _, _ => compParts Cat ws na nb

/-- **The blocks of the string of a node for a cup placed in a front** (Section 14.10, 'A cup in a front'): the string
cut at the requested offsets `h` and at their mirror images `|X| - h`, the blocks being nodes of the program. -/
def cupBlocks (p : ℕ) (G : List ℕ) : List Word :=
  (refsCut Cat ws (p + 1) p false (wrapCuts (Cat.flatW (ws.word p)).length 0
    (G ++ G.map ((Cat.flatW (ws.word p)).length + ·)))).map fun r => oflat Cat ws r.1 r.2

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

/-- **The parts of one node of the expressions**, given those of the earlier nodes and the items of all nodes. -/
noncomputable def nodeParts (K : RecordKit) (legs : ℕ → Option (List Item × List Item)) (G : List ℕ)
    (env : ℕ → NodeParts P) (i : ℕ) : ENode → NodeParts P
  | .fixed t s g =>
      match Cat.occSelAt ws leg i 0 (Cat.fixed t (legWord ws s) (legWord ws g))
          (Cat.flatW (legWord ws s)) (Cat.flatW (legWord ws g)) with
      | some x => localParts x (Cat.flatW (legWord ws s)) (Cat.flatW (legWord ws g))
      | none => ⟨none, none, none⟩
  | .fixedMap t s g =>
      match Cat.occSelAt ws leg i 0 (Cat.fixed t (legWord ws s) (legWord ws g))
          (Cat.flatW (legWord ws s)) (Cat.flatW (legWord ws g)) with
      | some x => localParts x (Cat.flatW (legWord ws s)) (Cat.flatW (legWord ws g))
      | none => ⟨none, none, none⟩
  | .cup p =>
      let X := Cat.flatW (ws.word p)
      ⟨some (.bend X), some (.disc (.bend X) .nil), some (.atom ((plusKinds Cat ws).cup X))⟩
  | .ident p => ⟨none, some (.leg (Cat.flatW (ws.word p)) .nil), some (.ident (Cat.flatW (ws.word p)))⟩
  | .juxt a b =>
      ⟨(env a).disc.bind fun da => (env b).disc.map fun db =>
          .local (da.port ++ (db.port ++ [])) none (.disc da (.disc db .nil)),
        (env a).body.bind fun ba => (env b).body.map fun bb => ba.append bb,
        none⟩
  | .mtensor a b =>
      ⟨(env a).disc.bind fun da => (env b).disc.map fun db =>
          .local (da.port ++ (db.port ++ [])) none (.disc da (.disc db .nil)),
        (env a).body.bind fun ba => (env b).body.map fun bb => ba.append bb,
        (env a).port.bind fun pa => (env b).port.map fun pb => .tensor pa pb⟩
  | .placeCup p a n =>
      match (legs a).bind fun la => splitItems ws n la.2 with
      | some c =>
          let pos := (discLetters Cat ws c.1).length
          let X := Cat.flatW (ws.word p)
          ⟨(env a).disc.map fun da => da.insertCups (plusKinds Cat ws) pos (cupBlocks Cat ws p G),
            (env a).disc.map fun da => .disc (da.insertCups (plusKinds Cat ws) pos (cupBlocks Cat ws p G)) .nil,
            (env a).port.bind fun t => portCup Cat ws t pos X⟩
      | none => ⟨none, none, none⟩
  | .rotate a k =>
      match (env a).disc, (legs a).bind fun la => splitItems ws k la.2 with
      | some da, some c =>
          let Y := discLetters Cat ws c.1
          let pp : Piece P := ⟨.pairing, Cat.capPorts ws (leafPorts Cat ws Y), WordNode.dualWord Y ++ Y, []⟩
          discParts (.pairing (wrapItems Cat ws da c.1) [] (WordNode.dualWord Y) (discLetters Cat ws c.2 ++ Y) pp)
      | _, _ => ⟨none, none, none⟩
  | .close a n p =>
      match (env a).disc, (legs a).bind fun la => (splitItems ws n la.2).bind fun c =>
          (splitItems ws (2 * (ws.word p).length) c.2).map fun d => (c, d) with
      | some da, some cd =>
          let Y := Cat.flatW (ws.word p)
          let pp : Piece P := ⟨.pairing, .cap (Cat.flatAddr ws p, true), Y ++ WordNode.dualWord Y, []⟩
          discParts (.pairing da (discLetters Cat ws cd.1.1) Y (discLetters Cat ws cd.2.2) pp)
      | _, _ => ⟨none, none, none⟩
  | .apply m a => compParts Cat ws (env a) (env m)
  | .mcomp a b => regroupParts Cat ws (env a) (env b) ((legs b).map Prod.snd)
  | .scalar _ a => env a
  | .bend a n =>
      match (env a).disc, (legs a).bind fun la => splitItems ws n la.1 with
      | some da, some c =>
          let X := discLetters Cat ws (dualItems c.1)
          let Z := discLetters Cat ws c.2
          discParts (.local Z (some (.tensor (.atom ((plusKinds Cat ws).cup X)) (.ident Z))) (.leg X (.disc da .nil)))
      | _, _ => ⟨none, none, none⟩
  | .detached t w =>
      match (K.detached t ws w).src with
      | [m] =>
          match detachedDisc Cat ws leg i m t G with
          | some Δ => discParts Δ
          | none => ⟨none, none, none⟩
      | _ => ⟨none, none, none⟩
  | .rotMap tR tL j k =>
      match rotMapDisc Cat ws leg K legs (env j).disc i tR tL j k with
      | some Δ => discParts Δ
      | none => ⟨none, none, none⟩
  | _ => ⟨none, none, none⟩

/-- The positions, in letters of the datum, of the gaps between the items of the target of the node `j`. -/
def Record.itemGaps (K : RecordKit) (r : Record) (j : ℕ) : List ℕ :=
  match r.exprLegs K j with
  | some (_, T) => (List.range (T.length + 1)).map fun n => (discLetters Cat r.program (T.take n)).length
  | none => []

/-- The gaps of the targets of both nodes of every composite of the expressions. -/
def Record.gapBase (K : RecordKit) (r : Record) : List ℕ :=
  (List.range r.exprs.length).flatMap fun b' =>
    match (r.exprs[b']? : Option ENode) with
    | some (ENode.mcomp a b) => Record.itemGaps Cat K r a ++ Record.itemGaps Cat K r b
    | _ => []

/-- **The gaps to be kept open in the fronts of the detached trees** (Section 14.10, 'A cup in a front'): the
positions, in letters of the datum, of the gaps between the items of the targets of both nodes of every composite,
and each of them moved by the difference of two of them, so that a gap is kept open also where earlier cups moved
it. -/
def Record.gapPlan (K : RecordKit) (r : Record) : List ℕ :=
  Record.gapBase Cat K r ++ (Record.gapBase Cat K r).flatMap fun a => (Record.gapBase Cat K r).flatMap fun b =>
    (Record.gapBase Cat K r).map fun c => a + (b - c)

/-- The parts of all nodes of an expression list, written after those of an earlier prefix. -/
noncomputable def partsFrom (K : RecordKit) (legs : ℕ → Option (List Item × List Item)) (G : List ℕ) :
    ℕ → List (NodeParts P) → List ENode → List (NodeParts P)
  | _, acc, [] => acc
  | i, acc, e :: rest =>
      partsFrom K legs G (i + 1) (acc ++ [nodeParts Cat ws leg K legs G (fun j => acc.getD j ⟨none, none, none⟩) i e]) rest

/-- **The disc of the node `i`** of the expressions of a record. -/
noncomputable def Record.discAt (K : RecordKit) (r : Record) (i : ℕ) : Option (Disc Letter (Piece P)) :=
  ((partsFrom Cat r.program leg K (r.exprLegs K) (Record.gapPlan Cat K r) 0 [] r.exprs).getD i ⟨none, none, none⟩).disc

end SymPlGH.Paper.Section14Composite
