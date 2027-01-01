module

public import SymPlGH.Paper.Section14RecordPlusLegs

/-!
# The expansion `D⁺` of a closed record (Section 14.10, 'The expansion of the closed diagram')

The expansion is written over the program of the strings of the datum: the program of the record read in the letters
of the datum (`PlusCatalogue.flat`), an empty node, a leaf for every letter of the datum, the dual of every node so
far, and for every such node and every colour letter (a colour wire of a side or its dual) the concatenations of the
node with the colour letter on either side (`plusProgram`). On it:

* the identities, cups and caps of a list of items (`idPorts`, `cupPorts`, `capPorts`);
* the crossing of a colour letter (the colour wire or its dual) with a port from its right by the table coupon of the
  crossings (`crossProgram`), and from its left by it with the string bent (`crossPinv`); a crossing with the string of a list
  of ports, one port after the other (`crossLeft`, `crossRight`); a crossing by the inverse passage is the crossing from
  the left; no colour is ever bent;
* a local tensor of the catalogue with a piece on each of its legs (`wrapOcc`): a reader on the legs that start a run,
  the identity elsewhere (`stdLeg`); a fixed tensor and a listed readout, whose outputs read forwards start runs, in
  the same way (`occSelAt`), the legs of `D⁺` selecting the label there (`stdLegS`, `Record.fwdOut`);
* the tree of a detached tree as a map from the colour wire of its root leg to its string (`treeMap`): equality
  tensors of three legs, crossings by the strings of nodes, and listed readouts with their absorbed crossings;
* every node of the expressions (`ENode.plus`): a juxtaposition, a placing of a cup, a rotation, a closing and a
  bending by their definitions in cups, caps and identities; a fixed tensor by its coupon; the map `β` of a string
  past the current of a bank by the table coupon of the transport, `Y M → N Y` (its inverse with the string bent
  round); the map `φ_ψ` by the tree, its loop from the inclusion, closed by the equality tensor of two
  legs; a fixed scalar is taken out; the identity on the string of a node is the identity on its port; the map of a rotated
  base-vector form is its snake: the cup of the bent letters, the two transports composed beside the map, the map, and
  the cap of the bent letters against the first letters of the map.

`Record.plusWithG Cat leg K r` is the expansion of the content of the plane of a closed record, with the pieces `leg`
at the legs of its local tensors; `Record.plusWith Cat starts K r` has a reader at the legs that `starts` names (the
starts of the runs), and the selection of the label at the outputs read forwards of the fixed tensors and the listed
readouts (`Record.fwdOut`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner

variable {P : PlusData} (Cat : PlusCatalogue P)

/-! ## The program of the expansion -/

instance PlusCatalogue.bankDecidable (M : ℕ) : Decidable (Cat.bank M) := Cat.bank_dec M

/-- The colour letters: the colour wire of a side (`c = false`) or its dual. -/
def PlusCatalogue.colourLetter (s c : Bool) : Letter :=
  if c then ((Cat.colour s).1, !(Cat.colour s).2) else Cat.colour s

/-- The index of a colour letter among the four. -/
def colourIndex (s c : Bool) : ℕ := 2 * s.toNat + c.toNat

variable (ws : WordProgram)

/-- The number of nodes of the flattened program. -/
def PlusCatalogue.n0 : ℕ := (Cat.flat ws).length

/-- The address of the empty node. -/
def PlusCatalogue.emptyAddr : ℕ := Cat.n0 ws

/-- The address of the leaf of a letter of the datum. -/
def PlusCatalogue.leafAddr (a : Letter) : ℕ := Cat.n0 ws + 1 + Cat.letters.idxOf a

/-- The number of nodes before the duals. -/
def PlusCatalogue.n1 : ℕ := Cat.n0 ws + 1 + Cat.letters.length

/-- The address of the dual of the node `q`. -/
def PlusCatalogue.dualAddr (q : ℕ) : ℕ := Cat.n1 ws + q

/-- The address of the concatenation of the port `(q, b)` with the colour letter `(s, c)`, after it (`after = true`)
or before it. -/
def PlusCatalogue.catAddr (q : ℕ) (b s c after : Bool) : ℕ :=
  2 * Cat.n1 ws + 16 * q + 8 * b.toNat + 2 * colourIndex s c + after.toNat

/-- The node of the port `(q, b)`: the node itself or its dual. -/
def PlusCatalogue.portNode (q : ℕ) (b : Bool) : ℕ := if b then Cat.dualAddr ws q else q

/-- The concatenations of one node with the four colour letters, on both sides, for both readings of the node. -/
def PlusCatalogue.catNodes (q : ℕ) : WordProgram :=
  [false, true].flatMap fun b => [(false, false), (false, true), (true, false), (true, true)].flatMap fun sc =>
    [WordNode.cat (Cat.leafAddr ws (Cat.colourLetter sc.1 sc.2)) (Cat.portNode ws q b),
      WordNode.cat (Cat.portNode ws q b) (Cat.leafAddr ws (Cat.colourLetter sc.1 sc.2))]

/-- The concatenations of one node with every letter of the datum, on both sides, for both readings of the node. -/
def PlusCatalogue.transNodes (q : ℕ) : WordProgram :=
  [false, true].flatMap fun b => Cat.letters.flatMap fun a =>
    [WordNode.cat (Cat.portNode ws q b) (Cat.leafAddr ws a), WordNode.cat (Cat.leafAddr ws a) (Cat.portNode ws q b)]

/-- The address of the concatenation of the port `(q, b)` with the letter `a`, before it (`after = true`: the letter
after the node) or after it. -/
def PlusCatalogue.transAddr (q : ℕ) (b : Bool) (a : Letter) (after : Bool) : ℕ :=
  18 * Cat.n1 ws + 4 * Cat.letters.length * q + 2 * Cat.letters.length * b.toNat + 2 * Cat.letters.idxOf a +
    (!after).toNat

/-- The program of the expansion before the concatenations with the letters. -/
def PlusCatalogue.plusProgram0 : WordProgram :=
  Cat.flat ws ++ [WordNode.empty] ++ Cat.letters.map (fun a => WordNode.letter a.1 a.2) ++
    (List.range (Cat.n1 ws)).map WordNode.dual ++ (List.range (Cat.n1 ws)).flatMap (Cat.catNodes ws)

/-- **The program of the expansion**. -/
def PlusCatalogue.plusProgram : WordProgram :=
  Cat.plusProgram0 ws ++ (List.range (Cat.n1 ws)).flatMap (Cat.transNodes ws)

/-! ## Ports, identities, cups, caps and crossings -/

/-- The ports of an item: the flattened node, or the leaves of the letters of a single letter. -/
def PlusCatalogue.itemPorts : Item → List (ℕ × Bool)
  | .node i b => [(Cat.flatAddr ws i, b)]
  | .wire a => (Cat.wl a).map fun l => (Cat.leafAddr ws l, false)

/-- The ports of a list of items. -/
def PlusCatalogue.ports (l : List Item) : List (ℕ × Bool) := l.flatMap (Cat.itemPorts ws)

/-- The dual of a list of ports. -/
def dualPorts (l : List (ℕ × Bool)) : List (ℕ × Bool) := l.reverse.map fun p => (p.1, !p.2)

/-- The identity on a list of ports. -/
def PlusCatalogue.idPorts : List (ℕ × Bool) → CExpr P.R.signature
  | [] => .identity (Cat.emptyAddr ws, false)
  | [p] => .identity p
  | p :: ps => .tensor (.identity p) (PlusCatalogue.idPorts ps)

/-- The cup `[] → W W^∨` of the string `W` of a list of ports, nested from the inside. -/
def PlusCatalogue.cupPorts : List (ℕ × Bool) → CExpr P.R.signature
  | [] => .identity (Cat.emptyAddr ws, false)
  | [p] => .cup p
  | p :: ps => .comp (.cup p) (.tensor (.identity p) (.tensor (PlusCatalogue.cupPorts ps) (.identity (p.1, !p.2))))

/-- The cap `W^∨ W → []` of the string `W` of a list of ports, nested from the inside. -/
def PlusCatalogue.capPorts : List (ℕ × Bool) → CExpr P.R.signature
  | [] => .identity (Cat.emptyAddr ws, false)
  | [p] => .cap p
  | p :: ps =>
      .comp (.tensor (Cat.idPorts ws (dualPorts ps)) (.tensor (.cap p) (Cat.idPorts ws ps)))
        (PlusCatalogue.capPorts ps)

/-- **The crossing** of the colour letter `(s, c)` (the colour wire of the side `s`, or its dual) from the right of one
port to its left, `Y A → A Y`, by the passage of its colour: the table coupon of the crossings. -/
def PlusCatalogue.crossProgram (s c : Bool) (p : ℕ × Bool) : CExpr P.R.signature :=
  .table Cat.crossLabel (Cat.catAddr ws p.1 p.2 s c true, false) (Cat.catAddr ws p.1 p.2 s c false, false)

/-- The leaf port of a colour letter. -/
def PlusCatalogue.colourPort (s c : Bool) : ℕ × Bool := (Cat.leafAddr ws (Cat.colourLetter s c), false)

/-- **The inverse crossing** `A Y → Y A`: the crossing of the dual string with the string bent at its two ends,
`A Y → Y Y^∨ A Y → Y A Y^∨ Y → Y A`; the colour is never bent. -/
def PlusCatalogue.crossPinv (s c : Bool) (p : ℕ × Bool) : CExpr P.R.signature :=
  .comp (.tensor (.cup p) (.tensor (.identity (Cat.colourPort ws s c)) (.identity p)))
    (.comp (.tensor (.identity p) (.tensor (Cat.crossProgram ws s c (p.1, !p.2)) (.identity p)))
      (.tensor (.identity p) (.tensor (.identity (Cat.colourPort ws s c)) (.cap p))))

/-- The crossing of the colour letter `(s, c)` from the right of one port, `Y A → A Y`. -/
def PlusCatalogue.crossLeft1 (s c : Bool) (p : ℕ × Bool) : CExpr P.R.signature := Cat.crossProgram ws s c p

/-- The crossing of the colour letter `(s, c)` from the left of one port, `A Y → Y A`. -/
def PlusCatalogue.crossRight1 (s c : Bool) (p : ℕ × Bool) : CExpr P.R.signature := Cat.crossPinv ws s c p

/-- The crossing of a colour letter from the right with the string of a list of ports given in reverse order. -/
def PlusCatalogue.crossLeftRev (s c : Bool) : List (ℕ × Bool) → CExpr P.R.signature
  | [] => .identity (Cat.colourPort ws s c)
  | q :: rest =>
      .comp (.tensor (Cat.idPorts ws rest.reverse) (Cat.crossLeft1 ws s c q))
        (.tensor (PlusCatalogue.crossLeftRev s c rest) (.identity q))

/-- **The crossing of a colour letter with the string of a list of ports from its right**, `Y A → A Y`, one port after
the other from the last. -/
def PlusCatalogue.crossLeft (s c : Bool) (ps : List (ℕ × Bool)) : CExpr P.R.signature :=
  Cat.crossLeftRev ws s c ps.reverse

/-- **The crossing of a colour letter with the string of a list of ports from its left**, `A Y → Y A`, one port after
the other from the first. -/
def PlusCatalogue.crossRight (s c : Bool) : List (ℕ × Bool) → CExpr P.R.signature
  | [] => .identity (Cat.colourPort ws s c)
  | p :: ps => .comp (.tensor (Cat.crossRight1 ws s c p) (Cat.idPorts ws ps))
      (.tensor (.identity p) (PlusCatalogue.crossRight s c ps))

/-! ## Local tensors with their readers -/

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

/-- The legs of a word of letters of the datum, from the leg `offset` on: the piece `lg o a` at the leg `o` with the
letter `a`. -/
def PlusCatalogue.readsAt (lg : ℕ → Letter → CExpr P.R.signature) (offset : ℕ) : Word → CExpr P.R.signature
  | [] => .identity (Cat.emptyAddr ws, false)
  | a :: rest => .tensor (lg offset a) (PlusCatalogue.readsAt lg (offset + 1) rest)

/-- **A local tensor with its legs**: the coupon `k` between the words `u` and `v` of letters of the datum, with the
piece `lg o a` on its leg `o` (the legs of the source first). -/
def PlusCatalogue.wrapOcc (lg : ℕ → Letter → CExpr P.R.signature) (k : Fin P.R.signature.coupons) (u v : Word) :
    CExpr P.R.signature :=
  .comp (Cat.readsAt ws lg 0 u) (.comp (.occ k) (Cat.readsAt ws lg u.length v))

/-- **The standard legs**: a reader on the legs that `starts` names (node, local tensor, leg), the identity
elsewhere. -/
def PlusCatalogue.stdLeg (starts : ℕ → ℕ → ℕ → Bool) (i j o : ℕ) (a : Letter) : CExpr P.R.signature :=
  if starts i j o then .read (P.X.letterOf a) else .identity (Cat.leafAddr ws a, false)

/-- The local tensor `k` at the address `(i, j)` (node `i`, local tensor `j`), if the catalogue has it. -/
def PlusCatalogue.occAt (i j : ℕ) (k : Option (Fin P.R.signature.coupons)) (u v : Word) :
    Option (CExpr P.R.signature) :=
  k.map fun k => Cat.wrapOcc ws (leg i j) k u v

/-- **A local tensor whose outputs start runs, with its legs**: a fixed tensor or a listed readout, with the pieces of
`leg` on all its legs (its outputs read forwards are where their runs start; the legs of `D⁺` select the label there,
`PlusCatalogue.stdLegS`). -/
def PlusCatalogue.occSelAt (i j : ℕ) (k : Option (Fin P.R.signature.coupons)) (u v : Word) :
    Option (CExpr P.R.signature) :=
  Cat.occAt ws leg i j k u v

/-! ## Detached trees -/

/-- The string of a list of letters of the kit in the letters of the datum. -/
def PlusCatalogue.flatW (w : Word) : Word := w.flatMap Cat.wl

/-- **The absorbed crossings of a readout leaf**: the node of a readout with `d + 1` absorbed crossings is the
concatenation `X^∨ Z X` of a node with the dual string of `X`, the string `Z` of the readout with `d` crossings, and
the string `X` of the last crossing, written `cat (cat _ Z) X`; the nodes `(X, Z)`. -/
def readoutSplit (ws : WordProgram) (p : ℕ) : Option (ℕ × ℕ) :=
  match ws.getD p .empty with
  | .cat l x =>
      match ws.getD l .empty with
      | .cat _ z => some (x, z)
      | _ => none
  | _ => none

/-- **A listed readout with `d` absorbed crossings** on the node `p`, as a map from the colour wire of its side to the
string of `p`: the crossings of the colour leg by the strings `X`, outermost first, and the listed readout. The counter
numbers the local tensors. -/
def PlusCatalogue.readoutMap (i : ℕ) (s : Bool) (k : ℕ) : ℕ → ℕ → ℕ → Option (CExpr P.R.signature)
  | 0, _, j => Cat.occSelAt ws leg i j (Cat.readout s k)
      [Cat.colourLetter s false] (Cat.wl (Cat.readoutWire s k))
  | d + 1, p, j =>
      (readoutSplit ws p).bind fun xz =>
        let X := (Cat.flatAddr ws xz.1, false)
        let Xd := (Cat.flatAddr ws xz.1, true)
        (PlusCatalogue.readoutMap i s k d xz.2 j).map fun inner =>
          .comp (.tensor (.identity (Cat.colourPort ws s false)) (.cup Xd))
            (.comp (.tensor (Cat.crossRight ws s false [Xd]) (.identity X))
              (.tensor (.identity Xd) (.tensor inner (.identity X))))

mutual
/-- **The tree of a detached tree from its root leg**, a map from the colour wire of the side `s` to the string of the
tree, with the counter of its local tensors: an equality tensor of `m ≥ 1` further legs is a chain of equality tensors
of three legs, a crossing by the string `Y` of the node `p` by the passage puts the cup `Y^∨ Y` and lets the colour
pass `Y` from its right (the subtree between `Y^∨` and `Y`), by the inverse passage it puts the cup `Y Y^∨` and lets the
colour pass `Y` from its left (the subtree between `Y` and `Y^∨`), and a readout leaf is its listed readout with its
absorbed crossings. -/
def PlusCatalogue.treeMap (i : ℕ) (s : Bool) : RTree → ℕ → Option (CExpr P.R.signature × ℕ)
  | .equality cs, j => PlusCatalogue.forestMap i s cs j
  | .crossing _ p inv c, j =>
      (PlusCatalogue.treeMap i s c j).map fun cj =>
        let Y := if inv then (Cat.flatAddr ws p, false) else (Cat.flatAddr ws p, true)
        let Yd := if inv then (Cat.flatAddr ws p, true) else (Cat.flatAddr ws p, false)
        (.comp (.tensor (.identity (Cat.colourPort ws s false)) (.cup Y))
            (.comp (.tensor (Cat.crossRight ws s false [Y]) (.identity Yd))
              (.tensor (.identity Y) (.tensor cj.1 (.identity Yd)))), cj.2)
  | .readout _ k p d, j => (Cat.readoutMap ws leg i s k d p j).map fun e => (e, j + d + 1)
  | .corner _, _ => none

/-- The further legs of an equality tensor from its leg above: one subtree is joined directly, several by equality
tensors of three legs. -/
def PlusCatalogue.forestMap (i : ℕ) (s : Bool) : RForest → ℕ → Option (CExpr P.R.signature × ℕ)
  | .nil, _ => none
  | .cons t .nil, j => PlusCatalogue.treeMap i s t j
  | .cons t rest, j =>
      (Cat.occAt ws leg i j (Cat.eqDup s) [Cat.colourLetter s false]
          [Cat.colourLetter s false, Cat.colourLetter s false]).bind fun dup =>
        (PlusCatalogue.treeMap i s t (j + 1)).bind fun tj =>
          (PlusCatalogue.forestMap i s rest tj.2).map fun rj => (.comp dup (.tensor rj.1 tj.1), rj.2)
end

/-! ## The nodes of the expressions -/

variable (K : RecordKit)

/-! ## The transport of a current past a list of ports -/

/-- Whether an item is a node of the program `ws`. -/
def itemIsNode (ws : WordProgram) : Item → Bool
  | .node i _ => decide (i < ws.length)
  | .wire _ => false

/-- The string of a list of ports. -/
def PlusCatalogue.portsWord (ps : List (ℕ × Bool)) : Word := ps.flatMap (portWordAt (Cat.plusProgram ws))

/-- **The current transported past a list of ports**, the last port first. -/
def PlusCatalogue.trF : List (ℕ × Bool) → ℕ → ℕ
  | [], M => M
  | a :: L, M => Cat.trW (portWordAt (Cat.plusProgram ws) a) (PlusCatalogue.trF L M)

/-- **The transport of a current past one port** `a`, `Y_a M → N Y_a`: the transport table of the catalogue at the
concatenations of the port with the two currents, followed by the reader of the transported current. -/
def PlusCatalogue.transB (a : ℕ × Bool) (M : ℕ) : CExpr P.R.signature :=
  .comp (.table Cat.transLabel (Cat.transAddr ws a.1 a.2 (M, false) true, false)
      (Cat.transAddr ws a.1 a.2 (Cat.trW (portWordAt (Cat.plusProgram ws) a) M, false) false, false))
    (.tensor (.read (P.X.letterOf (Cat.trW (portWordAt (Cat.plusProgram ws) a) M, false))) (.identity a))

/-- **The transport of a current past a list of ports**, `Y M → N Y`: the last port is crossed first; past no port,
the identity of the current. -/
def PlusCatalogue.transF : List (ℕ × Bool) → ℕ → CExpr P.R.signature
  | [], M => .identity (Cat.leafAddr ws (M, false), false)
  | [a], M => Cat.transB ws a M
  | a :: L, M => .comp (.tensor (.identity a) (PlusCatalogue.transF L M))
      (.tensor (Cat.transB ws a (Cat.trF ws L M)) (Cat.idPorts ws L))

/-- **The transport of a side of a rotation past the ports `D`**: past no wire the identity of the ports; at the wire
of the dual current `(N, true)` of a bank, the transport past `D` with its two current legs bent; at a wire of an
undualled bank current `(M, false)`, the transport past the dual ports between the cup and the pairing of `D`; and the
given expression `x` at every other wire, and wherever the wire of the target, `tgtWires`, is not the transported
current. -/
def PlusCatalogue.sideCore (D : List (ℕ × Bool)) (wires tgtWires : List Item) (x : CExpr P.R.signature) :
    CExpr P.R.signature :=
  match wires, tgtWires with
  | [], [] => Cat.idPorts ws D
  | [.wire a], [.wire b] =>
      match Cat.wl a with
      | [(N, true)] =>
          if (Cat.inclusion (Cat.side a) a).isSome ∧
              Cat.bank (Cat.trW (WordNode.dualWord (Cat.portsWord ws D)) N) ∧
              Cat.trF ws D (Cat.trW (WordNode.dualWord (Cat.portsWord ws D)) N) = N ∧
              Cat.wl b = [(Cat.trW (WordNode.dualWord (Cat.portsWord ws D)) N, true)] then
            let M := Cat.trW (WordNode.dualWord (Cat.portsWord ws D)) N
            .comp (.tensor (.identity (Cat.leafAddr ws (N, true), false))
                (.tensor (Cat.idPorts ws D) (.cup (Cat.leafAddr ws (M, false), false))))
              (.comp (.tensor (.identity (Cat.leafAddr ws (N, true), false))
                  (.tensor (Cat.transF ws D M) (.identity (Cat.leafAddr ws (M, true), false))))
                (.tensor (.cap (Cat.leafAddr ws (N, false), false))
                  (.tensor (Cat.idPorts ws D) (.identity (Cat.leafAddr ws (M, true), false)))))
          else x
      | [(M, false)] =>
          if Cat.bank M ∧ Cat.wl b = [(Cat.trF ws (dualPorts D) M, false)] then
            let N := (Cat.trF ws (dualPorts D) M, false)
            .comp (.tensor (Cat.cupPorts ws D) (.tensor (.identity (Cat.leafAddr ws (M, false), false))
                (Cat.idPorts ws D)))
              (.comp (.tensor (Cat.idPorts ws D) (.tensor (Cat.transF ws (dualPorts D) M) (Cat.idPorts ws D)))
                (.tensor (Cat.idPorts ws D) (.tensor (.identity (Cat.leafAddr ws N, false)) (Cat.capPorts ws D))))
          else x
      | _ => x
  | _, _ => x

/-- **The side of a rotation**: the transport past the ports `D` where they are ports of nodes (`ok`), and the given
expression otherwise. -/
def PlusCatalogue.sideE (D : List (ℕ × Bool)) (ok : Bool) (wires tgtWires : List Item)
    (x : CExpr P.R.signature) : CExpr P.R.signature :=
  if ok then Cat.sideCore ws D wires tgtWires x else x

/-- **The expansion of one node of the expressions**, given those of the earlier nodes and the items of all nodes. -/
def PlusCatalogue.nodePlus (legs : ℕ → Option (List Item × List Item)) (env : ℕ → Option (CExpr P.R.signature))
    (i : ℕ) : ENode → Option (CExpr P.R.signature)
  | .fixed t s g =>
      Cat.occSelAt ws leg i 0 (Cat.fixed t (legWord ws s) (legWord ws g))
        (Cat.flatW (legWord ws s)) (Cat.flatW (legWord ws g))
  | .fixedMap t s g =>
      Cat.occSelAt ws leg i 0 (Cat.fixed t (legWord ws s) (legWord ws g))
        (Cat.flatW (legWord ws s)) (Cat.flatW (legWord ws g))
  | .cup p => some (.cup (Cat.flatAddr ws p, false))
  | .ident p => some (.identity (Cat.flatAddr ws p, false))
  | .rotMap tR tL j k => (env tR).bind fun xR => (env tL).bind fun xL => (env j).bind fun xJ =>
      (legs tR).bind fun lR => (legs tL).bind fun lL => (legs j).bind fun lJ =>
        (splitItems ws k lJ.2).bind fun cJ =>
          (splitItems ws ((itemsWord ws lR.1).length - k) lR.1).bind fun cR =>
            (splitItems ws ((itemsWord ws lL.1).length - k) lL.1).bind fun cL =>
              (splitItems ws k lL.2).bind fun cLt => (splitItems ws k lR.2).map fun cRt =>
                let Pp := Cat.ports ws cJ.1
                let Qp := dualPorts Pp
                let G := CExpr.comp (.tensor (Cat.idPorts ws (Cat.ports ws cR.1)) (Cat.sideE ws Qp (cJ.1.all (itemIsNode ws)) cL.1 cLt.2 xL))
                  (.tensor (Cat.sideE ws Qp (cJ.1.all (itemIsNode ws)) cR.1 cRt.2 xR) (Cat.idPorts ws (Cat.ports ws cLt.2)))
                .comp (.tensor (Cat.idPorts ws (Cat.ports ws (cR.1 ++ cL.1))) (Cat.cupPorts ws Qp))
                  (.comp (.tensor G (Cat.idPorts ws Pp))
                    (.comp (.tensor (Cat.idPorts ws Qp) (.tensor xJ (Cat.idPorts ws Pp)))
                      (.tensor (Cat.capPorts ws Pp) (Cat.idPorts ws (Cat.ports ws cJ.2 ++ Pp)))))
  | .juxt a b => (env a).bind fun x => (env b).map fun y => .tensor x y
  | .mtensor a b => (env a).bind fun x => (env b).map fun y => .tensor x y
  | .placeCup p a n => (env a).bind fun x => (legs a).bind fun la => (splitItems ws n la.2).map fun c =>
      .comp x (.tensor (Cat.idPorts ws (Cat.ports ws c.1))
        (.tensor (.cup (Cat.flatAddr ws p, false)) (Cat.idPorts ws (Cat.ports ws c.2))))
  | .rotate a n => (env a).bind fun x => (legs a).bind fun la => (splitItems ws n la.2).map fun c =>
      let Y := Cat.ports ws c.1
      .comp (Cat.cupPorts ws (dualPorts Y))
        (.comp (.tensor (Cat.idPorts ws (dualPorts Y)) (.tensor x (Cat.idPorts ws Y)))
          (.tensor (Cat.capPorts ws Y) (Cat.idPorts ws (Cat.ports ws c.2 ++ Y))))
  | .close a n p => (env a).bind fun x => (legs a).bind fun la => (splitItems ws n la.2).bind fun c =>
      (splitItems ws (2 * (ws.word p).length) c.2).map fun d =>
        .comp x (.tensor (Cat.idPorts ws (Cat.ports ws c.1))
          (.tensor (.cap (Cat.flatAddr ws p, true)) (Cat.idPorts ws (Cat.ports ws d.2))))
  | .apply m a => (env a).bind fun x => (env m).map fun y => .comp x y
  | .mcomp a b => (env a).bind fun x => (env b).map fun y => .comp x y
  | .scalar _ a => env a
  | .bend a n => (env a).bind fun x => (legs a).bind fun la => (splitItems ws n la.1).map fun c =>
      let Y := Cat.ports ws c.1
      .comp (.tensor (Cat.cupPorts ws (dualPorts Y)) (Cat.idPorts ws (Cat.ports ws c.2)))
        (.tensor (Cat.idPorts ws (dualPorts Y)) x)
  | .transport p w inv =>
      let fp := Cat.flatAddr ws p
      let Y := Cat.flatW (ws.word p)
      match Cat.wl (K.wire w) with
      | [(M, false)] =>
        if Cat.bank M then
          if inv then
            let N := (Cat.trW (WordNode.dualWord Y) M, false)
            some (.comp (.tensor (.cup (fp, false)) (.tensor (.identity (Cat.leafAddr ws (M, false), false))
                (.identity (fp, false))))
              (.comp (.tensor (.identity (fp, false)) (.tensor
                  (.comp (.table Cat.transLabel
                      (Cat.transAddr ws fp true (M, false) true, false) (Cat.transAddr ws fp true N false, false))
                    (.tensor (.read (P.X.letterOf N)) (.identity (fp, true))))
                  (.identity (fp, false))))
                (.tensor (.identity (fp, false)) (.tensor (.identity (Cat.leafAddr ws N, false)) (.cap (fp, false))))))
          else
            some (.comp (.table Cat.transLabel (Cat.transAddr ws fp false (M, false) true, false)
                (Cat.transAddr ws fp false (Cat.trW Y M, false) false, false))
              (.tensor (.read (P.X.letterOf (Cat.trW Y M, false))) (.identity (fp, false))))
        else none
      | [(N, true)] =>
        let M := Cat.trW (WordNode.dualWord Y) N
        if inv = true ∧ (Cat.inclusion (Cat.side (K.wire w)) (K.wire w)).isSome ∧ Cat.bank M ∧ Cat.trW Y M = N then
          some (.comp (.tensor (.identity (Cat.leafAddr ws (N, true), false))
              (.tensor (.identity (fp, false)) (.cup (Cat.leafAddr ws (M, false), false))))
            (.comp (.tensor (.identity (Cat.leafAddr ws (N, true), false)) (.tensor
                (.comp (.table Cat.transLabel (Cat.transAddr ws fp false (M, false) true, false)
                    (Cat.transAddr ws fp false (N, false) false, false))
                  (.tensor (.read (P.X.letterOf (N, false))) (.identity (fp, false))))
                (.identity (Cat.leafAddr ws (M, true), false))))
              (.tensor (.cap (Cat.leafAddr ws (N, false), false))
                (.tensor (.identity (fp, false)) (.identity (Cat.leafAddr ws (M, true), false))))))
        else none
      | _ => none
  | .detached t w =>
      let V := K.detached t ws w
      match V.src with
      | [m] =>
        let s := Cat.side m
        (Cat.occAt ws leg i 0 (Cat.inclusion s m) (Cat.wl m)
            [Cat.colourLetter s true, Cat.colourLetter s false]).bind fun incl =>
          (Cat.occAt ws leg i 1 (Cat.eqOne s) [] [Cat.colourLetter s false]).bind fun one =>
            (Cat.treeMap ws leg i s t 2).bind fun tm =>
              (Cat.occAt ws leg i tm.2 (Cat.eqTwo s) [Cat.colourLetter s true, Cat.colourLetter s false] []).bind
                fun two => t.items.map fun l =>
                let Y := Cat.ports ws (dualItems l)
                .comp incl
                  (.comp (.tensor (.identity (Cat.colourPort ws s true))
                      (.tensor (.comp one tm.1) (.identity (Cat.colourPort ws s false))))
                    (.comp (.tensor (.identity (Cat.colourPort ws s true)) (Cat.crossLeft ws s false Y))
                      (.tensor two (Cat.idPorts ws Y))))
      | _ => none

/-- The equations of the expansion of a node, one for each kind of node. -/
theorem PlusCatalogue.nodePlus_equations :
    Nonempty (type_of% @PlusCatalogue.nodePlus.eq_def) ∧
    Nonempty (type_of% @PlusCatalogue.nodePlus.eq_1) ∧
    Nonempty (type_of% @PlusCatalogue.nodePlus.eq_2) ∧
    Nonempty (type_of% @PlusCatalogue.nodePlus.eq_3) ∧
    Nonempty (type_of% @PlusCatalogue.nodePlus.eq_4) ∧
    Nonempty (type_of% @PlusCatalogue.nodePlus.eq_5) ∧
    Nonempty (type_of% @PlusCatalogue.nodePlus.eq_6) ∧
    Nonempty (type_of% @PlusCatalogue.nodePlus.eq_7) ∧
    Nonempty (type_of% @PlusCatalogue.nodePlus.eq_8) ∧
    Nonempty (type_of% @PlusCatalogue.nodePlus.eq_9) ∧
    Nonempty (type_of% @PlusCatalogue.nodePlus.eq_10) ∧
    Nonempty (type_of% @PlusCatalogue.nodePlus.eq_11) ∧
    Nonempty (type_of% @PlusCatalogue.nodePlus.eq_12) ∧
    Nonempty (type_of% @PlusCatalogue.nodePlus.eq_13) ∧
    Nonempty (type_of% @PlusCatalogue.nodePlus.eq_14) ∧
    Nonempty (type_of% @PlusCatalogue.nodePlus.eq_15) ∧
    Nonempty (type_of% @PlusCatalogue.nodePlus.eq_16) :=
  ⟨⟨@PlusCatalogue.nodePlus.eq_def⟩, ⟨@PlusCatalogue.nodePlus.eq_1⟩, ⟨@PlusCatalogue.nodePlus.eq_2⟩, ⟨@PlusCatalogue.nodePlus.eq_3⟩, ⟨@PlusCatalogue.nodePlus.eq_4⟩, ⟨@PlusCatalogue.nodePlus.eq_5⟩, ⟨@PlusCatalogue.nodePlus.eq_6⟩, ⟨@PlusCatalogue.nodePlus.eq_7⟩, ⟨@PlusCatalogue.nodePlus.eq_8⟩, ⟨@PlusCatalogue.nodePlus.eq_9⟩, ⟨@PlusCatalogue.nodePlus.eq_10⟩, ⟨@PlusCatalogue.nodePlus.eq_11⟩, ⟨@PlusCatalogue.nodePlus.eq_12⟩, ⟨@PlusCatalogue.nodePlus.eq_13⟩, ⟨@PlusCatalogue.nodePlus.eq_14⟩, ⟨@PlusCatalogue.nodePlus.eq_15⟩, ⟨@PlusCatalogue.nodePlus.eq_16⟩⟩

/-- The expansions of all nodes of an expression list, written after those of an earlier prefix. -/
def PlusCatalogue.plusFrom (legs : ℕ → Option (List Item × List Item)) :
    ℕ → List (Option (CExpr P.R.signature)) → List ENode → List (Option (CExpr P.R.signature))
  | _, acc, [] => acc
  | i, acc, e :: rest =>
      PlusCatalogue.plusFrom legs (i + 1)
        (acc ++ [Cat.nodePlus ws leg K legs (fun j => acc.getD j none) i e]) rest

/-- The node of the content of the plane of a record: the content of its first face. -/
def Record.rootNode (r : Record) : ℕ := (r.faces.headD ([], [], 0)).2.2

/-- **The expansion `D⁺` of a record** over the program of the expansion, with the pieces `leg` at the legs of its
local tensors; the identity of the empty string where a node has no expansion. -/
def Record.plusWithG (K : RecordKit) (r : Record) : WordProgram × CExpr P.R.signature :=
  (Cat.plusProgram r.program,
    ((PlusCatalogue.plusFrom Cat r.program leg K (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).getD
      (.identity (Cat.emptyAddr r.program, false)))

/-! ## The words of the local tensors -/

/-- The node of a readout leaf after `d` absorbed crossings are peeled off. -/
def peelNode (ws : WordProgram) : ℕ → ℕ → ℕ
  | p, 0 => p
  | p, d + 1 => match readoutSplit ws p with
    | some xz => peelNode ws xz.2 d
    | none => p

mutual
/-- **The readout leaves of a tree with the numbers of their local tensors** in the expansion (numbered from `j` as
`treeMap` numbers them), and their nodes after the absorbed crossings; with the next number. -/
def RTree.readoutLegs (ws : WordProgram) : RTree → ℕ → List (ℕ × ℕ) × ℕ
  | .equality cs, j => RForest.readoutLegs ws cs j
  | .crossing _ _ _ c, j => RTree.readoutLegs ws c j
  | .readout _ _ p d, j => ([(j, peelNode ws p d)], j + d + 1)
  | .corner _, j => ([], j)

/-- The readout leaves of a forest with the numbers of their local tensors. -/
def RForest.readoutLegs (ws : WordProgram) : RForest → ℕ → List (ℕ × ℕ) × ℕ
  | .nil, j => ([], j)
  | .cons t .nil, j => RTree.readoutLegs ws t j
  | .cons t (.cons t' rest), j =>
      ((RTree.readoutLegs ws t (j + 1)).1 ++ (RForest.readoutLegs ws (.cons t' rest) (RTree.readoutLegs ws t (j + 1)).2).1,
        (RForest.readoutLegs ws (.cons t' rest) (RTree.readoutLegs ws t (j + 1)).2).2)
end

mutual
/-- **The local tensors of a tree** in the expansion of a detached tree of the side `s` (numbered from `j` as
`treeMap` numbers them), with their words: the equality tensors of three legs and the listed readouts. -/
def RTree.localWords (s : Bool) : RTree → ℕ → List (ℕ × Word × Word) × ℕ
  | .equality cs, j => RForest.localWords s cs j
  | .crossing _ _ _ c, j => RTree.localWords s c j
  | .readout _ k _ d, j => ([(j, [Cat.colourLetter s false], Cat.wl (Cat.readoutWire s k))], j + d + 1)
  | .corner _, j => ([], j)

/-- The local tensors of a forest, with their words. -/
def RForest.localWords (s : Bool) : RForest → ℕ → List (ℕ × Word × Word) × ℕ
  | .nil, j => ([], j)
  | .cons t .nil, j => RTree.localWords s t j
  | .cons t (.cons t' rest), j =>
      ((j, [Cat.colourLetter s false], [Cat.colourLetter s false, Cat.colourLetter s false]) ::
        ((RTree.localWords s t (j + 1)).1 ++
          (RForest.localWords s (.cons t' rest) (RTree.localWords s t (j + 1)).2).1),
        (RForest.localWords s (.cons t' rest) (RTree.localWords s t (j + 1)).2).2)
end

/-- **The words of the local tensor `j` of the node `i`** of the expressions, its source and its target, as the
expansion writes them. -/
def Record.legWords (r : Record) (i j : ℕ) : Option (Word × Word) :=
  match r.exprs.getD i (.cup 0) with
  | .fixed t s g | .fixedMap t s g =>
      if j = 0 ∧ (Cat.fixed t (legWord r.program s) (legWord r.program g)).isSome then
        some (Cat.flatW (legWord r.program s), Cat.flatW (legWord r.program g))
      else none
  | .detached t w =>
      match (K.detached t r.program w).src with
      | [m] =>
          if j = 0 then some (Cat.wl m, [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false])
          else if j = 1 then some ([], [Cat.colourLetter (Cat.side m) false])
          else if j = (RTree.localWords Cat (Cat.side m) t 2).2 then
            some ([Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false], [])
          else ((RTree.localWords Cat (Cat.side m) t 2).1.find? fun e => e.1 = j).map Prod.snd
      | _ => none
  | _ => none

/-- The leg `o` of a local tensor with the source `u` and the target `v` is a target leg whose letter is read
forwards. -/
def fwdOutLeg (u v : Word) (o : ℕ) : Bool :=
  decide (u.length ≤ o) && decide (o < u.length + v.length) && !((u ++ v).getD o (0, false)).2

/-- **The local tensor `j` of the node `i` carries no wire across**: the fixed tensor of a fixed node, or a listed
readout of a detached tree (its number among the readout leaves, `RTree.readoutLegs`). -/
def Record.fwdNode (r : Record) (i j : ℕ) : Bool :=
  match r.exprs.getD i (.cup 0) with
  | .detached t _ => (RTree.readoutLegs [] t 2).1.any fun jp => jp.1 == j
  | .fixed _ _ _ => true
  | .fixedMap _ _ _ => true
  | _ => false

/-- **The outputs read forwards of the local tensors that carry no wire across**: the legs `(i, j, o)` of the target
of a fixed tensor, and of a listed readout of a detached tree (its number among the readout leaves, `RTree.readoutLegs`),
whose letter is read forwards (`Record.legWords`). A run starts there, and the expansion selects its label there. -/
def Record.fwdOut (r : Record) (i j o : ℕ) : Bool :=
  Record.fwdNode r i j &&
  match Record.legWords Cat K r i j with
  | some uv => fwdOutLeg uv.1 uv.2 o
  | none => false

/-- **The legs of `D⁺`**: the selection of the label of the letter at the legs that `sel` names (the outputs read
forwards of the local tensors that carry no wire across), and elsewhere the standard legs. -/
def PlusCatalogue.stdLegS (sel starts : ℕ → ℕ → ℕ → Bool) (i j o : ℕ) (a : Letter) : CExpr P.R.signature :=
  if sel i j o then .select [P.X.letterOf a] else Cat.stdLeg ws starts i j o a

/-- **The expansion `D⁺` of a record** with readers at the legs that `starts` names, and the selection of the label
at the outputs read forwards of the fixed tensors and the listed readouts (`Record.fwdOut`). -/
def Record.plusWith (starts : ℕ → ℕ → ℕ → Bool) (K : RecordKit) (r : Record) : WordProgram × CExpr P.R.signature :=
  Record.plusWithG Cat (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) K r

end SymPlGH.Paper.Section14Record
