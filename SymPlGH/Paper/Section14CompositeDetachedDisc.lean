module

public import SymPlGH.Paper.Section14CompositeExpansion

/-!
# The disc of a detached tree (Section 14.10, Lemma 14.43, 'Trees')

In the tree of a map `φ_ψ` the disc of a subtree contains the subtree and the part of the loop that passes the wires
of the subtree; its port is the dual colour, the branch and the loop, `A^∨ A A`, and its front the auxiliary wires
of the subtree beyond the loop.

* a string that crosses the branch is a wrap (C2) round the disc of the subtree below (`crossWrap`), crossing the
  loop and the branch (`crossPiece`) and the dual colour (`crossDualPiece`, the colour passing from the right with
  its two colour legs bent);
* an equality tensor is (C1): the equality tensor with the cup of the colour between its two further legs, the
  segment of the loop between two neighbouring subtrees (`dupCupPiece`), followed by the discs of the subtrees;
* a listed readout with `d + 1` absorbed crossings is the wrap by the dual of the string of its last crossing round
  the readout with `d` crossings; with none it is (C1), its local tensor the readout with the loop passing its string
  followed by the cap of the dual colour with the loop (`readCapPiece`), its front the string of the readout
  (`readDisc0`);
* at the top the inclusion of the displacement wire, the equality tensor of one leg and the equality tensor of two
  legs bent round by the cup of the colour form the last local tensor (C1) (`topPiece`), after which the port is
  the displacement wire (`detachedDisc`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- The port of the disc of a subtree: the dual colour, the branch and the loop. -/
def detPort (s : Bool) : Word := [Cat.colourLetter s true, Cat.colourLetter s false, Cat.colourLetter s false]

/-- **The colour passing a string from its left**, `A Y → Y A`, for the string of a list of ports. -/
def crossPiece (s : Bool) (ps : List (ℕ × Bool)) : Piece P :=
  ⟨.crossing, Cat.crossRight ws s false ps, Cat.colourLetter s false :: Cat.pws ws ps,
    Cat.pws ws ps ++ [Cat.colourLetter s false]⟩

/-- **The dual colour passing a string from its left**, `A^∨ Y → Y A^∨`: the colour passing it from its right with
its two colour legs bent. -/
def crossDualExpr (s : Bool) (ps : List (ℕ × Bool)) : CExpr P.R.signature :=
  .comp (.tensor (.identity (Cat.colourPort ws s true)) (.tensor (Cat.idPorts ws ps) (.cup (Cat.colourPort ws s false))))
    (.comp (.tensor (.identity (Cat.colourPort ws s true))
        (.tensor (Cat.crossLeft ws s false ps) (.identity (Cat.colourPort ws s true))))
      (.tensor (.cap (Cat.colourPort ws s false)) (.tensor (Cat.idPorts ws ps) (.identity (Cat.colourPort ws s true)))))

/-- The dual colour passing a string from its left, as a part. -/
def crossDualPiece (s : Bool) (ps : List (ℕ × Bool)) : Piece P :=
  ⟨.crossing, crossDualExpr Cat ws s ps, Cat.colourLetter s true :: Cat.pws ws ps,
    Cat.pws ws ps ++ [Cat.colourLetter s true]⟩

/-- The crossings of a string with the port `A^∨ A A`: the loop, then the branch, then the dual colour. -/
def chiTerm (s : Bool) (ps : List (ℕ × Bool)) : Term Letter (Piece P) :=
  .comp (.tensor (.ident [Cat.colourLetter s true, Cat.colourLetter s false]) (.atom (crossPiece Cat ws s ps)))
    (.comp (.tensor (.ident [Cat.colourLetter s true]) (.tensor (.atom (crossPiece Cat ws s ps))
        (.ident [Cat.colourLetter s false])))
      (.tensor (.atom (crossDualPiece Cat ws s ps)) (.ident [Cat.colourLetter s false, Cat.colourLetter s false])))

/-- **A string crossing the branch** (C2): the wrap by the string of the ports `ps` round the disc of the subtree. -/
def crossWrap (s : Bool) (ps : List (ℕ × Bool)) (D : Disc Letter (Piece P)) : Disc Letter (Piece P) :=
  .wrap (detPort Cat s) (Cat.pws ws ps) (chiTerm Cat ws s ps) D

/-- The equality tensor with the cup of the colour between its two further legs, `A → A A A^∨ A`. -/
def dupCupPiece (s : Bool) (dup : CExpr P.R.signature) : Piece P :=
  ⟨.local, .comp dup (.tensor (.identity (Cat.colourPort ws s false))
      (.tensor (.cup (Cat.colourPort ws s false)) (.identity (Cat.colourPort ws s false)))),
    [Cat.colourLetter s false],
    [Cat.colourLetter s false, Cat.colourLetter s false, Cat.colourLetter s true, Cat.colourLetter s false]⟩

/-- **An equality tensor of the tree** (C1): the equality tensor with the cup between its legs beside the dual colour
and the loop, followed by the discs of the further subtrees and of the first. -/
def eqDisc (s : Bool) (dup : CExpr P.R.signature) (Dr Dt : Disc Letter (Piece P)) : Disc Letter (Piece P) :=
  .local (detPort Cat s) (some (.tensor (.ident [Cat.colourLetter s true])
      (.tensor (.atom (dupCupPiece Cat ws s dup)) (.ident [Cat.colourLetter s false]))))
    (.disc Dr (.disc Dt .nil))

/-- The readout with the loop passing its string, `A A → A Y`. -/
def readPiece (s : Bool) (k p : ℕ) (e : CExpr P.R.signature) : Piece P :=
  ⟨.local, .comp (.tensor e (.identity (Cat.colourPort ws s false)))
      (Cat.crossLeft ws s false [(Cat.flatAddr ws p, true)]),
    [Cat.colourLetter s false, Cat.colourLetter s false], Cat.colourLetter s false :: Cat.wl (Cat.readoutWire s k)⟩

/-- The pairing of the dual colour with the colour. -/
def colourCapPiece (s : Bool) : Piece P :=
  ⟨.pairing, .cap (Cat.colourPort ws s false), [Cat.colourLetter s true, Cat.colourLetter s false], []⟩

/-- **The readout with the loop passing its string, then the cap of the dual colour with the loop**, `A^∨ A A → Y`:
the local tensor of a listed readout without absorbed crossings. -/
def readCapPiece (s : Bool) (k p : ℕ) (e : CExpr P.R.signature) : Piece P :=
  ⟨.local, .comp (.tensor (.identity (Cat.colourPort ws s true)) (readPiece Cat ws s k p e).expr)
      (.tensor (.cap (Cat.colourPort ws s false)) (.identity (Cat.flatAddr ws p, true))),
    detPort Cat s, Cat.wl (Cat.readoutWire s k)⟩

/-- **A listed readout without absorbed crossings** (C1): the readout with the loop passing its string, then the cap of
the dual colour with the loop, as the local tensor; its front is the string of the readout. -/
def readDisc0 (s : Bool) (k p : ℕ) (e : CExpr P.R.signature) : Disc Letter (Piece P) :=
  .local (detPort Cat s) (some (.atom (readCapPiece Cat ws s k p e))) (.leg (Cat.wl (Cat.readoutWire s k)) .nil)

/-- The string of the letters of the datum of a node of the program, or of its dual. -/
def oflat (q : ℕ) (b : Bool) : Word :=
  if b then WordNode.dualWord (Cat.flatW (ws.word q)) else Cat.flatW (ws.word q)

/-- **The references of the blocks of the string of a node** cut at the given positions of its string of letters of
the datum (counted from its start): a node is kept whole where no position falls strictly inside it; a concatenation
is cut at the boundary of its two parts (the dual of a concatenation is the dual of the second part, then of the
first), a dual node is its node with the orientation flipped. The references are nodes of the program, so that the
string is never spelled out. -/
def refsCut : ℕ → ℕ → Bool → List ℕ → List (ℕ × Bool)
  | 0, q, b, _ => [(q, b)]
  | f + 1, q, b, cuts =>
      if cuts.any (fun c => decide (0 < c ∧ c < (oflat Cat ws q b).length)) then
        match ws.getD q .empty with
        | .cat x y =>
            if b then
              refsCut f y true (cuts.filter fun c => decide (c < (oflat Cat ws y true).length)) ++
                refsCut f x true ((cuts.filter fun c => decide ((oflat Cat ws y true).length < c)).map
                  (· - (oflat Cat ws y true).length))
            else
              refsCut f x false (cuts.filter fun c => decide (c < (oflat Cat ws x false).length)) ++
                refsCut f y false ((cuts.filter fun c => decide ((oflat Cat ws x false).length < c)).map
                  (· - (oflat Cat ws x false).length))
        | .dual x => refsCut f x (!b) cuts
        | _ => [(q, b)]
      else [(q, b)]

/-- **The wraps by the blocks of a string**, the first block outermost. -/
def crossWraps (s : Bool) (rs : List (ℕ × Bool)) (D : Disc Letter (Piece P)) : Disc Letter (Piece P) :=
  rs.foldr (fun r D => crossWrap Cat ws s [(Cat.flatAddr ws r.1, r.2)] D) D

/-- The positions in the front `X F X^∨` of a wrap that fall in the front of the disc inside, from its start. -/
def innerGaps (m : ℕ) (G : List ℕ) : List ℕ := (G.filter fun c => decide (m ≤ c)).map (· - m)

/-- **The cuts of the string `X` of a wrap** for the positions in the front `X F X^∨`: those strictly inside `X`, and
those strictly inside `X^∨` reflected into `X`. -/
def wrapCuts (m n : ℕ) (G : List ℕ) : List ℕ :=
  (G.filter fun c => decide (0 < c ∧ c < m)) ++
    ((G.filter fun c => decide (m + n < c ∧ c < 2 * m + n)).map fun c => 2 * m + n - c)

/-- The length of the string of the dual items of a tree. -/
def dualItemsLen (o : Option (List Item)) : ℕ := (o.map fun l => (Cat.pws ws (Cat.ports ws (dualItems l))).length).getD 0

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

/-- **A listed readout with `d` absorbed crossings**: with `d + 1` the wraps by the blocks of the dual of the string of
the last crossing round the readout with `d`, the string cut at the requested positions `G` of the front; the counter of
the local tensors is that of the readout. -/
def detRead (i : ℕ) (s : Bool) (k : ℕ) : ℕ → ℕ → ℕ → List ℕ → Option (Disc Letter (Piece P))
  | 0, p, j, _ => (Cat.occSelAt ws leg i j (Cat.readout s k) [Cat.colourLetter s false] (Cat.wl (Cat.readoutWire s k))).map
      fun e => readDisc0 Cat ws s k p e
  | d + 1, p, j, G => (readoutSplit ws p).bind fun xz =>
      (detRead i s k d xz.2 j (innerGaps (oflat Cat ws xz.1 true).length G)).map fun D =>
        crossWraps Cat ws s (refsCut Cat ws (xz.1 + 1) xz.1 true
          (wrapCuts (oflat Cat ws xz.1 true).length (oflat Cat ws xz.2 true).length G)) D

mutual
/-- **The disc of a subtree** of a detached tree of the side `s`, with the counter of its local tensors (as
`PlusCatalogue.treeMap`), a cup to be placed at each of the positions `G` of its front: a string that crosses the
branch is cut into blocks at the requested positions and their reflections. -/
def detTree (i : ℕ) (s : Bool) : RTree → ℕ → List ℕ → Option (Disc Letter (Piece P) × ℕ)
  | .equality cs, j, G => detForest i s cs j G
  | .crossing _ p inv c, j, G =>
      (detTree i s c j (innerGaps (oflat Cat ws p (!inv)).length G)).map fun dc =>
        (crossWraps Cat ws s (refsCut Cat ws (p + 1) p (!inv)
          (wrapCuts (oflat Cat ws p (!inv)).length (dualItemsLen Cat ws c.items) G)) dc.1, dc.2)
  | .readout _ k p d, j, G => (detRead Cat ws leg i s k d p j G).map fun D => (D, j + d + 1)
  | .corner _, _, _ => none

/-- The disc of the further subtrees at an equality tensor: one subtree is its disc, several are joined by
equality tensors of three legs. -/
def detForest (i : ℕ) (s : Bool) : RForest → ℕ → List ℕ → Option (Disc Letter (Piece P) × ℕ)
  | .nil, _, _ => none
  | .cons t .nil, j, G => detTree i s t j G
  | .cons t rest, j, G =>
      (Cat.occAt ws leg i j (Cat.eqDup s) [Cat.colourLetter s false]
          [Cat.colourLetter s false, Cat.colourLetter s false]).bind fun dup =>
        (detTree i s t (j + 1) (innerGaps (dualItemsLen Cat ws rest.items) G)).bind fun tj =>
          (detForest i s rest tj.2 G).map fun rj => (eqDisc Cat ws s dup rj.1 tj.1, rj.2)
end

/-- **The last local tensor of a detached tree**: the inclusion of the wire into `A^∨ A`, the equality tensor of one
leg on the branch, and the equality tensor of two legs bent round by the cup of the colour, `m → A^∨ A A`. -/
def topPiece (s : Bool) (U : Word) (incl one two : CExpr P.R.signature) : Piece P :=
  ⟨.local, .comp incl (.comp (.tensor (.identity (Cat.colourPort ws s true))
      (.tensor one (.identity (Cat.colourPort ws s false))))
    (.tensor (.comp (.tensor (.identity (Cat.colourPort ws s true)) (.cup (Cat.colourPort ws s false)))
        (.tensor two (.identity (Cat.colourPort ws s true))))
      (.tensor (.identity (Cat.colourPort ws s false)) (.identity (Cat.colourPort ws s false))))),
    U, detPort Cat s⟩

/-- **The disc of a detached tree** on the wire `m` (C1): the last local tensor, then the disc of the tree, a cup to be
placed at each of the positions `G` of its front. -/
def detachedDisc (i : ℕ) (m : Letter) (t : RTree) (G : List ℕ) : Option (Disc Letter (Piece P)) :=
  let s := Cat.side m
  (Cat.occAt ws leg i 0 (Cat.inclusion s m) (Cat.wl m) [Cat.colourLetter s true, Cat.colourLetter s false]).bind
    fun incl => (Cat.occAt ws leg i 1 (Cat.eqOne s) [] [Cat.colourLetter s false]).bind fun one =>
      (detTree Cat ws leg i s t 2 G).bind fun dt =>
        (Cat.occAt ws leg i dt.2 (Cat.eqTwo s) [Cat.colourLetter s true, Cat.colourLetter s false] []).map fun two =>
          .local (Cat.wl m) (some (.atom (topPiece Cat ws s (Cat.wl m) incl one two))) (.disc dt.1 .nil)

end SymPlGH.Paper.Section14Composite
