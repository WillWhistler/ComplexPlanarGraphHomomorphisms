module

public import SymPlGH.Paper.Section14PlusDiscRotExt
public import SymPlGH.Paper.Section14PlusDiscFamilyRotEntries
public import SymPlGH.Paper.Section14PlusWrapItem
public import SymPlGH.Paper.Section14CompositeDetachedDisc

/-!
# The letters of the expansion of a detached tree at the disc of the tree (Section 14.10, Lemma 14.47)

The expansion of a detached tree on the wire `m` (`PlusCatalogue.nodePlus`, 'Trees') is
`incl ; (1_{A^∨} ⊗ (one ; φ) ⊗ 1_A) ; (1_{A^∨} ⊗ χ_Y) ; (two ⊗ 1_Y)`, its disc (`detachedDisc`) the last local tensor
`topPiece` (with `incl`, `one` and `two`) followed by the disc of the tree. Every letter of the expansion off the colour
wires is taken to a letter of the term of the disc (`detNodeImg`), given by the path of a part of the term, an offset of
leaves from the first leaf of that part and the letter there:

* the letters of `incl`, `one` and `two` go to the same letters inside `topPiece`;
* the letters of a listed readout go to the same letters of the readout inside its local tensor (`readCapPiece`), those
  of an equality tensor of three legs to the same letters inside its local tensor (`dupCupPiece`);
* at a crossing of the branch by the string `Y`, whose disc is the wraps by the blocks of `Y`, a letter of `Y` in the
  block `b` at the place `j` goes, up to the arm of the crossing into the subtree, to the letter `2 j` of the cup of the
  wrap `b`; from there on to the letter `j` of the left identity of that wrap (`detCrossImg`);
* the letters of the crossing `χ_Y` and of `1_Y` at the end go where the letter of the target of `φ` at their place goes
  (`detFrontImg`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- A letter of the term of the disc: the path of a part, the offset of leaves from its first leaf, the letter. -/
abbrev DImg := List Step × ℕ × ℕ

/-! ## The crossings of the colour letter with a string of ports -/

/-- **The letter number in the string of the ports at a letter of the crossing of a colour letter from the right**
(`PlusCatalogue.crossLeftRev`), its leaves from `o`; none at the colour letter. -/
def crossLeftIdx (s c : Bool) : List (ℕ × Bool) → ℕ → ℕ × ℕ → Option ℕ
  | [], _, _ => none
  | q :: rest, o, x =>
      let L1 := leafCount (Cat.idPorts ws rest.reverse)
      let L2 := leafCount (PlusCatalogue.crossLeftRev Cat ws s c rest)
      let nq := (portWordAt (Cat.plusProgram ws) q).length
      let base := (portLens (Cat.plusProgram ws) rest.reverse).sum
      if x.1 < o then none
      else if x.1 < o + L1 then identsLetter (portLens (Cat.plusProgram ws) rest.reverse) (x.1 - o) x.2
      else if x.1 = o + L1 then
        (if x.2 < nq then some (base + x.2)
        else if nq + 2 ≤ x.2 ∧ x.2 < 2 * nq + 2 then some (base + (x.2 - (nq + 2))) else none)
      else if x.1 < o + L1 + 1 + L2 then crossLeftIdx s c rest (o + L1 + 1) x
      else if x.1 = o + L1 + 1 + L2 then (if x.2 < nq then some (base + x.2) else none)
      else none

/-! ## The crossing of the branch by a string -/

/-- **The strand of a letter of `crossRight` of one port** of `n` letters, its leaves from `o`: the letter `u` of the
port whose run the letter lies on, none at the colour letter. -/
def crossRightStrand (n o : ℕ) (x : ℕ × ℕ) : Option ℕ :=
  if x.1 < o then none
  else
    let a := x.1 - o
    if a = 0 ∨ a = 2 ∨ a = 3 ∨ a = 5 ∨ a = 6 ∨ a = 8 ∨ a = 10 then (if x.2 < n then some x.2 else none)
    else if a = 4 then
      (if x.2 < n then some (n - 1 - x.2) else if n + 2 ≤ x.2 ∧ x.2 < 2 * n + 2 then some (2 * n + 1 - x.2) else none)
    else none

/-- The letter counts of the blocks of a string. -/
def blockLens (rs : List (ℕ × Bool)) : List ℕ := rs.map fun r => (Cat.pws ws [(Cat.flatAddr ws r.1, r.2)]).length

/-- The leaves of the cup and of the crossings of the wrap by a block, and of the dual identity after them: the
offset of the left identity of the wrap from the first leaf of its cup. -/
def wrapLeftOff (s : Bool) (r : ℕ × Bool) : ℕ :=
  leafCount (Cat.cupPorts ws (leafPorts Cat ws (Cat.pws ws [(Cat.flatAddr ws r.1, r.2)]))) +
    leafCount (flatten Cat ws (chiTerm Cat ws s [(Cat.flatAddr ws r.1, r.2)])) +
    leafCount (Cat.idPorts ws (leafPorts Cat ws (WordNode.dualWord (Cat.pws ws [(Cat.flatAddr ws r.1, r.2)]))))

/-- **The letter of the disc of the letter `u` of a string crossing the branch** with the blocks `rs`, the disc of the
wraps at the path `pre`: before the arm into the subtree (`after = false`) the cup letter of its block, after it the
letter of the left identity of its block. -/
def crossBlockImg (s : Bool) (rs : List (ℕ × Bool)) (pre : List Step) (after : Bool) (u : ℕ) : Option DImg :=
  let bj := lensSplit (blockLens Cat ws rs) u
  if bj.1 < rs.length then
    some (pre ++ p36WrapSteps bj.1 ++ [Step.compL, Step.tens_r],
      (if after then wrapLeftOff Cat ws s (rs.getD bj.1 (0, false)) + bj.2 else 2 * bj.2), 0)
  else none

/-- **The letters of the expansion of a crossing of the branch by the port `Y`** (its leaves from `o`: the identity of
the colour, the cup of `Y`, `crossRight` of `Y`, the identity of `Y^∨`, the identity of `Y`, the subtree with `nc`
leaves, the identity of `Y^∨`), the wraps by the blocks `rs` at the path `pre`; `inner` reads the subtree. -/
def detCrossImg (s : Bool) (Y : ℕ × Bool) (rs : List (ℕ × Bool)) (pre : List Step) (o nc : ℕ)
    (inner : ℕ × ℕ → Option DImg) (x : ℕ × ℕ) : Option DImg :=
  let n := (portWordAt (Cat.plusProgram ws) Y).length
  if x.1 = o + 1 then (if x.2 < n then crossBlockImg Cat ws s rs pre false x.2 else none)
  else if o + 2 ≤ x.1 ∧ x.1 < o + 14 then (crossRightStrand n (o + 2) x).bind (crossBlockImg Cat ws s rs pre false)
  else if x.1 = o + 14 then (if x.2 < n then crossBlockImg Cat ws s rs pre false (n - 1 - x.2) else none)
  else if x.1 = o + 15 then (if x.2 < n then crossBlockImg Cat ws s rs pre true x.2 else none)
  else if o + 16 ≤ x.1 ∧ x.1 < o + 16 + nc then inner x
  else if x.1 = o + 16 + nc then (if x.2 < n then crossBlockImg Cat ws s rs pre false (n - 1 - x.2) else none)
  else none

variable (tl leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

/-- **The letters of a listed readout with `d` absorbed crossings** (`PlusCatalogue.readoutMap`, its leaves from `o`)
at the disc of the readout (`detRead`) at the path `pre`. -/
def detReadImg (i : ℕ) (s : Bool) (k : ℕ) : ℕ → ℕ → ℕ → ℕ → List ℕ → List Step → ℕ × ℕ → Option DImg
  | 0, p, j, o, _, pre, x =>
      match Cat.readoutMap ws tl i s k 0 p j with
      | some e => if o ≤ x.1 ∧ x.1 < o + leafCount e then some (pre ++ [Step.compL], 1 + (x.1 - o), x.2) else none
      | none => none
  | d + 1, p, j, o, G, pre, x =>
      match readoutSplit ws p with
      | some xz =>
          let rs := refsCut Cat ws (xz.1 + 1) xz.1 true
            (wrapCuts (oflat Cat ws xz.1 true).length (oflat Cat ws xz.2 true).length G)
          detCrossImg Cat ws s (Cat.flatAddr ws xz.1, true) rs pre o
            (((Cat.readoutMap ws tl i s k d xz.2 j).map leafCount).getD 0)
            (detReadImg i s k d xz.2 j (o + 16) (innerGaps (oflat Cat ws xz.1 true).length G)
              (pre ++ p36WrapSteps rs.length)) x
      | none => none

mutual
/-- **The letters of the expansion of a subtree** (`PlusCatalogue.treeMap`, its leaves from `o`, the counter `j`) at
the disc of the subtree (`detTree`, a cup to be placed at each of the positions `G` of its front) at the path `pre`. -/
def detTreeImg (i : ℕ) (s : Bool) : RTree → ℕ → ℕ → List ℕ → List Step → ℕ × ℕ → Option DImg
  | .equality cs, j, o, G, pre, x => detForestImg i s cs j o G pre x
  | .crossing _ p inv c, j, o, G, pre, x =>
      let rs := refsCut Cat ws (p + 1) p (!inv)
        (wrapCuts (oflat Cat ws p (!inv)).length (dualItemsLen Cat ws c.items) G)
      detCrossImg Cat ws s (Cat.flatAddr ws p, !inv) rs pre o
        (((Cat.treeMap ws tl i s c j).map fun cj => leafCount cj.1).getD 0)
        (detTreeImg i s c j (o + 16) (innerGaps (oflat Cat ws p (!inv)).length G) (pre ++ p36WrapSteps rs.length)) x
  | .readout _ k p d, j, o, G, pre, x => detReadImg Cat ws tl i s k d p j o G pre x
  | .corner _, _, _, _, _, _ => none

/-- The letters of the expansion of the further subtrees at an equality tensor (`PlusCatalogue.forestMap`) at their
disc (`detForest`): the equality tensor of three legs inside its local tensor, then the further subtrees and the
first. -/
def detForestImg (i : ℕ) (s : Bool) : RForest → ℕ → ℕ → List ℕ → List Step → ℕ × ℕ → Option DImg
  | .nil, _, _, _, _, _ => none
  | .cons t .nil, j, o, G, pre, x => detTreeImg i s t j o G pre x
  | .cons t rest, j, o, G, pre, x =>
      let jt := ((Cat.treeMap ws tl i s t (j + 1)).map Prod.snd).getD 0
      let nr := ((Cat.forestMap ws tl i s rest jt).map fun rj => leafCount rj.1).getD 0
      if o ≤ x.1 ∧ x.1 < o + 6 then some (pre ++ [Step.compL, Step.tens_r, Step.tens_l], x.1 - o, x.2)
      else if o + 6 ≤ x.1 ∧ x.1 < o + 6 + nr then detForestImg i s rest jt (o + 6) G (pre ++ [Step.compR, Step.tens_l]) x
      else detTreeImg i s t (j + 1) (o + 6 + nr) (innerGaps (dualItemsLen Cat ws rest.items) G)
        (pre ++ [Step.compR, Step.tens_r, Step.tens_l]) x
end

/-- **The letter of the disc of the letter of the target of the tree at the place `g`.** -/
def detFrontImg (i : ℕ) (s : Bool) (t : RTree) (o : ℕ) (G : List ℕ) (g : ℕ) : Option DImg :=
  match Cat.treeMap ws tl i s t 2 with
  | some tm => ((runTgt (Cat.plusProgram ws) tm.1 o)[g]?).bind fun y => detTreeImg Cat ws tl i s t 2 o G
      [Step.compR, Step.tens_l] y.1
  | none => none

/-- **The letters of the expansion of a detached tree on the wire `m`** (its leaves from `o`) at its disc
(`detachedDisc`, a cup to be placed at each of the positions `G` of its front). -/
def detNodeImg (i : ℕ) (m : Letter) (t : RTree) (G : List ℕ) (Y : List (ℕ × Bool)) (o : ℕ) (x : ℕ × ℕ) :
    Option DImg :=
  let s := Cat.side m
  let oT := o + (Cat.wl m).length + 10
  let nT := ((Cat.treeMap ws tl i s t 2).map fun tm => leafCount tm.1).getD 0
  let oC := oT + nT + 2
  let nC := leafCount (Cat.crossLeft ws s false Y)
  let oW := oC + nC
  if x.1 < o then none
  else if x.1 < oT then some ([Step.compL], x.1 - o, x.2)
  else if x.1 < oT + nT then detTreeImg Cat ws tl i s t 2 oT G [Step.compR, Step.tens_l] x
  else if x.1 < oC then none
  else if x.1 < oW then (crossLeftIdx Cat ws s false Y.reverse oC x).bind (detFrontImg Cat ws tl i s t oT G)
  else if x.1 < oW + 5 then some ([Step.compL], (Cat.wl m).length + 13 + (x.1 - oW), x.2)
  else (if oW + 5 ≤ x.1 then identsLetter (portLens (Cat.plusProgram ws) Y) (x.1 - (oW + 5)) x.2 else none).bind
    (detFrontImg Cat ws tl i s t oT G)

end SymPlGH.Paper.Section14Composite
