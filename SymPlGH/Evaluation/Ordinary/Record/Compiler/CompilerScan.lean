module

public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerLayers
public import SymPlGH.Geometry.PlaneTreeData

/-!
# The compiled groups of a plane tree code

Lemmas 17.8 and 17.9 and Theorem 17.23;
Lemma 17.24 (routing).

From the walk of a plane tree code (`SymPlGH.Geometry.PlaneTreeCode`: steps `(0, e)` down,
`(1, _)` up, `(2, e)` leg of the off-tree edge `e`) this file computes, as list functions:

* the vertex of every position of the walk (`walkVertices`), the index of a leg among the legs
  of its vertex (`legIndex`), the number of legs and the degree of a vertex;
* the pairing of odd legs inside a vertex (`sigmaN`: the parent leg with the first leg, then
  consecutive legs; at the root consecutive legs from the first), completed on the field legs in
  walk order, the edge mate (`tauN`), and the orientation (`outN`, least elements of the orbits
  of `ρ = τ σ`, see `CompilerOrient`);
* the weight line of every vertex (`vertexLine`) and the position at which it is consumed
  (`vertexKey`), the lines in consumption order (`consumedLines`);
* the groups of the compiled expression (`compiledGroups`): the collected neutral blocks of the
  lines (a parameter `collect`), the line swaps into reversed consumption order (`sortSwaps`),
  the scan of the walk (`scanStep`) and the caps in the cap order.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Geometry

variable {N : ℕ} {W : Type}

/-! ## The walk -/

/-- The vertex before every step, vertices numbered in the order they are entered (the root
is `0`). -/
def walkVerticesAux : List ℕ → ℕ → List WalkStep → List ℕ
  | _, _, [] => []
  | stack, next, s :: rest =>
      stack.headD 0 :: match s.1 with
        | 0 => walkVerticesAux (next :: stack) (next + 1) rest
        | 1 => walkVerticesAux stack.tail next rest
        | _ => walkVerticesAux stack next rest

/-- The vertex before every step of the walk. -/
def walkVertices (steps : List WalkStep) : List ℕ := walkVerticesAux [0] 1 steps

section Walk

variable (steps : List WalkStep)

/-- The tag of a position. -/
def tagAt (k : ℕ) : ℕ := (steps.getD k (0, 0)).1

/-- The edge of a position. -/
def edgeAt (k : ℕ) : ℕ := (steps.getD k (0, 0)).2

/-- The vertex of a position. -/
def vertexAt (k : ℕ) : ℕ := (walkVertices steps).getD k 0

/-- Whether the position is a leg of its vertex (a down step or an off-tree leg). -/
def isLegAt (k : ℕ) : Bool := tagAt steps k != 1

/-- The child entered by a down step: one more than the number of down steps before it. -/
def childAt (k : ℕ) : ℕ := 1 + ((List.range k).filter fun j => tagAt steps j = 0).length

/-- The index of a leg among the legs of its vertex. -/
def legIndex (k : ℕ) : ℕ :=
  ((List.range k).filter fun j => vertexAt steps j = vertexAt steps k ∧ isLegAt steps j).length

/-- The number of legs of a vertex. -/
def legCount (u : ℕ) : ℕ :=
  ((List.range steps.length).filter fun j => vertexAt steps j = u ∧ isLegAt steps j).length

/-- The degree of a vertex. -/
def degreeAt (u : ℕ) : ℕ := ((List.range steps.length).filter fun j => vertexAt steps j = u).length

/-- The position of the leg of index `i` of a vertex. -/
def legPos (u i : ℕ) : ℕ :=
  (List.range steps.length).findIdx fun j =>
    vertexAt steps j = u ∧ isLegAt steps j ∧ legIndex steps j = i

/-- The position of the up step of a vertex (its parent leg). -/
def upOf (u : ℕ) : ℕ :=
  (List.range steps.length).findIdx fun j => vertexAt steps j = u ∧ tagAt steps j = 1

/-- The position of the down step into a vertex. -/
def downInto (u : ℕ) : ℕ :=
  (List.range steps.length).findIdx fun j => tagAt steps j = 0 ∧ childAt steps j = u

/-- The partner of a position inside its vertex (none for a field leg). -/
def sigmaPart (k : ℕ) : Option ℕ :=
  let u := vertexAt steps k
  if tagAt steps k = 1 then
    (if 1 ≤ legCount steps u then some (legPos steps u 0) else none)
  else
    let i := legIndex steps k
    if u = 0 then
      (if i % 2 = 0 then (if i + 1 < legCount steps u then some (legPos steps u (i + 1)) else none)
       else some (legPos steps u (i - 1)))
    else
      (if i = 0 then some (upOf steps u)
       else if i % 2 = 1 then
         (if i + 1 < legCount steps u then some (legPos steps u (i + 1)) else none)
       else some (legPos steps u (i - 1)))

/-- The field legs, in walk order. -/
def fieldLegs : List ℕ := (List.range steps.length).filter fun k => sigmaPart steps k = none

/-- The pairing of odd legs, completed on the field legs consecutively. -/
def sigmaN (k : ℕ) : ℕ :=
  match sigmaPart steps k with
  | some j => j
  | none =>
      let i := (fieldLegs steps).idxOf k
      if i % 2 = 0 then (fieldLegs steps).getD (i + 1) k else (fieldLegs steps).getD (i - 1) k

/-- The edge mate of a position. -/
def tauN (k : ℕ) : ℕ :=
  if tagAt steps k = 0 then upOf steps (childAt steps k)
  else if tagAt steps k = 1 then downInto steps (vertexAt steps k)
  else (List.range steps.length).findIdx fun j =>
    j ≠ k ∧ tagAt steps j = 2 ∧ edgeAt steps j = edgeAt steps k

/-- `ρ = τ σ`. -/
def rhoN (k : ℕ) : ℕ := tauN steps (sigmaN steps k)

/-- The least element of the `ρ`-orbit of a position. -/
def orbitMinN (k : ℕ) : ℕ :=
  ((List.range steps.length).map fun t => (rhoN steps)^[t] k).foldl min k

/-- **The orientation** of a position: the oriented odd path leaves the vertex along it. -/
def outN (k : ℕ) : Bool := decide (orbitMinN steps k < orbitMinN steps (tauN steps k))

/-- The field leg of a vertex (meaningful at a vertex of odd degree). -/
def fieldLegOf (u : ℕ) : ℕ :=
  if u ≠ 0 ∧ legCount steps u = 0 then upOf steps u else legPos steps u (legCount steps u - 1)

end Walk

/-! ## Lines -/

section Lines

variable (hN : 0 < N) (steps : List WalkStep)

/-- The residue of a degree. -/
def residue (d : ℕ) : Fin N := ⟨d % N, Nat.mod_lt _ hN⟩

/-- The weight line of a vertex. -/
def vertexLine (u : ℕ) : LineLetter N :=
  if degreeAt steps u % 2 = 0 then (residue hN (degreeAt steps u), false)
  else (residue hN (degreeAt steps u), !outN steps (fieldLegOf steps u))

/-- The order in which the weight of a vertex is consumed: twice the position of the step at
which it is consumed, plus one for a vertex of degree one (consumed while the step entering it
is processed, after the weight of its parent at that step). -/
def vertexKey (u : ℕ) : ℕ :=
  if degreeAt steps u % 2 = 0 then
    2 * (if u = 0 then 0 else if 2 ≤ legCount steps u then legPos steps u 1 else upOf steps u)
  else if u ≠ 0 ∧ legCount steps u = 0 then 2 * downInto steps u + 1
  else 2 * fieldLegOf steps u

/-- The number of vertices. -/
def vertexCountN : ℕ := 1 + ((List.range steps.length).filter fun j => tagAt steps j = 0).length

/-- The vertices in consumption order. -/
def consumptionOrder : List ℕ :=
  (List.range (vertexCountN steps)).mergeSort fun u v => vertexKey steps u ≤ vertexKey steps v

/-- The lines in consumption order. -/
def consumedLines : List (LineLetter N) :=
  (consumptionOrder steps).map (vertexLine hN steps)

end Lines

/-! ## Sorting lines by adjacent swaps -/

/-- Swaps (positions) bringing the entry `t` from position `i` to position `o`. -/
def bubbleDown (o i : ℕ) : List ℕ := ((List.range (i - o)).map fun j => i - 1 - j)

/-- Apply a swap of the entries at `i` and `i + 1`. -/
def swapLines {α : Type} (l : List α) (i : ℕ) : List α :=
  match l.drop i with
  | a :: b :: rest => l.take i ++ b :: a :: rest
  | _ => l

/-- **Swaps sorting `cur` into `target`**: bring each target entry to the front of the
unsorted part, in order; returns the swap positions. -/
def sortSwaps {α : Type} [DecidableEq α] : ℕ → List α → List α → List ℕ
  | _, _, [] => []
  | o, cur, t :: ts =>
      let i := o + (cur.drop o).idxOf t
      let sw := bubbleDown o i
      sw ++ sortSwaps (o + 1) (sw.foldl swapLines cur) ts

/-! ## The scan -/

/-- An item to the right of the focus: an odd leg with its letter, or the centre of a vertex. -/
inductive Item where
  | leg (o : Bool)
  | centre (u : ℕ)
  deriving DecidableEq

/-- The state of the scan. -/
structure ScanState (N : ℕ) (W : Type) where
  lines : List (LineLetter N)
  done : List (ℕ × Bool)
  items : List Item
  groups : List (Group N W)

namespace ScanState

variable (st : ScanState N W)

/-- The position of the focus. -/
def focus : ℕ := st.lines.length + st.done.length

/-- Bring the last line next to the focus, across the done legs. -/
def bringLine : ScanState N W :=
  match st.lines.getLast? with
  | none => st
  | some ℓ =>
      { st with
        lines := st.lines.dropLast
        groups := st.groups ++ (st.done.zipIdx.map fun p =>
          Group.guarded (st.lines.length - 1 + p.2) (.exch ℓ p.1.2)) }

/-- Append groups. -/
def emit (gs : List (Group N W)) : ScanState N W := { st with groups := st.groups ++ gs }

end ScanState

section Scan

variable (hN : 0 < N) (steps : List WalkStep)

/-- The even weight of `u` is consumed at the first visit of its centre: before its leg `0` at
the root, before its leg `1` at another vertex, at the closing for a single leg. -/
def EvenDue (u i : ℕ) (closing : Bool) : Prop :=
  degreeAt steps u % 2 = 0 ∧
    (if closing then legCount steps u ≤ 1 else if u = 0 then i = 0 else i = 1)

instance (u i : ℕ) (closing : Bool) : Decidable (EvenDue steps u i closing) := by
  unfold EvenDue; infer_instance

/-- The step at the centre of `u` before its leg of index `i` (`closing`: after its last leg):
the even weight at the first visit of the centre, then a pair of legs, the odd weight with the
last leg, or the counit. -/
def centreEvent (u i : ℕ) (closing : Bool) (st : ScanState N W) : ScanState N W :=
  let st1 :=
    if EvenDue steps u i closing then
      let st' := st.bringLine
      { st' with
        groups := st'.groups ++
          [Group.guarded st'.focus (.evenField (residue hN (degreeAt steps u)))] }
    else st
  if closing then
    { st1.emit [Group.guarded st1.focus .counit] with items := st1.items.tail }
  else if 2 ≤ legCount steps u - i then
    let o := outN steps (legPos steps u i)
    { st1.emit [Group.guarded st1.focus .copy, Group.guarded st1.focus (.cup o)] with
      items := Item.leg o :: Item.leg (!o) :: st1.items }
  else
    let o := outN steps (legPos steps u i)
    let st' := st1.bringLine
    { st' with
      items := Item.leg o :: st'.items.tail
      groups := st'.groups ++
        [Group.guarded st'.focus (.oddField (residue hN (degreeAt steps u)) o)] }

/-- One step of the scan at position `k`. -/
def scanStep (st : ScanState N W) (k : ℕ) : ScanState N W :=
  let u := vertexAt steps k
  let t := tagAt steps k
  if t = 1 then
    (if degreeAt steps u % 2 = 0 then centreEvent hN steps u 0 true st else st)
  else
    let st1 := if st.items.head? = some (Item.centre u) then
        centreEvent hN steps u (legIndex steps k) false st else st
    let o := outN steps k
    if t = 2 then
      let st2 := if o then st1.emit [Group.guarded st1.focus (.edge o)] else st1
      { st2 with done := st2.done ++ [(edgeAt steps k, o)], items := st2.items.tail }
    else
      let st2 := st1.emit [Group.guarded st1.focus (.edge o)]
      let c := childAt steps k
      if legCount steps c = 0 then
        let st3 := st2.bringLine
        { st3 with
          items := st3.items.tail
          groups := st3.groups ++
            [Group.guarded st3.focus (.oddLeaf (residue hN (degreeAt steps c)) o)] }
      else
        { st2.emit [Group.guarded st2.focus (.split o)] with
          items := Item.leg o :: Item.centre c :: st2.items.tail }

/-- Close the done legs in the cap order. -/
def capGroups : List (ℕ × Bool) → List ℕ → List (Group N W)
  | _, [] => []
  | done, e :: rest =>
      let i := done.findIdx fun x => x.1 = e
      Group.guarded i (.cap (done.getD i (0, false)).2) ::
        capGroups ((done.eraseIdx i).eraseIdx i) rest

variable (words : W → List (LineLetter N))

/-- **The groups of the compiled expression** of a plane tree code with the collected blocks
`blocks` of its lines: blocks, swaps into reversed consumption order, the scan of the walk, the
closing of the root centre, the caps. -/
def compiledGroups (caps : List ℕ) (blocks : List W) : List (Group N W) :=
  let created := blocks.flatMap words
  let blockGroups := (blocks.zipIdx.map fun p =>
    Group.plain ((blocks.take p.2).flatMap words).length (.block p.1))
  let target := (consumedLines hN steps).reverse
  let swaps := sortSwaps 0 created target
  let swapGroups := (swaps.zipIdx.map fun p =>
    let cur := (swaps.take p.2).foldl swapLines created
    Group.plain p.1 (.swap (cur.getD p.1 (⟨0, hN⟩, false)) (cur.getD (p.1 + 1) (⟨0, hN⟩, false))))
  let st0 : ScanState N W :=
    { lines := target, done := [], items := [Item.centre 0], groups := [] }
  let st1 := (List.range steps.length).foldl (scanStep hN steps) st0
  let st2 := if degreeAt steps 0 % 2 = 0 then centreEvent hN steps 0 0 true st1 else st1
  blockGroups ++ swapGroups ++ st2.groups ++ capGroups st2.done caps

end Scan

/-- **The groups of the compiled expression of a plane tree code**: the counit alone for the
single vertex and when the lines cannot be collected into neutral blocks (failed total
transport), the compiled groups otherwise. -/
def compiledGroupsOf (hN : 0 < N) (words : W → List (LineLetter N))
    (collect : List (LineLetter N) → Option (List W)) (code : PlaneTreeCode) : List (Group N W) :=
  if code.2.1 = [] then [Group.guarded 0 .counit]
  else match collect (consumedLines hN code.2.1) with
    | none => [Group.guarded 0 .counit]
    | some blocks => compiledGroups hN code.2.1 words code.2.2 blocks

/-- The number of edges of a plane tree code: the tree edges (down steps) and the capped edges. -/
def compiledEdgeCount (code : PlaneTreeCode) : ℕ :=
  ((code.2.1).filter fun s => s.1 = 0).length + code.2.2.length

/-- **The scalar of the compiled expression of a plane tree code**: zero when the lines cannot be
collected into neutral blocks (failed total transport), the single-vertex value `single` for the
single vertex, and otherwise `s ^ |E|` times the normalizations `κ` of the lines of the vertices. -/
def compiledScalar {K : Type} [CommMonoidWithZero K] (hN : 0 < N)
    (collect : List (LineLetter N) → Option (List W)) (s single : K) (κ : LineLetter N → K)
    (code : PlaneTreeCode) : K :=
  match collect (consumedLines hN code.2.1) with
  | none => 0
  | some _ =>
      if code.2.1 = [] then single
      else s ^ compiledEdgeCount code *
        ((List.range (vertexCountN code.2.1)).map fun v => κ (vertexLine hN code.2.1 v)).prod

/-- **The compiled expression of a plane tree code** over fixed tables with roles. -/
def compiledExprOf {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}
    (ρ : CompiledRoles T N W) (hN : 0 < N) (collect : List (LineLetter N) → Option (List W))
    (code : PlaneTreeCode) : SymPlGH.Evaluation.Odd.Record.Expr T.signature [] [] :=
  compiledExpr ρ (compiledGroupsOf hN ρ.words collect code)

end SymPlGH.Evaluation.Ordinary.TypedRecord
