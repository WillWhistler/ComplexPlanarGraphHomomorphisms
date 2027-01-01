module

public import SymPlGH.Even.Direct.StripPositions
public import SymPlGH.Even.Direct.TerminalMembers
public import SymPlGH.Even.Direct.LabelStarts
public import SymPlGH.Even.Direct.DecoSlots

/-!
# The cut graph of a terminal state

Lemma 14.23, the construction of the positions from the finished diagram: the
ends of the letters of the owner recipes and of the port words of the coupon nodes, paired by two kinds of partners, the
transitions carrying a decorated value, and the letters and members read at every key and every carried position of
the instrumented elimination.

* **The ends** (`CEnd`): an end `((w, j), b)` of a letter of an owner recipe, or the end at the letter `i` of the port
  `k` of a coupon node `v`; the ends of the state off a set of letters (`endsOf rail`) are those of the letters of its
  owners and of the ports of its coupon nodes off `rail` (the physical rails); the equations, the starts and the
  reads concern all ends, the rails included (`endsOf (fun _ => false)`). The exposed end at a port position
  (`exposedEnd`) is the target end of the owner there, or the end of the coupon node.
* **The partners**: the other end of a letter, unless the letter is cut in its owner (`aPartner`, `Expr.ownerCut`); a
  join of the owner recipe, or else across the ribbon of a port the end at the same letter of the ribbon at its other
  port, unless the run there is a reset read (`bPartner`, `crossPartner`, `ReplayDeco.resetFlags`): the read of a
  label that no node starts, where the read starts the strand anew.
* **The transitions**: across a letter the value is kept; across a join of an owner its member is multiplied on the
  left by the factor of the join (`ownerFac`), placed at the variables of the owner in the compiled expression
  (`varOffset`); across a ribbon by `P_y⁻¹ P_x`, the prefixes of the two ports at the cap of the ribbon (`joinWeight`);
  the letter is toggled when the two ends have the same end bit (`endBit`). At a starting end (`CutStart`) the value is
  the letter of the decorated program there with its start and the unit member (`startValue`).
* **The prefixes, the keys and the carried positions**: the elimination run on the rows and the expressions only
  (`elimStepKt`, `finalKt`) accumulates the prefix of every port, the origin of every key (`KeyOrigin`: an owner word
  node, the cup or the cap of a rotation, or the cap of a ribbon), the carried positions with their members read off
  the values (`MemberRead`; a read entry of a cap is a ratio), and the variable offset of every vertex. The letters read
  at a key (`keyRead`) are those of its origin: the far word of a strip and its mirror, the word of a recipe cup or cap,
  the target of a leaf, transport or other table, the exposed ends of a port in the orientation of the port under the
  prefix at the rotation, of the two ports of a ribbon under their prefixes at its cap.
* **The inputs** (`inputsOf`): the input of every transport, the segments of its source under their arriving members
  (`passInputs`), moved by the instrumented elimination as it moves the oracle values (`inputsW`); the letters read at
  an input (`inputRead`) are the letters of the source of the transport.
* **The statement** (`CutGraphCorrect`): on the ends of the state the partners are involutions, every end is linked to
  exactly one starting end, the equations of the transitions and the starting ends (`PathSol`) have a solution, and
  every solution reads, at every key of the oracle and at every input, its selected letters, and at every carried
  position its member.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

/-! ## The ends -/

/-- **An end of the cut graph**: an end of a letter of an owner recipe, or the end at the letter `i` of the port `k`
of the coupon node `v`. -/
inductive CEnd where
  | own (x : ℕ × ℕ) (b : Bool)
  | term (v k i : ℕ)
  deriving DecidableEq

/-- The vertex at an index of a state. -/
def vertexAt (p : MacroState) (v : ℕ) : MacroVertex := p.1.2.2.getD v (.inl 0, [])

/-- The port `k` of the vertex `v`. -/
def portOf (p : MacroState) (v k : ℕ) : ℕ × Bool := (vertexAt p v).2.getD k (0, false)

/-- The length of the word of a port. -/
def portLen (p : MacroState) (q : ℕ × Bool) : ℕ := (macroWord p.1 q.1).length

/-- The position of the port `k` in the target of the vertex `v`: the lengths of the earlier ports. -/
def portOffset (p : MacroState) (v k : ℕ) : ℕ := (((vertexAt p v).2.take k).map (portLen p)).sum

/-- **The letter of the ribbon at a port position**: the same position at a forward port, reflected at a dual port. -/
def ribbonPos (p : MacroState) (q : ℕ × Bool) (i : ℕ) : ℕ := if q.2 then portLen p q - 1 - i else i

/-- The owner of an address: the first vertex whose recipe reads it. -/
def ownerOf (p : MacroState) (w : ℕ) : Option (ℕ × Recipe) :=
  ((List.range p.1.2.2.length).filterMap fun v =>
    match (vertexAt p v).1 with
    | .inr r => if w ∈ r.addresses then some (v, r) else none
    | .inl _ => none).head?

/-- The vertex and the index of a port: the first port of the state equal to it. -/
def portVertex (p : MacroState) (q : ℕ × Bool) : Option (ℕ × ℕ) :=
  ((List.range p.1.2.2.length).flatMap fun v =>
    ((List.range (vertexAt p v).2.length).filter fun k => decide (portOf p v k = q)).map fun k => (v, k)).head?

/-- **The exposed end at a port position**: the target end of the owner there, or the end of the coupon node. -/
def exposedEnd (p : MacroState) (v k i : ℕ) : CEnd :=
  match (vertexAt p v).1 with
  | .inr r =>
      match (Expr.tgtEnds p.1.1 r)[portOffset p v k + i]? with
      | some e => .own e.1 e.2
      | none => .term v k i
  | .inl _ => .term v k i

/-- **The port position of a target end of an owner**: the vertex, the port and the position. -/
def recPort (p : MacroState) (x : ℕ × ℕ) (b : Bool) : Option (ℕ × ℕ × ℕ) :=
  match ownerOf p x.1 with
  | some (v, r) =>
      if (x, b) ∈ Expr.tgtEnds p.1.1 r then
        ((List.range (vertexAt p v).2.length).find? fun k =>
          decide (portOffset p v k ≤ (Expr.tgtEnds p.1.1 r).idxOf (x, b) ∧
            (Expr.tgtEnds p.1.1 r).idxOf (x, b) < portOffset p v k + portLen p (portOf p v k))).map fun k =>
          (v, k, (Expr.tgtEnds p.1.1 r).idxOf (x, b) - portOffset p v k)
      else none
  | none => none

/-- The letter of the stored ribbon word at a port position. -/
def portLetter (p : MacroState) (q : ℕ × Bool) (i : ℕ) : Letter := (macroWord p.1 q.1).getD (ribbonPos p q i) (0, false)

/-- **The ends of a state off a set of letters**: both ends of every letter off `rail` of every owner recipe, and the
end at every position off `rail` of every port of every coupon node (all ends for `rail := fun _ => false`). -/
def endsOf (rail : Letter → Bool) (p : MacroState) : List CEnd :=
  (List.range p.1.2.2.length).flatMap fun v =>
    match (vertexAt p v).1 with
    | .inr r => ((Expr.positions p.1.1 r).filter fun x => !rail (Expr.letterOf p.1.1 x)).flatMap fun x =>
        [.own x false, .own x true]
    | .inl _ => (List.range (vertexAt p v).2.length).flatMap fun k =>
        ((List.range (portLen p (portOf p v k))).filter fun i => !rail (portLetter p (portOf p v k) i)).map
          fun i => .term v k i

section Ends

variable {L : ExactFieldPresentation} {R : RecordDatum L} (NT : NodeTables R.signature) (Dd : ReplayDeco)

/-- **The run of a port position**: the segment of the port containing it. -/
def runIndex (p : MacroState) (q : ℕ × Bool) (i : ℕ) : ℕ :=
  ((List.range (Dd.portSegs p q).length).find? fun j =>
    decide (i < (((Dd.portSegs p q).map fun s => (Dd.prog p).len s.1).take (j + 1)).sum)).getD 0

/-- The first position of a run of a port. -/
def runStart (p : MacroState) (q : ℕ × Bool) (j : ℕ) : ℕ :=
  (((Dd.portSegs p q).map fun s => (Dd.prog p).len s.1).take j).sum

/-- **A read position**: its run is a reset read (`ReplayDeco.resetFlags`), the read of a representative start whose
label no node starts; the read of a label that a node starts continues its strand. -/
def readAt (p : MacroState) (q : ℕ × Bool) (i : ℕ) : Bool := (Dd.resetFlags NT p q).getD (runIndex Dd p q i) false

/-- The direction of the run of a port position: `true` when the run leaves the node. -/
def leavesAt (p : MacroState) (q : ℕ × Bool) (i : ℕ) : Bool :=
  ((Dd.portSegs p q).getD (runIndex Dd p q i) (0, false, false, 0)).2.2.1

/-- **The partner across a ribbon** of a port position: the end at the same letter of the ribbon at its other port;
none at a read position. -/
def crossPartner (p : MacroState) (v k i : ℕ) : Option CEnd :=
  if readAt NT Dd p (portOf p v k) i then none
  else (portVertex p ((portOf p v k).1, !(portOf p v k).2)).map fun vk =>
    exposedEnd p vk.1 vk.2 (ribbonPos p ((portOf p v k).1, !(portOf p v k).2) (ribbonPos p (portOf p v k) i))

variable (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool)

open Classical in
/-- **The partner across a letter**: the other end of a letter of an owner, unless the letter is cut there. -/
def aPartner (p : MacroState) : CEnd → Option CEnd
  | .own x b =>
      match ownerOf p x.1 with
      | some (_, r) => if Expr.ownerCut p.1.1 listOne tsrc rail r x then none else some (.own x (!b))
      | none => none
  | .term _ _ _ => none

/-- **The partner through a join**: a join of the owner recipe, or else across the ribbon of the port of a target end;
the end of a coupon node across its ribbon. -/
def bPartner (p : MacroState) : CEnd → Option CEnd
  | .own x b =>
      match ownerOf p x.1 with
      | some (_, r) =>
          match Expr.joinPartner p.1.1 listOne tsrc r (x, b) with
          | some e' => some (.own e'.1 e'.2)
          | none => (recPort p x b).bind fun vki => crossPartner NT Dd p vki.1 vki.2.1 vki.2.2
      | none => none
  | .term v k i => crossPartner NT Dd p v k i

/-- The end bit of an end: its bit at a letter of an owner, `true` at a coupon node (a target end read forward). -/
def endBit : CEnd → Bool
  | .own _ b => b
  | .term _ _ _ => true

end Ends

/-! ## The prefixes, the keys and the carried positions -/

/-- **The origin of a key of the oracle**: the word node `k` of the vertex `v`; the cup or the cap of a rotation of a
port, with the prefix of the port after or before the rotation; the cap of a ribbon at two ports, with their
prefixes. -/
inductive KeyOrigin where
  | word (v k : ℕ)
  | rotCup (q : ℕ × Bool) (P : AccTerm)
  | rotCap (q : ℕ × Bool) (P : AccTerm)
  | ribCap (q₀ : ℕ × Bool) (P₀ : AccTerm) (q₁ : ℕ × Bool) (P₁ : AccTerm)

namespace KeyOrigin

/-- An origin placed after `n` variables. -/
def shift (n : ℕ) : KeyOrigin → KeyOrigin
  | .word v k => .word v k
  | .rotCup q P => .rotCup q (AccTerm.shift n P)
  | .rotCap q P => .rotCap q (AccTerm.shift n P)
  | .ribCap q₀ P₀ q₁ P₁ => .ribCap q₀ (AccTerm.shift n P₀) q₁ (AccTerm.shift n P₁)

end KeyOrigin

/-- **A member read off the values**: the member of the value at an end under a group term on the left, or the member
of a carried entry times the inverse of one member and another (a read entry of a cap). -/
inductive MemberRead where
  | at (e : CEnd) (g : AccTerm)
  | ratio (t a b : MemberRead)

namespace MemberRead

/-- A member read placed after `n` variables. -/
def shift (n : ℕ) : MemberRead → MemberRead
  | .at e g => .at e (AccTerm.shift n g)
  | .ratio t a b => .ratio (t.shift n) (a.shift n) (b.shift n)

/-- The ends whose values a member read reads. -/
def ends : MemberRead → List CEnd
  | .at e _ => [e]
  | .ratio t a b => t.ends ++ a.ends ++ b.ends

end MemberRead

section Track

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- The payload of a node of the tracking elimination: the expression, the prefix of every port of the row, the origin
of every key of its word nodes, its carried positions with their members read off the values, and the offset of the
variables of every vertex in it. -/
abbrev NodeKt (R : RecordDatum L) :=
  CExpr R.signature × List AccTerm × List (ℕ × KeyOrigin) × List (MemberRead × (ℕ × ℕ × Bool) × ℕ) ×
    List (ℕ × ℕ)

variable (NT : NodeTables R.signature) (Dd : ReplayDeco) (p : MacroState) (e0 : ℕ) (addr : ℕ → ℕ)

/-- **The tracked rotation** of a node by its first port, as `rotNodeW`: the prefix of the moved port multiplied by
the inverse of the top label, the keys moved by two, the cup and the cap of the rotation. -/
def rotNodeKt (q : ℕ × Bool) (row : List (ℕ × Bool)) (x : NodeKt R) : NodeKt R :=
  (rotNode e0 addr q row x.1, x.2.1.tail ++ [AccTerm.mul (.inv (rootTerm x.1 0)) (x.2.1.headD .one)],
    [(0, .rotCup q (AccTerm.mul (.inv (rootTerm x.1 0)) (x.2.1.headD .one)))] ++
      x.2.2.1.map (fun t => (t.1 + 2, t.2)) ++
      [(wordCount (CExpr.comp (.cup ((portAt addr q).1, !(portAt addr q).2))
          (.tensor (.tensor (.identity ((portAt addr q).1, !(portAt addr q).2)) x.1) (.identity (portAt addr q)))),
        .rotCap q (x.2.1.headD .one))], x.2.2.2)

/-- Rotate a tracked node by `k` ports. -/
def rotKKt : ℕ → List (ℕ × Bool) × NodeKt R → List (ℕ × Bool) × NodeKt R
  | 0, x => x
  | _ + 1, ([], c) => ([], c)
  | k + 1, (q :: row, c) => rotKKt k (row ++ [q], rotNodeKt e0 addr q row c)

/-- The member of a run of a port under a prefix: the value at the exposed end of its first letter. -/
def runMember (q : ℕ × Bool) (j : ℕ) (P : AccTerm) : MemberRead :=
  match portVertex p q with
  | some vk => .at (exposedEnd p vk.1 vk.2 (runStart Dd p q j)) P
  | none => .at (.term 0 0 0) P

/-- The entering flag of the pair `i` of the cap of the ports `(p'.1, !p'.2)`, `p'`. -/
def capEnters (p' : ℕ × Bool) (i : ℕ) : Bool := (Dd.entOf p (p'.1, !p'.2)).getD i false

/-- **The read entry of the pair `i` of a cap**, as `readEntry`: when the entering run is a reset read, the carried
entry at its letter carried to the leaving letter, its member times the inverse of the entering member and the leaving
one. -/
def readEntryKt (p' : ℕ × Bool) (x : NodeKt R) (i : ℕ) : Option (MemberRead × (ℕ × ℕ × Bool) × ℕ) :=
  let j := (Dd.portSegs p p').length - 1 - i
  let cF := runLetterW (Dd.segsOf p) (p'.1, !p'.2) i
  let cP := runLetterW (Dd.segsOf p) p' j
  let mF := runMember Dd p (p'.1, !p'.2) i (x.2.1.headD .one)
  let mP := runMember Dd p p' j ((x.2.1.drop 1).headD .one)
  if (if capEnters Dd p p' i then (Dd.resetFlags NT p (p'.1, !p'.2)).getD i false
      else (Dd.resetFlags NT p p').getD j false) then
    (x.2.2.2.1.find? fun t => t.2.1 == if capEnters Dd p p' i then cF else cP).map fun t =>
      (if capEnters Dd p p' i then .ratio t.1 mF mP else .ratio t.1 mP mF,
        if capEnters Dd p p' i then cP else cF, t.2.2)
  else none

/-- **The tracked cap** of the first two ports `(p'.1, !p'.2)`, `p'`: the key of the cap with the two prefixes, and
the read entries of its pairs. -/
def capNodeKt (p' : ℕ × Bool) (row : List (ℕ × Bool)) (x : NodeKt R) : NodeKt R :=
  (capNode e0 addr p' row x.1, x.2.1.drop 2,
    x.2.2.1 ++ [(wordCount x.1, .ribCap (p'.1, !p'.2) (x.2.1.headD .one) p' ((x.2.1.drop 1).headD .one))],
    x.2.2.2.1 ++ (List.range (Dd.portSegs p (p'.1, !p'.2)).length).filterMap (readEntryKt NT Dd p p' x),
    x.2.2.2.2)

/-- The tensor product of two tracked nodes, as `tensorW`: the vertices of the second placed after the variables of
the first. -/
def tensorKt (x y : NodeKt R) : NodeKt R :=
  (.tensor x.1 y.1, x.2.1 ++ y.2.1.map (AccTerm.shift (CExpr.varKinds x.1).length),
    x.2.2.1 ++ y.2.2.1.map (fun t => (t.1 + wordCount x.1, t.2.shift (CExpr.varKinds x.1).length)),
    x.2.2.2.1 ++ y.2.2.2.1.map (fun c =>
      (c.1.shift (CExpr.varKinds x.1).length, c.2.1, c.2.2 + (CExpr.varKinds x.1).length)),
    x.2.2.2.2 ++ y.2.2.2.2.map fun t => (t.1, t.2 + (CExpr.varKinds x.1).length))

/-- The tracked fusion of two nodes along the ribbon `e`, as `fuseNodesW`. -/
def fuseNodesKt (e : ℕ) (b : Bool) (x y : List (ℕ × Bool) × NodeKt R) : List (ℕ × Bool) × NodeKt R :=
  let x' := rotKKt e0 addr (x.1.idxOf (e, b) + 1) x
  let y' := rotKKt e0 addr (y.1.idxOf (e, !b)) y
  let t := rotKKt e0 addr (x'.1.length - 1) (x'.1 ++ y'.1, tensorKt x'.2 y'.2)
  (t.1.drop 2, capNodeKt NT Dd p e0 addr (e, !b) (t.1.drop 2) t.2)

/-- The tracked cap of a loop at one node, as `capLoopW`. -/
def capLoopKt (e : ℕ) (b : Bool) (x : List (ℕ × Bool) × NodeKt R) : List (ℕ × Bool) × NodeKt R :=
  let x' := rotKKt e0 addr (x.1.idxOf (e, b)) x
  (x'.1.drop 2, capNodeKt NT Dd p e0 addr (e, !b) (x'.1.drop 2) x'.2)

/-- One tracked step of the elimination, as `elimStepW`. -/
def elimStepKt (nodes : List (List (ℕ × Bool) × NodeKt R)) : List (List (ℕ × Bool) × NodeKt R) :=
  match fuseSplit nodes with
  | some (q, x, y, rest) => fuseNodesKt NT Dd p e0 addr q.1 q.2 x y :: rest
  | none =>
    match capSplit nodes with
    | some (q, x, rest) => capLoopKt NT Dd p e0 addr q.1 q.2 x :: rest
    | none => nodes

/-- `k` tracked steps of the elimination. -/
def eliminateKt : ℕ → List (List (ℕ × Bool) × NodeKt R) → List (List (ℕ × Bool) × NodeKt R)
  | 0, nodes => nodes
  | k + 1, nodes => eliminateKt k (elimStepKt NT Dd p e0 addr nodes)

/-- The tracked closure: the tensor product of the remaining nodes. -/
def closeNodesKt : List (List (ℕ × Bool) × NodeKt R) → NodeKt R
  | [] => (.identity (e0, false), [], [], [], [])
  | x :: rest => tensorKt x.2 (closeNodesKt rest)

end Track

/-! ## The inputs of the transports -/

section Inputs

variable {L : ExactFieldPresentation} {R : RecordDatum L}
  (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm) (transportLabel : ℕ)

/-- **The inputs of the transports of a recipe** (as `passTurns`, key by key, the members threaded alike): at a
transport, the segments of its source under their arriving members, at the word node of its table. -/
def passInputs : Recipe → ℕ → ℕ → List AccTerm → List (ℕ × DecoSel R AccTerm)
  | .coupon l s t, offW, _, ms =>
      if NT.listOne l = true ∧ l = transportLabel then
        [(offW + inWords NT ws l (ra s) (ra t), segSel (segs (ra s)) ms)]
      else []
  | .identity _, _, _, _ => []
  | .cup _, _, _, _ => []
  | .cap _, _, _, _ => []
  | .comp f g, offW, offV, ms =>
      passInputs f offW offV ms ++
        passInputs g (offW + wordCount (recipeC NT ws ra cutsAt f)) (offV + nVars (recipeC NT ws ra cutsAt f))
          (memOut NT ws ra cutsAt segs cw cv f offW offV ms)
  | .tensor f g, offW, offV, ms =>
      passInputs f offW offV (armIn NT ws ra cutsAt segs f g offV ms) ++
        passInputs g (offW + wordCount (recipeC NT ws ra cutsAt f)) (offV + nVars (recipeC NT ws ra cutsAt f))
          (ms.drop (f.segSrc segs ra).length)

end Inputs

/-! ## The cut graph of a state -/

section State

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K) (Dd : ReplayDeco)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)
  (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- The oracle values of the nodes of the decorated replay, as in `decoFinalW`. -/
abbrev decoTurnsOf : MacroState → MacroVertex → List (ℕ × DecoSel R AccTerm) :=
  nodeTurnsOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt
    (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
    (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
    (routeTabVOf hpos X Dd.progOf Dd.addrOf Dd.segsAt transportLabel coreOf (stripLetterVal Dd.segsAt)) rail

/-- The carried positions of the nodes of the decorated replay, as in `decoFinalW`. -/
abbrev decoCarriedOf : MacroState → MacroVertex → List (AccTerm × (ℕ × ℕ × Bool) × ℕ) :=
  nodeCarriedOf X NT T Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt
    (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
    (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf) (Dd.resetFlags NT)

/-- The members of a carried reader layer on the first `n` segments of a word, letter by letter: the value at the end
`b` of the letter of every segment. -/
def layerReads (p : MacroState) (w a : ℕ) (b : Bool) (n : ℕ) : List MemberRead :=
  (((Dd.segsAt p a).take n).zipIdx.map fun sj =>
    (List.range ((Dd.prog p).len sj.1.1)).map fun _ => MemberRead.at (.own (w, sj.2) b) .one).flatten

/-- **The members of the carried positions of an owner recipe** (as `passCarried`, entry by entry): at an occurrence
its source letters at their first ends and its target letters at their second ends (but the leg of a decoder); at a
table of list `1` its read source letters at their first ends, when it reads its inputs, then its fresh target letters
at their second ends; at a cap both ends of every cut letter. -/
def passCarriedReads (p : MacroState) : Recipe → List MemberRead
  | .coupon l s t =>
      if NT.listOne l then
        (match inReadOf NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t) with
          | some _ => ((List.range (Dd.segsAt p (Dd.raOf p s)).length).filter fun j =>
              segInFresh NT (Dd.segsAt p) l (Dd.raOf p s) (Dd.raOf p t) j).map fun j =>
                MemberRead.at (.own (s, j) false) .one
          | none => []) ++
        ((List.range (Dd.segsAt p (Dd.raOf p t)).length).filter fun j =>
          segFresh NT (Dd.segsAt p) l (Dd.raOf p s) (Dd.raOf p t) j).map fun j =>
            MemberRead.at (.own (t, j) true) .one
      else match NT.occOf l ((Dd.words p).word (Dd.raOf p s)) ((Dd.words p).word (Dd.raOf p t)) with
        | some k => layerReads Dd p s (Dd.raOf p s) false (Dd.segsAt p (Dd.raOf p s)).length ++
            match decoderLeg NT (Dd.words p) l (Dd.raOf p t) k with
            | some _ => layerReads Dd p t (Dd.raOf p t) true ((Dd.segsAt p (Dd.raOf p t)).length - 1)
            | none => layerReads Dd p t (Dd.raOf p t) true (Dd.segsAt p (Dd.raOf p t)).length
        | none => []
  | .identity _ => []
  | .cup _ => []
  | .cap w => (Dd.cutsAt p w).flatMap fun c => [MemberRead.at (.own (w, c.1) false) .one,
      MemberRead.at (.own (w, c.1) true) .one]
  | .comp f g => passCarriedReads p f ++ passCarriedReads p g
  | .tensor f g => passCarriedReads p f ++ passCarriedReads p g

/-- **The members of the carried positions of a node** (as `nodeCarriedOf`, entry by entry): at a coupon node every
position of every port; at an owner those of its recipe; then the read letter of every read layer of the node. -/
def nodeCarriedReads (p : MacroState) (vi : ℕ) : List MemberRead :=
  (match (vertexAt p vi).1 with
    | .inl _ => (List.range (vertexAt p vi).2.length).flatMap fun k =>
        (List.range (portLen p (portOf p vi k))).map fun i => MemberRead.at (exposedEnd p vi k i) .one
    | .inr r => passCarriedReads NT Dd p r) ++
  ((startPieces Dd.progOf Dd.addrOf p).filter fun st =>
      decide (readPort (readEnd (Dd.prog p)) st ∈ (vertexAt p vi).2)).map fun st =>
    MemberRead.at (exposedEnd p vi ((vertexAt p vi).2.idxOf (readPort (readEnd (Dd.prog p)) st))
      (portWordAt (Dd.words p) (readPorts st.2 (readEnd (Dd.prog p) st.2.2.1)).1).length) .one

/-- **The tracked nodes of a state**: every vertex with its row, its expression, the unit prefix at every port, the
keys of its oracle values with their origins, its carried positions with their members read off the values, and the
vertex at the variable offset `0`. -/
def trackNodes (p : MacroState) : List (List (ℕ × Bool) × NodeKt R) :=
  (List.range p.1.2.2.length).map fun v =>
    ((vertexAt p v).2,
      (nodeExprReadsC X NT T Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) p (vertexAt p v),
        (vertexAt p v).2.map fun _ => AccTerm.one,
        (decoTurnsOf X NT Dd hpos transportLabel coreOf rail p (vertexAt p v)).map fun t =>
          (t.1, KeyOrigin.word v t.1),
        ((decoCarriedOf X NT T Dd p (vertexAt p v)).zip (nodeCarriedReads NT Dd p v)).map fun cm =>
          (cm.2, cm.1.2),
        [(v, 0)]))

/-- **The tracking elimination of a state**: the closure of the tracked elimination. -/
def finalKt (p : MacroState) : NodeKt R :=
  closeNodesKt (Dd.progOf p).length
    (eliminateKt NT Dd p (Dd.progOf p).length (Dd.addrOf p) p.1.ribbonNames.length
      (trackNodes X NT T Dd hpos transportLabel coreOf rail p))

/-- **The variable offset of a vertex** in the compiled expression: the number of variables of the nodes placed before
it by the tensor products of the elimination. -/
def varOffset (p : MacroState) (v : ℕ) : ℕ :=
  ((finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.2.2.lookup v).getD 0

/-- **The prefix of a port at the cap of its ribbon** (one off the caps). -/
def capPrefix (p : MacroState) (q : ℕ × Bool) : AccTerm :=
  (((finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.1.filterMap fun t =>
    match t.2 with
    | .ribCap q₀ P₀ q₁ P₁ => if q₀ = q then some P₀ else if q₁ = q then some P₁ else none
    | _ => none).head?).getD .one

/-- **The weight of a step through a join**: the factor of the join of an owner, at the variables of the owner in the
compiled expression, or `P_y⁻¹ P_x` across a ribbon from the port `x` of the end to the port `y` of its partner. -/
def joinWeight (p : MacroState) : CEnd → AccTerm
  | .own x b =>
      match ownerOf p x.1 with
      | some (v, r) =>
          if (Expr.joinPartner p.1.1 listOne tsrc r (x, b)).isSome then
            AccTerm.shift (varOffset X NT T Dd hpos transportLabel coreOf rail p v)
              (ownerFac listOne tsrc NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) p r false (x, b))
          else
            match recPort p x b with
            | some vki =>
                AccTerm.mul (.inv (capPrefix X NT T Dd hpos transportLabel coreOf rail p
                    ((portOf p vki.1 vki.2.1).1, !(portOf p vki.1 vki.2.1).2)))
                  (capPrefix X NT T Dd hpos transportLabel coreOf rail p (portOf p vki.1 vki.2.1))
            | none => .one
      | none => .one
  | .term v k _ =>
      AccTerm.mul (.inv (capPrefix X NT T Dd hpos transportLabel coreOf rail p ((portOf p v k).1, !(portOf p v k).2)))
        (capPrefix X NT T Dd hpos transportLabel coreOf rail p (portOf p v k))

/-- **The decorated letter at an end**: the letter of the labelled word of the recipe word, or of the ribbon word at
the port position, read at the port. -/
def endLetter (p : MacroState) : CEnd → DecoLetter
  | .own x _ => (decoWordAt (Dd.prog p) (Dd.raOf p x.1) true).getD x.2 ((0, false), (0, 0), [])
  | .term v k i =>
      (decoWordAt (Dd.prog p) (Dd.addrOf p (portOf p v k).1) (!(portOf p v k).2)).getD i ((0, false), (0, 0), [])

open Classical in
/-- **A starting end**: the end of a leaving run of a coupon node, or of a reset
read run; the anchor of a cut strand of an owner, but an entering target end at a run that is no reset read. -/
def CutStart (p : MacroState) : CEnd → Prop
  | .term v k i => leavesAt Dd p (portOf p v k) i = true ∨ readAt NT Dd p (portOf p v k) i = true
  | .own x b =>
      match ownerOf p x.1 with
      | some (v, r) =>
          Expr.anchorOf p.1.1 listOne tsrc (Expr.ownerCut p.1.1 listOne tsrc rail r)
              (ownerLab listOne tsrc p (vertexAt p v)) r (x, b) = (x, b) ∧
            ¬ (∃ vki, recPort p x b = some vki ∧
              Expr.endOut (ownerLab listOne tsrc p (vertexAt p v)) (x, b) = false ∧
              readAt NT Dd p (portOf p vki.1 vki.2.1) vki.2.2 = false)
      | none => False

/-- A decorated value with its member in a group: an oriented letter, its start, and its member. -/
abbrev CutValG (G : Type) := Letter × (ℕ × ℕ) × G

/-- A decorated value: an oriented letter, its start, and its member. -/
abbrev CutVal (R : RecordDatum L) := CutValG R.Perms

/-- **The value at a starting end**: the letter and the start of the decorated program there, under the unit. -/
def startValue {G : Type} [Group G] (p : MacroState) (e : CEnd) : CutValG G :=
  ((endLetter Dd p e).1, (endLetter Dd p e).2.1, 1)

/-- **A solution of the equations of the cut graph** at a leaf assignment in a group, on all ends of the state, the
rails included: equal values at the two ends of an uncut letter; across a join the member multiplied on the left by
the evaluated weight and the letter toggled when the two end bits agree; the starting values at the starting ends. -/
structure PathSol (p : MacroState) {G : Type} [Group G] (leaf : ℕ → G) (v : CEnd → CutValG G) : Prop where
  letter : ∀ e ∈ endsOf (fun _ => false) p, ∀ e', aPartner listOne tsrc rail p e = some e' → v e' = v e
  join : ∀ e ∈ endsOf (fun _ => false) p, ∀ e', bPartner NT Dd listOne tsrc p e = some e' →
    v e' = (if endBit e == endBit e' then dualLetter (v e).1 else (v e).1, (v e).2.1,
      (joinWeight X NT T Dd hpos transportLabel coreOf rail listOne tsrc p e).eval leaf (fun _ => 1) * (v e).2.2)
  start : ∀ e ∈ endsOf (fun _ => false) p, CutStart NT Dd rail listOne tsrc p e → v e = startValue Dd p e

/-- **The member read off the values** at a leaf assignment. -/
def memberEval {G : Type} [Group G] (leaf : ℕ → G) (v : CEnd → CutValG G) : MemberRead → G
  | .at e g => g.eval leaf (fun _ => 1) * (v e).2.2
  | .ratio t a b => memberEval leaf v t * (memberEval leaf v a)⁻¹ * memberEval leaf v b

/-! ## The letters read at the keys -/

/-- **A letter read at a key**: the value at an end, read dualized when flagged, its member multiplied on the left by a
group term; or a literal selected letter. -/
inductive ReadItem (R : RecordDatum L) where
  | letter (e : CEnd) (dual : Bool) (g : AccTerm)
  | lit (s : Σ a : Fin R.letters, Fin (R.readerCount a))

/-- The selected letter of a read item at a reading, the values on the ends given. -/
def readItem (D : DecoReading R) (leaf : ℕ → R.Perms) (v : CEnd → CutVal R) :
    ReadItem R → List (Σ a : Fin R.letters, Fin (R.readerCount a))
  | .letter e d g => [D.selOf (g.eval leaf (fun _ => 1) * (v e).2.2)
      (if d then dualLetter (v e).1 else (v e).1, (v e).2.1, [])]
  | .lit s => [s]

/-- **The slot of a read item** in any group, the values on the ends given: the letter of the value at the end,
dualized when flagged, with its start and its member multiplied on the left by the group term; or the literal selected
letter. -/
def readSlot {G : Type} [Group G] (leaf : ℕ → G) (v : CEnd → CutValG G) : ReadItem R → List (SlotItem R G)
  | .letter e d g => [.inr (if d then dualLetter (v e).1 else (v e).1, (v e).2.1, g.eval leaf (fun _ => 1) * (v e).2.2)]
  | .lit s => [.inl s]

/-- The selected letter of a read item is read off its slot at the slot permutations. -/
theorem readItem_eq_map_readSlot (D : DecoReading R) (leaf : ℕ → R.Perms) (v : CEnd → CutVal R) (it : ReadItem R) :
    readItem D leaf v it = (readSlot leaf v it).map (SlotItem.sel D) := by
  cases it <;> rfl

/-- The selected letters of read items are read off their slots at the slot permutations. -/
theorem flatMap_readItem_eq_map (D : DecoReading R) (leaf : ℕ → R.Perms) (v : CEnd → CutVal R) (l : List (ReadItem R)) :
    l.flatMap (readItem D leaf v) = (l.flatMap (readSlot leaf v)).map (SlotItem.sel D) := by
  rw [List.map_flatMap]
  exact List.flatMap_congr fun it _ => readItem_eq_map_readSlot D leaf v it

/-- The letters `0, …, n - 1` of the word at `w`, at their ends `b`, read dualized when `d`. -/
def wordItems (w n : ℕ) (b d : Bool) : List (ReadItem R) :=
  (List.range n).map fun j => .letter (.own (w, j) b) d .one

/-- **The letters read at the word nodes of an owner recipe** (as `passTurns`, key by key): a transport its first
target letter; a strip the far word, then its letters reversed and dualized; a leaf every target letter at its four
slots; another table of list `1` the first slots of the readers of its entry; a read cup its word, then the word
reversed and dualized; a read cap off the rails its word reversed and dualized, then its word. -/
def passReads (p : MacroState) : Recipe → ℕ → List (ℕ × List (ReadItem R))
  | .coupon l s t, offW =>
      if NT.listOne l then
        if l = transportLabel then
          [(offW + inWords NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t), [.letter (.own (t, 0) true) false .one])]
        else match coreOf l with
          | some (.sl _) =>
              [(offW + inWords NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t),
                wordItems t (((Dd.segsAt p (Dd.raOf p t)).length - (Dd.segsAt p (Dd.raOf p s)).length) / 2)
                  true false ++
                ((wordItems t (((Dd.segsAt p (Dd.raOf p t)).length - (Dd.segsAt p (Dd.raOf p s)).length) / 2)
                  true true).reverse))]
          | some (.dl _) =>
              [(offW + inWords NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t),
                (List.range (Dd.segsAt p (Dd.raOf p t)).length).flatMap fun j =>
                [.letter (.own (t, j) true) false .one, .letter (.own (t, j) true) true .one,
                  .letter (.own (t, j) true) true .one, .letter (.own (t, j) true) false .one])]
          | _ => ((X.table l (portWordAt (Dd.words p) (Dd.raOf p s, false))
              (portWordAt (Dd.words p) (Dd.raOf p t, false))).map fun e =>
                (offW + inWords NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t),
                  (zeroSel hpos (SymPlGH.Evaluation.Odd.Record.Expr.readLetters e)).map ReadItem.lit)).toList
      else []
  | .identity _, _ => []
  | .cup w, offW => [(offW, wordItems w (Dd.segsAt p (Dd.raOf p w)).length true false ++
      (wordItems w (Dd.segsAt p (Dd.raOf p w)).length false true).reverse)]
  | .cap w, offW => if railWord rail (portWordAt (Dd.words p) (Dd.raOf p w, false)) then [] else
      [(offW + 4 * (Dd.cutsAt p w).length, (wordItems w (Dd.segsAt p (Dd.raOf p w)).length true true).reverse ++
        wordItems w (Dd.segsAt p (Dd.raOf p w)).length false false)]
  | .comp f g, offW => passReads p f offW ++
      passReads p g (offW + wordCount (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) f))
  | .tensor f g, offW => passReads p f offW ++
      passReads p g (offW + wordCount (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) f))

/-- **The exposed ends of a port** in its order, under a group term, each in the orientation of the port and dualized
when flagged: the value at a target end of end bit `false` (the dual half of a cup) is the dual of its port letter. -/
def portItems (p : MacroState) (q : ℕ × Bool) (d : Bool) (g : AccTerm) : List (ReadItem R) :=
  match portVertex p q with
  | some vk => (List.range (portLen p q)).map fun i =>
      .letter (exposedEnd p vk.1 vk.2 i) (d == endBit (exposedEnd p vk.1 vk.2 i)) g
  | none => []

/-- **The letters read at an origin**: those of the word node of an owner; at the cup and the cap of a rotation the
exposed ends of the port reversed and dualized, then in order, under the prefix; at the cap of a ribbon the exposed ends
of its two ports in order, each under its prefix. -/
def originRead (p : MacroState) : KeyOrigin → List (ReadItem R)
  | .word v k =>
      match (vertexAt p v).1 with
      | .inr r => ((passReads X NT Dd hpos transportLabel coreOf rail p r 0).lookup k).getD []
      | .inl _ => []
  | .rotCup q P => (portItems p q true P).reverse ++ portItems p q false P
  | .rotCap q P => (portItems p q true P).reverse ++ portItems p q false P
  | .ribCap q₀ P₀ q₁ P₁ => portItems p q₀ false P₀ ++ portItems p q₁ false P₁

/-- **The letters read at a key of the oracle**: those of its origin in the tracking elimination. -/
def keyRead (p : MacroState) (off : ℕ) : List (ReadItem R) :=
  (((finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.1.lookup off).map
    (originRead X NT Dd hpos transportLabel coreOf rail p)).getD []

/-! ## The inputs of a state -/

/-- The inputs of the transports of the nodes of the decorated replay: none at a coupon node, those of the recipe at an
owner, under the members of the node as in `decoTurnsOf`. -/
def decoInputsOf (p : MacroState) (v : MacroVertex) : List (ℕ × DecoSel R AccTerm) :=
  match v.1 with
  | .inl _ => []
  | .inr r => passInputs NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p)
      (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v)
      (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v) transportLabel r 0 0 []

/-- **The instrumented elimination run on the inputs**: `decoFinalW` with the oracle values of the nodes replaced by the
inputs of their transports, which the elimination moves as it moves the oracle values. -/
def inputsW (p : MacroState) : NodeW R :=
  finalW X NT T Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) Dd.segsOf Dd.entOf
    (nodePortsDeco Dd.addrOf Dd.segsAt Dd.memOf (Dd.resetFlags NT)) (decoInputsOf NT Dd transportLabel)
    (decoCarriedOf X NT T Dd) p

/-- An origin of a key at a transport: a word node of a vertex with an input. -/
def inputOrigin (p : MacroState) : KeyOrigin → Bool
  | .word v k => ((decoInputsOf NT Dd transportLabel p (vertexAt p v)).lookup k).isSome
  | _ => false

/-- **The inputs of a state** (the input oracle of the transports): at every key of the tracking elimination whose
origin is a transport, its offset and the input there of the elimination run on the inputs. -/
def inputsOf (p : MacroState) : List (ℕ × DecoSel R AccTerm) :=
  (finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.1.filterMap fun t =>
    if inputOrigin NT Dd transportLabel p t.2 then
      ((inputsW X NT T Dd transportLabel p).2.2.1.lookup t.1).map fun σ => (t.1, σ)
    else none

/-- **The letters read at the inputs of the transports of an owner recipe** (as `passInputs`, key by key): the letters
of the source of a transport at their first ends, read forward. -/
def passInputReads (p : MacroState) : Recipe → ℕ → List (ℕ × List (ReadItem R))
  | .coupon l s t, offW =>
      if NT.listOne l = true ∧ l = transportLabel then
        [(offW + inWords NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t),
          wordItems s (Dd.segsAt p (Dd.raOf p s)).length false false)]
      else []
  | .identity _, _ => []
  | .cup _, _ => []
  | .cap _, _ => []
  | .comp f g, offW => passInputReads p f offW ++
      passInputReads p g (offW + wordCount (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) f))
  | .tensor f g, offW => passInputReads p f offW ++
      passInputReads p g (offW + wordCount (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) f))

/-- **The letters read at the input of a key**: at a word node of an owner, the source letters of its transport. -/
def inputRead (p : MacroState) (off : ℕ) : List (ReadItem R) :=
  (((finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.1.lookup off).bind fun o =>
    match o with
    | .word v k =>
        match (vertexAt p v).1 with
        | .inr r => (passInputReads NT Dd transportLabel p r 0).lookup k
        | .inl _ => none
    | _ => none).getD []

/-! ## The statement -/

/-- Two ends joined by a walk through the partners of the ends of the state. -/
def Linked (p : MacroState) : CEnd → CEnd → Prop :=
  Relation.EqvGen fun e e' =>
    e ∈ endsOf (fun _ => false) p ∧
      (aPartner listOne tsrc rail p e = some e' ∨ bPartner NT Dd listOne tsrc p e = some e')

/-- **The cut graph of a state is correct**: on all ends of the state, the
rails included, the two partner maps stay among the ends and are involutions; every end is linked to exactly one
starting end; the equations of the cut graph have a solution at every leaf assignment in every group; and every
solution, in every group, has at every key of the oracle of the instrumented elimination and at every input of a
transport the slots of its read items at every value of the decorations, and at every carried position its member;
these reads name only ends of the state. -/
structure CutGraphCorrect (p : MacroState) : Prop where
  ends : ∀ e ∈ endsOf (fun _ => false) p, ∀ e',
    aPartner listOne tsrc rail p e = some e' ∨ bPartner NT Dd listOne tsrc p e = some e' →
      e' ∈ endsOf (fun _ => false) p
  inv_a : ∀ e ∈ endsOf (fun _ => false) p, ∀ e', aPartner listOne tsrc rail p e = some e' →
    aPartner listOne tsrc rail p e' = some e
  inv_b : ∀ e ∈ endsOf (fun _ => false) p, ∀ e', bPartner NT Dd listOne tsrc p e = some e' →
    bPartner NT Dd listOne tsrc p e' = some e
  starts : ∀ e ∈ endsOf (fun _ => false) p, ∃ s ∈ endsOf (fun _ => false) p, CutStart NT Dd rail listOne tsrc p s ∧
    Linked NT Dd rail listOne tsrc p e s ∧
    ∀ s' ∈ endsOf (fun _ => false) p, CutStart NT Dd rail listOne tsrc p s' → Linked NT Dd rail listOne tsrc p e s' →
      s' = s
  sol : ∀ {G : Type} [Group G] (leaf : ℕ → G), ∃ v : CEnd → CutValG G,
    PathSol X NT T Dd hpos transportLabel coreOf rail listOne tsrc p leaf v
  keySlots : ∀ {G : Type} [Group G] (leaf : ℕ → G) (v : CEnd → CutValG G),
    PathSol X NT T Dd hpos transportLabel coreOf rail listOne tsrc p leaf v →
    ∀ off σ, (decoFinalW X NT T Dd hpos transportLabel coreOf rail p).2.2.1.lookup off = some σ →
      ∀ dv : ℕ → G, DecoSel.slots (Dd.prog p) dv (σ.map (AccTerm.eval leaf (fun _ => 1))) =
        (keyRead X NT T Dd hpos transportLabel coreOf rail p off).flatMap (readSlot leaf v)
  carried : ∀ {G : Type} [Group G] (leaf : ℕ → G) (v : CEnd → CutValG G),
    PathSol X NT T Dd hpos transportLabel coreOf rail listOne tsrc p leaf v →
    (decoFinalW X NT T Dd hpos transportLabel coreOf rail p).2.2.2.map (fun c => c.1.eval leaf (fun _ => 1)) =
      (finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.2.1.map fun c => memberEval leaf v c.1
  inputSlots : ∀ {G : Type} [Group G] (leaf : ℕ → G) (v : CEnd → CutValG G),
    PathSol X NT T Dd hpos transportLabel coreOf rail listOne tsrc p leaf v →
    ∀ off σ, (inputsOf X NT T Dd hpos transportLabel coreOf rail p).lookup off = some σ →
      ∀ dv : ℕ → G, DecoSel.slots (Dd.prog p) dv (σ.map (AccTerm.eval leaf (fun _ => 1))) =
        (inputRead X NT T Dd hpos transportLabel coreOf rail p off).flatMap (readSlot leaf v)
  reads : (∀ off e d g, ReadItem.letter e d g ∈ keyRead X NT T Dd hpos transportLabel coreOf rail p off ++
      inputRead X NT T Dd hpos transportLabel coreOf rail p off → e ∈ endsOf (fun _ => false) p) ∧
    ∀ c ∈ (finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.2.1, ∀ e ∈ c.1.ends,
      e ∈ endsOf (fun _ => false) p

namespace CutGraphCorrect

variable {X NT T Dd hpos transportLabel coreOf rail listOne tsrc} {p : MacroState}
  (hC : CutGraphCorrect X NT T Dd hpos transportLabel coreOf rail listOne tsrc p)
include hC

/-- **Every solution reads, at every key of the oracle, its selected letters at every reading**: the slots at the slot
permutations. -/
theorem keys : ∀ (leaf : ℕ → R.Perms) (v : CEnd → CutVal R),
    PathSol X NT T Dd hpos transportLabel coreOf rail listOne tsrc p leaf v →
    ∀ off σ, (decoFinalW X NT T Dd hpos transportLabel coreOf rail p).2.2.1.lookup off = some σ →
      ∀ D : DecoReading R, DecoSel.den (Dd.prog p) D (σ.map (AccTerm.eval leaf (fun _ => 1))) =
        (keyRead X NT T Dd hpos transportLabel coreOf rail p off).flatMap (readItem D leaf v) := by
  intro leaf v hv off σ hσ D
  rw [DecoSel.den_eq_slots, hC.keySlots leaf v hv off σ hσ D.decoVal, flatMap_readItem_eq_map]

/-- **Every solution reads, at every input of a transport, its selected letters at every reading**: the slots at the
slot permutations. -/
theorem inputs : ∀ (leaf : ℕ → R.Perms) (v : CEnd → CutVal R),
    PathSol X NT T Dd hpos transportLabel coreOf rail listOne tsrc p leaf v →
    ∀ off σ, (inputsOf X NT T Dd hpos transportLabel coreOf rail p).lookup off = some σ →
      ∀ D : DecoReading R, DecoSel.den (Dd.prog p) D (σ.map (AccTerm.eval leaf (fun _ => 1))) =
        (inputRead X NT T Dd hpos transportLabel coreOf rail p off).flatMap (readItem D leaf v) := by
  intro leaf v hv off σ hσ D
  rw [DecoSel.den_eq_slots, hC.inputSlots leaf v hv off σ hσ D.decoVal, flatMap_readItem_eq_map]

end CutGraphCorrect

end State

end CutGraph

end SymPlGH.Record.Direct
