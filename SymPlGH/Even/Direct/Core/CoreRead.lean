module

public import SymPlGH.Even.Direct.Degree.DegreeTwoStateMove
public import SymPlGH.Even.Direct.Skeleton

/-!
# The data of the moves read off a state and a row of the schedule

Lemmas 14.7, 14.8 and 14.23. A move of the replay sees the
state and the row of the schedule. The writers take the live map, the incoming host ribbons, the COPY legs and the
stems of the corners; this file reads them:

* the rotation, the pairing and the original names of the darts are those of the row (`stepRot`, `stepPair`,
  `stepName`), and the dart of the move is the selected dart of the row (`stepDart`);
* the colour and the shore of a dart are read on the corner of its original name in the drawing: a node with a
  corner label whose first port is the leg ribbon of the name (`cornerAt?`, `readBlack`, `readShore`), and the
  incoming host ribbon is the second port of that corner (`readHostIn`); together with the row they give the live map
  (`readMap`);
* the stem of a corner is read by walking from its leg ribbon through the strips of its shore to the COPY node, one
  node per step (`walkStep`, `walkFrom`): the ribbon where the walk stops is the root (`readRoot`), the strips passed
  are the links (`readStem`), and the ports of the COPY node are the legs (`readLegs`); a vertex reads the legs at its
  black dart (`legsAt`).

On these data the moves of tag 0 in the cases B and C are functions of the state and the row (`tag0BCore`,
`tag0CCore`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CoreProg

open SymPlGH SymPlGH.NativeOwner
open SymPlGH.Record SymPlGH.Record.Direct

/-- **The labels of the physical nodes read by the moves**: the corners of the two shores, the COPY nodes and the
strips of the two shores. -/
structure CoreLabels where
  cornerP : ℕ
  cornerQ : ℕ
  copy : ℕ
  stripF : ℕ
  stripT : ℕ

namespace CoreLabels

variable (C : CoreLabels)

/-- The corner label of a shore. -/
def corner (s : Bool) : ℕ := if s then C.cornerQ else C.cornerP

/-- The strip label of a shore. -/
def strip (s : Bool) : ℕ := if s then C.stripT else C.stripF

end CoreLabels

/-- The labels of a replay table. -/
def ofTable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) : CoreLabels :=
  ⟨T.L.cornerP, T.L.cornerQ, T.L.copy, T.strip false, T.strip true⟩

/-- The corner of the table reader is the corner of the replay table. -/
theorem ofTable_corner {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (s : Bool) :
    (ofTable T).corner s = T.L.corner s := by
  cases s <;> rfl

/-- The strip of the table reader is the strip of the replay table. -/
theorem ofTable_strip {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (s : Bool) :
    (ofTable T).strip s = T.strip s := by
  cases s <;> rfl

/-! ## The row of the schedule -/

/-- The rotation table of the live map at a row. -/
def stepRot (step : FieldedCheckerboardStep) : List ℕ := step.1.1.1.2.1.1

/-- The pairing table of the live map at a row. -/
def stepPair (step : FieldedCheckerboardStep) : List ℕ := step.1.1.1.2.1.2

/-- The original names of the darts at a row. -/
def stepName (step : FieldedCheckerboardStep) : List ℕ := step.1.1.1.1

/-- The dart of the move selected at a row. -/
def stepDart (step : FieldedCheckerboardStep) : ℕ :=
  match step.2.1 with
  | some mv => mv.2.1
  | none => 0

/-! ## Corners -/

/-- A node carries the label `l`. -/
def hasLabel (l : ℕ) (v : MacroVertex) : Bool := decide (v.1 = .inl l)

/-- The ribbon at a port of a node (`0` off the ports). -/
def portAt (v : MacroVertex) (j : ℕ) : ℕ := (v.2.getD j (0,false)).1

/-- **A node is the corner of an original dart**: a corner label and the leg ribbon of the dart at its first port. -/
def isCornerOf (C : CoreLabels) (o : ℕ) (v : MacroVertex) : Bool :=
  (hasLabel C.cornerP v || hasLabel C.cornerQ v) && decide (0 < v.2.length) && decide (portAt v 0 = legName o)

/-- The nodes of a drawing with their positions. -/
def indexed (vs : List MacroVertex) : List (ℕ × MacroVertex) := vs.mapIdx fun i v => (i,v)

/-- **The corner of an original dart** in a list of nodes, with its position. -/
def cornerAt? (C : CoreLabels) (vs : List MacroVertex) (o : ℕ) : Option (ℕ × MacroVertex) :=
  ((indexed vs).filter fun p => isCornerOf C o p.2).head?

/-- **The colour of an original dart**: black when its corner is drawn. -/
def readBlack (C : CoreLabels) (vs : List MacroVertex) (o : ℕ) : Bool := (cornerAt? C vs o).isSome

/-- **The shore of an original dart**: the shore of the label of its corner. -/
def readShore (C : CoreLabels) (vs : List MacroVertex) (o : ℕ) : Bool :=
  match cornerAt? C vs o with
  | some p => hasLabel C.cornerQ p.2
  | none => false

/-- **The incoming host ribbon of an original dart**: the second port of its corner. -/
def readHostIn (C : CoreLabels) (vs : List MacroVertex) (o : ℕ) : ℕ :=
  match cornerAt? C vs o with
  | some p => portAt p.2 1
  | none => 0

/-- The position of the corner of an original dart (the number of nodes when it is not drawn). -/
def cornerIdx (C : CoreLabels) (vs : List MacroVertex) (o : ℕ) : ℕ :=
  match cornerAt? C vs o with
  | some p => p.1
  | none => vs.length

/-- **The live map read at a row and a drawing**: rotation, pairing and names of the row, colours and shores of
the corners of the drawing. -/
def readMap (C : CoreLabels) (vs : List MacroVertex) (step : FieldedCheckerboardStep) : LiveMap where
  count := (stepRot step).length
  rot i := (stepRot step).getD i 0
  pair i := (stepPair step).getD i 0
  name i := (stepName step).getD i 0
  black i := readBlack C vs ((stepName step).getD i 0)
  shore i := readShore C vs ((stepName step).getD i 0)

/-! ## Stems -/

/-- **The node with a port on a ribbon**, other than the node at the position `avoid`, with its position. -/
def portNode? (vs : List MacroVertex) (r avoid : ℕ) : Option (ℕ × MacroVertex) :=
  ((indexed vs).filter fun p => decide (p.1 ≠ avoid) && decide (r ∈ p.2.2.map Prod.fst)).head?

/-- The state of the walk along a stem: the current leg ribbon, the position of the last node, the links passed (the
link nearest the root first) and whether the walk has stopped. -/
abbrev WalkState := ℕ × ℕ × List StripLink × Bool

/-- **One step of the walk along a stem** towards the root: the other node on the current leg ribbon is a strip of
the label `strip` with four ports, entered at its out leg (a link read from the root) or at its in leg (a link read
towards the root); otherwise the walk stops. -/
def walkStep (strip : ℕ) (vs : List MacroVertex) : WalkState → WalkState
  | (r,cur,acc,true) => (r,cur,acc,true)
  | (r,cur,acc,false) =>
      match portNode? vs r cur with
      | none => (r,cur,acc,true)
      | some (k,v) =>
          if hasLabel strip v && decide (v.2.length = 4) then
            if portAt v 2 = r then (portAt v 0,k,(portAt v 1,portAt v 3,r,true) :: acc,false)
            else if portAt v 0 = r then (portAt v 2,k,(portAt v 1,portAt v 3,r,false) :: acc,false)
            else (r,cur,acc,true)
          else (r,cur,acc,true)

/-- **The walk along a stem** from a leg ribbon, leaving the node at the position `c₀`, one step per node. -/
def walkFrom (strip : ℕ) (vs : List MacroVertex) (r₀ c₀ : ℕ) : WalkState :=
  vs.foldl (fun w _ => walkStep strip vs w) (r₀,c₀,[],false)

/-- The walk along the stem of an original dart: from its leg ribbon, through the strips of its shore. -/
def stemWalk (C : CoreLabels) (vs : List MacroVertex) (o : ℕ) : WalkState :=
  walkFrom (C.strip (readShore C vs o)) vs (legName o) (cornerIdx C vs o)

/-- **The root of the stem of an original dart.** -/
def readRoot (C : CoreLabels) (vs : List MacroVertex) (o : ℕ) : ℕ := (stemWalk C vs o).1

/-- **The links of the stem of an original dart**, from the root. -/
def readStem (C : CoreLabels) (vs : List MacroVertex) (o : ℕ) : List StripLink := (stemWalk C vs o).2.2.1

/-- **The legs of the COPY node at the root of the stem of an original dart.** -/
def readLegs (C : CoreLabels) (vs : List MacroVertex) (o : ℕ) : List ℕ :=
  match portNode? vs (stemWalk C vs o).1 (stemWalk C vs o).2.1 with
  | some p => p.2.2.map Prod.fst
  | none => []

/-! ## The data of the writers -/

variable (C : CoreLabels) (vs : List MacroVertex) (step : FieldedCheckerboardStep)

/-- The incoming host ribbons of the darts. -/
def hostInOf (i : ℕ) : ℕ := readHostIn C vs ((readMap C vs step).name i)

/-- The roots of the stems of the darts. -/
def rootOf (i : ℕ) : ℕ := readRoot C vs ((readMap C vs step).name i)

/-- The stems of the darts. -/
def stemOf (i : ℕ) : List StripLink := readStem C vs ((readMap C vs step).name i)

/-- The COPY legs of a vertex, read at its black dart (the dart itself, or the next one around the vertex). -/
def legsAt (v : ℕ) : List ℕ :=
  let M := readMap C vs step
  readLegs C vs (M.name (if M.black v then v else M.rot v))

end SymPlGH.Record.Direct.CoreProg
