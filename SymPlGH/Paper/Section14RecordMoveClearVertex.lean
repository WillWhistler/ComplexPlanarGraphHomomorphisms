module

public import SymPlGH.Paper.Section14RecordMoveWBBare
public import SymPlGH.Paper.Section14RecordMoveWLP
public import SymPlGH.Paper.Section14RecordNorm

/-!
# The clearing of the root tree of one vertex of a record (Theorem 14.10, Lemma 14.11, Lemma 14.23)

Before the unshaded bigon and the unshaded doubled leaf the tree of a vertex is seen from a black corner `x` of the
vertex and made bare there (proof of Lemma 14.23, `The program of the strings`: a crossing moved across an equality
tensor becomes one crossing on each further leg): every crossing is moved down to the leaves, so that the tree is one
equality tensor over chains, each one crossing by the concatenated string of its stack over a leaf (a corner leaf, a
readout leaf, which absorbs the stack, or an empty equality tensor). On the record (`Record.clearVertex`):

* the tree of the vertex is re-rooted at the corner leaf of `x` (`RTree.rerootIn`, the old root corner attached where
  the root leg was), and then made bare (`RTree.bare`); between two consecutive chains below a stack whose string is
  the node `P` of the program the cup of `P` joins the second sides of the first chain to the first sides of the next
  (`RTree.bareGaps`);
* the leading chains without corner leaf (the grafts, which lie in the white corner after the root) leave the tree and
  end the stretch on the edge of `x`; the other chains are the further legs of one equality tensor (`RTree.collapse`:
  one chain alone is the tree);
* the entry of every dart of a face whose sector is a white corner of the vertex reads the items of the cleared tree
  in that corner, after the items of the stretch on its edge (`clearEntry`): a regrouping of the same legs with the
  legs of the cups inserted;
* the content of every face receives the cups that lie in its reading (`placeCups`): each cup is placed at its
  letter both in the map of the base-vector form of the content and in the content (`formSound_placeCup`), and the
  form of the content is replaced by the new one.

The dart code, the exponent, the corner leaves and the readout leaves of the trees do not change.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-! ## The contour with corners and gaps -/

/-- **A token of the contour of a cleared tree**: an item, a corner leaf, or a gap between two chains with the node of
the string of their common stack (none without a stack). -/
inductive CTok
  | item (it : RItem)
  | corner (c : ℕ)
  | gap (p : Option ℕ)

mutual
/-- The items and corner leaves of a tree in contour order. -/
def RTree.toks : RTree → List CTok
  | .equality cs => cs.toks
  | .crossing key p _ c => .item ⟨key, some false, p⟩ :: (c.toks ++ [.item ⟨key, some true, p⟩])
  | .readout key _ p _ => [.item ⟨key, none, p⟩]
  | .corner c => [.corner c]

/-- The items and corner leaves of a forest in contour order. -/
def RForest.toks : RForest → List CTok
  | .nil => []
  | .cons t rest => t.toks ++ rest.toks
end

mutual
/-- **The gaps of the clearing of a tree** below a stack whose string is the node `acc`: for every two consecutive
chains of `RTree.bare acc t s`, the node of the string of their common stack. -/
def RTree.bareGaps : Option ℕ → RTree → BState → List (Option ℕ)
  | _, .equality .nil, _ => []
  | acc, .equality (.cons t rest), s => RForest.bareGaps acc (.cons t rest) s
  | acc, .crossing _ p inv c, s =>
    RTree.bareGaps (some (pushNode s.1 acc p inv).1) c ((pushNode s.1 acc p inv).2, s.2)
  | _, .readout _ _ _ _, _ => []
  | _, .corner _, _ => []

/-- The gaps of the clearing of a forest: those of each tree, and one between the chains of two consecutive trees. -/
def RForest.bareGaps : Option ℕ → RForest → BState → List (Option ℕ)
  | _, .nil, _ => []
  | acc, .cons t .nil, s => RTree.bareGaps acc t s
  | acc, .cons t (.cons t' rest), s =>
    RTree.bareGaps acc t s ++ acc :: RForest.bareGaps acc (.cons t' rest) (RTree.bare acc t s).2
end

/-- The contour of a list of chains with the gaps between them. -/
def chainToks : List RTree → List (Option ℕ) → List CTok
  | [], _ => []
  | [c], _ => c.toks
  | c :: c' :: cs, g :: gs => c.toks ++ CTok.gap g :: chainToks (c' :: cs) gs
  | c :: c' :: cs, [] => c.toks ++ chainToks (c' :: cs) []

/-- **The sectors of a contour**: the tokens between consecutive corner leaves (one more sector than corners). -/
def splitCorners : List CTok → List (List CTok)
  | [] => [[]]
  | .corner _ :: rest => [] :: splitCorners rest
  | t :: rest =>
    match splitCorners rest with
    | s :: ss => (t :: s) :: ss
    | [] => [[t]]

/-- The items of a sector. -/
def secItems (s : List CTok) : List RItem := s.filterMap fun | .item it => some it | _ => none

/-- **The cups of a sector**, at their letters: for every gap below a stack with the node `p`, the letter where the
cup of `p` begins (the last `|p|` letters of the chain before the gap), counted from `n`. -/
def secCups (ws : WordProgram) : List CTok → ℕ → List (ℕ × ℕ)
  | [], _ => []
  | .item it :: rest, n => secCups ws rest (n + (ws.word it.node).length)
  | .gap (some p) :: rest, n => (n - (ws.word p).length, p) :: secCups ws rest n
  | _ :: rest, n => secCups ws rest n

/-! ## Darts -/

namespace DartCode

variable (c : DartCode)

/-- Two darts are at one vertex. -/
def sameVertex (i j : ℕ) : Bool := (List.range (c.count + 1)).any fun k => c.L^[k] i == j

/-- The name of the corner at a dart. -/
def cname (i : ℕ) : ℕ := c.cornerNames.getD i 0

/-- **The sector of a white corner** of the vertex rooted at `x`, among `n` sectors: the corners after the root are
`L⁻¹ x, L⁻² x, …`, the white ones at the odd powers. -/
def sectorOf (x n : ℕ) (i : ℕ) : Option ℕ := (List.range n).find? fun j => c.Linv^[2 * j + 1] x == i

end DartCode

/-! ## The readings and the contents -/

/-- **The entry of a dart after the clearing**: when the corner of its sector is the white corner `j` of the vertex,
the items of the stretch on its edge, then the items of the cleared tree in that corner. -/
def clearEntry (r : Record) (x : ℕ) (secs : List (List CTok)) (a a' : ℕ) (en : List RItem) : List RItem :=
  match r.graph.sectorOf x secs.length (r.graph.R a') with
  | some j => en.take (r.stretchItems (r.graph.R a)).length ++ secItems (secs.getD j [])
  | none => en

/-- The cups of the entry of a dart after the clearing, at their letters in the entry. -/
def clearEntryCups (r : Record) (ws : WordProgram) (x : ℕ) (secs : List (List CTok)) (a a' : ℕ) (en : List RItem) :
    List (ℕ × ℕ) :=
  match r.graph.sectorOf x secs.length (r.graph.R a') with
  | some j => secCups ws (secs.getD j []) (itemsLetters ws (en.take (r.stretchItems (r.graph.R a)).length))
  | none => []

/-- The darts of a face, each with the dart before it, and their entries. -/
def faceSlots (f : List ℕ × List (List RItem) × ℕ) : List ((ℕ × ℕ) × List RItem) :=
  (f.1.zip (f.1.rotate (f.1.length - 1))).zip f.2.1

/-- The new entries of a face, dart by dart. -/
def clearEntries (r : Record) (x : ℕ) (secs : List (List CTok)) (f : List ℕ × List (List RItem) × ℕ) :
    List (List RItem) :=
  (faceSlots f).map fun p => clearEntry r x secs p.1.1 p.1.2 p.2

/-- The cups of a run of darts of a face (each with the dart before it and its entry), read in the order given, at
their letters from the start of the run. -/
def runCups (r : Record) (ws : WordProgram) (x : ℕ) (secs : List (List CTok)) :
    List ((ℕ × ℕ) × List RItem) → List (ℕ × ℕ)
  | [] => []
  | q :: qs => clearEntryCups r ws x secs q.1.1 q.1.2 q.2 ++
      (runCups r ws x secs qs).map fun c => (itemsLetters ws (clearEntry r x secs q.1.1 q.1.2 q.2) + c.1, c.2)

/-- **The cups of a face after the clearing**, at their letters in its reading (the entries against the order of the
darts), in the order of the reading. -/
def clearFaceCups (r : Record) (ws : WordProgram) (x : ℕ) (secs : List (List CTok))
    (f : List ℕ × List (List RItem) × ℕ) : List (ℕ × ℕ) :=
  runCups r ws x secs (faceSlots f).reverse

/-- The expressions, the forms and the content node while cups are placed. -/
abbrev CupState := List ENode × List BVForm × ℕ

/-- **One cup placed** at the letter `c.1` of the content, by the string of the node `c.2`: in the map of the form of
the content and in the content; the form of the content becomes the new form. -/
def placeOneCup (s : CupState) (c : ℕ × ℕ) : CupState :=
  match s.2.1.find? fun fm => fm.node == s.2.2 with
  | some fm =>
    (s.1 ++ [.placeCup c.2 fm.map c.1, .placeCup c.2 s.2.2 c.1],
      s.2.1.map (fun g => if g.node = s.2.2 then ⟨s.1.length + 1, fm.right, fm.left, s.1.length⟩ else g),
      s.1.length + 1)
  | none => (s.1 ++ [.placeCup c.2 s.2.2 c.1], s.2.1, s.1.length)

/-- The cups of a face placed one after the other, in the order of its reading. -/
def placeCups (s : CupState) (cups : List (ℕ × ℕ)) : CupState := cups.foldl placeOneCup s

/-- **The faces after the clearing**, with the expressions and the forms: each face with its new entries and its
content with its cups placed. -/
def clearFaces (r : Record) (ws : WordProgram) (x : ℕ) (secs : List (List CTok)) :
    List (List ℕ × List (List RItem) × ℕ) → List ENode × List BVForm →
      List (List ℕ × List (List RItem) × ℕ) × List ENode × List BVForm
  | [], s => ([], s)
  | f :: fs, s =>
    let t := placeCups (s.1, s.2, f.2.2) (clearFaceCups r ws x secs f)
    let rest := clearFaces r ws x secs fs (t.1, t.2.1)
    ((f.1, clearEntries r x secs f, t.2.2) :: rest.1, rest.2)

/-! ## The clearing -/

/-- The stretch on the edge of the dart `i` with more hanging trees at its end (the first stretch of that edge, or a
new one). -/
def appendStretch (ss : List (ℕ × List (Bool × RTree))) (i : ℕ) (more : List (Bool × RTree)) :
    List (ℕ × List (Bool × RTree)) :=
  if ss.findIdx (fun s => s.1 == i) < ss.length then
    ss.modify (ss.findIdx fun s => s.1 == i) fun s => (s.1, s.2 ++ more)
  else if more = [] then ss else ss ++ [(i, more)]

/-- The tree of the vertex of the black corner `x`, re-rooted there (keys on the path moved above `b`); kept when it
is rooted there or has no corner leaf of `x`. -/
def rerootAt (c : DartCode) (b x ρ : ℕ) (t : RTree) : RTree :=
  if ρ ≠ x ∧ c.cname x ∈ t.cornerNames then t.rerootIn b (c.cname x) (.corner (c.cname ρ)) else t

/-- The place in the list of vertex trees of the vertex that holds the dart `x`. -/
def Record.hubIndex (r : Record) (x : ℕ) : ℕ := r.vertexTrees.findIdx fun v => r.graph.sameVertex v.1 x

/-- **The tree of a vertex cleared at its black corner `x`**: the root dart `ρ` of the vertex record holding `x`, the
chains of its tree re-rooted at `x`, their gaps, and the program after the clearing. -/
def Record.clearData (r : Record) (x : ℕ) : Option (ℕ × List RTree × List (Option ℕ) × WordProgram) :=
  if h : r.hubIndex x < r.vertexTrees.length then
    some ((r.vertexTrees[r.hubIndex x]).1,
      ((rerootAt r.graph r.freshKey x (r.vertexTrees[r.hubIndex x]).1 (r.vertexTrees[r.hubIndex x]).2).bare none
        (r.program, r.freshKey + r.freshKey)).1,
      (rerootAt r.graph r.freshKey x (r.vertexTrees[r.hubIndex x]).1 (r.vertexTrees[r.hubIndex x]).2).bareGaps none
        (r.program, r.freshKey + r.freshKey),
      ((rerootAt r.graph r.freshKey x (r.vertexTrees[r.hubIndex x]).1 (r.vertexTrees[r.hubIndex x]).2).bare none
        (r.program, r.freshKey + r.freshKey)).2.1)
  else none

/-- **The clearing of the tree of the vertex of the black corner `x`** (proof of Theorem 14.10, `Clearing`; proof of
Lemma 14.11): the tree re-rooted at `x` and made bare, its leading chains without corner leaf moved to the end of the
stretch on the edge of `x`, the entries of the darts whose sectors are its white corners read from the cleared tree,
and the cups placed in the contents. The record is unchanged when no vertex holds `x`. -/
def Record.clearVertex (r : Record) (x : ℕ) : Record :=
  match r.clearData x with
  | none => r
  | some (_, ch, gp, ws) =>
    let F := clearFaces r ws x (splitCorners (chainToks ch gp)) r.faces (r.exprs, r.forms)
    { r with
      vertexTrees := r.vertexTrees.set (r.hubIndex x)
        (x, RTree.collapse (ch.dropWhile fun t => t.cornerNames.isEmpty))
      stretches := appendStretch r.stretches (r.graph.R x)
        ((ch.takeWhile fun t => t.cornerNames.isEmpty).map fun g => (r.graph.shore.getD x false, g))
      faces := F.1
      program := ws
      exprs := F.2.1
      forms := F.2.2 }

end SymPlGH.Paper.Section14Record
