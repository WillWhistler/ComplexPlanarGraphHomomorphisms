module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsStart

/-!
# The runs of the shaded bigon: the record before the juxtaposition (proof of Lemma 14.23)

After the rotations and the cups of the two contents, the row of the runs of the shaded bigon stands at the record
`Record.sbPreMerge`: the program and the expressions of the move, the trees after the re-rooting with the new
crossings of the grafts as trees of their own (`Record.sbNewCross`: the crossing `2b` by the string of `I`, and the
crossing `2b + 1 + i` by the string of the `i`-th tree of the left side, each with the inverse passage), and the two
faces across the bigon holding the contents of the pipeline after the cups (`Record.sbPr₄`), each with one entry:

* the first face reads the far sides of the crossings of the trees of the left side, the last first, the rest of the
  entry of `Q_y` and the entries before it, the entries after it, the near side of `2b`, and the items of the trees
  of the left side (`Record.sbRead₁`);
* the second face reads the far side of `2b`, the rest of the entry of `P_x` after `J`, the entries before it, the
  entries after it, and the stretch `J I` with each tree of the left side replaced by the near side of its crossing
  (`Record.sbRead₂`).

Every item is read through the re-rooting. The graft at `Q_y` reads the stretch with the near sides and then the far
sides (`ygR_ritems`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- **The stretch with each tree of the left side replaced by the near side of its crossing.** -/
def sbStretchNear : List (Bool × RTree) → List ℕ → List (Option ℕ) → List RItem
  | [], _, _ => []
  | f :: fs, keys, nodes =>
    if f.1 then f.2.ritems ++ sbStretchNear fs keys nodes
    else match nodes.headD none with
      | some p => ⟨keys.headD 0, some false, p⟩ :: sbStretchNear fs keys.tail nodes.tail
      | none => sbStretchNear fs keys.tail nodes.tail

/-- **The far sides of the crossings of the trees of the left side**, the last first. -/
def sbStretchFar : List (Bool × RTree) → List ℕ → List (Option ℕ) → List RItem
  | [], _, _ => []
  | f :: fs, keys, nodes =>
    if f.1 then sbStretchFar fs keys nodes
    else match nodes.headD none with
      | some p => sbStretchFar fs keys.tail nodes.tail ++ [⟨keys.headD 0, some true, p⟩]
      | none => sbStretchFar fs keys.tail nodes.tail

/-- **The new crossings of the trees of the left side**, each a tree of its own, with the inverse passage. -/
def sbStretchCross : List (Bool × RTree) → List ℕ → List (Option ℕ) → List (ℕ × RTree)
  | [], _, _ => []
  | f :: fs, keys, nodes =>
    if f.1 then sbStretchCross fs keys nodes
    else match nodes.headD none with
      | some p => (0, .crossing (keys.headD 0) p true (.equality .nil)) :: sbStretchCross fs keys.tail nodes.tail
      | none => sbStretchCross fs keys.tail nodes.tail

/-- **The graft at `Q_y` reads the stretch with the near sides, then the far sides.** -/
theorem ygR_ritems : ∀ (fs : List (Bool × RTree)) (keys : List ℕ) (nodes : List (Option ℕ)),
    (ygR fs keys nodes).ritems = sbStretchNear fs keys nodes ++ sbStretchFar fs keys nodes
  | [], _, _ => rfl
  | f :: fs, keys, nodes => by
    unfold ygR sbStretchNear sbStretchFar
    by_cases h : f.1
    · simp only [h, ↓reduceIte, RTree.ritems, RForest.ritems, List.append_nil, ygR_ritems fs keys nodes,
        List.append_assoc]
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      cases nodes.headD none with
      | none => exact ygR_ritems fs keys.tail nodes.tail
      | some p =>
        simp only [RTree.ritems, ygR_ritems fs keys.tail nodes.tail, List.cons_append, List.append_assoc]

namespace Record

variable (r : Record) (d : ℕ)

/-- The keys of the crossings of the trees of the left side. -/
def sbLeftKeys : List ℕ := (List.range (r.sbParts d).sL.1.length).map fun i => 2 * r.sbKeyBound + 1 + i

/-- The stretch `J I`. -/
abbrev sbJI : List (Bool × RTree) := (r.sbParts d).J ++ (r.sbParts d).I

/-- The items of the trees of the left side. -/
def sbLeftItems : List RItem := ((r.sbJI d).filter fun f => !f.1).flatMap fun f => f.2.ritems

/-- The entries of the first face after the entry of `Q_y`, against the walk. -/
def sbRotO₁ : List RItem := ((r.sbF₁ d).2.1.drop ((r.sbF₁ d).1.idxOf (r.graph.sbQ d) + 1)).reverse.flatten

/-- The entries of the second face after the entry of `P_x`, against the walk. -/
def sbRotO₂ : List RItem := ((r.sbF₂ d).2.1.drop ((r.sbF₂ d).1.idxOf (r.graph.sbP d) + 1)).reverse.flatten

/-- The side `c` of the crossing `2b` by the string of `I`, when that string has a node. -/
def sbSide2b (c : Bool) : List RItem :=
  match (r.sbParts d).sI.1 with
  | some p => [⟨2 * r.sbKeyBound, some c, p⟩]
  | none => []

/-- **The new crossings of the grafts**, each a tree of its own, with the inverse passage. -/
def sbNewCross : List (ℕ × RTree) :=
  (match (r.sbParts d).sI.1 with
    | some p => [(0, RTree.crossing (2 * r.sbKeyBound) p true (.equality .nil))]
    | none => []) ++ sbStretchCross (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1

/-- **The reading of the first face before the juxtaposition.** -/
def sbRead₁ : List RItem :=
  (sbStretchFar (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1 ++ r.sbY₁ d ++ r.sbRotO₁ d ++ r.sbSide2b d false ++
    r.sbLeftItems d).map (relabel r.sbKeyBound (r.sbRrKeys d))

/-- **The reading of the second face before the juxtaposition.** -/
def sbRead₂ : List RItem :=
  (r.sbSide2b d true ++ r.sbRest₂ d ++ r.sbZ₂ d ++ r.sbRotO₂ d ++
    sbStretchNear (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1).map (relabel r.sbKeyBound (r.sbRrKeys d))

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- **The record before the juxtaposition**: the program and the expressions of the move, the trees after the
re-rooting with the new crossings, and the two faces across the bigon holding the contents after the cups. -/
def sbPreMerge : Record :=
  { r.sbRrE d ops with
    vertexTrees := r.sbRrTrees d ++ r.sbNewCross d
    faces := ((r.sbRrE d ops).faces.set (r.sbI₁ d)
        ((r.faces.getD (r.sbI₁ d) ([], [], 0)).1, [r.sbRead₁ d], (r.sbPr₄ d ops).contentOf 0)).set (r.sbI₂ d)
        ((r.faces.getD (r.sbI₂ d) ([], [], 0)).1, [r.sbRead₂ d], (r.sbPr₄ d ops).contentOf 1) }

theorem sbPreMerge_program : (r.sbPreMerge d ops).program = (r.sbF d ops).program := rfl
theorem sbPreMerge_exprs : (r.sbPreMerge d ops).exprs = (r.sbF d ops).exprs := rfl
theorem sbPreMerge_stretches : (r.sbPreMerge d ops).stretches = r.stretches := rfl

end Record

end SymPlGH.Paper.Section14Record
