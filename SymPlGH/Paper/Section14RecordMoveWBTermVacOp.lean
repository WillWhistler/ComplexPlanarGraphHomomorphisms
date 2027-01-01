module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacRec
public import SymPlGH.Paper.Section14RecordMoveWBCode

/-!
# The unshaded bigon on records: the vacuum step on the record (Theorem 14.10, `The content`)

The base vector `β_N` of the left side of the term of the disk is moved out of the bigon through the crossing on the
leg of the deleted `Q` (proof of Theorem 14.10; proof of Lemma 14.23, `The unshaded bigon`: "its leaf of the program
is added to the node that crosses the leg of the right vertex, a regrouping"). On the record, at the dart `i` of the
bigon on `L` (`φ i = F i` its other dart, `kb = L⁻¹ (R i)` the dart of the deleted `Q`, `k` its corner name):

* the program gets the nodes `vacNodes` of the letter `M` of `N` joined to the crossing just above `k`;
* the tree of the vertex of `φ i` gets the joined crossing `κQ` (a new key) in place of that crossing
  (`RTree.vacAt`);
* the items of the old crossing in the readings become items of `κQ` (`RItem.vacRename`); when no crossing was above
  `k`, the near side of `κQ` ends the entry of `φ i` in the disk and its far side starts the sector of the entry after
  `R (L⁻¹ kb)`, after the items of its stretch (`vacInsert`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack

/-- **A key above every key of the trees and of the items of a record.** -/
def Record.vacFreshKey (r : Record) : ℕ :=
  ((r.rtrees.flatMap RTree.keys) ++ (r.faces.flatMap fun f => f.2.1.flatten.map RItem.key)).foldr max 0 + 1

theorem vac_lt_foldr_max_succ {l : List ℕ} {x : ℕ} (h : x ∈ l) : x < l.foldr max 0 + 1 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp h with rfl | h
      · omega
      · have := ih h
        omega

theorem Record.key_lt_vacFreshKey {r : Record} {κ : ℕ} (h : κ ∈ r.rtrees.flatMap RTree.keys) : κ < r.vacFreshKey :=
  vac_lt_foldr_max_succ (List.mem_append_left _ h)

theorem Record.item_lt_vacFreshKey {r : Record} {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces)
    {it : RItem} (hit : it ∈ f.2.1.flatten) : it.key < r.vacFreshKey :=
  vac_lt_foldr_max_succ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨f, hf, List.mem_map_of_mem hit⟩))

/-- **The item of the old crossing `κ` becomes an item of the joined crossing `κQ` by `pQ`.** -/
def RItem.vacRename (κ κQ pQ : ℕ) (it : RItem) : RItem := if it.key = κ then ⟨κQ, it.side, pQ⟩ else it

/-- The other dart `φ i` of the bigon. -/
def DartCode.vacPhi (c : DartCode) (i : ℕ) : ℕ := c.F i

/-- The dart `kb = L⁻¹ (R i)` of the deleted `Q`. -/
def DartCode.vacKb (c : DartCode) (i : ℕ) : ℕ := c.Linv (c.R i)

/-- The dart `R (L⁻¹ kb)` whose edge holds the white corner beyond the stem of `kb`. -/
def DartCode.vacBeyond (c : DartCode) (i : ℕ) : ℕ := c.R (c.Linv (c.vacKb i))

/-- The dart after `w` in the list of the darts of a face (cyclically). -/
def nextIn (l : List ℕ) (w : ℕ) : ℕ := l.getD ((l.idxOf w + 1) % l.length) w

/-- **The two items of a crossing that is new**: its near side at the end of the entry of `φ i` in its face, its far
side in the face of `R (L⁻¹ kb)`, in the entry of the dart after it, after the items of the stretch of that dart. -/
def vacInsert (r : Record) (i κQ pQ : ℕ) (f : List ℕ × List (List RItem) × ℕ) : List ℕ × List (List RItem) × ℕ :=
  let f₁ : List ℕ × List (List RItem) × ℕ :=
    if r.graph.vacPhi i ∈ f.1 then
      (f.1, f.2.1.modify (f.1.idxOf (r.graph.vacPhi i)) (· ++ [⟨κQ, some false, pQ⟩]), f.2.2)
    else f
  if r.graph.vacBeyond i ∈ f₁.1 then
    (f₁.1, f₁.2.1.modify (f₁.1.idxOf (nextIn f₁.1 (r.graph.vacBeyond i))) (fun l =>
      l.take (r.stretchItems (r.graph.R (nextIn f₁.1 (r.graph.vacBeyond i)))).length ++ ⟨κQ, some true, pQ⟩ ::
        l.drop (r.stretchItems (r.graph.R (nextIn f₁.1 (r.graph.vacBeyond i)))).length), f₁.2.2)
  else f₁

/-- The corner name of the deleted `Q`. -/
def Record.vacCorner (r : Record) (i : ℕ) : ℕ := r.graph.cornerNames.getD (r.graph.vacKb i) 0

/-- The crossing just above the corner leaf of the deleted `Q`. -/
def Record.vacCross (r : Record) (i : ℕ) : Option (ℕ × ℕ × Bool) :=
  (r.wbTreeAt (r.graph.vacPhi i)).crossAt (r.vacCorner i)

/-- **The trees, the program and the readings after the vacuum of the letter `M` left the disk** at the dart `i`. -/
def Record.vacTrees (r : Record) (i : ℕ) (M : Letter) : Record :=
  { r with
    program := r.program ++ vacNodes r.program.length M (r.vacCross i)
    vertexTrees := r.vertexTrees.map fun w =>
      if w.1 = r.graph.vacPhi i then (w.1, w.2.vacAt (r.vacCorner i) r.vacFreshKey (vacNode r.program.length (r.vacCross i)))
      else w
    faces := match r.vacCross i with
      | some (κ, _, _) => r.faces.map fun f =>
          (f.1, f.2.1.map (List.map (RItem.vacRename κ r.vacFreshKey (vacNode r.program.length (r.vacCross i)))), f.2.2)
      | none => r.faces.map (vacInsert r i r.vacFreshKey (vacNode r.program.length (r.vacCross i))) }

end SymPlGH.Paper.Section14Record
