module

public import SymPlGH.Problem.Qrim.QrimNumberedContour
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Read physical Q-rim contacts at their original directed addresses

A contour occurrence retains the old dart number, the shore of
its next vertex and that vertex's original site number. The column
contacts and the intervening P-carried crossings use one issued row.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.Bridge SymPlGH.Complexity.Structured
open scoped Classical

/-- A Q-rim contact: a dart number with its direction and an address. -/
abbrev QrimContact := ℕ × (Bool × ℕ)

abbrev N_qrimNumberedContacts := natBitEncoding
abbrev B_qrimNumberedContacts := boolBitEncoding
abbrev QrimNumberedContacts.Sides := listBitEncoding B_qrimNumberedContacts
open QrimNumberedContacts
abbrev OldEdges := listBitEncoding bodyEdgeMarkBits
abbrev QrimNumberedContacts.Host := prodBitEncoding OldEdges Sides
abbrev One_qrimNumberedContacts := prodBitEncoding Host N_qrimNumberedContacts
/-- The bit encoding of `QrimContact`. -/
abbrev qrimContactBits : BitEncoding QrimContact := prodBitEncoding N_qrimNumberedContacts (prodBitEncoding B_qrimNumberedContacts N_qrimNumberedContacts)

def qrimContactAtProgram : Program ((List BodyEdgeMark × List Bool) × ℕ) QrimContact One_qrimNumberedContacts qrimContactBits := by
  let data := projectFirst Host N_qrimNumberedContacts
  let dart := projectSecond Host N_qrimNumberedContacts
  let edges := (projectFirst OldEdges Sides).comp data
  let sides := (projectSecond OldEdges Sides).comp data
  let atEdge := (selectFramedListGetD bodyEdgeMarkBits (false,0,0)).comp
    ((divTwo.comp dart).fanout edges)
  let span := (projectSecond B_qrimNumberedContacts (prodBitEncoding N_qrimNumberedContacts N_qrimNumberedContacts)).comp atEdge
  let left := (projectFirst N_qrimNumberedContacts N_qrimNumberedContacts).comp span
  let right := (projectSecond N_qrimNumberedContacts N_qrimNumberedContacts).comp span
  let target := (selectByBool N_qrimNumberedContacts).comp ((parity.comp dart).fanout (right.fanout left))
  let column := (selectFramedListGetD B_qrimNumberedContacts false).comp (target.fanout sides)
  exact dart.fanout (column.fanout target)

private theorem qrimContactAtProgram_run (edges : List BodyEdgeMark) (sides : List Bool) (d : ℕ) :
    (qrimContactAtProgram.run ((edges,sides),d)) =
      let edge := edges[d/2]?.getD (false,0,0)
      let target := if d%2 = 1 then edge.2.2 else edge.2.1
      (d,sides[target]?.getD false,target) := by
  simp [qrimContactAtProgram]

/-- Keep both kinds of event, in the exact order of the emitted contour. -/
def numberedQrimContactsProgram : Program ((List BodyEdgeMark × List Bool) × List ℕ) (List QrimContact)
    (prodBitEncoding Host (listBitEncoding N_qrimNumberedContacts)) (listBitEncoding qrimContactBits) :=
  retainedWordRow qrimContactAtProgram

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.PlaneDrawing Kasteleyn

variable {V E : Type} {G : MultiGraph V E}

/-- The two original numeric names in a contact, with its opposite shore. -/
def realQrimContact (site : V ↪ ℕ) (number : E ↪ ℕ) (column : V → Bool) (d : Dart E) : QrimContact :=
  (bodyPortNumber number d,column (G.dartPair d).2,site (G.dartPair d).2)

private theorem qrimContactAtProgram_original (body : G.SelectedSubgraph) (edges : List E) (number : E ↪ ℕ)
    (edgeIDs : ∀ i : Fin edges.length, number (edges.get i) = i.val) (site : V ↪ ℕ)
    (sides : List Bool) (column : V → Bool) (siteRead : ∀ v, sides[site v]?.getD false = column v)
    (d : Dart E) (present : d.1 ∈ edges) :
    qrimContactAtProgram.run ((body.numberedBodyTreeIncidence site edges,sides),bodyPortNumber number d) =
      realQrimContact (G := G) site number column d := by
  rcases d with ⟨e,dir⟩
  obtain ⟨i,same⟩ := List.mem_iff_get.mp present
  have index : number e = i.val := (congrArg number same).symm.trans (edgeIDs i)
  have lookup : ((body.numberedBodyTreeIncidence site edges)[number e]?.getD (false,0,0)).2 =
      (site (G.src e),site (G.dst e)) := by
    rw [index]
    unfold SelectedSubgraph.numberedBodyTreeIncidence
    rw [List.getElem?_map,List.getElem?_eq_getElem i.isLt]
    change (site (G.src (edges.get i)),site (G.dst (edges.get i))) = _
    rw [same]
  have side : (bodyPortNumber number (e,dir)) % 2 = 1 ↔ dir = true := by
    cases dir <;> simp [bodyPortNumber,bodyDartNumber]
  have edge : bodyPortNumber number (e,dir) / 2 = number e := bodyDartNumber_edge (number e) dir
  rw [qrimContactAtProgram_run]
  dsimp only
  rw [edge, lookup]
  cases dir <;> simp [side, realQrimContact, MultiGraph.dartPair, siteRead]

/-- The actual numbered mixed contour reads all original endpoints, with
column contacts and non-tree returns kept together and no renumbering. -/
theorem numberedQrimContactsProgram_atContour {D : PlaneDrawing G} {atlas : ExactRibbonAtlas D}
    {returns : Finset E} {c : G.Components returns} (row : QrimComponentContour atlas returns c)
    (site : V ↪ ℕ) (number : E ↪ ℕ) (edges : List E) (allEdges : ∀ e, e ∈ edges)
    (edgeIDs : ∀ i : Fin edges.length, number (edges.get i) = i.val)
    (sides : List Bool) (column : V → Bool) (siteRead : ∀ v, sides[site v]?.getD false = column v)
    (input : QrimContourInput)
    (marks : input.1.1 = (qrimReturnComponent returns c).numberedBodyTreeIncidence site edges)
    (literal : (numberedQrimContourProgram.run input).1 = row.word.map (bodyPortNumber number)) :
    numberedQrimContactsProgram.run ((input.1.1,sides),(numberedQrimContourProgram.run input).1) =
      row.word.map (realQrimContact (G := G) site number column) := by
  rw [literal,marks]
  simp only [numberedQrimContactsProgram, retainedWordRow_run, List.map_map]
  exact List.map_congr_left (fun d _ => qrimContactAtProgram_original
    (qrimReturnComponent returns c) edges number edgeIDs site sides column siteRead d (allEdges d.1))

end SymPlGH.TwoSorted
