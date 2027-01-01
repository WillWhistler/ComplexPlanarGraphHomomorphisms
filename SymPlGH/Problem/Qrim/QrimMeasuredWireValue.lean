module

public import SymPlGH.Problem.Qrim.QrimPlacedRimGraph
public import SymPlGH.Problem.Qrim.QrimWireTape
public import SymPlGH.Problem.Qrim.QrimWireCycle

/-!
# Value and exact private count at the placed original rim

The typed cycle follows the same cap tips and paid Q pins as the
placed graph. Its original column list is unchanged. The private
width correction uses the same row read by the numeric writer.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.QrimPlacedRows

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.PlaneDrawing Kasteleyn
open scoped Classical BigOperators

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G} {A : ExactRibbonAtlas D}
  {returns : Finset E} {column : V → Bool} (C : QrimPlacedRows A returns column)

/-- The column vertices. -/
abbrev Column (_ : QrimPlacedRows A returns column) := {v : V // column v = true}

/-- The positions of the contour word of a rim component. -/
abbrev Index (c : QrimRowComponent G returns column) :=
  Fin (C.row c).contour.word.length

/-- The positions of a contour word whose dart ends outside the column. -/
abbrev ReturnIndex (c : QrimRowComponent G returns column) :=
  {i : C.Index c // column (G.dartPair (C.dart ⟨c,i⟩)).2 = false}

/-- Actual cap tips followed by the actual Q ports of the
retained returns of this one row. -/
abbrev WirePrivate (c : QrimRowComponent G returns column) :=
  (C.Index c × Bool) ⊕ (C.ReturnIndex c × Bool)

def visitSites {c : QrimRowComponent G returns column} (i : C.Index c) :
    List (C.Column ⊕ C.WirePrivate c) :=
  let d := C.dart ⟨c,i⟩
  .inr (.inl (i,!d.2)) ::
    (if atColumn : column (G.dartPair d).2 = true
     then [.inl ⟨(G.dartPair d).2,atColumn⟩]
     else
       let p : C.ReturnIndex c := ⟨i,Bool.eq_false_of_not_eq_true atColumn⟩
       [.inr (.inr (p,!d.2)),.inr (.inr (p,d.2))]) ++ [.inr (.inl (i,d.2))]

/-- The wire sites of a rim component, listed along its contour word. -/
def wireSites (c : QrimRowComponent G returns column) : List (C.Column ⊕ C.WirePrivate c) :=
  (List.finRange (C.row c).contour.word.length).flatMap C.visitSites

/-- The wire sites of a column include its private vertex. -/
theorem wireSites_uses_private (c : QrimRowComponent G returns column) (w : C.WirePrivate c) :
    .inr w ∈ C.wireSites c := by
  rcases w with ⟨i,b⟩ | ⟨i,b⟩
  · apply List.mem_flatMap.mpr ⟨i,by simp,?_⟩
    by_cases col : column (G.dartPair (C.dart ⟨c,i⟩)).2 = true <;>
      cases direction : (C.dart ⟨c,i⟩).2 <;> cases b <;> simp [visitSites,col,direction]
  · apply List.mem_flatMap.mpr ⟨i.val,by simp,?_⟩
    cases direction : (C.dart ⟨c,i.val⟩).2 <;> cases b <;> simp [visitSites,i.property,direction]

private theorem mapped_darts (c : QrimRowComponent G returns column) :
    (List.finRange (C.row c).contour.word.length).map (fun i => C.dart ⟨c,i⟩) =
      (C.row c).contour.word := by
  apply List.ext_getElem
  · simp
  · intro i left right
    simp only [List.getElem_map,List.getElem_finRange]
    rfl

/-- The old sites in the contracted cycle are exactly the old
column contacts of the original return component, in order. -/
theorem wireSites_columns (c : QrimRowComponent G returns column) :
    (C.wireSites c).filterMap (Sum.elim some (fun _ => none)) =
      qrimColumnContacts G column (C.row c).contour.word := by
  rw [wireSites,List.filterMap_flatMap,qrimColumnContacts]
  conv_rhs => rw [← C.mapped_darts c,List.filterMap_map]
  have one (i : C.Index c) :
      (C.visitSites i).filterMap (Sum.elim some (fun _ => none)) =
        (if atColumn : column (G.dartPair (C.dart ⟨c,i⟩)).2 = true
          then some (⟨(G.dartPair (C.dart ⟨c,i⟩)).2,atColumn⟩ : C.Column) else none).toList := by
    by_cases col : column (G.dartPair (C.dart ⟨c,i⟩)).2 = true <;> simp [visitSites,col,List.filterMap_cons]
  generalize List.finRange (C.row c).contour.word.length = indices
  induction indices with
  | nil => rfl
  | cons i rest ih =>
    rw [List.flatMap_cons,one,ih]
    by_cases col : column (G.dartPair (C.dart ⟨c,i⟩)).2 = true <;>
      simp [Function.comp_apply,col]

/-- Each actual cap and return pin uses the original directed
address, on the same row that the numbered wire builder reads. -/
theorem wirePrivate_card_atNumberedRow (c : QrimRowComponent G returns column) (site : V ↪ ℕ)
    (number : E ↪ ℕ) :
    Fintype.card (C.WirePrivate c) =
      ((numberedQrimWireSitesProgram.run
        ((C.row c).contour.word.map (realQrimContact (G := G) site number column))).filterMap
          (Sum.elim (fun _ => none) some)).length := by
  have indexSet :
      ((List.finRange (C.row c).contour.word.length).filter
        (fun i => decide (column (G.dartPair (C.dart ⟨c,i⟩)).2 = false))).toFinset =
      Finset.univ.filter (fun i : C.Index c => column (G.dartPair (C.dart ⟨c,i⟩)).2 = false) := by
    ext i
    simp
  have returnCount :
      Fintype.card (C.ReturnIndex c) =
        (((C.row c).contour.word.map (realQrimContact (G := G) site number column)).filter
          fun p => !p.2.1).length := by
    rw [Fintype.card_subtype,← indexSet,List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
    conv_rhs => rw [← C.mapped_darts c,List.map_map,List.filter_map,List.length_map]
    congr 2
  rw [numberedQrimWireSitesProgram_private_count]
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
    returnCount,List.length_map]
  omega

/-- Contract the paid Q cycle on one actual row and retain its
physical cap-tip count from the numbered graph. -/
theorem wireCycle_value_atNumberedRow {Y Q K : Type*} [Fintype Y] [CommSemiring K]
    (c : QrimRowComponent G returns column) (site : V ↪ ℕ) (number : E ↪ ℕ)
    (tag : Y → Q) (width : ℕ) (uniform : ∀ i : Y, Nat.card {j : Y // tag j = tag i} = width)
    (mask : Y → Y → K) (entry : ∀ i j, mask i j = if tag i = tag j then 1 else 0)
    (a : C.Column → Y) (root : C.Column)
    (rootAt : root ∈ qrimColumnContacts G column (C.row c).contour.word) :
    let printed := numberedQrimWireSitesProgram.run
      ((C.row c).contour.word.map (realQrimContact (G := G) site number column))
    (∑ fresh : C.WirePrivate c → Y, ((qRimEdges (C.wireSites c)).map (fun e =>
      mask (Sum.elim a fresh e.1) (Sum.elim a fresh e.2))).prod) =
      (width : K)^((printed.filterMap (Sum.elim (fun _ => none) some)).length) *
        ((qRimEdges (qrimColumnContacts G column (C.row c).contour.word)).map
          (fun e => mask (a e.1) (a e.2))).prod := by
  dsimp only
  have atRoot : Sum.inl root ∈ C.wireSites c := by
    have part : root ∈ (C.wireSites c).filterMap (Sum.elim some (fun _ => none)) :=
      (C.wireSites_columns c).symm ▸ rootAt
    obtain ⟨p,visible,read⟩ := List.mem_filterMap.mp part
    rcases p with x | w
    · exact (Option.some.inj read : x = root) ▸ visible
    · cases read
  have value := qrimWireCycle_contract tag width uniform mask entry (C.wireSites c)
    (C.wireSites_uses_private c) root atRoot a
  rw [C.wireSites_columns c,C.wirePrivate_card_atNumberedRow c site number] at value
  exact value

end SymPlGH.TwoSorted.QrimPlacedRows
