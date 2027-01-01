module

public import SymPlGH.Problem.Qrim.QrimNumberedSiteCensus
public import SymPlGH.Problem.Qrim.QrimNumberedReturnRead
public import Mathlib.Data.List.NodupEquivFin

/-!
# Name the physical Q-rim slots by their printed ranks

The drawing and numeric cut use the same old cap and return
directions. The three bijections below account for every reserved
column vertex, four-cut return block and paid crossing occurrence.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.QrimPlacedRows

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.PlaneDrawing
open SymPlGH.Complexity.Structured Kasteleyn
open scoped Classical

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G} {A : ExactRibbonAtlas D}
  {returns : Finset E} {column : V → Bool} (C : QrimPlacedRows A returns column)
  (input : QrimRowsInput) (site : V ↪ ℕ) (number : E ↪ ℕ)
  (component : {part // part ∈ numberedQrimRowPartsProgram.run input.1} ≃ QrimRowComponent G returns column)
  (read : ∀ p, numberedQrimOneContactRowProgram.run (input,p.val) =
    (p.val.headD 0,(C.row (component p)).contour.word.map (realQrimContact (G := G) site number column)))

def rankNamedRoster {α β : Type} [DecidableEq β] (word : List β) (unique : word.Nodup)
    (name : α ↪ β) (read : ∀ x, x ∈ word ↔ ∃ a : α, name a = x) :
    α ≃ Fin word.length :=
  (Equiv.ofBijective
    (fun a => (⟨name a,(read _).mpr ⟨a,rfl⟩⟩ : {x // x ∈ word}))
    ⟨fun _ _ h => name.injective (congrArg Subtype.val h),
      fun b => let ⟨a,ha⟩ := (read _).mp b.property; ⟨a,Subtype.ext ha⟩⟩).trans (List.Nodup.getEquiv word unique).symm

abbrev PrivateColumnSite := C.Tip ⊕ (QrimReturnDart C.activeReturns × Bool)

/-- Two kinds of paid Q vertices, both keyed by an original dart. -/
def privateColumnName : C.PrivateColumnSite ↪ QrimPrivateWireSite where
  toFun
    | .inl (u,side) => (false,bodyPortNumber number (C.dart u),side)
    | .inr (d,side) => (true,bodyPortNumber number d.val,side)
  inj' := by
    rintro (⟨u,a⟩ | ⟨d,a⟩) (⟨v,b⟩ | ⟨e,b⟩) same
    · have sides := congrArg (fun p : QrimPrivateWireSite => p.2.2) same
      have darts := (bodyPortNumber number).injective
        (congrArg (fun p : QrimPrivateWireSite => p.2.1) same)
      cases C.dart_injective darts
      cases sides
      rfl
    · exact (Bool.false_ne_true (congrArg Prod.fst same)).elim
    · exact (Bool.false_ne_true (congrArg Prod.fst same).symm).elim
    · have sides := congrArg (fun p : QrimPrivateWireSite => p.2.2) same
      have darts : d = e := Subtype.ext ((bodyPortNumber number).injective
        (congrArg (fun p : QrimPrivateWireSite => p.2.1) same))
      cases darts
      cases sides
      rfl

include read in
theorem numberedQrimVertices_column_read (x : QrimPrivateWireSite) :
    x ∈ (numberedQrimVerticesProgram.run (numberedQrimContactRowsProgram.run input)).2 ↔
      ∃ s : C.PrivateColumnSite, C.privateColumnName number s = x := by
  let rows := numberedQrimContactRowsProgram.run input
  rw [numberedQrimVerticesProgram_column_mem]
  constructor
  · rintro ⟨row,present,p,contact,key,coupon⟩
    obtain ⟨u,rfl⟩ := (C.numberedQrimContacts_atOccurrence site number input component read p).mp
      (List.mem_flatMap.mpr ⟨row,present,contact⟩)
    rcases x with ⟨c,d,b⟩
    cases c
    · exact ⟨.inl (u,b),Prod.ext rfl (Prod.ext key.symm rfl)⟩
    · let dart : QrimReturnDart C.activeReturns := ⟨C.dart u,C.dart_is_active u (coupon rfl)⟩
      exact ⟨.inr (dart,b),Prod.ext rfl (Prod.ext key.symm rfl)⟩
  · rintro ⟨s,rfl⟩
    have written (u : C.Visit) :
        ∃ row ∈ rows, realQrimContact (G := G) site number column (C.dart u) ∈ row.2 :=
      List.mem_flatMap.mp ((C.numberedQrimContacts_atOccurrence site number input component read _).mpr ⟨u,rfl⟩)
    rcases s with ⟨u,b⟩ | ⟨d,b⟩
    · obtain ⟨row,present,contact⟩ := written u
      exact ⟨row,present,_,contact,rfl,fun h => (Bool.false_ne_true h).elim⟩
    · obtain ⟨u,same⟩ := C.exists_visit_at_return d
      obtain ⟨row,present,contact⟩ := written u
      have closed : column (G.dartPair d.val).2 = false := by
        have inReturns := (Finset.mem_filter.mp d.property).1
        rcases d with ⟨⟨e,side⟩,live⟩
        cases side
        · exact (C.rowEdge e inReturns).1
        · exact (C.rowEdge e inReturns).2
      exact ⟨row,present,_,contact,congrArg (bodyPortNumber number) same.symm,
        fun _ => (congrArg (fun x => column (G.dartPair x).2) same).trans closed⟩

def numberedQrimColumnRank : C.PrivateColumnSite ≃
    Fin (numberedQrimVerticesProgram.run (numberedQrimContactRowsProgram.run input)).2.length :=
  let rows := numberedQrimContactRowsProgram.run input
  let unique := (numberedQrimVerticesProgram_distinct rows
    (C.numberedQrimContacts_nodup site number input component read)).2
  rankNamedRoster _ unique (C.privateColumnName number) (C.numberedQrimVertices_column_read input site number component read)

theorem numberedQrimColumnRank_val (s : C.PrivateColumnSite) :
    (C.numberedQrimColumnRank input site number component read s).val =
      (numberedQrimVerticesProgram.run (numberedQrimContactRowsProgram.run input)).2.idxOf (C.privateColumnName number s) :=
  rfl

def numberedQrimDartRank : QrimReturnDart C.activeReturns ≃
    Fin (numberedQrimVerticesProgram.run (numberedQrimContactRowsProgram.run input)).1.1.length :=
  let rows := numberedQrimContactRowsProgram.run input
  let unique := (numberedQrimVerticesProgram_distinct rows
    (C.numberedQrimContacts_nodup site number input component read)).1
  let name := (Function.Embedding.subtype fun d : Dart E => d.1 ∈ C.activeReturns).trans (bodyPortNumber number)
  rankNamedRoster _ unique name (C.numberedQrimVertices_dart_read input site number component read)

theorem numberedQrimDartRank_val (d : QrimReturnDart C.activeReturns) :
    (C.numberedQrimDartRank input site number component read d).val =
      (numberedQrimVerticesProgram.run (numberedQrimContactRowsProgram.run input)).1.1.idxOf
        (bodyPortNumber number d.val) :=
  rfl

include read in
theorem numberedQrimReturnName_read (e : ℕ) :
    e ∈ (numberedQrimVerticesProgram.run (numberedQrimContactRowsProgram.run input)).1.2 ↔
      ∃ x : {x // x ∈ C.activeReturns}, number x.val = e := by
  let rows := numberedQrimContactRowsProgram.run input
  constructor
  · intro seen
    obtain ⟨name,atDart,same⟩ := ((numberedQrimVerticesProgram_edges rows).2 e).mp seen
    obtain ⟨d,nameRead⟩ := (C.numberedQrimVertices_dart_read input site number component read name).mp atDart
    refine ⟨⟨d.val.1,d.property⟩,?_⟩
    exact (bodyDartNumber_edge (number d.val.1) d.val.2).symm.trans ((congrArg (· / 2) nameRead).trans same)
  · rintro ⟨x,rfl⟩
    exact (C.numberedQrimVertices_edge_read input site number component read x.val).mpr x.property

def numberedQrimReturnRank : {e // e ∈ C.activeReturns} ≃
    Fin (numberedQrimVerticesProgram.run (numberedQrimContactRowsProgram.run input)).1.2.length :=
  let rows := numberedQrimContactRowsProgram.run input
  let unique := (numberedQrimVerticesProgram_edges rows).1
  let name := (Function.Embedding.subtype fun e : E => e ∈ C.activeReturns).trans number
  rankNamedRoster _ unique name (C.numberedQrimReturnName_read input site number component read)

theorem numberedQrimReturnRank_val (e : {e // e ∈ C.activeReturns}) :
    (C.numberedQrimReturnRank input site number component read e).val =
      (numberedQrimVerticesProgram.run (numberedQrimContactRowsProgram.run input)).1.2.idxOf (number e.val) :=
  rfl

end SymPlGH.TwoSorted.QrimPlacedRows
