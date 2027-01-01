module

public import SymPlGH.Problem.Qrim.QrimNumberedVertices
public import SymPlGH.Problem.Qrim.QrimRowsAtMixedCode

/-!
# The counted return roster is the actual set of clipped returns

The directional list preserves both ends of every selected original
return. The deduplicated edge list uses exactly the same underlying
occurrences as the drawing's four-cut subdivision.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.QrimPlacedRows

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.PlaneDrawing Kasteleyn
open SymPlGH.Complexity.Structured
open scoped Classical

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G} {A : ExactRibbonAtlas D}
  {returns : Finset E} {column : V → Bool} (C : QrimPlacedRows A returns column)

variable (input : QrimRowsInput) (site : V ↪ ℕ) (number : E ↪ ℕ)
  (component : {part // part ∈ numberedQrimRowPartsProgram.run input.1} ≃ QrimRowComponent G returns column)
  (read : ∀ p, numberedQrimOneContactRowProgram.run (input,p.val) =
    (p.val.headD 0,(C.row (component p)).contour.word.map (realQrimContact (G := G) site number column)))

include read

attribute [local irreducible] numberedQrimVerticesProgram numberedQrimContactRowsProgram
  numberedQrimOneContactRowProgram in
/-- Every emitted return name is on its original active strip;
conversely both original ends of every such strip occur. -/
theorem numberedQrimVertices_dart_read (d : ℕ) :
    d ∈ (numberedQrimVerticesProgram.run (numberedQrimContactRowsProgram.run input)).1.1 ↔
      ∃ dart : QrimReturnDart C.activeReturns, bodyPortNumber number dart.val = d := by
  rw [numberedQrimVerticesProgram_darts,numberedQrimContactRowsProgram_run]
  constructor
  · intro printed
    obtain ⟨row,rowSeen,dartSeen⟩ := List.mem_flatMap.mp printed
    obtain ⟨part,activePart,same⟩ := List.mem_map.mp rowSeen
    let p : {part // part ∈ numberedQrimRowPartsProgram.run input.1} := ⟨part,activePart⟩
    rw [← same,read p] at dartSeen
    obtain ⟨entry,entrySeen,name⟩ := List.mem_map.mp dartSeen
    obtain ⟨hit,side⟩ := List.mem_filter.mp entrySeen
    obtain ⟨dart,present,rfl⟩ := List.mem_map.mp hit
    obtain ⟨i,atIndex⟩ := List.mem_iff_get.mp present
    let u : C.Visit := ⟨component p,i⟩
    have sameDart : C.dart u = dart := atIndex
    have on_row : column (G.dartPair (C.dart u)).2 = false := by
      rw [sameDart]
      change (!column (G.dartPair dart).2) = true at side
      exact Bool.eq_false_of_not_eq_true
        (fun col => Bool.false_ne_true ((congrArg Bool.not col).symm.trans side))
    exact ⟨⟨dart,sameDart ▸ C.dart_is_active u on_row⟩,name⟩
  · rintro ⟨dart,rfl⟩
    obtain ⟨u,same⟩ := C.exists_visit_at_return dart
    let p := component.symm u.1
    have oldRow : component p = u.1 := component.apply_symm_apply u.1
    have named : dart.val ∈ (C.row (component p)).contour.word := by
      rw [oldRow,← same]
      exact List.get_mem _ _
    have head : column (G.dartPair dart.val).2 = false := by
      have active := (Finset.mem_filter.mp dart.property).1
      rcases dart with ⟨⟨e,b⟩,live⟩
      cases b
      · exact (C.rowEdge e active).1
      · exact (C.rowEdge e active).2
    let actual := numberedQrimOneContactRowProgram.run (input,p.val)
    apply List.mem_flatMap.mpr ⟨actual,List.mem_map.mpr ⟨p.val,p.property,rfl⟩,?_⟩
    dsimp only [actual]
    rw [read p]
    apply List.mem_map.mpr ⟨realQrimContact (G := G) site number column dart.val,?_ ,rfl⟩
    refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨dart.val,named,rfl⟩,?_⟩
    change (!column (G.dartPair dart.val).2) = true
    rw [head]
    rfl

/-- The original numeric edge key is present exactly when its
drawn strip has the two paid crossings. -/
theorem numberedQrimVertices_edge_read (e : E) :
    number e ∈ (numberedQrimVerticesProgram.run (numberedQrimContactRowsProgram.run input)).1.2 ↔
      e ∈ C.activeReturns := by
  rw [(numberedQrimVerticesProgram_edges (numberedQrimContactRowsProgram.run input)).2]
  constructor
  · rintro ⟨d,printed,same⟩
    obtain ⟨dart,rfl⟩ := (C.numberedQrimVertices_dart_read input site number component read d).mp printed
    have edgeName : number dart.val.1 = number e := by
      exact (bodyDartNumber_edge (number dart.val.1) dart.val.2).symm.trans same
    exact number.injective edgeName ▸ dart.property
  · intro active
    let dart : QrimReturnDart C.activeReturns := ⟨(e,true),active⟩
    refine ⟨bodyPortNumber number dart.val,?_,bodyDartNumber_edge (number e) true⟩
    exact (C.numberedQrimVertices_dart_read input site number component read _).mpr ⟨dart,rfl⟩

end SymPlGH.TwoSorted.QrimPlacedRows
