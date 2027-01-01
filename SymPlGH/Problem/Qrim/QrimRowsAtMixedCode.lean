module

public import SymPlGH.Problem.Qrim.QrimNumberedPlacedRows
public import SymPlGH.Problem.Qrim.QrimPlacedRimGraph

/-!
# A simultaneous physical rim on the emitted mixed-code rows

The numeric component partition and the old physical row
components correspond exactly. All chosen contours come from
one realization of the original computed LR rotation.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom PlanarHom.Complexity PlanarHom.MultiGraph PlanarHom.MultiGraph.PlaneDrawing
open Kasteleyn PlanarityLRRealization SymPlGH.Complexity.Structured
open scoped Classical

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G} {n : ℕ}

private theorem qrimPlacedRow_cast_word {A : ExactRibbonAtlas D} {returns : Finset E}
    {p q : G.Components returns} (eq : p = q) (row : QrimPlacedRow A returns p) :
    (eq ▸ row : QrimPlacedRow A returns q).contour.word = row.contour.word := by
  cases eq
  rfl

attribute [local irreducible] numberedQrimOneContactRowProgram numberedQrimRowPartsProgram in
/-- Use both directions of the checked numeric component census.
No emitted part is skipped and its old vertices are not renamed. -/
theorem exists_numberedQrimPlacedRows [Finite V] [Finite E] [DecidableEq V] [DecidableEq E]
    (A : ExactRibbonAtlas D) (site : V ≃ Fin n) (number : E ↪ ℕ) (returns : Finset E)
    (vertices : List V) (unique : vertices.Nodup) (sites : ∀ v, v ∈ vertices)
    (siteIDs : ∀ i : Fin vertices.length, (site (vertices.get i)).val = i.val)
    (edges : List E) (allEdges : ∀ e, e ∈ edges)
    (edgeIDs : ∀ i : Fin edges.length, number (edges.get i) = i.val)
    (sides : List Bool) (column : V → Bool) (sideRead : ∀ v, sides.getD (site v).val false = column v)
    (rowEdge : ∀ e ∈ returns, column (G.src e) = false ∧ column (G.dst e) = false)
    (crossEdge : ∀ e ∉ returns,
      (column (G.src e) = false ∧ column (G.dst e) = true) ∨
        (column (G.src e) = true ∧ column (G.dst e) = false))
    (original : RotationRows G)
    (orientation : ∀ v, original.row v ~r List.ofFn (fun i => ((A.row v).label i).val)) :
    let names := site.toEmbedding.trans Fin.valEmbedding
    let input : QrimRowsInput := ((numberedQrimReturnMarks (G := G) site edges returns,sides),
      numberedBodyRotations number original vertices)
    let parts := numberedQrimRowPartsProgram.run input.1
    ∃ C : QrimPlacedRows A returns column,
      ∃ component : {part // part ∈ parts} ≃ QrimRowComponent G returns column,
        ∀ p, numberedQrimOneContactRowProgram.run (input,p.val) =
          (p.val.headD 0,(C.row (component p)).contour.word.map (realQrimContact (G := G) names number column)) := by
  intro names input parts
  let Part := {part // part ∈ parts}
  have placed (p : Part) : ∃ root : V, names root = p.val.headD 0 ∧ column root = false ∧
      (∀ v, (site v).val ∈ p.val ↔ G.componentSetoid returns root v) ∧
      ∃ row : QrimPlacedRow A returns (Quotient.mk _ root),
        numberedQrimOneContactRowProgram.run (input,p.val) =
          (names root,row.contour.word.map (realQrimContact (G := G) names number column)) :=
    numberedQrimOneContactRowProgram_atPlacedRow A site number returns vertices unique sites siteIDs edges allEdges
      edgeIDs sides column sideRead original orientation p.val p.property
  choose root rootRead rootSide membership row read using placed
  let component (p : Part) : QrimRowComponent G returns column :=
    ⟨Quotient.mk _ (root p),root p,rootSide p,rfl⟩
  let code := numberedBodyIncidenceCode (selectMarkedBodyIncidence input.1.1)
  have partPrinted (p : Part) : p.val ∈ GraphComponentCode.parts code := by
    have readPart := p.property
    change p.val ∈ numberedQrimRowPartsProgram.run input.1 at readPart
    rw [numberedQrimRowPartsProgram_run] at readPart
    exact (List.mem_filter.mp readPart).1
  have injective : Function.Injective component := by
    intro p q same
    have joined : G.componentSetoid returns (root q) (root p) :=
      Quotient.exact (congrArg Subtype.val same.symm)
    exact Subtype.ext (GraphComponentCode.part_eq_of_common code p.val q.val (partPrinted p) (partPrinted q)
      (site (root p)).val ((membership p _).mpr ((G.componentSetoid returns).iseqv.refl _))
      ((membership q _).mpr joined))
  have surjective : Function.Surjective component := by
    intro c
    obtain ⟨v,atRow,vAt⟩ := c.property
    obtain ⟨part,printed,inPart⟩ := numberedQrimRowParts_covers (G := G) site edges returns
      (fun e _ => allEdges e) sides column sideRead rowEdge v atRow
    let p : Part := ⟨part,printed⟩
    exact ⟨p,Subtype.ext ((Quotient.sound ((membership p v).mp inPart)).trans vAt)⟩
  let equiv := Equiv.ofBijective component ⟨injective,surjective⟩
  let eqAt (c : QrimRowComponent G returns column) :
      (component (equiv.symm c)).val = c.val :=
    congrArg Subtype.val (equiv.apply_symm_apply c)
  let C : QrimPlacedRows A returns column :=
    ⟨fun c => eqAt c ▸ row (equiv.symm c),rowEdge,crossEdge⟩
  have sameWord (c : QrimRowComponent G returns column) :
      (C.row c).contour.word = (row (equiv.symm c)).contour.word :=
    qrimPlacedRow_cast_word (eqAt c) _
  refine ⟨C,equiv,fun p => ?_⟩
  rw [sameWord,equiv.symm_apply_apply,read p,rootRead p]

attribute [local irreducible] numberedQrimOneContactRowProgram numberedQrimMixedInputProgram
  numberedQrimRowPartsProgram in
/-- Connect the ordinary legal mixed input to one physical drawing
of all paid rim edges on the actual output of its costed reader. -/
theorem exists_numberedQrimDrawing_ofMixedCode (g : MixedCode) {bt ut : ℕ} (plane : g.PlanarValid bt ut)
    (connected : (GraphComponentCode.support g).Connected) (edgeful : 0 < g.edges.length)
    (returnLabel : ℕ) (sides : List Bool) (h : ℕ)
    (rowEdge : ∀ e ∈ qrimMixedReturnOccurrences returnLabel g,
      sides.getD ((g.toMultiGraph plane.1).src e).val false = false ∧
        sides.getD ((g.toMultiGraph plane.1).dst e).val false = false)
    (crossEdge : ∀ e ∉ qrimMixedReturnOccurrences returnLabel g,
      (sides.getD ((g.toMultiGraph plane.1).src e).val false = false ∧
        sides.getD ((g.toMultiGraph plane.1).dst e).val false = true) ∨
      (sides.getD ((g.toMultiGraph plane.1).src e).val false = true ∧
        sides.getD ((g.toMultiGraph plane.1).dst e).val false = false)) :
    let column (v : Fin g.vertices) := sides.getD v.val false
    let returns := qrimMixedReturnOccurrences returnLabel g
    let input := (numberedQrimMixedInputProgram returnLabel).run (g,sides)
    let parts := numberedQrimRowPartsProgram.run input.1
    ∃ D : PlaneDrawing (g.toMultiGraph plane.1), ∃ A : ExactRibbonAtlas D,
      ∃ C : QrimPlacedRows A returns column, (C.fullPaidRimGraph h).Planar ∧
        ∃ component : {part // part ∈ parts} ≃ QrimRowComponent (g.toMultiGraph plane.1) returns column,
          ∀ p, numberedQrimOneContactRowProgram.run (input,p.val) =
            (p.val.headD 0,(C.row (component p)).contour.word.map
              (realQrimContact (G := g.toMultiGraph plane.1) Fin.valEmbedding Fin.valEmbedding column)) := by
  intro column returns input parts
  obtain ⟨D,A,orientation⟩ := exists_qrimAtlas_of_numberedMixedCode g plane connected edgeful
  let rows := directRotationRows g plane.1 (PlanarityLRConstraints.decideAligned g).2
  have siteIDs (i : Fin (List.finRange g.vertices).length) :
      ((List.finRange g.vertices).get i).val = i.val := by
    simp only [List.get_finRange,Fin.val_cast]
  have edgeIDs (i : Fin (List.finRange g.edges.length).length) :
      ((List.finRange g.edges.length).get i).val = i.val := by
    simp only [List.get_finRange,Fin.val_cast]
  obtain ⟨C,component,exactRead⟩ := exists_numberedQrimPlacedRows A (Equiv.refl _) Fin.valEmbedding returns
    (List.finRange g.vertices) (List.nodup_finRange _) (fun _ => by simp) siteIDs
    (List.finRange g.edges.length) (fun _ => by simp) edgeIDs
    sides column (fun _ => rfl) rowEdge crossEdge rows orientation
  obtain ⟨drawing,_,_,_,_,_⟩ := C.exists_fullPaidRimDrawing h
  refine ⟨D,A,C,⟨drawing⟩,?_⟩
  have inputRead : input =
      ((numberedQrimReturnMarks (G := g.toMultiGraph plane.1) (Equiv.refl _)
         (List.finRange g.edges.length) returns,sides),
        numberedBodyRotations Fin.valEmbedding rows (List.finRange g.vertices)) := by
    dsimp only [input,returns,rows]
    rw [numberedQrimMixedInputProgram_run,qrimMixedReturnMarks_read returnLabel g plane.1,
      numberedQrimDirectRotations_read g plane.1]
  let readAt (x : QrimRowsInput) :=
    ∃ comp : {part // part ∈ numberedQrimRowPartsProgram.run x.1} ≃
        QrimRowComponent (g.toMultiGraph plane.1) returns column,
      ∀ p, numberedQrimOneContactRowProgram.run (x,p.val) =
        (p.val.headD 0,(C.row (comp p)).contour.word.map
          (realQrimContact (G := g.toMultiGraph plane.1) Fin.valEmbedding Fin.valEmbedding column))
  change readAt input
  exact (congrArg readAt inputRead).mpr ⟨component,exactRead⟩

end SymPlGH.TwoSorted
