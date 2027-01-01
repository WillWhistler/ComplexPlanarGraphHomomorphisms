module

public import SymPlGH.Problem.Qrim.QrimMixedInput
public import SymPlGH.Problem.Qrim.QrimAtlasOfNumberedCode

/-!
# The emitted row contact list reads the actual placed contour

The selected part supplies the old root and exactly the return mask
for the original measured tree. The root recut uses the same
literal rotation row computed for the original mixed graph.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.PlaneDrawing
open Kasteleyn PlanarityLRRealization SymPlGH.Complexity.Structured
open scoped Classical

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G} {n : ℕ}

private theorem numberedQrimPartMarks_component (site : V ≃ Fin n)
    (edges : List E) (returns : Finset E) (part : List ℕ)
    (root : V) (reads : ∀ v, (site v).val ∈ part ↔ G.componentSetoid returns root v) :
    numberedQrimPartMarks (numberedQrimReturnMarks (G := G) site edges returns).2 part =
      (qrimReturnComponent (G := G) returns (Quotient.mk (G.componentSetoid returns) root)).numberedBodyTreeIncidence
        (site.toEmbedding.trans Fin.valEmbedding) edges := by
  unfold numberedQrimPartMarks numberedQrimReturnMarks SelectedSubgraph.numberedBodyTreeIncidence
  rw [List.map_map]
  refine List.map_congr_left fun e _ => ?_
  have names : (site (G.src e)).val ∈ part ↔
      Quotient.mk (G.componentSetoid returns) (G.src e) = Quotient.mk _ root :=
    ⟨fun seen => (Quotient.sound ((reads _).mp seen)).symm,
      fun same => (reads _).mpr (Quotient.exact same.symm)⟩
  simp only [Function.comp_apply]
  refine Prod.ext (Bool.eq_iff_iff.mpr ?_) rfl
  simp [qrimReturnComponent,names]
  exact ⟨fun hit => @decide_eq_true _ (Classical.propDecidable _) hit,
    fun hit => @of_decide_eq_true _ (Classical.propDecidable _) hit⟩

attribute [local irreducible] numberedQrimOneContactRowProgram numberedQrimContourProgram
  numberedQrimContactsProgram in
/-- Every actually emitted part gives a measured contour whose
same directed dart order is printed by the original batch client. -/
theorem numberedQrimOneContactRowProgram_atPlacedRow [Finite V] [Finite E]
    [DecidableEq V] [DecidableEq E] (A : ExactRibbonAtlas D)
    (site : V ≃ Fin n) (number : E ↪ ℕ) (returns : Finset E)
    (vertices : List V) (unique : vertices.Nodup) (sites : ∀ v, v ∈ vertices)
    (siteIDs : ∀ i : Fin vertices.length, (site (vertices.get i)).val = i.val)
    (edges : List E) (allEdges : ∀ e, e ∈ edges)
    (edgeIDs : ∀ i : Fin edges.length, number (edges.get i) = i.val)
    (sides : List Bool) (column : V → Bool) (sideRead : ∀ v, sides.getD (site v).val false = column v)
    (original : RotationRows G)
    (orientation : ∀ v, original.row v ~r List.ofFn (fun i => ((A.row v).label i).val))
    (part : List ℕ)
    (present : part ∈ numberedQrimRowPartsProgram.run (numberedQrimReturnMarks (G := G) site edges returns,sides)) :
    let names := site.toEmbedding.trans Fin.valEmbedding
    let input : QrimRowsInput := ((numberedQrimReturnMarks (G := G) site edges returns,sides),
      numberedBodyRotations number original vertices)
    ∃ root : V, names root = part.headD 0 ∧ column root = false ∧
      (∀ v, (site v).val ∈ part ↔ G.componentSetoid returns root v) ∧
      ∃ row : QrimPlacedRow A returns (Quotient.mk _ root),
        numberedQrimOneContactRowProgram.run (input,part) =
          (names root,row.contour.word.map (realQrimContact (G := G) names number column)) := by
  intro names input
  obtain ⟨root,rootRead,atRow,samePart⟩ := numberedQrimRowParts_at (G := G) site edges returns
    (fun e _ => allEdges e) sides column sideRead part present
  have mask := numberedQrimPartMarks_component (G := G) site edges returns part root samePart
  obtain ⟨row,printed⟩ := exists_numberedQrimPlacedRow A returns (Quotient.mk _ root) root rfl
    names number vertices unique sites edges allEdges edgeIDs original orientation
  obtain ⟨i,recover⟩ := List.mem_iff_get.mp (sites root)
  have headNumber : i.val = part.headD 0 := (siteIDs i).symm.trans ((congrArg (fun v => (site v).val) recover).trans
      rootRead)
  have seed : (numberedBodyRotations number original vertices).getD (part.headD 0) [] =
      (original.row root).map (bodyPortNumber number) := by
    rw [← headNumber,List.getD_eq_getElem?_getD,numberedBodyRotations,List.getElem?_map,List.getElem?_eq_getElem i.isLt]
    change (original.row (vertices.get i)).map (bodyPortNumber number) = _
    rw [recover]
  have job : numberedQrimRowContourInput input part =
      (((qrimReturnComponent (G := G) returns (Quotient.mk (G.componentSetoid returns) root)).numberedBodyTreeIncidence
          names edges,names root),
        numberedBodyRotations number original vertices,(original.row root).map (bodyPortNumber number)) := by
    dsimp only [numberedQrimRowContourInput,input,names]
    rw [mask,seed,← rootRead]
    rfl
  have exactSides (v : V) : sides[names v]?.getD false = column v := by
    rw [← List.getD_eq_getElem?_getD]
    exact sideRead v
  have contacts := numberedQrimContactsProgram_atContour row.contour names number edges allEdges edgeIDs
    sides column exactSides (numberedQrimRowContourInput input part) (congrArg (fun x : QrimContourInput => x.1.1) job)
    (congrArg (fun x : QrimContourInput => (numberedQrimContourProgram.run x).1) job |>.trans printed)
  refine ⟨root,rootRead,atRow,samePart,row,?_⟩
  rw [numberedQrimOneContactRowProgram_run]
  exact Prod.ext rootRead.symm contacts

end SymPlGH.TwoSorted
