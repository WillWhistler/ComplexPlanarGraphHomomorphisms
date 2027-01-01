module

public import SymPlGH.Problem.Numbered.NumberedBodyRotationRead
public import SymPlGH.Problem.FirstRetainedCap
public import SymPlGH.Problem.PairedPlacedCapRows

/-!
# Start the numbered body in its original measured root gap

An oriented rotation is cyclic. Once its first port is fixed,
the root recut and the printed rotation give the same linear row.
The recut keeps all original cap directions.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph Kasteleyn PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing PlanarityLRRealization
open Set

private theorem recutBodyRow_of_cycle (a : ℕ) (printed measured : List ℕ)
    (distinct : printed.Nodup) (cyclic : printed ~r measured) (atFirst : measured.head? = some a) :
    recutBodyRow (a,printed) = measured := by
  obtain ⟨tail,shape⟩ : ∃ tail, measured = a :: tail := by
    cases measured with
    | nil => simp at atFirst
    | cons b tail =>
      have read : b = a := Option.some.inj atFirst
      exact ⟨tail,congrArg (· :: tail) read⟩
  have there : a ∈ printed := cyclic.mem_iff.mpr (shape.symm ▸ List.mem_cons_self ..)
  obtain ⟨front,back,cut⟩ := List.append_of_mem there
  have root := recutBodyRow_at a front back (cut ▸ distinct)
  have same : printed ~r a :: (back ++ front) := by
    rw [cut]
    simpa only [List.cons_append] using
      (List.isRotated_append : front ++ (a :: back) ~r (a :: back) ++ front)
  have order : ((back ++ front) ++ [a]) ~r (tail ++ [a]) :=
    (List.isRotated_concat a (back ++ front)).trans (same.symm.trans
      ((shape ▸ cyclic).trans (List.isRotated_concat a tail).symm))
  have firstDistinct := ((List.isRotated_concat a (back ++ front)).trans same.symm).nodup_iff.mpr distinct
  have secondDistinct := order.nodup_iff.mp firstDistinct
  have tails := List.append_cancel_right (ending_words_eq _ _ a firstDistinct secondDistinct
    (fun _ => order.mem_iff) (List.formPerm_eq_of_isRotated firstDistinct order))
  rw [cut,root,shape,tails]

variable {V E : Type} {G : MultiGraph V E} [DecidableEq E] [Finite E]
  {D : PlaneDrawing G} {U : V → Set Plane} {R : E → Set Plane}
  {plate : ∀ v, ExactDrawingVertexDisk D v (U v)}
  {strip : ∀ e, ExactDrawingEdgeStrip plate e (R e)}

/-- Recut the measured original plate at the selected first lead.
The resulting numerical row is determined by the printed rotation. -/
theorem exists_recut_numberedBodyRoot (number : E ↪ ℕ) (original : RotationRows G) (root : V)
    (row : NumberedRimCapMeasure (plate root).chart (outgoingRibbonCap strip root))
    (first : {a : Dart E // (G.dartPair a).1 = root})
    (orientation : original.row root ~r List.ofFn (fun i => (row.label i).val)) :
    ∃ recut : NumberedRimCapMeasure (plate root).chart (outgoingRibbonCap strip root),
      recut.reverseCap = row.reverseCap ∧
      List.ofFn (fun i => bodyPortNumber number (recut.label i).val) =
        recutBodyRow (bodyPortNumber number first.val,(original.row root).map (bodyPortNumber number)) := by
  obtain ⟨recut,starts,same,rotated⟩ := row.exists_recut_first_ordered first
  let print := bodyPortNumber number
  let old := List.ofFn (fun i => (row.label i).val)
  let fresh := List.ofFn (fun i => (recut.label i).val)
  have rootCut : old ~r fresh := by
    have order : List.ofFn row.label ~r List.ofFn recut.label := ⟨(row.label.symm first).val,rotated.symm⟩
    simpa only [old,fresh,List.map_ofFn,Function.comp_def] using order.map Subtype.val
  have headed : (fresh.map print).head? = some (print first.val) := by
    have names : fresh = (List.ofFn recut.label).map Subtype.val := by
      simp only [fresh,List.map_ofFn,Function.comp_def]
    rw [List.head?_map,names,List.head?_map,starts]
    rfl
  have exactRow := recutBodyRow_of_cycle (print first.val) ((original.row root).map print)
    (fresh.map print) ((original.nodup root).map print.injective) (orientation.trans rootCut |>.map print) headed
  exact ⟨recut,same,by simpa only [fresh,List.map_ofFn,Function.comp_def] using exactRow.symm⟩

end SymPlGH
