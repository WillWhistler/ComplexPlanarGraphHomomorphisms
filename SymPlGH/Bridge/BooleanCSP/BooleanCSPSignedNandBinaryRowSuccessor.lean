module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPSignedNandLRRows
public import SymPlGH.Bridge.BinaryLRComputedSourcePlanarity
public import SymPlGH.Bridge.MarkerLeafNumericTables

/-!
# Literal LR binary row successors in the public CSP port numbering

The source-paid binary rows use `2e` for the first endpoint and `2e+1`
for the second. Their cyclic successor is the even-dart rotation of the
computed planar binary incidence map at exactly that public port ID.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source
open PlanarHom.Complexity
open PlanarHom.PlanarityLRDirect
open PlanarHom.PlanarityLRConstraints
open PlanarHom.PlanarityLRRealization
open SymPlGH.Medial

noncomputable section

/-- The literal numeric LR row successor is the typed computed source
rotation, after the first/second-port scope numbering. -/
theorem caiFuSignedNandLREdgeRow_formPerm_eq_computedRotation
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
    (vertex : Fin g.vertices)
    (dart : PlanarHom.MultiGraph.Medial.Dart (Fin g.edges.length))
    (hvertex : ((g.toMultiGraph hg).dartPair dart).1 = vertex) :
    ((caiFuSignedNandLREdgeRows g)[vertex.val]'(by
      rw [caiFuSignedNandLREdgeRows_length]
      exact vertex.isLt)).formPerm
        (binaryLRScopeIndexEquiv g.edges.length dart).val =
      (binaryLRScopeIndexEquiv g.edges.length
        (computedRotation g hg dart)).val := by
  let bits := (decideAligned g).2
  let raw := eraseDart dart
  let row := directRow g bits vertex.val
  have htyped : dart ∈ typedDirectRow g hg bits vertex :=
    (mem_typedDirectRow g hg bits vertex dart).mpr hvertex
  have hraw : raw ∈ row :=
    (mem_typedDirectRow_iff_erase g hg bits vertex dart).mp htyped
  have hn : row.Nodup := directRow_nodup g hg bits vertex.isLt
  have hrow :
      (caiFuSignedNandLREdgeRows g)[vertex.val]'(by
        rw [caiFuSignedNandLREdgeRows_length]
        exact vertex.isLt) =
        row.map caiFuSignedNandDartScopeID := by
    simp [caiFuSignedNandLREdgeRows, row, bits]
  have hcurrent :
      caiFuSignedNandDartScopeID raw =
        (binaryLRScopeIndexEquiv g.edges.length dart).val := by
    cases dart with
    | mk edge side =>
        simp [raw, eraseDart, caiFuSignedNandDartScopeID,
          binaryLRScopeIndexEquiv_val]
  have hmap := map_formPerm_apply caiFuSignedNandDartScopeID
    caiFuSignedNandDartScopeID_injective row hn hraw
  have hnext := rowNext_eq_formPerm row hn raw hraw
  have hrotation := directRotationRows_erase g hg bits dart
  change eraseDart (computedRotation g hg dart) =
    directRotation g bits raw at hrotation
  have hhost : PlanarHom.PlanarityRotationCode.host g raw = vertex.val := by
    rw [show raw = eraseDart dart from rfl, eraseDart_host g hg dart, hvertex]
  calc
    ((caiFuSignedNandLREdgeRows g)[vertex.val]'(by
      rw [caiFuSignedNandLREdgeRows_length]
      exact vertex.isLt)).formPerm
        (binaryLRScopeIndexEquiv g.edges.length dart).val =
        caiFuSignedNandDartScopeID (row.formPerm raw) := by
      rw [hrow, ← hcurrent]
      exact hmap
    _ = caiFuSignedNandDartScopeID
        (directRotation g bits raw) := by
      rw [directRotation, hhost]
      exact congrArg caiFuSignedNandDartScopeID hnext.symm
    _ = caiFuSignedNandDartScopeID
        (eraseDart (computedRotation g hg dart)) := by
      rw [hrotation]
    _ = (binaryLRScopeIndexEquiv g.edges.length
        (computedRotation g hg dart)).val := by
      cases computedRotation g hg dart with
      | mk edge side =>
          cases side <;> simp [caiFuSignedNandDartScopeID, eraseDart,
            binaryLRScopeIndexEquiv_val]

/-- The even dart at public binary scope ID `2e+port` has twice the
literal LR row successor as its numeric rotation value. -/
theorem caiFuSignedNandLREdgeRow_evenRotation_val
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
    (vertex : Fin g.vertices)
    (dart : PlanarHom.MultiGraph.Medial.Dart (Fin g.edges.length))
    (hvertex : ((g.toMultiGraph hg).dartPair dart).1 = vertex) :
    ((binaryLRComputedIncidenceMap g hg).rotation
      (binaryLRComputedEvenDart g hg dart)).val =
      2 * (((caiFuSignedNandLREdgeRows g)[vertex.val]'(by
        rw [caiFuSignedNandLREdgeRows_length]
        exact vertex.isLt)).formPerm
          (binaryLRScopeIndexEquiv g.edges.length dart).val) := by
  have heven := congrArg Fin.val
    (binaryLRComputedIncidenceMap_evenRotation g hg dart)
  have hval := binaryLRComputedEvenDart_val g hg
    (computedRotation g hg dart)
  have hscope := binaryLRScopeIndexEquiv_val g.edges.length
    (computedRotation g hg dart)
  have hrow := caiFuSignedNandLREdgeRow_formPerm_eq_computedRotation
    g hg vertex dart hvertex
  calc
    ((binaryLRComputedIncidenceMap g hg).rotation
      (binaryLRComputedEvenDart g hg dart)).val =
        (binaryLRComputedEvenDart g hg
          (computedRotation g hg dart)).val := heven
    _ = 2 * (binaryLRScopeIndexEquiv g.edges.length
        (computedRotation g hg dart)).val := by
      rw [hval, hscope]
    _ = _ := by rw [← hrow]

end

end SymPlGH.Bridge
