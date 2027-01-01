module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZDoublePolygonNumericProgram

/-! Arithmetic alignment between the source-paid numeric doubled
polygon and the typed parallel-copy/Fisher rotation. -/

@[expose] public section

namespace SymPlGH.Bridge

open PlanarHom
open PlanarHom.Complexity
open PlanarHom.MultiGraph
open PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization
open PlanarHom.ParallelSource
open PlanarHom.RadialPotts.Assembly
open Classical

noncomputable section

variable {V E : Type} [Fintype E] [DecidableEq (Dart E)]
  {G : MultiGraph V E}

omit [DecidableEq (Dart E)] in
/-- The source dart slot of the cycle occurrence of a dart on edge `e` is `2 e + 1` if the dart's
    flag is `true` and `2 e` otherwise. -/
theorem xzzPolygonSourceDartSlot_cycleIndex
    (edge : E ≃ Fin (Fintype.card E))
    (dart : Dart (E × Fin 2)) :
    xzzPolygonSourceDartSlot (xzzFig3CycleOccurrenceIndex edge dart).val =
      2 * (edge dart.1.1).val + if dart.2 then 1 else 0 := by
  rcases dart with ⟨⟨source, copy⟩, side⟩
  fin_cases copy <;> cases side <;>
    simp [xzzPolygonSourceDartSlot,
      xzzFig3CycleOccurrenceIndex_val, finTwoEquiv] <;>
    omega

omit [DecidableEq (Dart E)] in
/-- The cycle occurrence of a dart uses the rotation exactly when the dart is copy one. -/
theorem xzzPolygonUsesRotation_cycleIndex
    (edge : E ≃ Fin (Fintype.card E))
    (dart : Dart (E × Fin 2)) :
    xzzPolygonUsesRotation (xzzFig3CycleOccurrenceIndex edge dart).val =
      decide (caiFuXZZLocalPairIndex dart = 1) := by
  rcases dart with ⟨⟨source, copy⟩, side⟩
  fin_cases copy <;> cases side <;>
    simp [xzzPolygonUsesRotation,
      xzzFig3CycleOccurrenceIndex_val,
      caiFuXZZLocalPairIndex, orientedIndex, finTwoEquiv] <;>
    omega

/-- A list in the same edge-dart order as the paid LR table, for an
abstract typed source rotation. -/
def xzzTypedRotationTable {V : Type} {m : ℕ}
    {G : MultiGraph V (Fin m)} (R : RotationRows G) : List ℕ :=
  List.ofFn (fun index : Fin (2 * m) =>
    (dartIndexEquiv m
      (R.rotation ((dartIndexEquiv m).symm index))).val)

/-- The typed rotation table of the doubled polygon has twice as many entries as the source has
    edges. -/
theorem xzzTypedRotationTable_length {V : Type} {m : ℕ}
    {G : MultiGraph V (Fin m)} (R : RotationRows G) :
    (xzzTypedRotationTable R).length = 2 * m := by
  simp [xzzTypedRotationTable]

/-- The typed rotation table sends a dart index to the index of its rotation. -/
theorem xzzTypedRotationTable_lookup {V : Type} {m : ℕ}
    {G : MultiGraph V (Fin m)} (R : RotationRows G)
    (base : Dart (Fin m)) :
    (xzzTypedRotationTable R)[(dartIndexEquiv m base).val]?.getD 0 =
      (dartIndexEquiv m (R.rotation base)).val := by
  let index := dartIndexEquiv m base
  have hlt : index.val < 2 * m := index.isLt
  have hbase : (dartIndexEquiv m).symm ⟨index.val, hlt⟩ = base :=
    Equiv.symm_apply_apply _ base
  simp only [xzzTypedRotationTable, List.getElem?_ofFn]
  rw [dite_eq_left hlt]
  simp only [Option.getD_some]
  exact congrArg (fun dart => (dartIndexEquiv m (R.rotation dart)).val) hbase

/-- The numeric target formula is the literal doubled-rotation
successor whenever the supplied table has the exact source successor
at every numbered dart. -/
theorem xzzPolygonSideTarget_eq_typed
    (edge : E ≃ Fin (Fintype.card E)) (R : RotationRows G)
    (rotation : List ℕ)
    (hlookup : ∀ base : Dart E,
      rotation[2 * (edge base.1).val + if base.2 then 1 else 0]?.getD 0 =
        2 * (edge (R.rotation base).1).val +
          if (R.rotation base).2 then 1 else 0)
    (dart : Dart (E × Fin 2)) :
    xzzPolygonSideTarget rotation
        (xzzFig3CycleOccurrenceIndex edge dart).val =
      (xzzFig3CycleOccurrenceIndex edge
        ((rows R 2).rotation dart)).val := by
  let base : Dart E := baseDart dart
  let i : Fin 2 := caiFuXZZLocalPairIndex dart
  have hcopy : copyDart base i = dart := caiFuXZZ_copy_base dart
  have hsource :
      xzzPolygonSourceDartSlot
          (xzzFig3CycleOccurrenceIndex edge dart).val =
        2 * (edge base.1).val + if base.2 then 1 else 0 := by
    simpa [base, baseDart] using
      xzzPolygonSourceDartSlot_cycleIndex edge dart
  have hflag :
      xzzPolygonUsesRotation
          (xzzFig3CycleOccurrenceIndex edge dart).val =
        decide (i = 1) := by
    simpa [i] using xzzPolygonUsesRotation_cycleIndex edge dart
  have hcases (q : Fin 2) : q = 0 ∨ q = 1 := by
    fin_cases q <;> simp
  rcases hcases i with hfirst | hsecond
  · have hflag0 :
        xzzPolygonUsesRotation
          (xzzFig3CycleOccurrenceIndex edge dart).val = false := by
      rw [hflag]
      simp [hfirst]
    have hrot : (rows R 2).rotation dart =
        copyDart base (1 : Fin 2) := by
      rw [← hcopy]
      rw [hfirst]
      simpa using rotation_inner R base (0 : Fin 2) (by decide)
    first | rw [xzzPolygonSideTarget, hflag0, hsource, hrot] | (rw [xzzPolygonSideTarget]; dsimp only; rw [hflag0, hsource, hrot])
    simpa using xzzCopyOneAddress_eq_cycleIndex edge base
  · have hflag1 :
        xzzPolygonUsesRotation
          (xzzFig3CycleOccurrenceIndex edge dart).val = true := by
      rw [hflag]
      simp [hsecond]
    have hrot : (rows R 2).rotation dart =
        copyDart (R.rotation base) (0 : Fin 2) := by
      rw [← hcopy]
      rw [hsecond]
      simpa using rotation_last R 1 base
    first | rw [xzzPolygonSideTarget, hflag1, hsource, hrot] | (rw [xzzPolygonSideTarget]; dsimp only; rw [hflag1, hsource, hrot])
    try dsimp only
    rw [hlookup base]
    simpa using xzzCopyZeroAddress_eq_cycleIndex edge (R.rotation base)

omit [DecidableEq (Dart E)] in
/-- The numeric external row at a chosen source edge and parallel-copy
index has the same ordered endpoints as the typed graph. -/
theorem xzzDoublePolygonNumericCode_externalRow
    (edge : E ≃ Fin (Fintype.card E)) (rotation : List ℕ)
    (hlen : rotation.length = 2 * Fintype.card E)
    (source : E) (copy : Fin 2) :
    (xzzDoublePolygonNumericCode rotation).edges[
        2 * (edge source).val + copy.val]'(by
          simp [xzzDoublePolygonNumericCode, hlen]
          omega) =
      (2 * (2 * (edge source).val + copy.val) + 1,
        2 * (2 * (edge source).val + copy.val)) := by
  have hindex : 2 * (edge source).val + copy.val < rotation.length := by
    rw [hlen]
    omega
  simp only [xzzDoublePolygonNumericCode]
  rw [List.getElem_append_left (by simpa [hlen] using hindex)]
  simp

/-- The numeric polygon-side row at a chosen typed dart has precisely
the endpoints of the typed doubled rotation. -/
theorem xzzDoublePolygonNumericCode_polygonRow
    (edge : E ≃ Fin (Fintype.card E)) (R : RotationRows G)
    (rotation : List ℕ)
    (hlen : rotation.length = 2 * Fintype.card E)
    (hlookup : ∀ base : Dart E,
      rotation[2 * (edge base.1).val + if base.2 then 1 else 0]?.getD 0 =
        2 * (edge (R.rotation base).1).val +
          if (R.rotation base).2 then 1 else 0)
    (dart : Dart (E × Fin 2)) :
    (xzzDoublePolygonNumericCode rotation).edges[
        2 * Fintype.card E +
          (xzzFig3CycleOccurrenceIndex edge dart).val]'(by
          simp [xzzDoublePolygonNumericCode, hlen]
          have := (xzzFig3CycleOccurrenceIndex edge dart).isLt
          omega) =
      ((xzzFig3CycleOccurrenceIndex edge dart).val,
       (xzzFig3CycleOccurrenceIndex edge
         ((rows R 2).rotation dart)).val) := by
  have htarget := xzzPolygonSideTarget_eq_typed edge R rotation hlookup dart
  simp [xzzDoublePolygonNumericCode, hlen, htarget]

private theorem xzzDoublePolygonOrderedCode_edgeAt_val
    (edge : E ≃ Fin (Fintype.card E)) (R : RotationRows G)
    (occurrence : (E × Fin 2) ⊕ Dart (E × Fin 2)) :
    (xzzFiniteGraphCodeEdgeEquiv
      (caiFuXZZDoublePolygon R)
      (xzzDoublePolygonVertexCardIndex edge)
      (xzzDoublePolygonEdgeIndex edge) occurrence).val =
      (xzzDoublePolygonEdgeIndex edge occurrence).val := by
  simp [xzzFiniteGraphCodeEdgeEquiv, Equiv.trans_apply, finCongr_apply]

/-- Numeric printing in the supplied dart-rotation order is exactly
the endpoint-list code of the typed doubled polygon. -/
theorem xzzDoublePolygonNumericCode_eq_ordered
    (edge : E ≃ Fin (Fintype.card E)) (R : RotationRows G)
    (rotation : List ℕ)
    (hlen : rotation.length = 2 * Fintype.card E)
    (hlookup : ∀ base : Dart E,
      rotation[2 * (edge base.1).val + if base.2 then 1 else 0]?.getD 0 =
        2 * (edge (R.rotation base).1).val +
          if (R.rotation base).2 then 1 else 0) :
    xzzDoublePolygonNumericCode rotation =
      xzzDoublePolygonOrderedCode edge R := by
  refine congrArg₂ GraphCode.mk ?_ ?_
  · simp [hlen, Dart, Fintype.card_prod]
    omega
  · apply List.ext_getElem
    · simp [hlen, Dart, Fintype.card_sum, Fintype.card_prod]
      omega
    · intro i hi hj
      let occurrence := (xzzDoublePolygonEdgeIndex edge).symm
        (⟨i, by simpa using hj⟩ :
          Fin (Fintype.card ((E × Fin 2) ⊕ Dart (E × Fin 2))))
      have hindex : (xzzDoublePolygonEdgeIndex edge occurrence).val = i := by
        simp [occurrence]
      rcases occurrence with ⟨source, copy⟩ | dart
      · change (xzzDoublePolygonNumericCode rotation).edges.get ⟨i, hi⟩ =
          (xzzDoublePolygonOrderedCode edge R).edges.get ⟨i, hj⟩
        have hrow := xzzDoublePolygonNumericCode_externalRow
          edge rotation hlen source copy
        have htyped := xzzDoublePolygonOrderedCode_externalRow
          edge R source copy
        have htypedIndex := xzzDoublePolygonOrderedCode_edgeAt_val
          edge R (.inl (source, copy))
        have hnumIndex : 2 * (edge source).val + copy.val = i := by
          simpa only [xzzDoublePolygonEdgeIndex_external_val] using hindex
        have hfin :
            xzzFiniteGraphCodeEdgeEquiv
              (caiFuXZZDoublePolygon R)
              (xzzDoublePolygonVertexCardIndex edge)
              (xzzDoublePolygonEdgeIndex edge) (.inl (source, copy)) =
                ⟨i, hj⟩ := Fin.ext (htypedIndex.trans hindex)
        have hrow' : (xzzDoublePolygonNumericCode rotation).edges.get ⟨i, hi⟩ =
            (2 * (2 * (edge source).val + copy.val) + 1,
              2 * (2 * (edge source).val + copy.val)) := by
          rw [List.get_eq_getElem]
          simpa only [← hnumIndex] using hrow
        have htyped' : (xzzDoublePolygonOrderedCode edge R).edges.get ⟨i, hj⟩ =
            (2 * (2 * (edge source).val + copy.val) + 1,
              2 * (2 * (edge source).val + copy.val)) := by
          rw [hfin] at htyped
          exact htyped
        exact hrow'.trans htyped'.symm

      · change (xzzDoublePolygonNumericCode rotation).edges.get ⟨i, hi⟩ =
          (xzzDoublePolygonOrderedCode edge R).edges.get ⟨i, hj⟩
        have hrow := xzzDoublePolygonNumericCode_polygonRow
          edge R rotation hlen hlookup dart
        have htyped := xzzDoublePolygonOrderedCode_polygonRow
          edge R dart
        have htypedIndex := xzzDoublePolygonOrderedCode_edgeAt_val
          edge R (.inr dart)
        have hnumIndex :
            2 * Fintype.card E +
              (xzzFig3CycleOccurrenceIndex edge dart).val = i := by
          rcases dart with ⟨⟨source, copy⟩, side⟩
          have hedge := xzzDoublePolygonEdgeIndex_polygon_val
            edge source copy side
          have hcycle := xzzFig3CycleOccurrenceIndex_val
            edge source copy side
          rw [hedge] at hindex
          rw [hcycle]
          omega
        have hfin :
            xzzFiniteGraphCodeEdgeEquiv
              (caiFuXZZDoublePolygon R)
              (xzzDoublePolygonVertexCardIndex edge)
              (xzzDoublePolygonEdgeIndex edge) (.inr dart) =
                ⟨i, hj⟩ := Fin.ext (htypedIndex.trans hindex)
        have hrow' : (xzzDoublePolygonNumericCode rotation).edges.get ⟨i, hi⟩ =
            ((xzzFig3CycleOccurrenceIndex edge dart).val,
              (xzzFig3CycleOccurrenceIndex edge
                ((rows R 2).rotation dart)).val) := by
          rw [List.get_eq_getElem]
          simpa only [← hnumIndex] using hrow
        have htyped' : (xzzDoublePolygonOrderedCode edge R).edges.get ⟨i, hj⟩ =
            ((xzzFig3CycleOccurrenceIndex edge dart).val,
              (xzzFig3CycleOccurrenceIndex edge
                ((rows R 2).rotation dart)).val) := by
          rw [hfin] at htyped
          exact htyped
        exact hrow'.trans htyped'.symm

/-- With a finite-ordinal source edge type, the typed rotation table
supplies the exact lookup premise automatically. -/
theorem xzzDoublePolygonNumericCode_typed
    {W : Type} {m : ℕ} {H : MultiGraph W (Fin m)}
    (R : RotationRows H) :
    xzzDoublePolygonNumericCode (xzzTypedRotationTable R) =
      xzzDoublePolygonOrderedCode
        (finCongr (Fintype.card_fin m).symm) R := by
  apply xzzDoublePolygonNumericCode_eq_ordered
    (finCongr (Fintype.card_fin m).symm) R (xzzTypedRotationTable R)
  · simp [xzzTypedRotationTable]
  · intro base
    simpa only [finCongr_apply, Fin.val_cast,
      dartIndexEquiv_val, dartIndex] using
      xzzTypedRotationTable_lookup R base

end
end SymPlGH.Bridge
