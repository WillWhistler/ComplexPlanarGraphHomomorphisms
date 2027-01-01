module

public import SymPlGH.Bridge.CanonicalOrderedActionSemantics

/-!
# Physical action on an arbitrary initial row

The threaded-list host's size premise ranges over every initial
physical row, including malformed lengths. Decode such a row as a
function on the distinct complete feature order, assigning zero to
missing values and ignoring entries past the order length. The
first physical generator step is the certified linear action on
that decoded function, and it always returns a canonical-length row.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- The field value represented by an arbitrary physical row at a
typed coordinate; an absent list entry is zero. -/
noncomputable def decodePhysicalFeatureRow
    {I K : Type} [BEq I] [Zero K]
    (order : List I) (row : List K) (i : I) : K :=
  row[order.idxOf i]?.getD 0

/-- A complete distinct coordinate order makes the physical dot
product with any vector row equal to the typed finite sum against
that row's decoded values. -/
theorem fieldListDotProductProgram_run_arbitrary_row
    {d : ℕ} (P : Presentation d)
    {I : Type} [Fintype I] [DecidableEq I]
    [BEq I] [LawfulBEq I]
    (order : List I) (hnodup : order.Nodup)
    (hcover : ∀ i : I, i ∈ order)
    (coefficients : I → P.K) (raw : List P.K) :
    P.fieldListDotProductProgram.run
        (order.map coefficients, raw) =
      ∑ i : I, coefficients i *
        decodePhysicalFeatureRow order raw i := by
  let decoded := decodePhysicalFeatureRow order raw
  have hrow :
      P.fieldListDotProductProgram.run
          (order.map coefficients, raw) =
        P.fieldListDotProductProgram.run
          (order.map coefficients, order.map decoded) := by
    rw [P.fieldListDotProductProgram_run_fin,
      P.fieldListDotProductProgram_run_fin]
    apply Finset.sum_congr rfl
    intro j _
    let jo : Fin order.length :=
      ⟨j.val, by simpa only [List.length_map] using j.isLt⟩
    have hidx : order.idxOf (order.get jo) = j.val := by
      simpa only [List.get_eq_getElem] using
        hnodup.idxOf_getElem j.val jo.isLt
    simp only [List.get_eq_getElem] at hidx
    have hjo : order[j.val]? = some (order.get jo) := by
      simpa only [List.get_eq_getElem] using
        (List.getElem?_eq_getElem jo.isLt)
    have hvalue : raw[j.val]?.getD 0 =
        (order.map decoded)[j.val]?.getD 0 := by
      rw [List.getElem?_map, hjo]
      simp [decoded, decodePhysicalFeatureRow, hidx]
    exact congrArg
      (fun value => (order.map coefficients).get j * value)
      hvalue
  rw [hrow]
  exact fieldListDotProductProgram_run_complete_order
    P order hnodup hcover coefficients decoded

/-- One certified physical action step is exact even when the input
vector row has arbitrary length. The output is serialized in the
canonical bounded-feature order. -/
theorem physicalPositiveWordActionStepProgram_run_arbitrary
    {d : ℕ} (P : Presentation d)
    {X A : Type} [Fintype X] [DecidableEq X]
    [Fintype A] [BEq A] [LawfulBEq A]
    (aEncoding : BitEncoding A)
    (generators : A → Matrix X X P.K)
    (a : A) (n : ℕ)
    [BEq (BoundedMonomialExponent (X × X) n)]
    [LawfulBEq (BoundedMonomialExponent (X × X) n)]
    (raw : List P.K) :
    let order := boundedFeatureCoordinateOrder (C := X × X) n
    let decoded := decodePhysicalFeatureRow order raw
    (physicalPositiveWordActionStepProgram P aEncoding
      generators).run ((n, raw), a) =
        (n, order.map
          ((canonicalPrintedActionTable P generators n).action a
            decoded)) := by
  classical
  intro order decoded
  rw [physicalPositiveWordActionStepProgram_run,
    canonicalRestrictedActionTableProgram_eq_ordered,
    physicalActionMatrixVectorProgram_run]
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro source _
  change P.fieldListDotProductProgram.run
      (order.map (fun target =>
        (canonicalPrintedActionTable P generators n).entries a
          source target), raw) =
    ((canonicalPrintedActionTable P generators n).action a
      decoded) source
  rw [fieldListDotProductProgram_run_arbitrary_row P
    order (boundedFeatureCoordinateOrder_nodup n)
    (boundedFeatureCoordinateOrder_cover n)]
  simp [SuppliedBoundedMatrixActionTable.action,
    Matrix.mulVec, dotProduct, decoded]

end SymPlGH.Bridge
