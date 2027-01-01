module

public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedEndpointMask
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuAdjacentPairFlipLeftProduct
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuAdjacentPairChordSites
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuDoubleOneExistingLabel
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualEvenDoubleOneSource
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBinaryCoreSubstitution
/-!
# A physical parity mask equals an endpoint table flip

Changing the parity target of the two left rows at the endpoints
has the same closed value as complementing the two physical edge
variables at the selected right occurrence. The proof uses a finite
assignment involution, so repeated palette labels are harmless.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open scoped BigOperators

private theorem caiFuParityPlusOne_complement
    {F : Type} [Field F] (weight : ℕ) :
    (if (weight + 1) % 2 = 0 then (1 : F) else 0) =
      1 - (if weight % 2 = 0 then (1 : F) else 0) := by
  by_cases h : weight % 2 = 0
  · have hn : (weight + 1) % 2 ≠ 0 := by omega
    simp [h, hn]
  · have hn : (weight + 1) % 2 = 0 := by omega
    simp [h, hn]

/-- For any two distinct physical edge names, the left parity-mask
value is the left product after complementing exactly those edge bits.
If both edges meet one left row, the two toggles cancel. -/
theorem caiFuEndpointMask_leftRow_eq_edgeFlip
    {F : Type} [Field F]
    (base : RawCode)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (first second : Fin base.edgeCount)
    (hneq : first ≠ second)
    (row : Fin base.left.length)
    (bits : Fin base.edgeCount → Fin 2) :
    let firstRow := ((sidePortEquiv base.left hleft).symm first).1
    let secondRow := ((sidePortEquiv base.left hleft).symm second).1
    caiFuParityRowWithMask (F := F)
        (caiFuTwoRowMaskAction firstRow secondRow
          (fun _ => false) row)
        bits (base.left.get row) =
      caiFuEvenParityRowValue (F := F)
        (caiFuPairFlipEdgeAssignment first second bits)
        (base.left.get row) := by
  let firstRow := ((sidePortEquiv base.left hleft).symm first).1
  let secondRow := ((sidePortEquiv base.left hleft).symm second).1
  let weight := booleanHammingWeight
    (fun port : Fin (base.left.get row).ports.length =>
      bits ((base.left.get row).ports.get port))
  rw [caiFuPairEdges_leftRowValue base hleft first second hneq row bits]
  change caiFuParityRowWithMask
      (caiFuTwoRowMaskAction firstRow secondRow (fun _ => false) row)
      bits (base.left.get row) =
    if (weight + (if row = firstRow then 1 else 0) +
        (if row = secondRow then 1 else 0)) % 2 = 0
    then 1 else 0
  by_cases hsame : firstRow = secondRow
  · have hmod :
        (weight + (if row = firstRow then 1 else 0) +
          (if row = secondRow then 1 else 0)) % 2 =
            weight % 2 := by
      rw [← hsame]
      by_cases hr : row = firstRow
      · simp only [ite_eq_left hr]
        omega
      · simp [hr]
    rw [hmod]
    simp [caiFuTwoRowMaskAction, hsame,
      caiFuParityRowWithMask, caiFuEvenParityRowValue, weight]
  · have hnotboth : ¬(row = firstRow ∧ row = secondRow) := by
      rintro ⟨hfirst, hsecond⟩
      exact hsame (hfirst.symm.trans hsecond)
    by_cases hfirst : row = firstRow
    · have hsecond : row ≠ secondRow := by
        intro heq
        exact hnotboth ⟨hfirst, heq⟩
      have hmod :
          (weight + (if row = firstRow then 1 else 0) +
            (if row = secondRow then 1 else 0)) % 2 =
              (weight + 1) % 2 := by simp [hfirst, hsame]
      rw [hmod, caiFuParityPlusOne_complement]
      simp [caiFuTwoRowMaskAction, hsame, hfirst,
        caiFuToggleTwoRows, caiFuParityRowWithMask,
        caiFuEvenParityRowValue, weight]
    · by_cases hsecond : row = secondRow
      · have hmod :
            (weight + (if row = firstRow then 1 else 0) +
              (if row = secondRow then 1 else 0)) % 2 =
                (weight + 1) % 2 := by
                  simp [hsecond, hsame, eq_comm]
        rw [hmod, caiFuParityPlusOne_complement]
        simp [caiFuTwoRowMaskAction, hsame, hsecond,
          caiFuToggleTwoRows, caiFuParityRowWithMask,
          caiFuEvenParityRowValue, weight]
      · have hmod :
            (weight + (if row = firstRow then 1 else 0) +
              (if row = secondRow then 1 else 0)) % 2 =
                weight % 2 := by simp [hfirst, hsecond]
        rw [hmod]
        simp [caiFuTwoRowMaskAction, hsame, hfirst, hsecond,
          caiFuToggleTwoRows, caiFuParityRowWithMask,
          caiFuEvenParityRowValue, weight]

end SymPlGH.Bridge
