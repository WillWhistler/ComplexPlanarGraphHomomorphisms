module

public import SymPlGH.Bridge.PlaneNumericPhaseTargets
public import SymPlGH.Core.KoszulPhase
public import SymPlGH.Core.PortOrder

/-!
Semantics of the numeric phase programs on a plane: the numeric port tables give the edge order,
the numeric XOR machine computes the odd-inversion count, and the numeric face phase target equals
the Koszul phase.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Core
open SymPlGH.Problem.Matching
open SymPlGH.Algorithm.Pfaffian

/-- Projecting edge labels from the ordered numeric port records gives
the literal ordered source ports of a dependent raw row list. -/
theorem numericPortTable_edgeOrder
    {e : ℕ} (rows : List (Row e)) :
    (numericPortTable (rows.map Row.toNumeric)).map Prod.fst =
      (sidePorts rows).map Fin.val := by
  simp [numericPortTable, sidePorts,
    Row.toNumeric, List.mapIdx_eq_ofFn,
    List.map_flatten, List.map_ofFn,
    List.flatMap_def, List.map_map]
  congr 1
  conv_rhs => rw [← List.ofFn_get rows]
  rw [List.map_ofFn]
  apply List.ofFn_inj.mpr
  funext i
  simp only [Function.comp_def]
  rw [List.map_ofFn]
  change List.ofFn (fun j : Fin (rows.get i).ports.length =>
      ((rows.get i).ports.get j).val) =
    (rows.get i).ports.map Fin.val
  simp [List.get_eq_getElem]

/-- The numeric ordered darts of a raw code are its ordered darts. -/
theorem numericRawOrderedDarts_rawCode
    (code : RawCode) :
    numericRawOrderedDarts code.toNumeric =
      (orderedDarts code).map fun dart =>
        (dart.1.val, dart.2) := by
  simp [numericRawOrderedDarts, orderedDarts,
    List.map_append, List.map_map,
    Function.comp_def]
  congr 1
  · simpa [RawCode.toNumeric,
      List.map_map, Function.comp_def] using
      congrArg (List.map fun edge : ℕ => (edge, false))
        (numericPortTable_edgeOrder code.left)
  · simpa [RawCode.toNumeric,
      List.map_map, Function.comp_def] using
      congrArg (List.map fun edge : ℕ => (edge, true))
        (numericPortTable_edgeOrder code.right)

private theorem boolFlipBit_xor
    (first second : Bool) :
    boolFlipBit (first ^^ second) =
      boolFlipBit first + boolFlipBit second := by
  cases first <;> cases second <;> decide

private theorem boolFlipBit_foldl_xor
    (bits : List Bool) :
    boolFlipBit (bits.foldl Bool.xor false) =
      (bits.map boolFlipBit).sum := by
  have aux (initial : Bool) :
      boolFlipBit (bits.foldl Bool.xor initial) =
        boolFlipBit initial +
          (bits.map boolFlipBit).sum := by
    induction bits generalizing initial with
    | nil => simp only [List.foldl_nil,
        List.map_nil, List.sum_nil, add_zero]
    | cons bit rest ih =>
        rw [List.foldl_cons, ih,
          boolFlipBit_xor]
        simp only [List.map_cons, List.sum_cons]
        ac_rfl
  simpa [boolFlipBit] using aux false

/-- The numeric pairwise XOR machine computes exactly the finite
inversion count modulo two, for every source-ordered numeric letter
list, including malformed or repeated destination ranks. -/
theorem numericOddInversionPhase_eq_count
    (letters : List (ℕ × Bool)) :
    boolFlipBit (numericOddInversionPhase letters) =
      ((Finset.univ.filter
        (fun ij : Fin letters.length × Fin letters.length =>
          ij.1 < ij.2 ∧
          letters[ij.1.val].2 ∧
          letters[ij.2.val].2 ∧
          letters[ij.1.val].1 >
            letters[ij.2.val].1)).card : ZMod 2) := by
  rw [numericOddInversionPhase,
    boolFlipBit_foldl_xor]
  rw [List.flatMap_def]
  rw [List.map_flatten, List.sum_flatten]
  simp only [List.mapIdx_eq_ofFn,
    List.map_ofFn, List.sum_ofFn,
    Function.comp_apply]
  rw [Finset.natCast_card_filter]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp [numericOddInversionBit,
    boolFlipBit, Bool.and_eq_true]
  simp only [and_assoc]

/-- If a numeric face's endpoint test is the prescribed binary edge
vector, its computed target is the exact Koszul phase of that vector.
This theorem isolates the source-to-numeric face mapping as the
pointwise boundary-bit hypothesis. -/
theorem numericRawFacePhaseTarget_eq_koszul
    (code : RawCode)
    (face : ℕ)
    (bits : Fin code.edgeCount → ZMod 2)
    (hboundary : ∀ edge : Fin code.edgeCount,
      numericIncidenceBit face
        ((numericRawFaceEndpointPairs
          code.toNumeric)[edge.val]?.getD (0, 0)) =
      binaryOdd (bits edge)) :
    boolFlipBit
        (numericRawFacePhaseTarget
          (numericRawFaceEndpointPairs code.toNumeric)
          (numericRawOrderedDarts code.toNumeric)
          face) =
      koszulBinaryPhase code bits := by
  unfold numericRawFacePhaseTarget
  rw [numericRawOrderedDarts_rawCode]
  have hletters :
      ((orderedDarts code).map fun dart =>
          (dart.1.val, dart.2)).map
        (numericRawFaceLetter face
          (numericRawFaceEndpointPairs code.toNumeric)) =
      (orderedDarts code).map fun dart =>
        (pairedRank dart, binaryOdd (bits dart.1)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro dart _
    simp [numericRawFaceLetter, pairedRank,
      hboundary dart.1]
  rw [hletters]
  have hcount := numericOddInversionPhase_eq_count
    ((orderedDarts code).map fun dart =>
      (pairedRank dart, binaryOdd (bits dart.1)))
  let letters := (orderedDarts code).map fun dart =>
    (pairedRank dart, binaryOdd (bits dart.1))
  have hlen : letters.length = (orderedDarts code).length := by
    simp [letters]
  let e : Fin letters.length × Fin letters.length ≃
      Fin (orderedDarts code).length ×
        Fin (orderedDarts code).length :=
    (finCongr hlen).prodCongr (finCongr hlen)
  have hcard :
      (Finset.univ.filter
        (fun ij : Fin letters.length × Fin letters.length =>
          ij.1 < ij.2 ∧
          letters[ij.1.val].2 ∧
          letters[ij.2.val].2 ∧
          letters[ij.1.val].1 > letters[ij.2.val].1)).card =
      oddInversionCountBits code (binaryOdd ∘ bits) := by
    unfold oddInversionCountBits
    apply Finset.card_bijective e e.bijective
    intro ij
    simp [e, letters, List.getElem_map]
  exact hcount.trans (congrArg (fun n : ℕ => (n : ZMod 2)) hcard)

end SymPlGH.Bridge
