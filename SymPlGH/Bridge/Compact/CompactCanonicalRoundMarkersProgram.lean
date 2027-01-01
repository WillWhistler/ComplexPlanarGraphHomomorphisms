module

public import SymPlGH.Bridge.CanonicalFeatureOrderNodup
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Costed markers for the feature-dimension round count

The source-paid bounded-feature coordinate writer lists every
feature once. Mapping each printed row to a unit marker yields a
standard-TM2 list with exactly one marker per required compact
round. No numerical dimension oracle is used.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- The bounded feature coordinate order has length equal to the number of bounded monomial
    exponents. -/
theorem boundedFeatureCoordinateOrder_length_eq_card
    {C : Type} [Fintype C] [DecidableEq C]
    (n : ℕ) :
    (boundedFeatureCoordinateOrder (C := C) n).length =
      Fintype.card (BoundedMonomialExponent C n) := by
  classical
  let order := boundedFeatureCoordinateOrder (C := C) n
  have hcover : order.toFinset = Finset.univ := by
    ext feature
    simp only [Finset.mem_univ, List.mem_toFinset, iff_true]
    exact boundedFeatureCoordinateOrder_cover n feature
  have hnodup : order.Nodup :=
    boundedFeatureCoordinateOrder_nodup n
  calc
    order.length = order.toFinset.card :=
      (List.toFinset_card_of_nodup hnodup).symm
    _ = Fintype.card (BoundedMonomialExponent C n) := by
      rw [hcover, Finset.card_univ]

/-- The program printing one marker per round, as many as the feature dimension. -/
noncomputable def canonicalCompactRoundMarkersProgram
    {C : Type} [Fintype C] [DecidableEq C] :
    Program ℕ (List Unit)
      unaryNatBitEncoding (listBitEncoding unitBitEncoding) :=
  (mapFramedList (constant (listBitEncoding natBitEncoding)
    unitBitEncoding ())).comp
      (boundedFeatureCoordinateOrderProgram (C := C))

/-- The round markers program writes one marker per round. -/
@[simp] theorem canonicalCompactRoundMarkersProgram_run
    {C : Type} [Fintype C] [DecidableEq C] (n : ℕ) :
    (canonicalCompactRoundMarkersProgram (C := C)).run n =
      List.replicate
        (Fintype.card (BoundedMonomialExponent C n)) () := by
  have hlength :
      ((boundedFeatureCoordinateOrderProgram (C := C)).run n).length =
        Fintype.card (BoundedMonomialExponent C n) := by
    rw [← boundedFeatureCoordinateOrder_binaryRows n,
      List.length_map]
    exact boundedFeatureCoordinateOrder_length_eq_card n
  have hmap : ∀ rows : List (List ℕ),
      rows.map (fun _ => ()) = List.replicate rows.length () := by
    intro rows
    induction rows with
    | nil => rfl
    | cons _ rest ih => simp [ih, List.replicate_succ]
  calc
    (canonicalCompactRoundMarkersProgram (C := C)).run n =
        ((boundedFeatureCoordinateOrderProgram (C := C)).run n).map
          (fun _ => ()) := by
      simp only [canonicalCompactRoundMarkersProgram,
        Program.comp_run, mapFramedList_run]
    _ = List.replicate
          ((boundedFeatureCoordinateOrderProgram (C := C)).run n).length
            () := hmap _
    _ = List.replicate
          (Fintype.card (BoundedMonomialExponent C n)) () := by
      rw [hlength]

end SymPlGH.Bridge
