module

public import SymPlGH.Problem.Rational.RationalRimBodySiteSides

/-!
# Saved folded region data

The saved body shares its marked incidence and rotation table. Each
component retains the original root and anchor, residual cap edits,
and earlier coefficient handles.
-/

@[expose] public section

namespace SymPlGH

/-- A component root: a number and a pair. -/
abbrev FoldedRegionComponentRoot := ℕ × (ℕ × ℕ)

abbrev RootNumber := PlanarHom.Complexity.BitEncoding.nat

/-- The bit encoding of `FoldedRegionComponentRoot`. -/
abbrev foldedRegionComponentRootBits : SymPlGH.BitEncoding FoldedRegionComponentRoot :=
  (RootNumber.prod (RootNumber.prod RootNumber)).toFinEncoding

namespace Record

open SymPlGH

/-- The shared body: an incidence and its rows. -/
abbrev FoldedRegionSharedBody := MarkedBodyIncidence × List (List ℕ)

/-- Retain the exact finite incidence read by the rational front end. -/
noncomputable abbrev FoldedRegionSharedBody.ofRational (rim : RationalRimBodyInput)
    (rotations : List (List ℕ)) : FoldedRegionSharedBody :=
  (rationalRimBodyIncidenceProgram.run rim,rotations)

/-- A recipe component: a root and its edges. -/
abbrev FoldedRegionRecipeComponent := FoldedRegionComponentRoot × (List BodyEdit × List ℕ)

/-- The recipe body: the shared body and its components. -/
abbrev FoldedRegionRecipeBody :=
  FoldedRegionSharedBody × (List FoldedRegionRecipeComponent × (List FoldedRegionRecipeComponent × List BodyEdit))

abbrev FoldedRegionRecipeData.SourceNat := PlanarHom.Complexity.BitEncoding.nat
open FoldedRegionRecipeData
abbrev SourceList := SourceNat.list
abbrev FoldedRegionRecipeData.Edits := (SourceNat.prod (SourceNat.prod SourceList)).list.toFinEncoding
/-- The bit encoding of `FoldedRegionSharedBody`, as pairs of
    `markedBodyIncidenceCode.toFinEncoding` and `SourceList.list.toFinEncoding`. -/
abbrev foldedRegionSharedBodyBits : BitEncoding FoldedRegionSharedBody :=
  prodBitEncoding markedBodyIncidenceCode.toFinEncoding SourceList.list.toFinEncoding

/-- The bit encoding of `FoldedRegionRecipeComponent`. -/
abbrev foldedRegionRecipeComponentBits : BitEncoding FoldedRegionRecipeComponent :=
  prodBitEncoding foldedRegionComponentRootBits (prodBitEncoding Edits (listBitEncoding natBitEncoding))

abbrev FoldedRegionRecipeData.Components := listBitEncoding foldedRegionRecipeComponentBits

/-- The bit encoding of `FoldedRegionRecipeBody`. -/
abbrev foldedRegionRecipeBodyBits : BitEncoding FoldedRegionRecipeBody :=
  prodBitEncoding foldedRegionSharedBodyBits (prodBitEncoding Components (prodBitEncoding Components Edits))

end Record
end SymPlGH
