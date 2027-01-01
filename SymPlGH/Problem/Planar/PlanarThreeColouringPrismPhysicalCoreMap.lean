module

public import SymPlGH.Problem.Planar.PlanarThreeColouringPaperOneWayConverterMap
public import SymPlGH.Problem.Planar.PlanarPottsTwoCornerEdgeInput
public import SymPlGH.Source.Map.MapDisjointSumJoin
public import SymPlGH.Source.Map.MapReverseRotationPlane

/-!
# A physical two-converter prism core

Two copies of the literal 152-dart Figure 14 converter share their
full-colour signal vertex and gray frame vertex. The second converter
is mirrored. A single edge between the two black-frame vertices
forces the second to take the third colour. The result is a 306-dart
plane map. This core does not expose the three ordered frame-pair
sectors of the complete Figure 17 prism.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Source

set_option maxRecDepth 8192

/-- The inverse rotation table of the physical
converter. Its pairing table is identical. -/
def paperOneWayMirrorCode : MapCode where
  dartCount := 152
  rotation := ![
    2, 10, 4, 7, 0, 62, 1, 44, 6, 48,
    8, 5, 14, 38, 18, 31, 12, 98, 16, 59,
    22, 3, 24, 43, 20, 47, 32, 42, 26, 46,
    13, 54, 36, 51, 30, 90, 34, 69, 40, 17,
    28, 114, 21, 29, 27, 9, 23, 41, 52, 11,
    45, 66, 50, 61, 56, 35, 58, 92, 15, 110,
    49, 76, 64, 57, 60, 95, 68, 79, 33, 89,
    53, 80, 70, 84, 72, 96, 74, 65, 71, 86,
    78, 83, 73, 55, 82, 75, 88, 81, 67, 91,
    87, 37, 94, 85, 63, 97, 93, 77, 100, 19,
    102, 109, 39, 124, 106, 137, 104, 117, 99, 122,
    112, 105, 108, 145, 118, 103, 25, 148, 116, 131,
    101, 142, 120, 113, 126, 132, 128, 136, 130, 139,
    115, 151, 134, 121, 125, 141, 138, 135, 127, 147,
    133, 144, 140, 123, 111, 143, 107, 150, 146, 119,
    129, 149]
  pairing := paperOneWayConverterCode.pairing

private theorem paperOneWayMirrorCode_inverse
    (dart : Fin 152) :
    paperOneWayConverterCode.rotation
      (paperOneWayMirrorCode.rotation dart) = dart := by
  fin_cases dart <;> rfl

/-- The mirror converter is the converter with reversed rotation. -/
theorem paperOneWayMirrorCode_eq_reverseRotation :
    paperOneWayMirrorCode =
      paperOneWayConverterCode.reverseRotation
        paperOneWayConverterCode_wellFormed := by
  have hrotation : paperOneWayMirrorCode.rotation =
      (paperOneWayConverterCode.rotationPermutation
        paperOneWayConverterCode_wellFormed).symm := by
    funext dart
    apply (paperOneWayConverterCode.rotationPermutation
      paperOneWayConverterCode_wellFormed).injective
    calc
      _ = dart := paperOneWayMirrorCode_inverse dart
      _ = _ := (Equiv.apply_symm_apply _ _).symm
  unfold paperOneWayMirrorCode MapCode.reverseRotation
  congr 1

/-- The mirror converter is plane. -/
theorem paperOneWayMirrorCode_isPlane :
    paperOneWayMirrorCode.IsPlane := by
  rw [paperOneWayMirrorCode_eq_reverseRotation]
  exact (paperOneWayConverterCode.reverseRotation_isPlane_iff
    paperOneWayConverterCode_wellFormed).2
      paperOneWayConverterCode_isPlane

/-- The two disconnected physical converter copies. -/
def prismCoreSum : MapCode :=
  paperOneWayConverterCode.disjointSum paperOneWayMirrorCode

/-- First identify the two full-colour signal vertices. -/
def prismCoreFullJoin : MapCode :=
  prismCoreSum.joinVertexCorners
    (finSumFinEquiv (Sum.inl (⟨106, by decide⟩ : Fin 152)))
    (finSumFinEquiv (Sum.inr (⟨104, by decide⟩ : Fin 152)))

/-- The full join of the prism core is plane. -/
theorem prismCoreFullJoin_isPlane : prismCoreFullJoin.IsPlane := by
  exact paperOneWayConverterCode.disjointSum_joinVertexCorners_isPlane
    paperOneWayMirrorCode paperOneWayConverterCode_isPlane
      paperOneWayMirrorCode_isPlane
        ⟨106, by decide⟩ ⟨104, by decide⟩

/-- The gray sockets remain distinct vertices after the signal join.
Keeping this certificate public avoids recompiling the 304-dart
vertex-orbit decision in every later semantic theorem. -/
theorem prismCoreGrayJoin_sites_separate :
    ¬(prismCoreFullJoin.rotationPermutation
      prismCoreFullJoin_isPlane.1).SameCycle
        (⟨25, by decide⟩ : Fin prismCoreFullJoin.dartCount)
          ⟨268, by decide⟩ := by
  decide

/-- Then identify their gray frame vertices on the now common face. -/
def prismCoreGrayJoin : MapCode :=
  prismCoreFullJoin.joinVertexCorners ⟨25, by decide⟩ ⟨268, by decide⟩

/-- The gray join of the prism core is plane. -/
theorem prismCoreGrayJoin_isPlane : prismCoreGrayJoin.IsPlane := by
  apply prismCoreFullJoin.joinVertexCorners_isPlane
    prismCoreFullJoin_isPlane ⟨25, by decide⟩ ⟨268, by decide⟩
  · exact prismCoreGrayJoin_sites_separate
  · decide

/-- Add the frame edge between the two black vertices. -/
def prismPhysicalCoreCode : MapCode :=
  twoCornerEdgeMapCode prismCoreGrayJoin
    ⟨20, by decide⟩ ⟨176, by decide⟩

/-- The prism core map is plane. -/
theorem prismPhysicalCoreCode_isPlane :
    prismPhysicalCoreCode.IsPlane := by
  let input : PlanarPottsInput :=
    ⟨prismCoreGrayJoin, prismCoreGrayJoin_isPlane⟩
  have hsame : (input.val.facePermutation input.property.1).SameCycle
      (input.val.rotation ⟨20, by decide⟩)
      (input.val.rotation ⟨176, by decide⟩) := by decide
  exact (twoCornerPlanarPottsInput input
    ⟨20, by decide⟩ ⟨176, by decide⟩
      (by decide) hsame).property

end SymPlGH.Problem
