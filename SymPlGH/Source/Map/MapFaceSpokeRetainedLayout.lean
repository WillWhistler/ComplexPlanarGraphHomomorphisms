module

public import SymPlGH.Source.Map.MapFaceSpokeDeletionCoverage
public import SymPlGH.Source.Permutation.PermutationSelectedReturnPlane

/-!
# Retain the signed edges and every black-face spoke

The selected carrier keeps the old address of every surviving dart.
The first-return rotation removes the old positive-edge positions.
Every spoke centre keeps its entire ordered face word. In particular,
the tour at a chosen centre reads the original black face from its
given start.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source

open Permutation
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A]
variable (bit negative : A → Bool)

def keptFlag : FaceSpokeDart bit → Prop
  | .inl d => negative d = true
  | .inr _ => True

/-- The retained darts of the face-spoke expansion. -/
def faceSpokeRetained : Finset (FaceSpokeDart bit) :=
  Finset.univ.filter (keptFlag bit negative)

/-- The retained darts of the face-spoke expansion, as a type. -/
abbrev RetainedSpokeDart := ↥(faceSpokeRetained bit negative)

omit [DecidableEq A] in
/-- An old dart is retained exactly when it is negative. -/
theorem mem_faceSpokeRetained_old (d : A) :
    (Sum.inl d : FaceSpokeDart bit) ∈ faceSpokeRetained bit negative ↔ negative d = true := by
  simp [faceSpokeRetained,keptFlag]

omit [DecidableEq A] in
/-- Every spoke dart is retained. -/
theorem mem_faceSpokeRetained_spoke (d : FaceDartOfColour bit true) (side : Bool) :
    (Sum.inr (d,side) : FaceSpokeDart bit) ∈ faceSpokeRetained bit negative := by
  simp [faceSpokeRetained,keptFlag]

variable (face : Equiv.Perm A) (constant : ∀ d, bit (face d) = bit d)
variable (pair : Equiv.Perm A) (negativeStable : ∀ d, negative (pair d) = negative d)

omit [DecidableEq A] in
include negativeStable in
/-- The retained face spoke darts are closed under pairing. -/
theorem faceSpokeRetained_stable (d : FaceSpokeDart bit) :
    faceSpokePair bit pair d ∈ faceSpokeRetained bit negative ↔ d ∈ faceSpokeRetained bit negative := by
  rcases d with d | ⟨d,side⟩
  · change (Sum.inl (pair d) : FaceSpokeDart bit) ∈ faceSpokeRetained bit negative ↔
      (Sum.inl d : FaceSpokeDart bit) ∈ faceSpokeRetained bit negative
    rw [mem_faceSpokeRetained_old,mem_faceSpokeRetained_old,negativeStable]
  · simp [faceSpokePair,faceSpokeRetained,keptFlag]

/-- The retained closed rotation on the original addresses and
the literal new spoke addresses. -/
def faceSpokeRetainedRotation : Equiv.Perm (RetainedSpokeDart bit negative) :=
  selectedReturn (faceSpokeRotation bit face constant pair) (· ∈ faceSpokeRetained bit negative)

/-- The edge pairing restricted to the retained darts. -/
def faceSpokeRetainedPair : Equiv.Perm (RetainedSpokeDart bit negative) :=
  (faceSpokePair bit pair).subtypePerm (faceSpokeRetained_stable bit negative pair negativeStable)

/-- Exact face-centre visit from its original public dart. -/
def retainedSpokeCentre (d : FaceDartOfColour bit true) : RetainedSpokeDart bit negative :=
  ⟨.inr (d,true),mem_faceSpokeRetained_spoke bit negative d true⟩

/-- Centre rotations still take the original inverse face step. -/
theorem faceSpokeRetainedRotation_centre (d : FaceDartOfColour bit true) :
    faceSpokeRetainedRotation bit negative face constant pair (retainedSpokeCentre bit negative d) =
      retainedSpokeCentre bit negative ((colouredFaceTurn bit face constant true).symm d) := by
  let rotate := faceSpokeRotation bit face constant pair
  have step := faceSpokeRotation_atCentre bit face constant pair d
  have stayed : rotate (retainedSpokeCentre bit negative d).val ∈ faceSpokeRetained bit negative := by
    change (faceSpokeRotation bit face constant pair) (.inr (d,true)) ∈ _
    rw [step]
    exact mem_faceSpokeRetained_spoke bit negative _ _
  apply Subtype.ext
  exact (selectedReturn_at_nextKept rotate (· ∈ faceSpokeRetained bit negative) _ stayed).trans step

/-- Follow the ordered ports at the centre in the same direction
as the original face walk. This is the recorded order at every
old occurrence, including along wraparound. -/
theorem faceSpokeRetainedRotation_centreTour (seed : FaceDartOfColour bit true) (k : ℕ) :
    ((faceSpokeRetainedRotation bit negative face constant pair).symm^[k])
        (retainedSpokeCentre bit negative seed) =
      retainedSpokeCentre bit negative (((colouredFaceTurn bit face constant true)^[k]) seed) := by
  let current := faceSpokeRetainedRotation bit negative face constant pair
  let old := colouredFaceTurn bit face constant true
  have forward (d : FaceDartOfColour bit true) :
      current.symm (retainedSpokeCentre bit negative d) = retainedSpokeCentre bit negative (old d) := by
    apply current.injective
    rw [current.apply_symm_apply]
    exact ((faceSpokeRetainedRotation_centre bit negative face constant pair (old d)).trans
      (congrArg (retainedSpokeCentre bit negative) (old.symm_apply_apply d))).symm
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih]
    exact (forward _).trans (congrArg (retainedSpokeCentre bit negative)
      (Function.iterate_succ_apply' old k seed).symm)

end SymPlGH.Source
