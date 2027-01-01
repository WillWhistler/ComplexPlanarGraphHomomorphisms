module

public import SymPlGH.Decision.Spaces.Pair.StrandData
public import SymPlGH.Decision.Spaces.Pair.GradeLaw

/-!
# The detector data of a graded strand in a braided category

Section 43 with Section 17 (the category is braided, since both passages commute with the projections by the
reader square, so monodromy on arbitrary homogeneous words is the bicharacter of their total grades).

In a braided monoidal dagger category with unitary braiding, the braiding of a graded strand `A` with every
object is a passage of the strand (`braidPassage`): its tensor and unit laws are the hexagon and unit
identities, its naturality for every map is the naturality of the braiding, and it commutes with the grade
projections in its first argument, so the grade-zero pairs commute with the cabled passage
(`GradeLawAt.ofNeutral`). The cabled passage of `A A` is the braiding of `A A`. The only remaining input
of the detector data is the trivial double braiding of `A A` with itself on the range of the grade-zero
pairs (`StrandDetectorData.ofBraided`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening SymPlGH.Decision.Spaces.Words

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] {d : MonoidalDagger C}

/-- **The detector data of a graded strand in a braided category** (Sections 43 and 17): the
braiding as the passage, given unitarity of the braiding and the trivial double braiding of `A A` on the
range of the grade-zero pairs. -/
def StrandDetectorData.ofBraided (hu : ∀ X Y : C, d.adjoint (β_ X Y).hom = (β_ X Y).inv)
    (K : GradedStrand d)
    (hsymm : (gradeZeroPairs K.proj ⊗ₘ gradeZeroPairs K.proj) ≫
        (β_ (K.A.obj ⊗ K.A.obj) (K.A.obj ⊗ K.A.obj)).hom ≫ (β_ (K.A.obj ⊗ K.A.obj) (K.A.obj ⊗ K.A.obj)).hom =
      gradeZeroPairs K.proj ⊗ₘ gradeZeroPairs K.proj) :
    StrandDetectorData d where
  K := K
  pass T := (β_ K.A.obj T).hom
  ptensor T T' := BraidedCategory.braiding_tensor_right_hom _ _ _
  punit := braiding_tensorUnit_right _
  punitary T := by rw [hu, Iso.inv_hom_id]
  punitary' T := by rw [hu, Iso.hom_inv_id]
  hself T := BraidedCategory.braiding_naturality_right _ _
  hm := BraidedCategory.braiding_naturality_right _ _
  hu := BraidedCategory.braiding_naturality_right _ _
  hp a := BraidedCategory.braiding_naturality_right _ _
  hpass T := gradeZero_cable_comm
    (P := mkPassage (d := d) K.A.obj (fun T => (β_ K.A.obj T).hom)
      (fun _ _ => BraidedCategory.braiding_tensor_right_hom _ _ _) (braiding_tensorUnit_right _)
      (fun T => by rw [hu, Iso.inv_hom_id]) (fun T => by rw [hu, Iso.hom_inv_id]))
    (proj := K.proj) (GradeLawAt.ofNeutral T fun a => BraidedCategory.braiding_naturality_left (K.proj a) T)
  hsymm := by
    have h := hsymm
    rw [BraidedCategory.braiding_tensor_left_hom] at h
    exact h

end SymPlGH.Decision.Spaces.Pair
