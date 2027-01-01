module

public import SymPlGH.Source.Map.MapFaceSpokeSiteOrbits

/-!
# Simultaneously subdivide selected paired edges

The original flags keep their rotation. Each selected old dart
pairs with its corresponding new flag, and the two new flags
of an edge form a two-port vertex. The face walk inserts just
one new flag after the selected old dart on each side.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.Permutation

variable {A : Type} (take : A → Bool)

/-- The selected darts. -/
abbrev SelectedDart := FaceDartOfColour take true
/-- The darts after subdivision: the old darts and one new dart for each selected dart. -/
abbrev SubdividedDart := A ⊕ SelectedDart take

variable (mate : Equiv.Perm A) (stable : ∀ d, take (mate d) = take d)

/-- The mate permutation restricted to the selected darts. -/
def selectedOldMate : Equiv.Perm (SelectedDart take) :=
  mate.subtypePerm (fun d => by rw [stable])

def selectedSubdivisionMateFun : SubdividedDart take → SubdividedDart take
  | .inl d => if chosen : take d = true then .inr ⟨d,chosen⟩ else .inl (mate d)
  | .inr d => .inl d.val

variable (involutive : Function.Involutive mate)

/-- Each selected old end pairs with the new vertex's flag at
its exact old dart address. -/
def selectedSubdivisionMate : Equiv.Perm (SubdividedDart take) where
  toFun := selectedSubdivisionMateFun take mate
  invFun := selectedSubdivisionMateFun take mate
  left_inv := by
    rintro (d | d)
    · by_cases yes : take d = true
      · simp [selectedSubdivisionMateFun,yes]
      · simp [selectedSubdivisionMateFun,yes,stable,involutive d]
    · simp [selectedSubdivisionMateFun,d.property]
  right_inv := by
    rintro (d | d)
    · by_cases yes : take d = true
      · simp [selectedSubdivisionMateFun,yes]
      · simp [selectedSubdivisionMateFun,yes,stable,involutive d]
    · simp [selectedSubdivisionMateFun,d.property]

/-- In the selected subdivision, the mate of an old dart `d` is the new dart at `d` if `d` is
    selected and the old dart `mate d` otherwise. -/
theorem selectedSubdivisionMate_old (d : A) :
    selectedSubdivisionMate take mate stable involutive (.inl d) =
      if chosen : take d = true then .inr ⟨d,chosen⟩ else .inl (mate d) := rfl

/-- The subdivision mate of a new dart is its old dart. -/
theorem selectedSubdivisionMate_new (d : SelectedDart take) :
    selectedSubdivisionMate take mate stable involutive (.inr d) = .inl d.val := rfl

/-- The selected subdivision mate is an involution. -/
theorem selectedSubdivisionMate_involutive : Function.Involutive (selectedSubdivisionMate take mate stable involutive) :=
  (selectedSubdivisionMate take mate stable involutive).left_inv

/-- The selected subdivision mate has no fixed points. -/
theorem selectedSubdivisionMate_fixedPointFree (noFixed : ∀ d, mate d ≠ d) (d : SubdividedDart take) :
    selectedSubdivisionMate take mate stable involutive d ≠ d := by
  rcases d with d | d
  · rw [selectedSubdivisionMate_old]
    split
    · exact Sum.inr_ne_inl
    · exact fun eq => noFixed d (Sum.inl.inj eq)
  · rw [selectedSubdivisionMate_new]
    exact Sum.inl_ne_inr

variable (rotate : Equiv.Perm A)

/-- Old rotations are unchanged and each new two-port vertex
uses the original opposite-dart involution. -/
def selectedSubdivisionRotation : Equiv.Perm (SubdividedDart take) :=
  rotate.sumCongr (selectedOldMate take mate stable)

/-- The subdivision rotation acts on old flags as the rotation. -/
@[simp] theorem selectedSubdivisionRotation_old (d : A) :
    selectedSubdivisionRotation take mate stable rotate (.inl d) = .inl (rotate d) := rfl

/-- The subdivision rotation sends a new dart to the new dart of its old mate. -/
@[simp] theorem selectedSubdivisionRotation_new (d : SelectedDart take) :
    selectedSubdivisionRotation take mate stable rotate (.inr d) = .inr (selectedOldMate take mate stable d) := rfl

private abbrev face := rotate * mate

private def faceSpliceLabels :
    SubdividedDart (take ∘ (face mate rotate).symm) ≃ SubdividedDart take :=
  Equiv.sumCongr (Equiv.refl A)
    (((face mate rotate).symm.subtypeEquiv (fun _ => Iff.rfl)).trans (selectedOldMate take mate stable))

private theorem faceSpliceLabels_turn (d : SubdividedDart (take ∘ (face mate rotate).symm)) :
    faceSpliceLabels take mate stable rotate
        (siteSpokeTurn (take ∘ (face mate rotate).symm) (face mate rotate) d) =
      (selectedSubdivisionRotation take mate stable rotate * selectedSubdivisionMate take mate stable involutive)
        (faceSpliceLabels take mate stable rotate d) := by
  let turn := face mate rotate
  rcases d with d | d
  · change (faceSpliceLabels take mate stable rotate)
      (siteSpokeTurn (take ∘ turn.symm) turn (.inl d)) =
        (selectedSubdivisionRotation take mate stable rotate * selectedSubdivisionMate take mate stable involutive) (.inl d)
    rw [siteSpokeTurn_old]
    change (faceSpliceLabels take mate stable rotate)
      (if mark : take (turn.symm (turn d)) = true then
        .inr ⟨turn d,mark⟩ else .inl (turn d)) =
      (selectedSubdivisionRotation take mate stable rotate)
        ((selectedSubdivisionMate take mate stable involutive) (.inl d))
    rw [selectedSubdivisionMate_old]
    by_cases chosen : take d = true
    · have inserted : take (turn.symm (turn d)) = true := by rw [turn.symm_apply_apply,chosen]
      rw [dite_eq_left chosen,dite_eq_left inserted,selectedSubdivisionRotation_new]
      apply congrArg Sum.inr
      apply Subtype.ext
      change mate (turn.symm (turn d)) = mate d
      rw [turn.symm_apply_apply]
    · have inserted : ¬ take (turn.symm (turn d)) = true := by rw [turn.symm_apply_apply]; exact chosen
      rw [dite_eq_right chosen,dite_eq_right inserted,selectedSubdivisionRotation_old]
      rfl
  · change (Sum.inl d.val : SubdividedDart take) =
      (selectedSubdivisionRotation take mate stable rotate * selectedSubdivisionMate take mate stable involutive)
        (.inr ((selectedOldMate take mate stable) ⟨turn.symm d.val,d.property⟩))
    rw [Equiv.Perm.mul_apply,selectedSubdivisionMate_new,selectedSubdivisionRotation_old]
    exact congrArg Sum.inl (turn.apply_symm_apply d.val).symm

/-- Each old face stays one face in the selected subdivision.
The proof counts the same cycles with the inserted flags. -/
theorem selectedSubdivision_faceCount [Fintype A] [DecidableEq A] :
    orbitCount (selectedSubdivisionRotation take mate stable rotate *
        selectedSubdivisionMate take mate stable involutive) =
      orbitCount (rotate * mate) := by
  let turn := face mate rotate
  have transport := orbitCount_conj_equiv (faceSpliceLabels take mate stable rotate)
    (faceSpliceLabels_turn take mate stable involutive rotate)
  exact transport.symm.trans (orbitCount_eq_of_orbitQuotient_equiv (siteSpokeOrbitEquiv (take ∘ turn.symm) turn))

end SymPlGH.Source.Permutation
