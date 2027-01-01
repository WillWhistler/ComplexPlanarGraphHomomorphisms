module

public import SymPlGH.Source.Map.MapFaceSpokeSiteOrbits

/-!
# Euler characteristic of the black-face spoke expansion

Each new black centre replaces its former face count with a site
count. Each new spoke creates one triangle and contributes one
edge. White face walks and the original site orbits retain
their contributions.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source

open Permutation

variable {A : Type} (bit : A → Bool)

private def shadedDarts : FaceDartOfColour bit false ⊕ FaceDartOfColour bit true ≃ A where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun d := if dark : bit d = true then .inr ⟨d,dark⟩ else .inl ⟨d,Bool.eq_false_of_not_eq_true dark⟩
  left_inv := by
    rintro (d | d)
    · simp [d.property]
    · simp [d.property]
  right_inv := by
    intro d
    by_cases dark : bit d = true <;> simp [dark]

variable (face : Equiv.Perm A) (constant : ∀ d, bit (face d) = bit d)
variable [Fintype A] [DecidableEq A]

/-- The original face orbits split between the two original colours. -/
theorem colouredFaceTurn_count :
    orbitCount (colouredFaceTurn bit face constant false) +
      orbitCount (colouredFaceTurn bit face constant true) = orbitCount face := by
  rw [← orbitCount_sumCongr]
  apply orbitCount_conj_equiv (shadedDarts bit)
  intro d
  cases d <;> rfl

variable (pair rotate : Equiv.Perm A)

/-- The exact old and new Euler differences agree before any
positive edge is removed. -/
theorem faceSpokeEuler_eq
    (involutive : Function.Involutive pair) (oldFace : face = pair.trans rotate) :
    (orbitCount (faceSpokeRotation bit face constant pair) : ℤ) +
        orbitCount (faceSpokeTurn bit face constant) - (Fintype.card (FaceSpokeDart bit) / 2 : ℕ) =
      (orbitCount rotate : ℤ) + orbitCount face - (Fintype.card A / 2 : ℕ) := by
  have size : Fintype.card (FaceSpokeDart bit) / 2 =
      Fintype.card A / 2 + Fintype.card (FaceDartOfColour bit true) := by
    have card : Fintype.card (A ⊕ (FaceDartOfColour bit true × Bool)) =
        Fintype.card A + Fintype.card (FaceDartOfColour bit true × Bool) := Fintype.card_sum
    rw [Fintype.card_prod,Fintype.card_bool] at card
    change Fintype.card (FaceSpokeDart bit) = _ at card
    rw [card]
    omega
  have faces : (orbitCount face : ℤ) =
      (orbitCount (colouredFaceTurn bit face constant false) : ℤ) +
        orbitCount (colouredFaceTurn bit face constant true) := by
    exact_mod_cast (colouredFaceTurn_count bit face constant).symm
  rw [faceSpokeRotation_orbitCount bit rotate face constant pair involutive oldFace,
    faceSpokeTurn_orbitCount,size,faces]
  push_cast
  ring

end SymPlGH.Source
