module

public import SymPlGH.Decision.Compile.Bal.Read

/-!
# The reading of a whiskered map

See Section 44. In a flat reading, a map `h : P → Q` whiskered on the left by
`X` and on the right by `Z` reads as the Kronecker product `I_X ⊗ h ⊗ I_Z` of the literal identities and the
reading of `h`, cut down by the projections of the two words (`FlatCat.read_whisker_kron`). Every decoded value
of such a map is therefore a product `N (I ⊗ h ⊗ I) R` with fixed `N` and `R`: the form of the linear tests with
identities beside the tested map.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C] {d : MonoidalDagger C}
  (r : FlatCat d)

namespace FlatCat

/-- The projection of a letter list is idempotent. -/
theorem fP_idem (X : C) :
    mL r.dim (r.ol X) (r.ol X) (r.ol X) (r.fP (r.ol X)) (r.fP (r.ol X)) = r.fP (r.ol X) := by
  rw [← r.read_id, ← r.read_comp, Category.comp_id]

/-- The projection of a product absorbs, on its left, the Kronecker product of the projections of the
factors. -/
theorem fProgram_kL_left (X Y : C) :
    mL r.dim (r.ol X ++ r.ol Y) (r.ol X ++ r.ol Y) (r.ol X ++ r.ol Y) (r.fP (r.ol X ++ r.ol Y))
      (kL r.dim (r.ol X) (r.ol X) (r.ol Y) (r.ol Y) (r.fP (r.ol X)) (r.fP (r.ol Y))) = r.fP (r.ol X ++ r.ol Y) := by
  have h := r.read_tensor (𝟙 X) (𝟙 Y)
  rw [tensorHom_id, id_whiskerRight] at h
  simp only [r.read_id, r.ol_tensor] at h
  exact h.symm

/-- The projection of a product absorbs, on its right, the Kronecker product of the projections of the
factors. -/
theorem fProgram_kL_right (X Y : C) :
    mL r.dim (r.ol X ++ r.ol Y) (r.ol X ++ r.ol Y) (r.ol X ++ r.ol Y)
      (kL r.dim (r.ol X) (r.ol X) (r.ol Y) (r.ol Y) (r.fP (r.ol X)) (r.fP (r.ol Y))) (r.fP (r.ol X ++ r.ol Y)) =
      r.fP (r.ol X ++ r.ol Y) := by
  have h := r.read_tensor' (𝟙 X) (𝟙 Y)
  rw [tensorHom_id, id_whiskerRight] at h
  simp only [r.read_id, r.ol_tensor] at h
  exact h.symm

/-- The flat projection of the letter list of an object is boxed by that list. -/
theorem boxL_fP (l : List ℕ) (X : C) (h : r.ol X = l) : BoxL r.dim l l (r.fP l) := by
  subst h; exact r.boxed_fP X

/-- On the source of a whiskered map, the projection of the word absorbs the projection of the last factor
beside identities. -/
theorem fProgram_absorb_right (X P Z : C) :
    mL r.dim (r.ol X ++ (r.ol P ++ r.ol Z)) (r.ol X ++ (r.ol P ++ r.ol Z)) (r.ol X ++ (r.ol P ++ r.ol Z))
      (kL r.dim (r.ol X) (r.ol X) (r.ol P ++ r.ol Z) (r.ol P ++ r.ol Z) (iL r.dim (r.ol X))
        (kL r.dim (r.ol P) (r.ol P) (r.ol Z) (r.ol Z) (iL r.dim (r.ol P)) (r.fP (r.ol Z))))
      (r.fP (r.ol X ++ (r.ol P ++ r.ol Z))) = r.fP (r.ol X ++ (r.ol P ++ r.ol Z)) := by
  have hX := r.boxed_fP X
  have hZ := r.boxed_fP Z
  have hP := r.boxed_fP P
  have hPZ : BoxL r.dim (r.ol P ++ r.ol Z) (r.ol P ++ r.ol Z) (r.fP (r.ol P ++ r.ol Z)) :=
    r.boxL_fP _ (P ⊗ Z) (r.ol_tensor P Z)
  have eIn := r.fProgram_kL_right X (P ⊗ Z)
  have ePZ := r.fProgram_kL_right P Z
  rw [r.ol_tensor] at eIn
  -- the projection of `P Z` absorbs `I_P ⊗ fP_Z` on its left
  have e1 : mL r.dim (r.ol P ++ r.ol Z) (r.ol P ++ r.ol Z) (r.ol P ++ r.ol Z)
      (kL r.dim (r.ol P) (r.ol P) (r.ol Z) (r.ol Z) (iL r.dim (r.ol P)) (r.fP (r.ol Z)))
      (r.fP (r.ol P ++ r.ol Z)) = r.fP (r.ol P ++ r.ol Z) := by
    conv_lhs => rw [← ePZ]
    rw [← mL_assoc, mL_kL, mL_iL_left hP, r.fP_idem Z, ePZ]
  conv_lhs => rw [← eIn]
  rw [← mL_assoc, mL_kL, mL_iL_left hX, e1, eIn]

/-- **The reading of a whiskered map**: `read (X ◁ (h ▷ Z)) = P_{XQZ} (I_X ⊗ read h ⊗ I_Z) P_{XPZ}`. -/
theorem read_whisker_kron (X Z : C) {P Q : C} (h : P ⟶ Q) :
    r.read (X ◁ (h ▷ Z)) = mL r.dim (r.ol X ++ (r.ol P ++ r.ol Z)) (r.ol X ++ (r.ol Q ++ r.ol Z))
      (r.ol X ++ (r.ol Q ++ r.ol Z)) (r.fP (r.ol X ++ (r.ol Q ++ r.ol Z)))
      (mL r.dim (r.ol X ++ (r.ol P ++ r.ol Z)) (r.ol X ++ (r.ol P ++ r.ol Z)) (r.ol X ++ (r.ol Q ++ r.ol Z))
        (kL r.dim (r.ol X) (r.ol X) (r.ol P ++ r.ol Z) (r.ol Q ++ r.ol Z) (iL r.dim (r.ol X))
          (kL r.dim (r.ol P) (r.ol Q) (r.ol Z) (r.ol Z) (r.read h) (iL r.dim (r.ol Z))))
        (r.fP (r.ol X ++ (r.ol P ++ r.ol Z)))) := by
  have hX := r.boxed_fP X
  have hZ := r.boxed_fP Z
  have hh := r.boxed h
  have eL := r.read_whiskerLeft X (h ▷ Z)
  have eR := r.read_whiskerRight h Z
  simp only [r.ol_tensor] at eL eR
  rw [eR] at eL
  -- the Kronecker factor of the reading
  have k1 : kL r.dim (r.ol X) (r.ol X) (r.ol P ++ r.ol Z) (r.ol Q ++ r.ol Z) (r.fP (r.ol X))
      (mL r.dim (r.ol P ++ r.ol Z) (r.ol Q ++ r.ol Z) (r.ol Q ++ r.ol Z) (r.fP (r.ol Q ++ r.ol Z))
        (kL r.dim (r.ol P) (r.ol Q) (r.ol Z) (r.ol Z) (r.read h) (r.fP (r.ol Z)))) =
      mL r.dim (r.ol X ++ (r.ol P ++ r.ol Z)) (r.ol X ++ (r.ol Q ++ r.ol Z)) (r.ol X ++ (r.ol Q ++ r.ol Z))
        (kL r.dim (r.ol X) (r.ol X) (r.ol Q ++ r.ol Z) (r.ol Q ++ r.ol Z) (r.fP (r.ol X)) (r.fP (r.ol Q ++ r.ol Z)))
        (kL r.dim (r.ol X) (r.ol X) (r.ol P ++ r.ol Z) (r.ol Q ++ r.ol Z) (iL r.dim (r.ol X))
          (kL r.dim (r.ol P) (r.ol Q) (r.ol Z) (r.ol Z) (r.read h) (r.fP (r.ol Z)))) := by
    rw [mL_kL, mL_iL_right hX]
  -- the tested map beside literal identities and the projection of the last factor
  have k2 : kL r.dim (r.ol P) (r.ol Q) (r.ol Z) (r.ol Z) (r.read h) (r.fP (r.ol Z)) =
      mL r.dim (r.ol P ++ r.ol Z) (r.ol P ++ r.ol Z) (r.ol Q ++ r.ol Z)
        (kL r.dim (r.ol P) (r.ol Q) (r.ol Z) (r.ol Z) (r.read h) (iL r.dim (r.ol Z)))
        (kL r.dim (r.ol P) (r.ol P) (r.ol Z) (r.ol Z) (iL r.dim (r.ol P)) (r.fP (r.ol Z))) := by
    rw [mL_kL, mL_iL_right hh, mL_iL_left hZ]
  have eOut := r.fProgram_kL_left X (Q ⊗ Z)
  rw [r.ol_tensor] at eOut
  have hin := r.read_id_mul (X ◁ (h ▷ Z))
  simp only [r.ol_tensor] at hin
  rw [← hin, eL, k1, ← mL_assoc, eOut, k2, kL_iL_mL, mL_assoc, mL_assoc, r.fProgram_absorb_right X P Z]

end FlatCat

end SymPlGH.Decision.Compile.Bal
