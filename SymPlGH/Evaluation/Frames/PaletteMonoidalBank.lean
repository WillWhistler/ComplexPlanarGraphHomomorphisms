module

public import SymPlGH.Evaluation.Frames.PaletteGradedBank
public import SymPlGH.Evaluation.Frames.MonoidalBank

/-!
# The palette bank as a monoidal graded bank

See Section 13 (the units of the codes are actual), (Theorems 15.22 and 14.1).

The palette bank (`paletteBank`) with the empty word as unit, charted by the constant chart on the
single colour tuple of length zero, is a monoidal graded bank (`paletteMonoidalBank`): the tensor of
charts and the reassociation are submatrices and commute with relabelling by definition, and the
unitors read the colour tuples through the casts `0 + n = n` and `n + 0 = n`, which the bank allows by
`recastCuts`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces Word
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q}

/-- The flat letters of `empty ⊗ w`, cast, are those of `w`. -/
theorem flat_empty_left_cast {R : ResiduePalette P} (w : Word (Letter R)) :
    flat (.tensor .empty w) ∘ Fin.cast (Nat.zero_add (len w)).symm = flat w := by
  funext j
  change Fin.append (Fin.elim0 : Fin 0 → Letter R) (flat w) (Fin.cast (Nat.zero_add (len w)).symm j) = flat w j
  rw [Fin.append_left_nil _ _ rfl]
  rfl

/-- The flat letters of `w ⊗ empty`, cast, are those of `w`. -/
theorem flat_empty_right_cast {R : ResiduePalette P} (w : Word (Letter R)) :
    flat (.tensor w .empty) ∘ Fin.cast (Nat.add_zero (len w)).symm = flat w := by
  funext j
  change Fin.append (flat w) (Fin.elim0 : Fin 0 → Letter R) (Fin.cast (Nat.add_zero (len w)).symm j) = flat w j
  rw [Fin.append_right_nil _ _ rfl]
  rfl

/-- The shores of `empty ⊗ w`, reindexed along `0 + len w = len w`, are the shores of `w`. -/
theorem shores_empty_left_cast {R : ResiduePalette P} (w : Word (Letter R)) :
    shores (.tensor .empty w) ∘ Fin.cast (Nat.zero_add (len w)).symm = shores w := by
  funext j
  exact congrArg Prod.fst (congrFun (flat_empty_left_cast w) j)

/-- The currents of `empty ⊗ w`, reindexed along `0 + len w = len w`, are the currents of `w`. -/
theorem currents_empty_left_cast {R : ResiduePalette P} (w : Word (Letter R)) :
    currents (.tensor .empty w) ∘ Fin.cast (Nat.zero_add (len w)).symm = currents w := by
  funext j
  exact congrArg Prod.snd (congrFun (flat_empty_left_cast w) j)

/-- The shores of `w ⊗ empty`, reindexed along `len w + 0 = len w`, are the shores of `w`. -/
theorem shores_empty_right_cast {R : ResiduePalette P} (w : Word (Letter R)) :
    shores (.tensor w .empty) ∘ Fin.cast (Nat.add_zero (len w)).symm = shores w := by
  funext j
  exact congrArg Prod.fst (congrFun (flat_empty_right_cast w) j)

/-- The currents of `w ⊗ empty`, reindexed along `len w + 0 = len w`, are the currents of `w`. -/
theorem currents_empty_right_cast {R : ResiduePalette P} (w : Word (Letter R)) :
    currents (.tensor w .empty) ∘ Fin.cast (Nat.add_zero (len w)).symm = currents w := by
  funext j
  exact congrArg Prod.snd (congrFun (flat_empty_right_cast w) j)

/-- The shores of `w`, cast to `0 + len w`, are the shores of `empty ⊗ w`. -/
theorem shores_empty_left_cast' {R : ResiduePalette P} (w : Word (Letter R)) :
    shores w ∘ Fin.cast (Nat.zero_add (len w)) = shores (.tensor .empty w) := by
  rw [← shores_empty_left_cast w]
  funext j
  rfl

/-- The currents of `w`, cast to `0 + len w`, are the currents of `empty ⊗ w`. -/
theorem currents_empty_left_cast' {R : ResiduePalette P} (w : Word (Letter R)) :
    currents w ∘ Fin.cast (Nat.zero_add (len w)) = currents (.tensor .empty w) := by
  rw [← currents_empty_left_cast w]
  funext j
  rfl

/-- The shores of `w`, cast to `len w + 0`, are the shores of `w ⊗ empty`. -/
theorem shores_empty_right_cast' {R : ResiduePalette P} (w : Word (Letter R)) :
    shores w ∘ Fin.cast (Nat.add_zero (len w)) = shores (.tensor w .empty) := by
  rw [← shores_empty_right_cast w]
  funext j
  rfl

/-- The currents of `w`, cast to `len w + 0`, are the currents of `w ⊗ empty`. -/
theorem currents_empty_right_cast' {R : ResiduePalette P} (w : Word (Letter R)) :
    currents w ∘ Fin.cast (Nat.add_zero (len w)) = currents (.tensor w .empty) := by
  rw [← currents_empty_right_cast w]
  funext j
  rfl

/-- The constant chart of the empty word on the unit family. -/
def paletteUnitChart (q : ℕ) : Matrix (Fin 0 → Fin q ⊕ Fin q) ((unitIdx Unit).T () ()) ℂ := fun _ _ => 1

/-- The unit chart of the palette is an isometry. -/
theorem paletteUnitChart_iso (q : ℕ) : (paletteUnitChart q)ᴴ * paletteUnitChart q = 1 := by
  ext x y
  obtain rfl : x = y := Subtype.ext rfl
  rw [Matrix.one_apply_eq, Matrix.mul_apply]
  simp [paletteUnitChart]

/-- **The palette bank is a monoidal graded bank** (Section 13 and Theorem 15.22): unit the empty word. -/
def paletteMonoidalBank (R : ResiduePalette P) : MonoidalBank Unit :=
  { paletteBank R with
    prod_relabel := fun {u v I I' J J'} A C e f => by
      refine Matrix.ext fun z ij => ?_
      obtain ⟨⟨⟩, i, j⟩ := ij
      rfl
    assocW_relabel := fun _ _ => rfl
    one := .empty
    unitChart := paletteUnitChart q
    iso_unit := paletteUnitChart_iso q
    lunitW := fun {w I} X => X.submatrix (fun pins => pins ∘ Fin.cast (Nat.zero_add (len w))) id
    runitW := fun {w I} X => X.submatrix (fun pins => pins ∘ Fin.cast (Nat.add_zero (len w))) id
    lunitW_in := fun {w x I J} X Y M => by
      constructor
      · intro h
        exact R.currentCodeMapBank_recastCuts h (Nat.zero_add (len w)).symm rfl (shores_empty_left_cast w) rfl
          (currents_empty_left_cast w) rfl (Equiv.refl _) (Equiv.refl _) rfl rfl
      · intro h
        have h' := R.currentCodeMapBank_recastCuts (A' := X) (B' := Y) h (Nat.zero_add (len w)) rfl
          (shores_empty_left_cast' w) rfl (currents_empty_left_cast' w) rfl (Equiv.refl _) (Equiv.refl _)
          (by ext; rfl) rfl
        simp only [Equiv.coe_refl, Matrix.submatrix_id_id] at h'
        exact h'
    lunitW_out := fun {w x I J} Y X M => by
      constructor
      · intro h
        exact R.currentCodeMapBank_recastCuts h rfl (Nat.zero_add (len w)).symm rfl (shores_empty_left_cast w) rfl
          (currents_empty_left_cast w) (Equiv.refl _) (Equiv.refl _) rfl rfl
      · intro h
        have h' := R.currentCodeMapBank_recastCuts (A' := Y) (B' := X) h rfl (Nat.zero_add (len w)) rfl
          (shores_empty_left_cast' w) rfl (currents_empty_left_cast' w) (Equiv.refl _) (Equiv.refl _) rfl
          (by ext; rfl)
        simp only [Equiv.coe_refl, Matrix.submatrix_id_id] at h'
        exact h'
    runitW_in := fun {w x I J} X Y M => by
      constructor
      · intro h
        exact R.currentCodeMapBank_recastCuts h (Nat.add_zero (len w)).symm rfl (shores_empty_right_cast w) rfl
          (currents_empty_right_cast w) rfl (Equiv.refl _) (Equiv.refl _) rfl rfl
      · intro h
        have h' := R.currentCodeMapBank_recastCuts (A' := X) (B' := Y) h (Nat.add_zero (len w)) rfl
          (shores_empty_right_cast' w) rfl (currents_empty_right_cast' w) rfl (Equiv.refl _) (Equiv.refl _)
          (by ext; rfl) rfl
        simp only [Equiv.coe_refl, Matrix.submatrix_id_id] at h'
        exact h'
    runitW_out := fun {w x I J} Y X M => by
      constructor
      · intro h
        exact R.currentCodeMapBank_recastCuts h rfl (Nat.add_zero (len w)).symm rfl (shores_empty_right_cast w) rfl
          (currents_empty_right_cast w) (Equiv.refl _) (Equiv.refl _) rfl rfl
      · intro h
        have h' := R.currentCodeMapBank_recastCuts (A' := Y) (B' := X) h rfl (Nat.add_zero (len w)) rfl
          (shores_empty_right_cast' w) rfl (currents_empty_right_cast' w) (Equiv.refl _) (Equiv.refl _) rfl
          (by ext; rfl)
        simp only [Equiv.coe_refl, Matrix.submatrix_id_id] at h'
        exact h'
    lunitW_prod := fun {w I} A => by
      refine Matrix.ext fun z t => ?_
      obtain ⟨⟨⟩, ⟨⟨⟩, h⟩, i⟩ := t
      change paletteUnitChart q _ _ * A _ i = A z i
      exact (one_mul _).trans (congrArg (fun f => A f i) (funext fun j => congrArg z (Fin.ext (Nat.zero_add _))))
    runitW_prod := fun {w I} A => by
      refine Matrix.ext fun z t => ?_
      obtain ⟨⟨⟩, i, ⟨⟨⟩, h⟩⟩ := t
      change A _ i * paletteUnitChart q _ _ = A z i
      exact (mul_one _).trans (congrArg (fun f => A f i) (funext fun j => congrArg z (Fin.ext rfl)))
    lunitW_relabel := fun _ _ => rfl
    runitW_relabel := fun _ _ => rfl }

end SymPlGH.Evaluation.Frames
