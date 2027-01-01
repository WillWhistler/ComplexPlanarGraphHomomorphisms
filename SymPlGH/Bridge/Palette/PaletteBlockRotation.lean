module

public import SymPlGH.Bridge.Palette.PaletteVisibleRotationIterate
public import SymPlGH.Bridge.Palette.PaletteJuxtapositionVisible
/-!
# Moving two adjacent boundary blocks around the outer face

Cyclic rotation through the width of the second block exchanges the two
blocks. The resulting type uses the harmless arithmetic equality
`n + m = m + n`; the proof below keeps that cast explicit.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH SymPlGH.Statement SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget

variable {F : Type} [Field F] {d : ℕ}

/-- The finite cyclic shift by the final block width is the canonical
two-block flip, up to the port-count cast. -/
theorem finRotate_iterate_blockFlip (n m : ℕ) (i : Fin (n + m)) :
    ((finRotate (n + m))^[m]) i =
      Fin.cast (Nat.add_comm m n) (finAddFlip i) := by
  haveI : NeZero (n + m) := ⟨by have := i.isLt; omega⟩
  have h := rotateAssignmentN_apply
    (domainCardinality := n + m) m
    (fun j : Fin (n + m) => j) i
  rw [rotateAssignmentN_eq_iterate] at h
  change ((finRotate (n + m))^[m]) i =
    i + Fin.ofNat (n + m) m at h
  rw [h]
  apply Fin.ext
  have hof : (Fin.ofNat (n + m) m).val = m % (n + m) := by
    rw [Fin.ofNat_eq_cast]
    exact Fin.val_natCast m (n + m)
  rcases lt_or_ge i.val n with hi | hi
  · have hflip := finAddFlip_apply_mk_left
      (m := n) (n := m) (k := i.val) hi
      (by omega) (by omega)
    have heq : i = (⟨i.val, by omega⟩ : Fin (n + m)) := by
      apply Fin.ext
      rfl
    rw [heq, hflip]
    simp only [Fin.val_cast]
    have hm : m < n + m := by omega
    rw [Fin.val_add, hof, Nat.mod_eq_of_lt hm]
    have hsum : i.val + m < n + m := by omega
    rw [Nat.mod_eq_of_lt hsum]
    omega
  · have hflip := finAddFlip_apply_mk_right
      (m := n) (n := m) (k := i.val) hi i.isLt
    have heq : i = (⟨i.val, by omega⟩ : Fin (n + m)) := by
      apply Fin.ext
      rfl
    rw [heq, hflip]
    simp only [Fin.val_cast]
    rw [Fin.val_add, hof]
    by_cases hn : n = 0
    · subst n
      simp only [Nat.zero_add, Nat.mod_self, Nat.add_zero,
        Nat.sub_zero] at *
      exact Nat.mod_eq_of_lt (by simpa using i.isLt)
    have hm : m < n + m := by omega
    rw [Nat.mod_eq_of_lt hm]
    have hsum : i.val + m < (n + m) + (n + m) := by
      have := i.isLt
      omega
    have hlower : n + m ≤ i.val + m := by omega
    rw [Nat.mod_eq_sub_mod hlower]
    rw [Nat.mod_eq_of_lt (by omega : i.val + m - (n + m) < n + m)]
    omega

/-- The rotated word, read at the new position of an old port, is its
original colour. -/
theorem rotateBoundaryWordN_at_rotated {n : ℕ}
    (steps : ℕ) (word : Fin n → Bool) (index : Fin n) :
    rotateBoundaryWordN steps word
        (((finRotate n))^[steps] index) = word index := by
  induction steps generalizing word index with
  | zero => rfl
  | succ steps ih =>
      rw [rotateBoundaryWordN_succ,
        Function.iterate_succ_apply]
      rw [ih (rotateBoundaryColour word) (finRotate n index)]
      change word ((finRotate n).symm (finRotate n index)) =
        word index
      rw [(finRotate n).symm_apply_apply]

/-- Rotating the last block to the front gives the concatenated colour
word in swapped order, after the explicit port-count cast. -/
theorem rotateBoundaryWordN_append_blockSwap
    (n m : ℕ) (second : Fin n → Bool) (first : Fin m → Bool) :
    rotateBoundaryWordN m (Fin.append second first) ∘
        Fin.cast (Nat.add_comm m n) =
      Fin.append first second := by
  have hpoint (index : Fin (n + m)) :
      rotateBoundaryWordN m (Fin.append second first)
        (Fin.cast (Nat.add_comm m n) (finAddFlip index)) =
        Fin.append second first index := by
    rw [← finRotate_iterate_blockFlip n m index]
    exact rotateBoundaryWordN_at_rotated m _ index
  funext index
  refine Fin.addCases (fun left => ?_) (fun right => ?_) index
  · have h := hpoint (Fin.natAdd n left)
    rw [finAddFlip_apply_natAdd, Fin.append_right] at h
    simpa only [Function.comp_apply, Fin.append_left] using h
  · have h := hpoint (Fin.castAdd m right)
    rw [finAddFlip_apply_castAdd, Fin.append_left] at h
    simpa only [Function.comp_apply, Fin.append_right] using h

/-- Tensor coefficients after any number of physical one-click
rotations are read at the corresponding cyclically shifted assignment. -/
theorem PaletteFormalBoundary.sourceValue_rotateN {n : ℕ}
    {palette : Palette F d} {word : Fin n → Bool}
    (steps : ℕ) (diagram : PaletteFormalBoundary palette word)
    (assignment : Fin n → Domain d) :
    (diagram.rotateN steps).sourceValue assignment =
      diagram.sourceValue (rotateAssignmentN steps assignment) := by
  induction steps generalizing word diagram with
  | zero => rfl
  | succ steps ih =>
      change (diagram.rotate.rotateN steps).sourceValue assignment =
        diagram.sourceValue
          ((rotateAssignmentN steps assignment) ∘ finRotate n)
      rw [ih diagram.rotate, PaletteFormalBoundary.sourceValue_rotate]
      rfl

/-- Reindexing a boundary by an equality of port counts changes no
visible class; the equality is kept explicit at the typed interface. -/
noncomputable def paletteVisibleCastPortCount
    (palette : Palette F d) {n m : ℕ} (h : n = m)
    (word : Fin n → Bool) :
    evaluatedVisible (formalSourceClosure palette word) ≃ₗ[F]
      evaluatedVisible (formalSourceClosure palette
        (word ∘ Fin.cast h.symm)) := by
  cases h
  exact LinearEquiv.refl F _

/-- Casting the port count keeps the visible marks. -/
@[simp] theorem paletteVisibleCastPortCount_mark
    (palette : Palette F d) {n m : ℕ} (h : n = m)
    (word : Fin n → Bool)
    (diagram : PaletteFormalBoundary palette word) :
    paletteVisibleCastPortCount palette h word
      (Submodule.Quotient.mk
        (formalSourceEval palette word
          (Finsupp.single diagram 1))) =
      Submodule.Quotient.mk
        (formalSourceEval palette (word ∘ Fin.cast h.symm)
          (Finsupp.single (diagram.castPortCount h) 1)) := by
  cases h
  rw [formalSourceEval_single, formalSourceEval_single]
  congr 1

/-- Equality of colour words only changes the type of the visible
quotient. -/
noncomputable def paletteVisibleRelabelColour
    (palette : Palette F d) {n : ℕ}
    {word newWord : Fin n → Bool} (h : word = newWord) :
    evaluatedVisible (formalSourceClosure palette word) ≃ₗ[F]
      evaluatedVisible (formalSourceClosure palette newWord) := by
  cases h
  exact LinearEquiv.refl F _

/-- Relabelling colours keeps the visible marks. -/
@[simp] theorem paletteVisibleRelabelColour_mark
    (palette : Palette F d) {n : ℕ}
    {word newWord : Fin n → Bool} (h : word = newWord)
    (diagram : PaletteFormalBoundary palette word) :
    paletteVisibleRelabelColour palette h
      (Submodule.Quotient.mk
        (formalSourceEval palette word
          (Finsupp.single diagram 1))) =
      Submodule.Quotient.mk
        (formalSourceEval palette newWord
          (Finsupp.single (diagram.relabelColour h) 1)) := by
  cases h
  rfl

end SymPlGH.Bridge
