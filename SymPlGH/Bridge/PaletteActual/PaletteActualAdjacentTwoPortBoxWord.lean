module

public import SymPlGH.Bridge.PaletteActual.PaletteActualAdjacentTwoPortBoxContraction

/-!
# Boundary order of a two-port palette attachment

The free box port is first; the surviving host ports retain their
original order.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

namespace PaletteFormalBoundary

private theorem rotateBoundaryColour_snoc
    {n : ℕ} (word : Fin n → Bool) (last : Bool) :
    rotateBoundaryColour (Fin.snoc word last) = Fin.cons last word := by
  funext i
  have h := congrFun (Fin.snoc_eq_cons_rotate word last)
    ((finRotate (n + 1)).symm i)
  simpa only [rotateBoundaryColour, Function.comp_apply,
    Equiv.apply_symm_apply] using h

private theorem twoPortLast_deleted_word
    (n : ℕ) (hostWord : Fin (n + 1) → Bool)
    (boxWord : Fin 2 → Bool) :
    deleteBoundaryWord (Fin.append hostWord boxWord)
        (twoPortLastFirst n) (twoPortLastSecond n)
        (twoPortLastFirst_ne_second n) =
      Fin.snoc (Fin.init hostWord) (boxWord 1) := by
  have hprefix : middlePrefix n 1 (Fin.append hostWord boxWord) =
      Fin.init hostWord := by
    funext i
    change (Fin.append hostWord boxWord)
      (⟨i.val, by omega⟩ : Fin ((n + 1) + 2)) = hostWord i.castSucc
    have hidx : (⟨i.val, by omega⟩ : Fin ((n + 1) + 2)) =
        Fin.castAdd 2 i.castSucc := Fin.ext rfl
    rw [hidx, Fin.append_left]
  have hsuffix : middleSuffix n 1 (Fin.append hostWord boxWord) =
      (fun _ : Fin 1 => boxWord 1) := by
    funext i
    fin_cases i
    change (Fin.append hostWord boxWord)
      (⟨n + 2, by omega⟩ : Fin ((n + 1) + 2)) = boxWord 1
    have hidx : (⟨n + 2, by omega⟩ : Fin ((n + 1) + 2)) =
        Fin.natAdd (n + 1) (1 : Fin 2) := Fin.ext rfl
    rw [hidx, Fin.append_right]
  have hmiddle := middlePair_deleted_word n 1
    (Fin.append hostWord boxWord)
  change deleteBoundaryWord (Fin.append hostWord boxWord)
      (twoPortLastFirst n) (twoPortLastSecond n)
      (twoPortLastFirst_ne_second n) = _
  rw [hprefix, hsuffix] at hmiddle
  have hsingle : (fun _ : Fin 1 => boxWord 1) =
      Fin.cons (boxWord 1) Fin.elim0 := by
    funext i
    fin_cases i
    rfl
  rw [hsingle, ← Fin.snoc_eq_append] at hmiddle
  exact hmiddle

/-- The output shore word is the box's free shore followed by the
host's surviving shore word. -/
theorem twoPortLastOutputWord_eq_cons
    (n : ℕ) (hostWord : Fin (n + 1) → Bool)
    (boxWord : Fin 2 → Bool) :
    twoPortLastOutputWord n hostWord boxWord =
      Fin.cons (boxWord 1) (Fin.init hostWord) := by
  unfold twoPortLastOutputWord
  rw [twoPortLast_deleted_word]
  rw [rotateBoundaryColour_snoc]
  funext i
  rfl

end PaletteFormalBoundary
end SymPlGH.Bridge
