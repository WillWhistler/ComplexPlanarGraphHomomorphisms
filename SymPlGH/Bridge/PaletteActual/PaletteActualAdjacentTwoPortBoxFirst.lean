module

public import SymPlGH.Bridge.PaletteActual.PaletteActualAdjacentTwoPortBoxWord
public import SymPlGH.Source.BoundaryRotationInverse

/-!
# Actual binary box attachment at the first host port

Backward cyclic rotation moves the first host leg to the last place.
The adjacent join then leaves the free box leg first and the original
host tail in order.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram

variable {F : Type} [Field F] {d : ℕ}

namespace PaletteFormalBoundary

omit [Field F] in
theorem relabelBack_isComponentwiseOuterPlane
    {n : ℕ} (gadget : OrderedGadget F d n)
    (hplanar : gadget.IsComponentwiseOuterPlane) :
    (gadget.relabel (finRotate n).symm).IsComponentwiseOuterPlane := by
  unfold OrderedGadget.IsComponentwiseOuterPlane at hplanar ⊢
  rcases gadget with ⟨shape, hcount, hwell, signature⟩
  cases hcount
  exact Source.rotateBoundaryBack_isPlanar shape hwell hplanar

/-- Move the first exposed port to the last position while retaining
the same planar palette-labelled diagram. -/
def rotateBack {n : ℕ} {palette : Palette F d}
    {word : Fin n → Bool}
    (diagram : PaletteFormalBoundary palette word) :
    PaletteFormalBoundary palette (word ∘ finRotate n) where
  gadget := diagram.gadget.relabel (finRotate n).symm
  planar := relabelBack_isComponentwiseOuterPlane
    diagram.gadget diagram.planar
  cert := diagram.cert.relabel (finRotate n).symm
  word := by
    rw [PaletteFlagGadget.typedColour_relabel, diagram.word]
    rfl

/-- Backward rotation is a permutation of boundary assignments. -/
theorem sourceValue_rotateBack
    {n : ℕ} {palette : Palette F d} {word : Fin n → Bool}
    (diagram : PaletteFormalBoundary palette word)
    (assignment : Fin n → Domain d) :
    diagram.rotateBack.sourceValue assignment =
      diagram.sourceValue (assignment ∘ (finRotate n).symm) := by
  exact diagram.gadget.evaluate_relabel (finRotate n).symm assignment

/-- The exposed colour at the final rotated host port was its
original first-port colour. -/
theorem rotateBack_last_colour
    (n : ℕ) (word : Fin (n + 1) → Bool) :
    (word ∘ finRotate (n + 1)) (Fin.last n) = word 0 := by
  simp only [Function.comp_apply, finRotate_last]

/-- Backward rotation sends the surviving host prefix to the old tail. -/
theorem rotateBack_init_word
    (n : ℕ) (word : Fin (n + 1) → Bool) :
    Fin.init (word ∘ finRotate (n + 1)) = Fin.tail word := by
  funext i
  change word (finRotate (n + 1) i.castSucc) = word i.succ
  have hrot : finRotate (n + 1) i.castSucc = i.succ := by
    apply Fin.ext
    exact congrArg Fin.val (finRotate_of_lt i.isLt)
  rw [hrot]

/-- The old first port of the host is joined to the first box port.
The free box port is output zero, followed by the original host tail. -/
def attachTwoPortAtFirst
    {n : ℕ} {palette : Palette F d}
    {hostWord : Fin (n + 1) → Bool}
    {boxWord : Fin 2 → Bool}
    (host : PaletteFormalBoundary palette hostWord)
    (box : PaletteFormalBoundary palette boxWord)
    (hcolour : hostWord 0 ≠ boxWord 0) :
    PaletteFormalBoundary palette
      (Fin.cons (boxWord 1) (Fin.tail hostWord)) :=
  let hrot : (hostWord ∘ finRotate (n + 1)) (Fin.last n) ≠
      boxWord 0 := by
    simpa only [rotateBack_last_colour] using hcolour
  (host.rotateBack.attachTwoPortAtLast box hrot).relabelColour (by
    rw [twoPortLastOutputWord_eq_cons, rotateBack_init_word])

private theorem snoc_rotate_symm
    {n : ℕ} (tail : Fin n → Domain d) (x : Domain d) :
    (Fin.snoc tail x) ∘ (finRotate (n + 1)).symm =
      Fin.cons x tail := by
  funext i
  have h := congrFun (Fin.snoc_eq_cons_rotate tail x)
    ((finRotate (n + 1)).symm i)
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h

/-- Exact ordered value of first-port binary attachment. -/
theorem sourceValue_attachTwoPortAtFirst
    {n : ℕ} {palette : Palette F d}
    {hostWord : Fin (n + 1) → Bool}
    {boxWord : Fin 2 → Bool}
    (host : PaletteFormalBoundary palette hostWord)
    (box : PaletteFormalBoundary palette boxWord)
    (hcolour : hostWord 0 ≠ boxWord 0)
    (assignment : Fin (n + 1) → Domain d) :
    (host.attachTwoPortAtFirst box hcolour).sourceValue assignment =
      ∑ x : Domain d,
        host.sourceValue (Fin.cons x (Fin.tail assignment)) *
          box.sourceValue
            (Fin.cons x (fun _ : Fin 1 => assignment 0)) := by
  unfold attachTwoPortAtFirst
  rw [sourceValue_relabelColour]
  rw [sourceValue_attachTwoPortAtLast]
  unfold twoPortLastContract
  apply Finset.sum_congr rfl
  intro x _
  rw [sourceValue_rotateBack]
  rw [snoc_rotate_symm]

end PaletteFormalBoundary
end SymPlGH.Bridge
