module

public import SymPlGH.Source.Map.MapOrderedShapePresentation
public import SymPlGH.Source.Fixed.FixedPairingCurveLocal

/-!
# Pair the literal consecutive ports at black corners

A white outgoing dart pairs with its successor in the port row. A
black outgoing dart pairs with its predecessor. The first and last
positions are consecutive in the same circular order.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Diagram

/-- The mate at the black corner in a forward cyclic row. -/
def checkerboardPortMate {n : ℕ} (black : Fin n → Bool) (i : Fin n) : Fin n :=
  if black i then (finRotate n).symm i else finRotate n i

/-- The checkerboard port pairing is an involution. -/
theorem checkerboardPortMate_involutive {n : ℕ} (black : Fin n → Bool)
    (alternate : ∀ i, black (finRotate n i) = !black i) :
    Function.Involutive (checkerboardPortMate black) := by
  intro i
  have previous := alternate ((finRotate n).symm i)
  rw [Equiv.apply_symm_apply] at previous
  cases h : black i
  · have after : black (finRotate n i) = true := by
      rw [alternate,h]
      rfl
    simp only [checkerboardPortMate,h,after,Bool.false_eq_true,ite_false,ite_true,Equiv.symm_apply_apply]
  · have before : black ((finRotate n).symm i) = false := by simpa [h] using previous.symm
    simp only [checkerboardPortMate,h,before,Bool.false_eq_true,ite_false,ite_true,Equiv.apply_symm_apply]

/-- The checkerboard port pairing has no fixed points. -/
theorem checkerboardPortMate_ne {n : ℕ} (black : Fin n → Bool)
    (alternate : ∀ i, black (finRotate n i) = !black i)
    (i : Fin n) : checkerboardPortMate black i ≠ i := by
  intro same
  have previous := alternate ((finRotate n).symm i)
  rw [Equiv.apply_symm_apply] at previous
  have next := alternate i
  cases h : black i <;> simp [checkerboardPortMate,h] at same <;> simp_all

namespace FixedPortPairing

variable {code : ShapeCode} (routed : FixedPortPairing code)
  (selected : Fin code.vertexCount → Bool) (black : ∀ v, Fin (code.arity v) → Bool)
  (alternate : ∀ v, selected v = true → ∀ i, black v (finRotate (code.arity v) i) = !black v i)

/-- Keep the routed local mates outside the selected components. -/
def selectCheckerboard : FixedPortPairing code where
  mate v i := if selected v then checkerboardPortMate (black v) i else routed.mate v i
  mate_involutive v i := by
    cases h : selected v
    · simpa only [h,Bool.false_eq_true,ite_false] using routed.mate_involutive v i
    · simpa only [h,ite_true] using checkerboardPortMate_involutive (black v) (alternate v h) i
  mate_fixedPointFree v i := by
    cases h : selected v
    · simpa only [h,Bool.false_eq_true,ite_false] using routed.mate_fixedPointFree v i
    · simpa only [h,ite_true] using checkerboardPortMate_ne (black v) (alternate v h) i

/-- At selected vertices the pairing is the checkerboard pairing. -/
@[simp] theorem selectCheckerboard_mate_selected (v : Fin code.vertexCount)
    (h : selected v = true) (i : Fin (code.arity v)) :
    (routed.selectCheckerboard selected black alternate).mate v i = checkerboardPortMate (black v) i := by
  simp [selectCheckerboard,h]

/-- At other vertices the pairing is the routed pairing. -/
@[simp] theorem selectCheckerboard_mate_routed (v : Fin code.vertexCount)
    (h : selected v = false) (i : Fin (code.arity v)) :
    (routed.selectCheckerboard selected black alternate).mate v i = routed.mate v i := by
  simp [selectCheckerboard,h]

end FixedPortPairing

end SymPlGH.Source
