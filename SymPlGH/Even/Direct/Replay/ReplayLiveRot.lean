module

public import SymPlGH.Even.Direct.Replay.ReplayLiveInv

/-!
# The rotation of a live state

Lemmas 14.23 and 14.34. The snake of a rotation carries the positions of the moved port through the
top label of the state: at a compatible turn tuple of the rotated state, the position at a letter of the moved port
is the position at the inner port moved by the inverse of the top label, and so is the decorated word of the moved
runs. So a letter of the rotated state carries the position of its run exactly when the corresponding letter of the
state does, and the rotation keeps the live invariant (`liveOK_rotNodeW`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- The second half of a diagonal pair of words reads the first half reversed. -/
theorem posOf_diag_half (U V : SelWord R) {n : ℕ} (hU : U.length = n) (hd : TurnDiag n (R.posOf (U ++ V)))
    {j : ℕ} (hj : j < n) : R.posOf V j = R.posOf U (n - 1 - j) := by
  have a1 := posOf_append_right U V j
  have a2 : R.posOf (U ++ V) (n - 1 - j) = R.posOf U (n - 1 - j) := posOf_append_left U V (by omega)
  have a3 := hd (n - 1 - j) (by omega)
  rw [show n + n - 1 - (n - 1 - j) = U.length + j by omega, a1, a2] at a3
  exact a3.symm

section Rotation

variable {d : ℕ} (code : R.Perms ↪ Fin d) (laws : R.Laws)
  (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool) (P : DecoProgram) (D : DecoReading R)
  (segs : ℕ → List (ℕ × Bool)) (ent rd : ℕ × Bool → List Bool) (rr : ℕ × Bool → ℕ → ℕ) (e0 : ℕ)
  (addr : ℕ → ℕ) {Rd : (ℕ → R.Perms) → CExpr R.signature → List (Fin d) → Prop}
  {Cr : CExpr R.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → R.Perms → Prop}

end Rotation

end SymPlGH.Record.Direct
