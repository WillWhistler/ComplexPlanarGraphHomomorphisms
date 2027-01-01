module

public import SymPlGH.Bridge.PaletteActual.PaletteActualBlockRotation
public import SymPlGH.Bridge.PaletteActual.PaletteActualReflectedReducedGram
public import SymPlGH.Bridge.Palette.PaletteBinaryGlueVisible
public import SymPlGH.Bridge.Palette.PaletteBoundaryJuxtaposition

/-!
# Ordinary squared norms of actual diagrams

An exposed boundary can be read in any basis assignment order. The
physical join and cap use the one-port and two-port Gram readouts
with both shores and empty surviving blocks allowed.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram SymPlGH.Diagram.OrderedGadget
open scoped BigOperators Classical

variable {F : Type} [Field F] {d n m a c : ℕ} {palette : Palette F d}

namespace PaletteFormalBoundary

/-- Contract every boundary assignment against its ordinary conjugate. -/
def ordinaryBoundarySquaredNorm (conjugate : F →+* F)
    {word : Fin n → Bool} (diagram : PaletteFormalBoundary palette word) : F :=
  ∑ x, conjugate (diagram.sourceValue x) * diagram.sourceValue x

private theorem append_comp_finAddFlip
    {A : Type} (first : Fin a → A) (last : Fin c → A) :
    Fin.append first last ∘ finAddFlip = Fin.append last first := by
  funext index
  refine Fin.addCases (fun i => ?_) (fun j => ?_) index
  · rw [Function.comp_apply, finAddFlip_apply_castAdd, Fin.append_right, Fin.append_left]
  · rw [Function.comp_apply, finAddFlip_apply_natAdd, Fin.append_left, Fin.append_right]

theorem oppositeReversedWord_twice {ports : ℕ} (word : Fin ports → Bool) :
    oppositeReversedWord (oppositeReversedWord word) = word := by
  funext i
  simp [oppositeReversedWord]

/-- Close the initial opposite pair using one actual free strand.
The rectangular composition also handles a final pair with no
surviving ports. -/
def capInitialPair (pair : Fin 2 → Bool) (last : Fin c → Bool)
    (hcolour : pair 0 ≠ pair 1)
    (diagram : PaletteFormalBoundary palette (Fin.append pair last)) :
    PaletteFormalBoundary palette (Fin.append (Fin.elim0 : Fin 0 → Bool) last) :=
  let emptyWord : Fin 0 → Bool := Fin.elim0
  let closing := (binaryClosureContext palette pair hcolour).relabelColour
    (show oppositeReversedWord pair = Fin.append emptyWord (oppositeReversedWord pair) by
      funext i
      have hi : Fin.natAdd 0 i = i := Fin.ext (Nat.zero_add i.val)
      simpa only [hi] using (Fin.append_right emptyWord (oppositeReversedWord pair) i).symm)
  mirrorMiddleCompose emptyWord (oppositeReversedWord pair) last closing
    (diagram.relabelColour (by rw [oppositeReversedWord_twice]))

/-- The actual free strand, read as a row on the two capped ports. -/
def initialPairCup (F : Type) [Field F] (d : ℕ) :
    Matrix (Fin 0 → Domain d) (Fin 2 → Domain d) F :=
  fun _ assignment => if assignment 0 = assignment 1 then 1 else 0

end PaletteFormalBoundary

end SymPlGH.Bridge
