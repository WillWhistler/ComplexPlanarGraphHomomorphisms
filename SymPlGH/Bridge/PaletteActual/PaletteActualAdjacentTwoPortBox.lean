module

public import SymPlGH.Bridge.Palette.PaletteAdjacentGlue
public import SymPlGH.Bridge.Palette.PaletteVisibleRotation
public import SymPlGH.Bridge.Palette.PaletteJuxtapositionPairing
public import SymPlGH.Source.PairGlueConsecutiveBoundary

/-!
# Actual palette closure under a consecutive two-port box join

A two-port palette box can be attached to the final host boundary port
when their exposed endpoint colours are opposite. The physical join is
between consecutive ports of the juxtaposed boundary; the box survivor
then rotates to the first output position.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.HalfEdge
open SymPlGH.Source

variable {F : Type} [Field F] {d : ℕ}

namespace PaletteFormalBoundary

/-- The selected host and box ports in the juxtaposed boundary. -/
def twoPortLastFirst (n : ℕ) : Fin ((n + 1) + 2) :=
  ⟨n, by omega⟩

/-- The position `n + 1`, the second of the last three ports. -/
def twoPortLastSecond (n : ℕ) : Fin ((n + 1) + 2) :=
  ⟨n + 1, by omega⟩

/-- The position `n + 2`, the third of the last three ports. -/
def twoPortLastThird (n : ℕ) : Fin ((n + 1) + 2) :=
  Fin.cast (by omega : n + 3 = (n + 1) + 2)
    (consecutivePairThird n)

/-- The two ports joined by a consecutive two-port box are distinct. -/
theorem twoPortLastFirst_ne_second (n : ℕ) :
    twoPortLastFirst n ≠ twoPortLastSecond n := by
  intro h
  have hv := congrArg Fin.val h
  change n = n + 1 at hv
  omega

/-- The third and first last ports differ. -/
theorem twoPortLastThird_ne_first (n : ℕ) :
    twoPortLastThird n ≠ twoPortLastFirst n := by
  intro h
  apply consecutivePairThird_ne_first n
  apply Fin.ext
  exact congrArg Fin.val h

/-- The third and second last ports differ. -/
theorem twoPortLastThird_ne_second (n : ℕ) :
    twoPortLastThird n ≠ twoPortLastSecond n := by
  intro h
  apply consecutivePairThird_ne_second n
  apply Fin.ext
  exact congrArg Fin.val h

/-- The predecessor of the first last port is the third. -/
theorem twoPortLastFirst_predecessor (n : ℕ) :
    (finRotate ((n + 1) + 2)).symm (twoPortLastFirst n) =
      twoPortLastThird n := by
  let hsize : (n + 1) + 2 = n + 3 := by omega
  apply Fin.cast_injective hsize
  rw [← SymPlGH.Source.Permutation.finRotate_symm_cast hsize]
  simpa [twoPortLastFirst, twoPortLastThird] using
    consecutivePair_first_predecessor n

/-- The predecessor of the second last port is the first. -/
theorem twoPortLastSecond_predecessor (n : ℕ) :
    (finRotate ((n + 1) + 2)).symm (twoPortLastSecond n) =
      twoPortLastFirst n := by
  let hsize : (n + 1) + 2 = n + 3 := by omega
  apply Fin.cast_injective hsize
  rw [← SymPlGH.Source.Permutation.finRotate_symm_cast hsize]
  simpa [twoPortLastFirst, twoPortLastSecond] using
    consecutivePair_second_predecessor n

/-- The colours at the two last ports differ. -/
theorem twoPortLastColour_ne
    {n : ℕ} {palette : Palette F d}
    {hostWord : Fin (n + 1) → Bool}
    {boxWord : Fin 2 → Bool}
    (_host : PaletteFormalBoundary palette hostWord)
    (_box : PaletteFormalBoundary palette boxWord)
    (hcolour : hostWord (Fin.last n) ≠ boxWord 0) :
    (Fin.append hostWord boxWord) (twoPortLastFirst n) ≠
      (Fin.append hostWord boxWord) (twoPortLastSecond n) := by
  have hfirst : twoPortLastFirst n =
      Fin.castAdd 2 (Fin.last n) := by apply Fin.ext; rfl
  have hsecond : twoPortLastSecond n =
      Fin.natAdd (n + 1) (0 : Fin 2) := by apply Fin.ext; rfl
  rw [hfirst, hsecond]
  simpa using hcolour

/-- The exposed box port is first, followed by the host's surviving
ports, with the output width simplified to `n + 1`. -/
def twoPortLastOutputWord
    (n : ℕ) (hostWord : Fin (n + 1) → Bool)
    (boxWord : Fin 2 → Bool) : Fin (n + 1) → Bool :=
  (rotateBoundaryColour
    (deleteBoundaryWord (Fin.append hostWord boxWord)
      (twoPortLastFirst n) (twoPortLastSecond n)
      (twoPortLastFirst_ne_second n))) ∘
    Fin.cast (by omega : n + 1 = ((n + 1) + 2) - 2)

/-- Attach a two-port box at the last host port, put its survivor
first, and retain the unsimplified deletion width. -/
def attachTwoPortAtLastRaw
    {n : ℕ} {palette : Palette F d}
    {hostWord : Fin (n + 1) → Bool}
    {boxWord : Fin 2 → Bool}
    (host : PaletteFormalBoundary palette hostWord)
    (box : PaletteFormalBoundary palette boxWord)
    (hcolour : hostWord (Fin.last n) ≠ boxWord 0) :
    PaletteFormalBoundary palette
      (rotateBoundaryColour
        (deleteBoundaryWord (Fin.append hostWord boxWord)
          (twoPortLastFirst n) (twoPortLastSecond n)
          (twoPortLastFirst_ne_second n))) :=
  ((host.juxtapose box).closeAdjacentCanonical
      (twoPortLastFirst n) (twoPortLastSecond n)
      (twoPortLastThird n)
      (twoPortLastFirst_ne_second n)
      (twoPortLastThird_ne_first n)
      (twoPortLastThird_ne_second n)
      (twoPortLastFirst_predecessor n)
      (twoPortLastSecond_predecessor n)
      (twoPortLastColour_ne host box hcolour)).rotate

/-- The same actual construction with output width simplified to the
host's original width. -/
def attachTwoPortAtLast
    {n : ℕ} {palette : Palette F d}
    {hostWord : Fin (n + 1) → Bool}
    {boxWord : Fin 2 → Bool}
    (host : PaletteFormalBoundary palette hostWord)
    (box : PaletteFormalBoundary palette boxWord)
    (hcolour : hostWord (Fin.last n) ≠ boxWord 0) :
    PaletteFormalBoundary palette
      (twoPortLastOutputWord n hostWord boxWord) :=
  (host.attachTwoPortAtLastRaw box hcolour).castPortCount (by omega)

end PaletteFormalBoundary
end SymPlGH.Bridge
