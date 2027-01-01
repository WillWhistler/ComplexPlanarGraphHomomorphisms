module

public import SymPlGH.Core.MixedOpenedReferenceAnchors
public import SymPlGH.Core.OrderedCodePassageSquares
public import SymPlGH.Core.Physical.PhysicalCableCopyOrderedPassage
public import SymPlGH.Core.Physical.PhysicalRegularGeneratorPassage
public import SymPlGH.Core.Physical.PhysicalRegularOpeningMatrix
public import SymPlGH.Core.PrefixWireMatrix

/-!
# The actual last COPY in a mixed reference opening
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.CopyPartition

open Matrix
open scoped Kronecker

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

omit [Fintype B] in
/-- The COPY of the last wire of one wire is the interleaved copy of one code. -/
theorem copyLastWireMatrix_one :
    copyLastWireMatrix (C := B) (K := ℂ) (n := 0) = interleavedCableCopy (C := B) 1 := by
  rw [interleavedCableCopy_one_codes]
  ext y x
  change (if appendLastCopy x = y then (1 : ℂ) else 0) = if (y 0,y 1) = (x 0,x 0) then 1 else 0
  have same : appendLastCopy x = y ↔ (y 0,y 1) = (x 0,x 0) := by
    constructor
    · rintro rfl
      rfl
    · intro pair
      funext i
      fin_cases i
      · exact (congrArg Prod.fst pair).symm
      · exact (congrArg Prod.snd pair).symm
  simp only [same]

/-- **The COPY of the last wire is natural for the ordered cable of a magic passage**: the copy squares of the magic
blocks, placed after the unchanged wires. -/
theorem copyLastWireMatrix_orderedPassNatural (p : Matrix (A × B) (B × A) ℂ)
    (copy : CheckerboardBlockProjections p) (n : ℕ) :
    MatrixPassNatural (orderedCablePassage p (n+1)) (orderedCablePassage p (n+2))
      (copyLastWireMatrix (C := B) (K := ℂ) (n := n)) := by
  have unchanged := MatrixPassNatural.one (orderedCablePassage p n)
  have full := unchanged.horizontalCableMatrix p copy.ordered_copy_squares.1
  have placed : horizontalCableMatrix (1 : Matrix (Fin n → B) (Fin n → B) ℂ)
      (interleavedCableCopy (C := B) 1) = copyLastWireMatrix (C := B) (K := ℂ) (n := n) := by
    rw [← copyLastWireMatrix_one]
    exact prefixWireMatrix_copyLastWireMatrix n 0
  rw [placed] at full
  exact full

variable {n : ℕ} (R : Matrix (Fin 2 → B) (Fin 2 → B) ℂ)
  (square : R*R = 1) (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R)

end SymPlGH.CopyPartition
