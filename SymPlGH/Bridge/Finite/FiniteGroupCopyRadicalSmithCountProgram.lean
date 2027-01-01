module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithKernelCount
public import SymPlGH.Complexity.Structured.NaturalDivision
public import Mathlib.Data.Nat.Size

/-!
# Costed radical cardinality from two Smith kernel counts

The Gram system counts coefficient words in the preimage of the
semantic radical. A second Smith count measures redundancy in the
surjective generator map. Their quotient is the radical cardinality.
Both counts are computed by supplied standard-TM2 programs; the
division itself is the checked binary long-division machine.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open scoped Classical

abbrev FiniteGroupCopyRadicalSmithCountProgram.N := natBitEncoding
open FiniteGroupCopyRadicalSmithCountProgram
abbrev FiniteGroupCopyRadicalSmithCountProgram.LN := listBitEncoding N

/-- Compose two source-paid Smith kernel counts with binary division.
The first counts the Gram radical preimage, and the second counts the
surjective presentation's coefficient kernel. -/
noncomputable def radicalCardFromSmithCountsProgram
    {Source : Type} (encoding : BitEncoding Source)
    (preimageCount redundancyCount :
      Program Source ℕ encoding N) :
    Program Source ℕ encoding N :=
  (projectFirst N N).comp
    (naturalDivMod.comp
      (preimageCount.fanout redundancyCount))

/-- The radical cardinality program computes the radical size from the Smith counts. -/
@[simp] theorem radicalCardFromSmithCountsProgram_run
    {Source : Type} (encoding : BitEncoding Source)
    (preimageCount redundancyCount :
      Program Source ℕ encoding N) (source : Source) :
    (radicalCardFromSmithCountsProgram encoding
      preimageCount redundancyCount).run source =
      preimageCount.run source / redundancyCount.run source := by
  rfl

/-- A concrete count program from two physically printed fixed-modulus
Smith diagonals. The first diagonal belongs to the Gram kernel; the
second belongs to the presentation redundancy kernel. -/
noncomputable def radicalCardFromSmithDiagonalsProgram
    {Source : Type} (encoding : BitEncoding Source)
    (modulus : ℕ) [NeZero modulus]
    (preimageDiagonal redundancyDiagonal :
      Program Source (List ℕ) encoding LN) :
    Program Source ℕ encoding N :=
  radicalCardFromSmithCountsProgram encoding
    ((diagonalKernelCountProgram modulus).comp
      preimageDiagonal)
    ((diagonalKernelCountProgram modulus).comp
      redundancyDiagonal)

/-- The radical cardinality program from Smith diagonals computes the cardinality. -/
@[simp] theorem radicalCardFromSmithDiagonalsProgram_run
    {Source : Type} (encoding : BitEncoding Source)
    (modulus : ℕ) [NeZero modulus]
    (preimageDiagonal redundancyDiagonal :
      Program Source (List ℕ) encoding LN)
    (source : Source) :
    (radicalCardFromSmithDiagonalsProgram encoding modulus
      preimageDiagonal redundancyDiagonal).run source =
        (diagonalKernelCountProgram modulus).run
            (preimageDiagonal.run source) /
          (diagonalKernelCountProgram modulus).run
            (redundancyDiagonal.run source) := rfl

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
