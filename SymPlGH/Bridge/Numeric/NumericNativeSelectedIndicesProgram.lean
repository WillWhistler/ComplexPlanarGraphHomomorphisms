module

public import SymPlGH.Bridge.Finite.FiniteTrainFamilyShoreMixedNumericCutFilter

/-!
# Source-paid numeric index row of a Boolean selection mask

The W4 forest compiler repeatedly selects old vertices and wires in
their source order. This standard-TM2 primitive scans a physically
framed Boolean mask and returns the indices of true entries, with no
binary counter expansion. Predicate production and typed W4 meaning
remain separate.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev NumericNativeSelectedIndicesProgram.N := natBitEncoding
open NumericNativeSelectedIndicesProgram
abbrev NumericNativeSelectedIndicesProgram.B := boolBitEncoding
private abbrev NB := prodBitEncoding N B

/-- Exact numeric selection operation on arbitrary masks. -/
def numericNativeSelectedIndices (mask : List Bool) : List ℕ :=
  ((mask.mapIdx fun index selected => (index, selected)).filter
    Prod.snd).map Prod.fst

/-- Polynomial-time standard-TM2 selector paid for by the mask's
actual encoded frames. -/
noncomputable def numericNativeSelectedIndicesProgram :
    Program (List Bool) (List ℕ)
      (listBitEncoding B) (listBitEncoding N) := by
  let enumerated := enumerateFramedList B
  let chosen := (filterFramedList (projectSecond N B)).comp
    enumerated
  exact (mapFramedList (projectFirst N B)).comp chosen

/-- `numericNativeSelectedIndicesProgram` computes `numericNativeSelectedIndices`. -/
@[simp] theorem numericNativeSelectedIndicesProgram_run
    (mask : List Bool) :
    numericNativeSelectedIndicesProgram.run mask =
      numericNativeSelectedIndices mask := by
  have hfirst : (projectFirst N B).run =
      (Prod.fst : ℕ × Bool → ℕ) := by
    funext pair
    rfl
  have hsecond : (projectSecond N B).run =
      (Prod.snd : ℕ × Bool → Bool) := by
    funext pair
    rfl
  simp [numericNativeSelectedIndicesProgram,
    numericNativeSelectedIndices, hfirst, hsecond]

end SymPlGH.Bridge
