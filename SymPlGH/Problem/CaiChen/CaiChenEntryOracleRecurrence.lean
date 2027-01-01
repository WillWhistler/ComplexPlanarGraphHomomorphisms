module

public import SymPlGH.Problem.Nonplanar.NonplanarCSPMarginalRowRecurrence
public import SymPlGH.Complexity.Structured.ProofErasedSubtype
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListSingleton

/-!
# The marginal recurrence on record entry queries

The source payload and an ordered assignment are the only
physical data of an entry query. Row packets give the
selected pivot and the normalized vector of a marginal,
with absence representing the zero row.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Problem.CaiChen

open SymPlGH SymPlGH.Complexity.Structured
open scoped BigOperators

/-- A record entry query: a context and a prefix. -/
abbrev RecordEntryQuery (Context : Type) (d : ℕ) := Context × List (Fin d)

/-- The bit encoding of `RecordEntryQuery Context d`. -/
abbrev recordEntryQueryBits {Context : Type} {d : ℕ} (contextBits : BitEncoding Context) :
    BitEncoding (RecordEntryQuery Context d) :=
  prodBitEncoding contextBits (listBitEncoding (finBitEncoding d))

/-- Append a selected colour without changing the record
source or the order of any previous assignment entry. -/
def recordEntryAppendProgram {Context : Type} {d : ℕ} (contextBits : BitEncoding Context) :
    Program (RecordEntryQuery Context d × Fin d) (RecordEntryQuery Context d)
      (prodBitEncoding (recordEntryQueryBits contextBits) (finBitEncoding d))
      (recordEntryQueryBits contextBits) := by
  let D := finBitEncoding d
  let A := listBitEncoding D
  let Q := recordEntryQueryBits (d := d) contextBits
  let query := projectFirst Q D
  let previous := (projectSecond contextBits A).comp query
  let colour := (singletonFramedList D).comp (projectSecond Q D)
  exact ((projectFirst contextBits A).comp query).fanout
    ((appendFramedList D).comp (previous.fanout colour))

/-- The append program extends the prefix by a colour. -/
@[simp] theorem recordEntryAppendProgram_run {Context : Type} {d : ℕ}
    (contextBits : BitEncoding Context) (input : Context)
    (pre : List (Fin d)) (colour : Fin d) :
    (recordEntryAppendProgram contextBits).run ((input, pre), colour) =
      (input, pre ++ [colour]) := rfl

/-- The numerical part of one selected row of a prefix marginal. -/
abbrev EntryRowPacket (K : Type) (d : ℕ) := Option (Fin d × List K)

namespace ExactRows

variable {K : Type} [CommSemiring K] {d n : ℕ} {entry : List (Fin d) → K}

end ExactRows

end SymPlGH.Problem.CaiChen
