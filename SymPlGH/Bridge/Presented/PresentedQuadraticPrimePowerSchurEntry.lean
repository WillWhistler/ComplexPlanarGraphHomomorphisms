module

public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerPivotSelection
public import SymPlGH.Complexity.Structured.FixedFiniteValueTable
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Source-paid entry of a fixed prime-power Schur remainder

For a fixed modulus, the four residues in a cyclic-pivot Schur entry
form a finite lookup key. This is one paid arithmetic component of the
physical Gram update. The row scan, phase update, and unit-pivot
iteration are separate.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_presentedQuadraticPrimePowerSchurEntry := natBitEncoding
abbrev PresentedQuadraticPrimePowerSchurEntry.KeyEncoding :=
  prodBitEncoding N_presentedQuadraticPrimePowerSchurEntry (prodBitEncoding N_presentedQuadraticPrimePowerSchurEntry (prodBitEncoding N_presentedQuadraticPrimePowerSchurEntry N_presentedQuadraticPrimePowerSchurEntry))
open PresentedQuadraticPrimePowerSchurEntry

/-- All four-tuples of canonical residues for a fixed modulus. -/
def primePowerSchurEntryKeys (modulus : ℕ) :
    List (ℕ × (ℕ × (ℕ × ℕ))) :=
  (List.range modulus).product
    ((List.range modulus).product
      ((List.range modulus).product (List.range modulus)))

/-- Every tuple of residues is a Schur entry key. -/
theorem mem_primePowerSchurEntryKeys
    (modulus b c e d : ℕ)
    (hb : b < modulus) (hc : c < modulus)
    (he : e < modulus) (hd : d < modulus) :
    (b, (c, (e, d))) ∈ primePowerSchurEntryKeys modulus := by
  simp [primePowerSchurEntryKeys, List.mem_range,
    hb, hc, he, hd]

/-- The exact canonical residue of the single-entry Schur update
`d - c b⁻¹ e` in `ZMod (p^a)`. A nonunit `b` has a total inverse too,
but the evaluator uses this output only when the pivot is a unit. -/
def primePowerSchurEntryValue
    (p a : ℕ) (_hp : p.Prime) (_ha : 0 < a)
    (b c e d : ℕ) : ℕ := by
  letI : NeZero (p ^ a) :=
    ⟨Nat.ne_of_gt (pow_pos _hp.pos a)⟩
  exact (((d : ZMod (p ^ a)) -
    (c : ZMod (p ^ a)) * (b : ZMod (p ^ a))⁻¹ *
      (e : ZMod (p ^ a))).val)

/-- The Schur entry value is below the modulus. -/
theorem primePowerSchurEntryValue_lt
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (b c e d : ℕ) :
    primePowerSchurEntryValue p a hp ha b c e d < p ^ a := by
  letI : NeZero (p ^ a) :=
    ⟨Nat.ne_of_gt (pow_pos hp.pos a)⟩
  exact ZMod.val_lt _

/-- Modulo `p ^ a`, the Schur entry value is `d - c * b⁻¹ * e`. -/
theorem primePowerSchurEntryValue_cast
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (b c e d : ℕ) :
    (primePowerSchurEntryValue p a hp ha b c e d :
      ZMod (p ^ a)) =
      (d : ZMod (p ^ a)) -
        (c : ZMod (p ^ a)) * (b : ZMod (p ^ a))⁻¹ *
          (e : ZMod (p ^ a)) := by
  letI : NeZero (p ^ a) :=
    ⟨Nat.ne_of_gt (pow_pos hp.pos a)⟩
  simp [primePowerSchurEntryValue]

/-- Standard-TM2 finite-table program for one fixed-modulus Schur
entry. Its table size is a constant depending on `p^a`, while all
four source residues are part of the input word. -/
noncomputable def primePowerSchurEntryProgram
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a) :
    Program (ℕ × (ℕ × (ℕ × ℕ))) ℕ KeyEncoding N_presentedQuadraticPrimePowerSchurEntry :=
  fixedFiniteValueTableProgram KeyEncoding N_presentedQuadraticPrimePowerSchurEntry
    (primePowerSchurEntryKeys (p ^ a))
    (fun key => primePowerSchurEntryValue p a hp ha
      key.1 key.2.1 key.2.2.1 key.2.2.2) 0

/-- The Schur entry program computes the canonical value. -/
theorem primePowerSchurEntryProgram_canonical
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (b c e d : ℕ)
    (hb : b < p ^ a) (hc : c < p ^ a)
    (he : e < p ^ a) (hd : d < p ^ a) :
    (primePowerSchurEntryProgram p a hp ha).run
        (b, (c, (e, d))) =
      primePowerSchurEntryValue p a hp ha b c e d := by
  exact fixedFiniteValueTableProgram_mem KeyEncoding N_presentedQuadraticPrimePowerSchurEntry
    (primePowerSchurEntryKeys (p ^ a))
    (fun key => primePowerSchurEntryValue p a hp ha
      key.1 key.2.1 key.2.2.1 key.2.2.2) 0
    (b, (c, (e, d)))
    (mem_primePowerSchurEntryKeys (p ^ a) b c e d
      hb hc he hd)

/-- Map the paid entry lookup over a physically framed matrix of
already assembled Schur keys. The input and output row boundaries are
retained in their original order. -/
noncomputable def primePowerSchurEntryRowsProgram
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a) :
    Program
      (List (List (ℕ × (ℕ × (ℕ × ℕ)))))
      (List (List ℕ))
      (listBitEncoding (listBitEncoding KeyEncoding))
      (listBitEncoding (listBitEncoding N_presentedQuadraticPrimePowerSchurEntry)) :=
  mapFramedList (mapFramedList
    (primePowerSchurEntryProgram p a hp ha))

/-- The Schur entry rows program applies the entry program to each entry. -/
@[simp] theorem primePowerSchurEntryRowsProgram_run
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (rows : List (List (ℕ × (ℕ × (ℕ × ℕ))))) :
    (primePowerSchurEntryRowsProgram p a hp ha).run rows =
      rows.map fun row => row.map
        (primePowerSchurEntryProgram p a hp ha).run := by
  simp [primePowerSchurEntryRowsProgram]

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
