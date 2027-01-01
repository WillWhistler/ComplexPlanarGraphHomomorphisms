module

public import SymPlGH.Problem.Live.LiveFoldedReplayOwners
public import SymPlGH.Problem.Folded.FoldedOwnerPersistentClock

/-!
# Bit charges for the live owner directory and retained archives
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH

private abbrev N := natBitEncoding

/-- The chronological store and the cup catalogue, independent of
the live lookup tables. -/
def LiveFoldedReplayOwners.archives (owners : LiveFoldedReplayOwners) : FoldedOwnerArchives :=
  (owners.1.1, owners.2.2)

/-- A present vacuum slot stores a source address and a bank key.
Each coefficient handle refers to the chronological store. -/
structure LiveFoldedReplayOwners.DirectoryFits (owners : LiveFoldedReplayOwners)
    (rows limit : ℕ) : Prop where
  vacuumCount : owners.1.2.length ≤ rows
  handleCount : owners.2.1.length ≤ rows
  vacuumAddresses : ∀ row ∈ owners.1.2, ∀ slot,
    some slot = row.1 ∨ some slot = row.2 → slot.1 ≤ limit ∧ slot.2 ≤ limit
  handles : ∀ i, some i ∈ owners.2.1 → i ≤ limit

private theorem natSize_le (value limit : ℕ) (bounded : value ≤ limit) : N.size value ≤ limit := by
  rw [natBitEncoding_size_eq_natSize]
  exact Nat.size_le.mpr (bounded.trans_lt Nat.lt_two_pow_self)

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

private abbrev Core := checkerboardReplayStateBits G k

end SymPlGH.Record
