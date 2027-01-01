module

public import SymPlGH.Problem.ArchivedHostPhysicalTrees
public import SymPlGH.Problem.White.WhiteBigonMeasuredSlotTree

/-!
# Read the allocated strip addresses of saved host trees

Literal unary instructions use their allocated strip rows. Saved
references can only read trees of earlier owners, so no existing
slot can acquire a newly allocated address by opening such a child.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH

/-- Every literal passage in this original row has a strip
address below the current registry limit. -/
def ArchivedHostLiteralStripsBelow (limit : ℕ) (row : List ArchivedHostLocalInstruction) : Prop :=
  ∀ i flags, (.inl (.inr (.inl (i,flags))) : ArchivedHostLocalInstruction) ∈ row → i < limit

/-- A bound on the literal strip addresses of a row is monotone in the bound. -/
theorem ArchivedHostLiteralStripsBelow.mono {a b : ℕ} {row : List ArchivedHostLocalInstruction}
    (old : ArchivedHostLiteralStripsBelow a row) (grows : a ≤ b) : ArchivedHostLiteralStripsBelow b row :=
  fun i flags used => (old i flags used).trans_le grows

/-- Two rows with strip addresses below a bound concatenate to a row with addresses below the
    bound. -/
theorem ArchivedHostLiteralStripsBelow.append {bound : ℕ} {left right : List ArchivedHostLocalInstruction}
    (before : ArchivedHostLiteralStripsBelow bound left) (after : ArchivedHostLiteralStripsBelow bound right) :
    ArchivedHostLiteralStripsBelow bound (left ++ right) := by
  intro i flags used
  rcases List.mem_append.mp used with earlier | later
  · exact before i flags earlier
  · exact after i flags later

end SymPlGH.Record
