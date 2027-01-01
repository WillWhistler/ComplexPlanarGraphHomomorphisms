module

public import SymPlGH.Core.Native.NativeWordAppendTrace

/-!
# Transport old word addresses through a literal extension

The encoded prefix preserves both the earlier constructors and the
word read at each of their original addresses.
-/

@[expose] public section

namespace SymPlGH.NativeOwner.WordDag

/-- A literal prefix of typed addressed rows preserves the read at
each original position. -/
theorem read_of_addressedPrefix {n m : ℕ} (old : WordDag ℕ n) (next : WordDag ℕ m)
    (retained : old.addressedWord <+: next.addressedWord) (grows : n ≤ m) (i : Fin n) :
    next.read (i.castLE grows) = old.read i := by
  induction next with
  | nil =>
    have empty : n = 0 := Nat.eq_zero_of_le_zero grows
    subst n
    exact i.elim0
  | @push width before instruction earlier =>
    by_cases fits : n ≤ width
    · have oldRows : old.addressedWord <+: before.addressedWord := by
        rw [addressedWord_push,List.isPrefix_append_of_length (by simpa using fits)] at retained
        exact retained
      change (before.push instruction).read (i.castLE fits).castSucc = _
      rw [read_push_castSucc,earlier oldRows fits]
    · have equal : n = width+1 := by omega
      subst n
      have same := addressedWord_injective (retained.eq_of_length (by simp))
      subst old
      rfl

/-- Retain the typed port reads on a given extended addressed tape. -/
def extensionOfAddressedPrefix {n m : ℕ} (old : WordDag ℕ n) (next : WordDag ℕ m)
    (retained : old.addressedWord <+: next.addressedWord) : Extension old :=
  let grows : n ≤ m := by simpa only [addressedWord_length] using retained.length_le
  ⟨m,next,grows,read_of_addressedPrefix old next retained grows⟩

end SymPlGH.NativeOwner.WordDag
