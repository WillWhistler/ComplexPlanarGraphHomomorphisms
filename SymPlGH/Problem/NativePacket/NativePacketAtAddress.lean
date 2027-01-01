module

public import SymPlGH.Problem.NativeSource.NativeSourceOnePassageTape
public import SymPlGH.Core.Native.NativeWordAppendTrace

/-!
# Interpret packet letters at their registered word addresses
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneSegment

open SymPlGH.NativeOwner

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U A : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)

/-- Original decoder letters can share a mark and carry different
site charges. Resolve a letter at its own node, before following
the ordinary concatenation and reversal instructions. -/
def tapeAt (letter : ℕ → A → NativeSourceOneSegment sources one) :
    {n : ℕ} → WordDag A n → Vector (NativeSourceOneSegment sources one) n
  | _, .nil => #v[]
  | n+1, .push d node =>
    let earlier := tapeAt letter d
    earlier.push (readNode L V (letter n) earlier.get node)

/-- Pushing a node onto a word DAG does not change the tape entries of the earlier nodes. -/
@[simp] theorem tapeAt_get_castSucc (letter : ℕ → A → NativeSourceOneSegment sources one)
    {n : ℕ} (d : WordDag A n) (node : WordNode A (Fin n)) (i : Fin n) :
    (tapeAt L V letter (d.push node)).get i.castSucc = (tapeAt L V letter d).get i := by
  simp [tapeAt]

/-- After pushing a node onto a word DAG, the tape entry of the new last node is that node read
    against the earlier tape. -/
@[simp] theorem tapeAt_get_last (letter : ℕ → A → NativeSourceOneSegment sources one)
    {n : ℕ} (d : WordDag A n) (node : WordNode A (Fin n)) :
    (tapeAt L V letter (d.push node)).get (Fin.last n) =
      readNode L V (letter n) (tapeAt L V letter d).get node := by
  simp [tapeAt]

/-- Adding instructions never changes the original addresses at which
their letters are resolved. -/
theorem tapeAt_get_of_addressedPrefix (letter : ℕ → ℕ → NativeSourceOneSegment sources one)
    {n m : ℕ} (d : WordDag ℕ n) (e : WordDag ℕ m) (old : d.addressedWord <+: e.addressedWord)
    (fit : n ≤ m) (i : Fin n) :
    (tapeAt L V letter e).get (i.castLE fit) = (tapeAt L V letter d).get i := by
  induction e with
  | nil =>
    have zero : n = 0 := Nat.eq_zero_of_le_zero fit
    subst n
    exact i.elim0
  | @push width before instruction ih =>
    by_cases earlier : n ≤ width
    · have retained : d.addressedWord <+: before.addressedWord := by
        rw [WordDag.addressedWord_push,List.isPrefix_append_of_length (by simpa using earlier)] at old
        exact old
      change (tapeAt L V letter (before.push instruction)).get (i.castLE earlier).castSucc = _
      rw [tapeAt_get_castSucc,ih retained earlier]
    · have same : n = width+1 := by omega
      subst n
      have equal := WordDag.addressedWord_injective (old.eq_of_length (by simp))
      subst d
      rfl

/-- With a letter map independent of the address, the addressed tape is the ordinary tape. -/
@[simp] theorem tapeAt_const (letter : A → NativeSourceOneSegment sources one)
    {n : ℕ} (d : WordDag A n) :
    tapeAt L V (fun _ => letter) d = tape L V letter d := by
  induction d with
  | nil => rfl
  | push d node ih => simp only [tapeAt,tape,ih]

end SymPlGH.TwoSorted.NativeSourceOneSegment
