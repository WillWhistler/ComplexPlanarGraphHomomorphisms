module

public import SymPlGH.Problem.Native.NativeFringeReplayBindings
public import SymPlGH.Problem.Native.NativeGroupedFringeRows
public import SymPlGH.Problem.NativeSource.NativeSourceOnePassageTape
public import SymPlGH.Core.Native.NativeWordAppendTrace

/-!
# Read the original paid packet at a replayed fringe address

The signed port list alone does not determine the passage through a
word. This interpretation keeps the original packet, including the
payments for each join and bend that the interchange writes.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.NativeOwner SymPlGH.TwoSorted.MarkedOwnerCut

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)

namespace NativeSourceOneSegment

/-- A literal prefix preserves the packet at every old address. -/
theorem tape_get_of_addressedPrefix (letter : ℕ → NativeSourceOneSegment sources one)
    {n m : ℕ} (d : WordDag ℕ n) (e : WordDag ℕ m) (old : d.addressedWord <+: e.addressedWord)
    (fit : n ≤ m) (i : Fin n) :
    (tape L V letter e).get (i.castLE fit) = (tape L V letter d).get i := by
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
      change (tape L V letter (before.push instruction)).get (i.castLE earlier).castSucc = _
      rw [tape_get_castSucc,ih retained earlier]
    · have same : n = width+1 := by omega
      subst n
      have equal := WordDag.addressedWord_injective (old.eq_of_length (by simp))
      subst d
      rfl

end NativeSourceOneSegment

namespace NativeFringeEntry

/-- The actual packet at an occurrence, forgetting only its host
decoder. Both ends are still the original named source. -/
def sourceOneSegment {side : Bool} {host : CheckerboardEncoderControl R side (if side then rc else lc) embed}
    (F : NativeFringeEntry sources one host) : NativeSourceOneSegment sources one :=
  ⟨⟨one,one,F.arity,F.word,F.current,F.Index,F.packet⟩,rfl,rfl⟩

/-- After an interchange, the segment is the dual of the second segment followed by both segments. -/
@[simp] theorem afterInterchange_sourceOneSegment (F : NativeFringeEntry sources one L)
    (G : NativeFringeEntry sources one V) :
    (afterInterchange L V F G).sourceOneSegment =
      NativeSourceOneSegment.cat L V G.sourceOneSegment.dual
        (NativeSourceOneSegment.cat L V F.sourceOneSegment G.sourceOneSegment) := rfl

section Groups

variable [Nonempty I] {side : Bool}
  (H : CheckerboardEncoderControl R side (if side then rc else lc) embed)

/-- The empty group has the empty segment. -/
@[simp] theorem groupList_nil_sourceOneSegment :
    (groupList (sources := sources) (one := one) L V H []).sourceOneSegment =
      NativeSourceOneSegment.empty L V one := rfl

/-- The source-one segment of a grouped fringe list with a head entry is the concatenation of the
    head's segment and the rest's segment. -/
@[simp] theorem groupList_cons_sourceOneSegment (F : NativeFringeEntry sources one H)
    (rest : List (NativeFringeEntry sources one H)) :
    (groupList L V H (F :: rest)).sourceOneSegment =
      NativeSourceOneSegment.cat L V F.sourceOneSegment (groupList L V H rest).sourceOneSegment := rfl

end Groups

local notation "Entry" => NamedHostFringe (NativeFringeEntry sources one L) (NativeFringeEntry sources one V)

end NativeFringeEntry

end SymPlGH.TwoSorted
