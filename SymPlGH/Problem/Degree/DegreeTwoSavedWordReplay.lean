module

public import SymPlGH.Problem.SavedHostArchiveWord
public import SymPlGH.Problem.SavedHostAddressedPacket
public import SymPlGH.Problem.Degree.DegreeTwoDecoderStripPackets

/-!
# Use the saved host's one paid word on the actual COPY fan

The saved owner's word and the decoder visits share one addressed
table. The new strip records use consecutive pairs from one flow
on the actual carrier of that word.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured SymPlGH.TwoSorted
open SymPlGH.TwoSorted.NativeFringeEntry

abbrev N_degreeTwoSavedWordReplay := natBitEncoding
abbrev W_degreeTwoSavedWordReplay := addressedWordBits
abbrev DegreeTwoSavedWordReplay.Paths := decoderStripPathsBits
open DegreeTwoSavedWordReplay
abbrev Rows_degreeTwoSavedWordReplay := listBitEncoding N_degreeTwoSavedWordReplay
abbrev Calls := prodBitEncoding fieldedCheckerboardStepBits rootRosterBits
abbrev DegreeTwoSavedWordReplay.Cut := prodBitEncoding Calls Paths
abbrev DegreeTwoSavedWordReplay.Old := savedHostArchiveWordInputBits
abbrev DegreeTwoSavedWordReplay.Out := prodBitEncoding (prodBitEncoding W_degreeTwoSavedWordReplay N_degreeTwoSavedWordReplay) (prodBitEncoding Paths Rows_degreeTwoSavedWordReplay)

/-- The input of the saved word replay. -/
abbrev DegreeTwoSavedWordReplayInput := SavedHostArchiveWordInput ×
    ((FieldedCheckerboardStep × RootRoster) × DecoderStripPaths)

/-- Extend the original word table and append its common handle
at the actual decoder visits. -/
def degreeTwoSavedWordReplayProgram :
    Program DegreeTwoSavedWordReplayInput ((AddressedWord × ℕ) × (DecoderStripPaths × List ℕ))
      (prodBitEncoding Old Cut) Out := by
  let saved := projectFirst Old Cut
  let source := projectSecond Old Cut
  let written := savedHostArchiveWordProgram.comp saved
  let original := projectSecond
    (prodBitEncoding (listBitEncoding (listBitEncoding archivedHostLocalInstructionBits)) N_degreeTwoSavedWordReplay)
    (prodBitEncoding W_degreeTwoSavedWordReplay savedHostWordRosterBits)
  let roster := (projectSecond W_degreeTwoSavedWordReplay savedHostWordRosterBits).comp (original.comp saved)
  let rows := (projectSecond N_degreeTwoSavedWordReplay Rows_degreeTwoSavedWordReplay).comp roster
  let middle := (projectSecond W_degreeTwoSavedWordReplay N_degreeTwoSavedWordReplay).comp written
  let first := (projectFirst Calls Paths).comp source
  let paths := (projectSecond Calls Paths).comp source
  let replay := degreeTwoDecoderStripReplayProgram.comp (first.fanout (paths.fanout (rows.fanout middle)))
  exact written.fanout replay

theorem read_from_prefix {n m : ℕ} (old : WordDag ℕ n) (new : WordDag ℕ m)
    (retained : old.addressedWord <+: new.addressedWord) (size : n ≤ m) (i : Fin n) :
    new.read (i.castLE size) = old.read i := by
  induction new with
  | nil =>
    have zero : n = 0 := Nat.eq_zero_of_le_zero size
    subst n
    exact i.elim0
  | @push width before command ih =>
    by_cases fits : n ≤ width
    · have original : old.addressedWord <+: before.addressedWord := by
        rw [WordDag.addressedWord_push,List.isPrefix_append_of_length (by simpa using fits)] at retained
        exact retained
      change (before.push command).read (i.castLE fits).castSucc = old.read i
      rw [WordDag.read_push_castSucc,ih original fits]
    · have equal : n = width + 1 := by omega
      subst n
      have same := WordDag.addressedWord_injective (retained.eq_of_length (by simp))
      subst old
      rfl

/-- The old ordered port words persist under the actual saved
tree writer. -/
def SavedHostAddressedWord.extension {n : ℕ} {d : WordDag ℕ n} (out : SavedHostAddressedWord d) :
    WordDag.Extension d :=
  ⟨out.size,out.dag,out.grows,read_from_prefix d out.dag out.retained out.grows⟩

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)
  (letter : ℕ → NativeSourceOneSegment sources one)

abbrev DegreeTwoSavedWordReplay.WordPacket {n : ℕ} (d : WordDag ℕ n) (address : Fin n) :=
  (NativeSourceOneSegment.tape L V letter d).get address

/-- A physical coordinate path on the exact saved native word
replays unchanged on the written packet. No reassociation or
change of port order is used. -/
def SavedHostAddressedWord.flow {n : ℕ} {d : WordDag ℕ n} (out : SavedHostAddressedWord d)
    {A : NativeSourceOneSegment sources one} (same : WordPacket L V letter out.dag out.root = A)
    {m : ℕ} (coordinates : Fin m → A.val.Index) : Fin m → (WordPacket L V letter out.dag out.root).val.Index :=
  fun i => cast (congrArg (fun w : NativeSourceOneSegment sources one => w.val.Index) same.symm) (coordinates i)

end SymPlGH.Record
