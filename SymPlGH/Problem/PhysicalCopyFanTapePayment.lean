module

public import SymPlGH.Problem.BlackBigon.BlackBigonStackFanAppend
public import SymPlGH.Problem.Native.NativeFringePacketReplay
public import SymPlGH.Core.Native.NativeWordAddressedExtension

/-!
# Preserve native tape payment in one physical COPY fan

Old registry entries keep their source packets. Decoder arms
retain the copied word, and corner arms share its appended mate.
The three intervals exhaust the actual emitted registry length.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  {words : WordDag ℕ n} {ports : ℕ → PortRow R}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)
  (letter : ℕ → NativeSourceOneSegment sources one)

local notation "Tape" => NativeSourceOneSegment.tape L V letter

theorem beforeDual_prefix (source : Fin n) (ext : WordDag.Extension (words.push (.dual source)))
    (retained : (words.push (.dual source)).addressedWord <+: ext.dag.addressedWord) :
    words.addressedWord <+: ext.dag.addressedWord :=
  (show words.addressedWord <+: (words.push (.dual source)).addressedWord from by
    rw [WordDag.addressedWord_push]
    exact List.prefix_append _ _).trans retained

set_option maxRecDepth 2600 in
/-- The old, copied and bent packet reads of an emitted physical
fan suffice to certify native payment at every registered index. -/
theorem physicalCopyFan_registryPaid
    (directory : ℕ → NativeArchivedHostStrip words ports sources one)
    (old next : List ℕ) (physical : List DecoratedRootSlot) (source : ℕ) (sourceFits : source < old.length)
    (ext : WordDag.Extension (words.push (.dual (directory source).wordAddress)))
    (read : ℕ → NativeArchivedHostStrip ext.dag ports sources one)
    (retained : (words.push (.dual (directory source).wordAddress)).addressedWord <+: ext.dag.addressedWord)
    (oldPaid : ∀ i < old.length, (Tape words).get (directory i).wordAddress = (directory i).sourceOneSegment)
    (count : next.length = old.length+physical.length) :
    let strip := directory source
    let original := WordDag.extensionOfAddressedPrefix words ext.dag (beforeDual_prefix strip.wordAddress ext retained)
    let decoders := ((physical.filter Prod.fst).map Prod.snd).length
    let corners := ((physical.filter (fun port => !port.1)).map Prod.snd).length
    (∀ i < old.length, read i = (directory i).extendWordTable original) →
    (∀ j : Fin decoders, ∃ u v : strip.Carrier,
      read (old.length+j.val) = (strip.withEnds u v).extendWordTable original) →
    (∀ j : Fin corners, ∃ u v : strip.Carrier,
      read (old.length+decoders+j.val) = (strip.mateVisit u v).extendWordTable ext) →
    ∀ i < next.length, (Tape ext.dag).get (read i).wordAddress = (read i).sourceOneSegment := by
  intro strip original decoders corners previous copies mates i inside
  have keeps : ∀ j : Fin n, (Tape ext.dag).get (j.castLE original.grows) = (Tape words).get j :=
    NativeSourceOneSegment.tape_get_of_addressedPrefix L V letter words ext.dag
      (beforeDual_prefix strip.wordAddress ext retained) original.grows
  by_cases entered : i < old.length
  · rw [previous i entered]
    exact (keeps (directory i).wordAddress).trans (oldPaid i entered)
  · have split : physical.length = decoders+corners := by
      simpa only [decoders,corners,List.length_map] using List.length_eq_length_filter_add (l:=physical) Prod.fst
    by_cases forward : i < old.length+decoders
    · let j : Fin decoders := ⟨i-old.length,by omega⟩
      have position : old.length+j.val = i := by dsimp [j]; omega
      obtain ⟨u,v,changeAt⟩ := copies j
      rw [position] at changeAt
      rw [changeAt]
      exact (keeps strip.wordAddress).trans (oldPaid source sourceFits)
    · let j : Fin corners := ⟨i-(old.length+decoders),by omega⟩
      have position : old.length+decoders+j.val = i := by dsimp [j]; omega
      obtain ⟨u,v,changeAt⟩ := mates j
      rw [position] at changeAt
      rw [changeAt]
      change (Tape ext.dag).get ((Fin.last n).castLE ext.grows) = strip.sourceOneSegment.dual
      rw [NativeSourceOneSegment.tape_get_of_addressedPrefix L V letter (words.push (.dual strip.wordAddress)) ext.dag
        retained ext.grows,NativeSourceOneSegment.tape_get_last,NativeSourceOneSegment.readNode]
      exact congrArg NativeSourceOneSegment.dual (oldPaid source sourceFits)

end SymPlGH.Record
