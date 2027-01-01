module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicCosetTypedAffineSpan
public import SymPlGH.Core.Finite.FiniteGroupCopyGeneratorGram
public import SymPlGH.Complexity.Structured.FramedListZipDefault
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.NaturalDivision

/-!
# Source-paid flat words for Smith generator pairs

A fixed-modulus machine adds framed numeric words coordinatewise and
reduces each entry to its canonical residue. A second machine reads a
printed Smith coset and two numeric generator indices, then prints the
offset, its translate by the pair sum, and its two single-generator
translates. Out-of-range indices use an empty generator word; the
semantic theorem uses valid bounded indices.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Core
open scoped BigOperators

abbrev FiniteNetworkCyclicCosetWordPairProgram.N := natBitEncoding
open FiniteNetworkCyclicCosetWordPairProgram
abbrev FiniteNetworkCyclicCosetWordPairProgram.LN := listBitEncoding N
abbrev FiniteNetworkCyclicCosetWordPairProgram.LLN := listBitEncoding LN
abbrev FiniteNetworkCyclicCosetWordPairProgram.Pair := prodBitEncoding N N
noncomputable abbrev FiniteNetworkCyclicCosetWordPairProgram.Source :=
  prodBitEncoding cosetEncoding Pair
abbrev FlatPacket := prodBitEncoding LN
  (prodBitEncoding LN (prodBitEncoding LN LN))
abbrev FiniteNetworkCyclicCosetWordPairProgram.LP := listBitEncoding Pair
abbrev LFlatPacket := listBitEncoding FlatPacket

/-- One canonical modular sum coordinate. -/
noncomputable def cyclicWordAddEntryProgram (modulus : ℕ) :
    Program (ℕ × ℕ) ℕ Pair N := by
  let summed : Program _ ℕ Pair N := add
  let divisor : Program _ ℕ Pair N :=
    constant Pair N modulus
  exact (projectSecond N N).comp
    (naturalDivMod.comp (summed.fanout divisor))

/-- The entry addition program adds modulo the modulus. -/
@[simp] theorem cyclicWordAddEntryProgram_run
    (modulus left right : ℕ) :
    (cyclicWordAddEntryProgram modulus).run (left, right) =
      (left + right) % modulus := by
  simp [cyclicWordAddEntryProgram]

/-- Coordinatewise canonical modular addition, retaining the first
word's physical length. -/
noncomputable def cyclicWordAddProgram (modulus : ℕ) :
    Program (List ℕ × List ℕ) (List ℕ)
      (prodBitEncoding LN LN) LN :=
  (mapFramedList (cyclicWordAddEntryProgram modulus)).comp
    (zipFramedListsWithDefault N N 0)

/-- The word addition program adds two words entrywise modulo the modulus. -/
@[simp] theorem cyclicWordAddProgram_run
    (modulus : ℕ) (left right : List ℕ) :
    (cyclicWordAddProgram modulus).run (left, right) =
      left.mapIdx fun index value =>
        (value + right[index]?.getD 0) % modulus := by
  simp [cyclicWordAddProgram,
    zipFramedListsWithDefault_run,
    List.mapIdx_eq_ofFn]
  funext index
  simp

/-- Numeric modular addition agrees with addition in the typed
common-modulus vector space, even if the second word is short. -/
theorem cyclicWordAddProgram_typed
    (modulus : ℕ) (left right : List ℕ) :
    cosetTypedVector modulus left.length
      ((cyclicWordAddProgram modulus).run (left, right)) =
      cosetTypedVector modulus left.length left +
        cosetTypedVector modulus left.length right := by
  funext coordinate
  simp [cosetTypedVector, cyclicWordAddProgram_run,
    List.getElem_mapIdx, ZMod.natCast_mod,
    Nat.cast_add]

/-- For words of the right length the word addition is vector addition. -/
theorem cyclicWordAddProgram_typed_of_length
    (modulus width : ℕ) (left right : List ℕ)
    (hleft : left.length = width) :
    cosetTypedVector modulus width
      ((cyclicWordAddProgram modulus).run (left, right)) =
      cosetTypedVector modulus width left +
        cosetTypedVector modulus width right := by
  subst width
  exact cyclicWordAddProgram_typed modulus left right

/-- The word sum has the length of the first word. -/
@[simp] theorem cyclicWordAddProgram_length
    (modulus : ℕ) (left right : List ℕ) :
    ((cyclicWordAddProgram modulus).run
      (left, right)).length = left.length := by
  simp [cyclicWordAddProgram_run]

/-- The entries of the word sum are reduced residues. -/
theorem cyclicWordAddProgram_canonical
    (modulus : ℕ) (hmodulus : 0 < modulus)
    (left right : List ℕ) :
    ∀ value ∈ (cyclicWordAddProgram modulus).run (left, right),
      value < modulus := by
  rw [cyclicWordAddProgram_run, List.mapIdx_eq_ofFn]
  intro value hvalue
  obtain ⟨coordinate, rfl⟩ := List.mem_ofFn.mp hvalue
  exact Nat.mod_lt _ hmodulus

/-- Canonical numeric words are determined by their typed modular
vectors and their physical width. -/
theorem canonicalWords_eq_of_typedVector_eq
    (modulus width : ℕ)
    (left right : List ℕ)
    (hleft : left.length = width)
    (hright : right.length = width)
    (hleftCanonical : ∀ value ∈ left, value < modulus)
    (hrightCanonical : ∀ value ∈ right, value < modulus)
    (hvector : cosetTypedVector modulus width left =
      cosetTypedVector modulus width right) :
    left = right := by
  apply List.ext_getElem
  · exact hleft.trans hright.symm
  · intro index hfirst hsecond
    have hwidth : index < width := by
      simpa only [← hleft] using hfirst
    have hcoordinate := congrFun hvector ⟨index, hwidth⟩
    have hfirstBound := hleftCanonical _ (List.getElem_mem hfirst)
    have hsecondBound := hrightCanonical _ (List.getElem_mem hsecond)
    have hval := congrArg ZMod.val hcoordinate
    simpa only [cosetTypedVector,
      List.getElem?_eq_getElem hfirst,
      List.getElem?_eq_getElem hsecond,
      Option.getD_some,
      ZMod.val_natCast_of_lt hfirstBound,
      ZMod.val_natCast_of_lt hsecondBound] using hval

/-- The typed generator homomorphism sends the `index`-th cyclic unit vector to the `index`-th
    typed generator. -/
theorem cosetTypedGeneratorHom_cyclicUnit
    (modulus : ℕ) (coset : CosetWord)
    (index : Fin coset.2.2.length) :
    cosetTypedGeneratorHom modulus coset
        (groupCopyCyclicUnit modulus coset.2.2.length index) =
      cosetTypedGenerator modulus coset index := by
  funext coordinate
  simp [cosetTypedGeneratorHom, groupCopyCyclicUnit,
    cosetTypedGenerator]

/-- Four canonical flat words at one printed generator pair. -/
noncomputable def cosetGeneratorPairFlatPacketProgram
    (modulus : ℕ) :
    Program (CosetWord × (ℕ × ℕ))
      (List ℕ × (List ℕ × (List ℕ × List ℕ)))
      Source FlatPacket := by
  let coset : Program _ CosetWord Source cosetEncoding :=
    projectFirst cosetEncoding Pair
  let pair : Program _ (ℕ × ℕ) Source Pair :=
    projectSecond cosetEncoding Pair
  let firstIndex : Program _ ℕ Source N :=
    (projectFirst N N).comp pair
  let secondIndex : Program _ ℕ Source N :=
    (projectSecond N N).comp pair
  let tail : Program _ (List ℕ × List (List ℕ)) Source
      (prodBitEncoding LN LLN) :=
    (projectSecond N (prodBitEncoding LN LLN)).comp coset
  let offset : Program _ (List ℕ) Source LN :=
    (projectFirst LN LLN).comp tail
  let generators : Program _ (List (List ℕ)) Source LLN :=
    (projectSecond LN LLN).comp tail
  let first : Program _ (List ℕ) Source LN :=
    (selectFramedListGetD LN []).comp
      (firstIndex.fanout generators)
  let second : Program _ (List ℕ) Source LN :=
    (selectFramedListGetD LN []).comp
      (secondIndex.fanout generators)
  let addWords := cyclicWordAddProgram modulus
  let sum : Program _ (List ℕ) Source LN :=
    addWords.comp (first.fanout second)
  let baseSum : Program _ (List ℕ) Source LN :=
    addWords.comp (offset.fanout sum)
  let baseFirst : Program _ (List ℕ) Source LN :=
    addWords.comp (offset.fanout first)
  let baseSecond : Program _ (List ℕ) Source LN :=
    addWords.comp (offset.fanout second)
  exact offset.fanout
    (baseSum.fanout (baseFirst.fanout baseSecond))

/-- The generator pair program writes the flat packet of two generators. -/
@[simp] theorem cosetGeneratorPairFlatPacketProgram_run
    (modulus : ℕ) (coset : CosetWord)
    (first second : ℕ) :
    (cosetGeneratorPairFlatPacketProgram modulus).run
      (coset, (first, second)) =
      (coset.2.1,
        ((cyclicWordAddProgram modulus).run
            (coset.2.1,
              (cyclicWordAddProgram modulus).run
                (coset.2.2[first]?.getD [],
                  coset.2.2[second]?.getD [])),
          ((cyclicWordAddProgram modulus).run
              (coset.2.1, coset.2.2[first]?.getD []),
            (cyclicWordAddProgram modulus).run
              (coset.2.1, coset.2.2[second]?.getD [])))) := by
  simp [cosetGeneratorPairFlatPacketProgram]

/-- The four printed numeric words represent the Smith offset and
the corresponding one- and two-generator affine translates. -/
theorem cosetGeneratorPairFlatPacketProgram_typed
    (modulus : ℕ) (coset : CosetWord)
    (hvalid : CosetValid modulus coset)
    (first second : Fin coset.2.2.length) :
    let packet := (cosetGeneratorPairFlatPacketProgram modulus).run
      (coset, (first.val, second.val))
    cosetTypedVector modulus coset.1 packet.1 =
        cosetTypedVector modulus coset.1 coset.2.1 ∧
      cosetTypedVector modulus coset.1 packet.2.1 =
        cosetTypedVector modulus coset.1 coset.2.1 +
          cosetTypedGeneratorHom modulus coset
            (groupCopyCyclicUnit modulus coset.2.2.length first +
              groupCopyCyclicUnit modulus coset.2.2.length second) ∧
      cosetTypedVector modulus coset.1 packet.2.2.1 =
        cosetTypedVector modulus coset.1 coset.2.1 +
          cosetTypedGeneratorHom modulus coset
            (groupCopyCyclicUnit modulus coset.2.2.length first) ∧
      cosetTypedVector modulus coset.1 packet.2.2.2 =
        cosetTypedVector modulus coset.1 coset.2.1 +
          cosetTypedGeneratorHom modulus coset
            (groupCopyCyclicUnit modulus coset.2.2.length second) := by
  let firstWord := coset.2.2[first.val]?.getD []
  let secondWord := coset.2.2[second.val]?.getD []
  have hfirstLen : firstWord.length = coset.1 := by
    dsimp [firstWord]
    rw [List.getElem?_eq_getElem first.isLt]
    exact (hvalid.2.2.2.2 _
      (List.getElem_mem first.isLt)).1
  dsimp only
  rw [cosetGeneratorPairFlatPacketProgram_run]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rw [cyclicWordAddProgram_typed_of_length
      modulus coset.1 coset.2.1 _ hvalid.2.1]
    rw [cyclicWordAddProgram_typed_of_length
      modulus coset.1 firstWord secondWord hfirstLen]
    simp only [firstWord, secondWord, map_add,
      cosetTypedGeneratorHom_cyclicUnit,
      cosetTypedGenerator]
  · rw [cyclicWordAddProgram_typed_of_length
      modulus coset.1 coset.2.1 _ hvalid.2.1]
    simp only [cosetTypedGeneratorHom_cyclicUnit,
      cosetTypedGenerator]
  · rw [cyclicWordAddProgram_typed_of_length
      modulus coset.1 coset.2.1 _ hvalid.2.1]
    simp only [cosetTypedGeneratorHom_cyclicUnit,
      cosetTypedGenerator]

/-- For a valid coset word, each of the four lists in the flat packet of a generator pair has
    length equal to the coset's dimension. -/
theorem cosetGeneratorPairFlatPacketProgram_shape
    (modulus : ℕ) (coset : CosetWord)
    (hvalid : CosetValid modulus coset)
    (first second : ℕ) :
    let packet := (cosetGeneratorPairFlatPacketProgram modulus).run
      (coset, (first, second))
    packet.1.length = coset.1 ∧
      packet.2.1.length = coset.1 ∧
      packet.2.2.1.length = coset.1 ∧
      packet.2.2.2.length = coset.1 := by
  dsimp only
  rw [cosetGeneratorPairFlatPacketProgram_run]
  simp [hvalid.2.1]

/-- For a valid coset word, every entry of each of the four lists in the flat packet of a generator
    pair is below the modulus. -/
theorem cosetGeneratorPairFlatPacketProgram_canonical
    (modulus : ℕ) (coset : CosetWord)
    (hvalid : CosetValid modulus coset)
    (first second : ℕ) :
    let packet := (cosetGeneratorPairFlatPacketProgram modulus).run
      (coset, (first, second))
    (∀ value ∈ packet.1, value < modulus) ∧
      (∀ value ∈ packet.2.1, value < modulus) ∧
      (∀ value ∈ packet.2.2.1, value < modulus) ∧
      (∀ value ∈ packet.2.2.2, value < modulus) := by
  dsimp only
  rw [cosetGeneratorPairFlatPacketProgram_run]
  exact ⟨hvalid.2.2.1,
    cyclicWordAddProgram_canonical modulus hvalid.1 _ _,
    cyclicWordAddProgram_canonical modulus hvalid.1 _ _,
    cyclicWordAddProgram_canonical modulus hvalid.1 _ _⟩

/-- Print a flat word packet for every source-paid generator-index
pair, retaining the printed Smith coset. -/
noncomputable def cosetGeneratorPairFlatPacketsProgram
    (modulus : ℕ) :
    Program (CosetWord × List (ℕ × ℕ))
      (List (List ℕ × (List ℕ × (List ℕ × List ℕ))))
      (prodBitEncoding cosetEncoding LP) LFlatPacket :=
  retainedWordRow (cosetGeneratorPairFlatPacketProgram modulus)

/-- The packets program computes the flat packet of each listed generator pair. -/
@[simp] theorem cosetGeneratorPairFlatPacketsProgram_run
    (modulus : ℕ) (coset : CosetWord)
    (pairs : List (ℕ × ℕ)) :
    (cosetGeneratorPairFlatPacketsProgram modulus).run
      (coset, pairs) =
      pairs.map fun pair =>
        (cosetGeneratorPairFlatPacketProgram modulus).run
          (coset, pair) := rfl

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
