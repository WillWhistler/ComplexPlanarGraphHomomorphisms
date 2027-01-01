module

public import SymPlGH.Complexity.Structured.FramedListCartesian
public import SymPlGH.Core.Finite.FiniteGeneratorFeatureRound

/-!
# Physical positive-word candidate enumeration

Given the literal finite generator order and currently accepted word
samples, this standard-TM2 program prints the exact sample-major
candidate list consumed by the compact basis round. No compact
state, coefficient, or trace is hidden in the enumerator.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- Prefix one generator letter to a framed positive word. -/
noncomputable def prependGeneratorWordProgram
    {A : Type} (aEncoding : BitEncoding A) :
    Program (List A × A) (List A)
      (prodBitEncoding (listBitEncoding aEncoding) aEncoding)
      (listBitEncoding aEncoding) := by
  let Word := listBitEncoding aEncoding
  let Pair := prodBitEncoding Word aEncoding
  let word : Program _ _ Pair Word :=
    projectFirst Word aEncoding
  let generator : Program _ _ Pair aEncoding :=
    projectSecond Word aEncoding
  let singleton : Program _ _ Pair Word :=
    (singletonFramedList aEncoding).comp generator
  exact (appendFramedList aEncoding).comp
    (singleton.fanout word)

/-- The prepend program prepends a generator to a word. -/
@[simp] theorem prependGeneratorWordProgram_run
    {A : Type} (aEncoding : BitEncoding A)
    (word : List A) (generator : A) :
    (prependGeneratorWordProgram aEncoding).run
      (word, generator) = generator :: word := by
  simp [prependGeneratorWordProgram]

/-- Costed sample-major enumeration of all one-letter extensions. -/
noncomputable def compactGeneratorWordCandidatesProgram
    {A : Type} (aEncoding : BitEncoding A) :
    Program (List A × List (List A))
      (List (List A))
      (prodBitEncoding
        (listBitEncoding aEncoding)
        (listBitEncoding (listBitEncoding aEncoding)))
      (listBitEncoding (listBitEncoding aEncoding)) := by
  let LetterList := listBitEncoding aEncoding
  let SampleList := listBitEncoding LetterList
  let Pair := prodBitEncoding LetterList aEncoding
  let input := swapProduct LetterList SampleList
  let pairs := cartesianFramedList LetterList aEncoding
  let words := mapFramedList
    (prependGeneratorWordProgram aEncoding)
  exact words.comp (pairs.comp input)

/-- The generator word candidates program lists the candidate words. -/
@[simp] theorem compactGeneratorWordCandidatesProgram_run
    {A : Type} (aEncoding : BitEncoding A)
    (generatorOrder : List A)
    (samples : List (List A)) :
    (compactGeneratorWordCandidatesProgram aEncoding).run
      (generatorOrder, samples) =
        generatorWordCandidates generatorOrder samples := by
  simp [compactGeneratorWordCandidatesProgram,
    generatorWordCandidates, List.flatMap_def,
    List.map_map, Function.comp_def]

end SymPlGH.Bridge
