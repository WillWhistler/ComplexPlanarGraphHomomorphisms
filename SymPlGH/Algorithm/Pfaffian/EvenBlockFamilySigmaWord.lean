module

public import SymPlGH.Algorithm.Pfaffian.EvenBlockFamilySigmaOrder

/-!
# The numeric word of an ordered family of even blocks

An even block family is often built from a list of local mode words.
This file proves that the family's canonical dependent-sum order
reads exactly the concatenation of those words. Empty blocks are
retained in the indexing relation and contribute no mode.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open scoped Classical

variable {K α : Type} [Field K]

/-- Read the local word at a block-labelled mode position. The
relation records the exact length equality needed for the cast. -/
def evenBlockFamilyWordAt
    (words : List (List α))
    (blocks : List (EvenSkewBlock K))
    (hrel : List.Forall₂
      (fun word block => 2 * block.pairs = word.length)
      words blocks)
    (position : Σ index : Fin blocks.length,
      Fin (2 * (blocks.get index).pairs)) : α := by
  let wordIndex : Fin words.length :=
    Fin.cast hrel.length_eq.symm position.1
  have hsize :
      2 * (blocks.get position.1).pairs =
        (words.get wordIndex).length :=
    hrel.get wordIndex.isLt position.1.isLt
  exact (words.get wordIndex).get
    (Fin.cast hsize position.2)

/-- Reading all dependent block positions in canonical numeric order
gives literally the flattened input word, without a permutation. -/
theorem evenBlockFamilyWordAt_flatten
    (words : List (List α))
    (blocks : List (EvenSkewBlock K))
    (hrel : List.Forall₂
      (fun word block => 2 * block.pairs = word.length)
      words blocks) :
    List.ofFn (fun position : Fin (2 * evenBlockFamilyPairs blocks) =>
      evenBlockFamilyWordAt words blocks hrel
        (evenBlockFamilySigmaFinEquiv blocks position)) =
      words.flatten := by
  rw [evenBlockFamilySigmaFinEquiv_word_flatten]
  have hlocal (index : Fin blocks.length) :
      (List.ofFn fun mode : Fin (2 * (blocks.get index).pairs) =>
        evenBlockFamilyWordAt words blocks hrel ⟨index, mode⟩) =
      words.get (Fin.cast hrel.length_eq.symm index) := by
    let wordIndex : Fin words.length :=
      Fin.cast hrel.length_eq.symm index
    have hsize :
        2 * (blocks.get index).pairs =
          (words.get wordIndex).length :=
      hrel.get wordIndex.isLt index.isLt
    change (List.ofFn fun mode : Fin (2 * (blocks.get index).pairs) =>
      (words.get wordIndex).get (Fin.cast hsize mode)) =
        words.get wordIndex
    rw [List.ofFn_congr hsize]
    simpa only [Fin.cast_cast, Fin.cast_eq_self] using
      (List.ofFn_get (words.get wordIndex))
  have hblocks :
      (List.ofFn fun index : Fin blocks.length =>
        List.ofFn fun mode : Fin (2 * (blocks.get index).pairs) =>
          evenBlockFamilyWordAt words blocks hrel ⟨index, mode⟩) =
      List.ofFn (fun index : Fin blocks.length =>
        words.get (Fin.cast hrel.length_eq.symm index)) := by
    congr 1
    funext index
    exact hlocal index
  rw [hblocks]
  have houter :
      List.ofFn (fun index : Fin blocks.length =>
        words.get (Fin.cast hrel.length_eq.symm index)) = words := by
    simpa only [List.ofFn_get] using
      (List.ofFn_congr hrel.length_eq (List.get words)).symm
  rw [houter]

end SymPlGH.Algorithm.Pfaffian
