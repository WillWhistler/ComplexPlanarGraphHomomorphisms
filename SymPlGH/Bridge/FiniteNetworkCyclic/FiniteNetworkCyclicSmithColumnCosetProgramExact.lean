module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithColumnCosetProgram

/-!
# Exact inverse-shear coset printing on valid words

The framed printer preserves input row lengths on every source word.
For a valid coset its rows already have the declared dimension, and
the printed result agrees exactly with the algebraic inverse shear.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open scoped Classical

/-- The natural residue printed by the source-paid subtraction is
the canonical representative of the modular inverse-shear entry. -/
theorem columnBackwardResidue_eq_val
    (modulus scalar current targetValue : ℕ)
    (hpositive : 0 < modulus) :
    (current + modulus - scalar * targetValue % modulus) % modulus =
      ((current : ZMod modulus) -
        (scalar : ZMod modulus) * (targetValue : ZMod modulus)).val := by
  letI : NeZero modulus := ⟨Nat.ne_of_gt hpositive⟩
  have hle : scalar * targetValue % modulus ≤ current + modulus := by
    have hmod := Nat.mod_lt (scalar * targetValue) hpositive
    omega
  have hcast :
      (((current + modulus - scalar * targetValue % modulus : ℕ) :
          ZMod modulus)) =
        (current : ZMod modulus) -
          (scalar : ZMod modulus) * (targetValue : ZMod modulus) := by
    rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self,
      add_zero, ZMod.natCast_mod, Nat.cast_mul]
  simpa only [ZMod.val_natCast] using congrArg ZMod.val hcast

/-- On a canonical row of the declared dimension, the framed
length-preserving printer is the exact algebraic inverse shear. -/
theorem columnBackwardFramedWord_eq
    (modulus count scalar : ℕ)
    (hpositive : 0 < modulus)
    (source target : Fin count) (hdistinct : source ≠ target)
    (word : List ℕ)
    (hlength : word.length = count)
    (hbound : ∀ value ∈ word, value < modulus) :
    columnBackwardFramedWord modulus scalar source.val target.val word =
      columnBackwardWord modulus count hpositive source target
        (scalar : ZMod modulus) hdistinct word := by
  apply List.ext_getElem
  · simp [hlength]
  · intro index hleft hright
    have hindex : index < count := by
      simpa [columnBackwardFramedWord, hlength] using hleft
    have hsourceIndex : source.val < word.length := by
      rw [hlength]; exact source.isLt
    have htargetIndex : target.val < word.length := by
      rw [hlength]; exact target.isLt
    by_cases hisSource : index = source.val
    · subst index
      simp only [columnBackwardFramedWord] at hleft
      simp only [columnBackwardFramedWord, columnBackwardWord,
        wordOfVector, List.getElem_ofFn]
      change (word.set source.val
        ((word[source.val]?.getD 0 + modulus -
          scalar * (word[target.val]?.getD 0) % modulus) % modulus))[source.val] =
        ((columnBackwardVector source target (scalar : ZMod modulus)
          (wordVector modulus count word)) source).val
      rw [List.getElem_set_self]
      simp [columnBackwardVector, wordVector,
        hsourceIndex, htargetIndex]
      exact columnBackwardResidue_eq_val modulus scalar
        word[source.val] word[target.val] hpositive
    · have hvalue : word[index] < modulus :=
        hbound _ (List.getElem_mem (by omega : index < word.length))
      have hfin : (⟨index, hindex⟩ : Fin count) ≠ source := by
        intro h
        exact hisSource (congrArg Fin.val h)
      simp only [columnBackwardFramedWord] at hleft
      simp only [columnBackwardFramedWord, columnBackwardWord,
        wordOfVector, List.getElem_ofFn]
      change (word.set source.val
        ((word[source.val]?.getD 0 + modulus -
          scalar * (word[target.val]?.getD 0) % modulus) % modulus))[index] =
        ((columnBackwardVector source target (scalar : ZMod modulus)
          (wordVector modulus count word)) ⟨index, hindex⟩).val
      rw [List.getElem_set_of_ne (Ne.symm hisSource)]
      simp [columnBackwardVector, wordVector, hfin,
        List.getElem?_eq_getElem (by omega : index < word.length),
        ZMod.val_natCast, Nat.mod_eq_of_lt hvalue]

/-- On valid cosets, the standard TM2 output is exactly the printed
inverse shear used in the algebraic membership theorem. -/
theorem cyclicColumnBackwardCosetProgram_run_eq
    (modulus scalar : ℕ)
    (coset : CosetWord) (hvalid : CosetValid modulus coset)
    (source target : Fin coset.1) (hdistinct : source ≠ target) :
    (cyclicColumnBackwardCosetProgram modulus).run
        (((scalar, source.val), target.val), coset) =
      columnBackwardCoset modulus coset hvalid.1 source target
        (scalar : ZMod modulus) hdistinct := by
  rw [cyclicColumnBackwardCosetProgram_run]
  unfold columnBackwardFramedCoset columnBackwardCoset
  congr 1
  apply Prod.ext
  · exact columnBackwardFramedWord_eq modulus coset.1 scalar
      hvalid.1 source target hdistinct coset.2.1
      hvalid.2.1 hvalid.2.2.1
  · apply List.map_congr_left
    intro generator hgenerator
    exact columnBackwardFramedWord_eq modulus coset.1 scalar
      hvalid.1 source target hdistinct generator
      (hvalid.2.2.2.2 generator hgenerator).1
      (hvalid.2.2.2.2 generator hgenerator).2

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
