module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithCosetRing

/-!
# Printed cyclic cosets under a column shear

An inverse column shear acts on the printed offset and on every
printed generator. Its linearity and the ring interpretation of the
Smith contract connect this operation to exact coset membership.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open scoped Classical

/-- Print a modular vector as a canonical natural-residue list. -/
def wordOfVector (modulus count : ℕ)
    (_hpositive : 0 < modulus)
    (vector : Fin count → ZMod modulus) : List ℕ := by
  letI : NeZero modulus := ⟨Nat.ne_of_gt _hpositive⟩
  exact List.ofFn (fun index => (vector index).val)

/-- The word of a vector has the given length. -/
@[simp] theorem wordOfVector_length
    (modulus count : ℕ) (hpositive : 0 < modulus)
    (vector : Fin count → ZMod modulus) :
    (wordOfVector modulus count hpositive vector).length = count := by
  simp [wordOfVector]

/-- The entries of the word of a vector are reduced residues. -/
theorem wordOfVector_bound
    (modulus count : ℕ) (hpositive : 0 < modulus)
    (vector : Fin count → ZMod modulus) :
    ∀ value ∈ wordOfVector modulus count hpositive vector,
      value < modulus := by
  letI : NeZero modulus := ⟨Nat.ne_of_gt hpositive⟩
  intro value hvalue
  simp only [wordOfVector, List.mem_ofFn] at hvalue
  obtain ⟨index, rfl⟩ := hvalue
  exact (vector index).val_lt

/-- The vector of the word of a vector is the vector. -/
@[simp] theorem wordVector_wordOfVector
    (modulus count : ℕ) (hpositive : 0 < modulus)
    (vector : Fin count → ZMod modulus) :
    wordVector modulus count
        (wordOfVector modulus count hpositive vector) = vector := by
  letI : NeZero modulus := ⟨Nat.ne_of_gt hpositive⟩
  funext index
  simp [wordVector, wordOfVector]

/-- Print the inverse modular column shear on a canonical word. -/
noncomputable def columnBackwardWord
    (modulus count : ℕ) (hpositive : 0 < modulus)
    (source target : Fin count) (scalar : ZMod modulus)
    (hdistinct : source ≠ target)
    (word : List ℕ) : List ℕ :=
  wordOfVector modulus count hpositive
    (columnBackwardLinearEquiv source target scalar hdistinct
      (wordVector modulus count word))

/-- The backward column transport keeps the word length. -/
@[simp] theorem columnBackwardWord_length
    (modulus count : ℕ) (hpositive : 0 < modulus)
    (source target : Fin count) (scalar : ZMod modulus)
    (hdistinct : source ≠ target) (word : List ℕ) :
    (columnBackwardWord modulus count hpositive
      source target scalar hdistinct word).length = count := by
  simp [columnBackwardWord]

/-- The inverse column shear keeps every entry of a printed word below the modulus. -/
theorem columnBackwardWord_bound
    (modulus count : ℕ) (hpositive : 0 < modulus)
    (source target : Fin count) (scalar : ZMod modulus)
    (hdistinct : source ≠ target) (word : List ℕ) :
    ∀ value ∈ columnBackwardWord modulus count hpositive
      source target scalar hdistinct word,
      value < modulus := by
  exact wordOfVector_bound modulus count hpositive _

/-- The vector of the backward transported word is the backward column equivalence applied to the
    vector of the word. -/
@[simp] theorem wordVector_columnBackwardWord
    (modulus count : ℕ) (hpositive : 0 < modulus)
    (source target : Fin count) (scalar : ZMod modulus)
    (hdistinct : source ≠ target) (word : List ℕ) :
    wordVector modulus count
        (columnBackwardWord modulus count hpositive
          source target scalar hdistinct word) =
      columnBackwardLinearEquiv source target scalar hdistinct
        (wordVector modulus count word) := by
  simp [columnBackwardWord]

/-- Apply the inverse shear to the offset and each printed generator,
retaining the declared dimension and generator count. -/
noncomputable def columnBackwardCoset
    (modulus : ℕ) (coset : CosetWord)
    (hpositive : 0 < modulus)
    (source target : Fin coset.1) (scalar : ZMod modulus)
    (hdistinct : source ≠ target) : CosetWord :=
  (coset.1,
    (columnBackwardWord modulus coset.1 hpositive
        source target scalar hdistinct coset.2.1,
      coset.2.2.map
        (columnBackwardWord modulus coset.1 hpositive
          source target scalar hdistinct)))

/-- The backward transport of a valid coset is valid. -/
theorem columnBackwardCoset_valid
    (modulus : ℕ) (coset : CosetWord)
    (hvalid : CosetValid modulus coset)
    (source target : Fin coset.1) (scalar : ZMod modulus)
    (hdistinct : source ≠ target) :
    CosetValid modulus
      (columnBackwardCoset modulus coset hvalid.1
        source target scalar hdistinct) := by
  refine ⟨hvalid.1, ?_, ?_, ?_, ?_⟩
  · exact columnBackwardWord_length modulus coset.1 hvalid.1
      source target scalar hdistinct coset.2.1
  · exact columnBackwardWord_bound modulus coset.1 hvalid.1
      source target scalar hdistinct coset.2.1
  · simpa [columnBackwardCoset] using hvalid.2.2.2.1
  · intro generator hgenerator
    obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hgenerator
    exact ⟨columnBackwardWord_length modulus coset.1 hvalid.1
      source target scalar hdistinct old,
        columnBackwardWord_bound modulus coset.1 hvalid.1
          source target scalar hdistinct old⟩

/-- The printed coset's vector expression is transported by the same
inverse shear as its offset and each generator. -/
theorem ringCosetVector_columnBackwardCoset
    (modulus : ℕ) (coset : CosetWord)
    (hpositive : 0 < modulus)
    (source target : Fin coset.1) (scalar : ZMod modulus)
    (hdistinct : source ≠ target)
    (coefficients : List ℕ) :
    ringCosetVector modulus
        (columnBackwardCoset modulus coset hpositive
          source target scalar hdistinct) coefficients =
      columnBackwardLinearEquiv source target scalar hdistinct
        (ringCosetVector modulus coset coefficients) := by
  simp [ringCosetVector, columnBackwardCoset,
    wordVector_columnBackwardWord, map_add,
    map_list_sum]
  congr 1
  congr 1
  apply List.map_congr_left
  intro generator hgenerator
  have hindex : generator < coset.2.2.length :=
    List.mem_range.mp hgenerator
  simp [List.getElem?_eq_getElem hindex,
    wordVector_columnBackwardWord, map_smul]
  rfl

/-- Printed coset membership is carried exactly by the inverse
column shear, with the same generator coefficients. -/
theorem columnBackwardCoset_contains_iff
    (modulus : ℕ) (coset : CosetWord)
    (hvalid : CosetValid modulus coset)
    (source target : Fin coset.1) (scalar : ZMod modulus)
    (hdistinct : source ≠ target)
    (labels : List ℕ)
    (hlength : labels.length = coset.1)
    (hbound : ∀ value ∈ labels, value < modulus) :
    CosetContains modulus
        (columnBackwardCoset modulus coset hvalid.1
          source target scalar hdistinct)
        (columnBackwardWord modulus coset.1 hvalid.1
          source target scalar hdistinct labels) ↔
      CosetContains modulus coset labels := by
  rw [cosetContains_iff_vector, cosetContains_iff_vector]
  let transform := columnBackwardLinearEquiv
    source target scalar hdistinct
  constructor
  · rintro ⟨_, _, _, coefficients,
      hcoeffLength, hcoeffBounds, hvector⟩
    refine ⟨hvalid, hlength, hbound, coefficients,
      ?_, hcoeffBounds, ?_⟩
    · simpa [columnBackwardCoset] using hcoeffLength
    · apply transform.injective
      change wordVector modulus coset.1
          (columnBackwardWord modulus coset.1 hvalid.1
            source target scalar hdistinct labels) =
        ringCosetVector modulus
          (columnBackwardCoset modulus coset hvalid.1
            source target scalar hdistinct) coefficients at hvector
      rw [wordVector_columnBackwardWord,
        ringCosetVector_columnBackwardCoset] at hvector
      exact hvector
  · rintro ⟨_, _, _, coefficients,
      hcoeffLength, hcoeffBounds, hvector⟩
    refine ⟨columnBackwardCoset_valid modulus coset hvalid
        source target scalar hdistinct,
      columnBackwardWord_length modulus coset.1 hvalid.1
        source target scalar hdistinct labels,
      columnBackwardWord_bound modulus coset.1 hvalid.1
        source target scalar hdistinct labels,
      coefficients, ?_, hcoeffBounds, ?_⟩
    · simpa [columnBackwardCoset] using hcoeffLength
    · change wordVector modulus coset.1
          (columnBackwardWord modulus coset.1 hvalid.1
            source target scalar hdistinct labels) =
        ringCosetVector modulus
          (columnBackwardCoset modulus coset hvalid.1
            source target scalar hdistinct) coefficients
      rw [wordVector_columnBackwardWord,
        ringCosetVector_columnBackwardCoset]
      exact congrArg transform hvector

/-- Forward transport is inverse transport with a negated column
coefficient. It takes a coset of transformed variables back to the
original variable coordinates. -/
noncomputable def columnForwardCoset
    (modulus : ℕ) (coset : CosetWord)
    (hpositive : 0 < modulus)
    (source target : Fin coset.1) (scalar : ZMod modulus)
    (hdistinct : source ≠ target) : CosetWord :=
  columnBackwardCoset modulus coset hpositive
    source target (-scalar) hdistinct

/-- Print the matching forward-sheared label word. -/
noncomputable def columnForwardWord
    (modulus count : ℕ) (hpositive : 0 < modulus)
    (source target : Fin count) (scalar : ZMod modulus)
    (hdistinct : source ≠ target)
    (word : List ℕ) : List ℕ :=
  columnBackwardWord modulus count hpositive
    source target (-scalar) hdistinct word

/-- The vector of the forward-sheared word is the forward column shear of the vector of the word. -/
theorem wordVector_columnForwardWord
    (modulus count : ℕ) (hpositive : 0 < modulus)
    (source target : Fin count) (scalar : ZMod modulus)
    (hdistinct : source ≠ target) (word : List ℕ) :
    wordVector modulus count
        (columnForwardWord modulus count hpositive
          source target scalar hdistinct word) =
      columnForwardVector source target scalar
        (wordVector modulus count word) := by
  rw [columnForwardWord, wordVector_columnBackwardWord]
  change columnBackwardVector source target (-scalar)
      (wordVector modulus count word) = _
  exact columnBackwardVector_neg_eq_forward source target scalar
    (wordVector modulus count word)

/-- For labels below the modulus of the right length, the forward transported coset contains the
    forward transported word exactly when the original coset contains the labels. -/
theorem columnForwardCoset_contains_iff
    (modulus : ℕ) (coset : CosetWord)
    (hvalid : CosetValid modulus coset)
    (source target : Fin coset.1) (scalar : ZMod modulus)
    (hdistinct : source ≠ target)
    (labels : List ℕ)
    (hlength : labels.length = coset.1)
    (hbound : ∀ value ∈ labels, value < modulus) :
    CosetContains modulus
        (columnForwardCoset modulus coset hvalid.1
          source target scalar hdistinct)
        (columnForwardWord modulus coset.1 hvalid.1
          source target scalar hdistinct labels) ↔
      CosetContains modulus coset labels :=
  columnBackwardCoset_contains_iff modulus coset hvalid
    source target (-scalar) hdistinct labels hlength hbound

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
