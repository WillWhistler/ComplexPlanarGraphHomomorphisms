module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithColumnForwardCosetProgramExact
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithColumnNumericComparison
/-!
# Comparison of printed and canonical numeric forward shears

The coset printer and the column-solution equivalence use the same
modular forward shear. This module identifies their canonical numeric
lists exactly, so a printed coset can be used with `SystemSolution`.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open scoped Classical

/-- The forward word used by the printed coset transport is exactly
the forward image of the canonical solution-word equivalence. -/
theorem columnForwardWord_eq_numericEquiv
    (modulus count : ℕ) (hpositive : 0 < modulus)
    (source target : Fin count) (scalar : ZMod modulus)
    (hdistinct : source ≠ target)
    (word : CanonicalLabelWord modulus count) :
    columnForwardWord modulus count hpositive source target scalar
        hdistinct word.val =
      (columnForwardNumericWordEquiv modulus count hpositive source
        target scalar hdistinct word).val := by
  let forward := columnForwardWord modulus count hpositive
    source target scalar hdistinct word.val
  let numeric := columnForwardNumericWordEquiv modulus count hpositive
    source target scalar hdistinct word
  have hforwardLength : forward.length = count := by
    simp [forward, columnForwardWord]
  have hforwardBound : ∀ value ∈ forward, value < modulus := by
    exact columnBackwardWord_bound modulus count hpositive
      source target (-scalar) hdistinct word.val
  have hnumericLength : numeric.val.length = count := numeric.property.1
  have hnumericBound : ∀ value ∈ numeric.val, value < modulus :=
    numeric.property.2
  apply List.ext_getElem
  · exact hforwardLength.trans hnumericLength.symm
  · intro index hleft hright
    let i : Fin count := ⟨index, hforwardLength ▸ hleft⟩
    have hfw : forward[index] < modulus :=
      hforwardBound _ (List.getElem_mem hleft)
    have hnum : numeric.val[index] < modulus :=
      hnumericBound _ (List.getElem_mem hright)
    have hvector := congrArg (fun vector : Fin count → ZMod modulus =>
      vector i) (wordVector_columnForwardWord modulus count hpositive
        source target scalar hdistinct word.val)
    have hnumeric := columnForwardNumericWordEquiv_coord hpositive
      source target scalar hdistinct word i
    have hcastD :
        (((forward[index]?.getD 0 : ℕ) : ZMod modulus)) =
          (((numeric.val[index]?.getD 0 : ℕ) : ZMod modulus)) := by
      simpa [forward, numeric, wordVector] using
        hvector.trans hnumeric.symm
    have hcast : ((forward[index] : ℕ) : ZMod modulus) =
        ((numeric.val[index] : ℕ) : ZMod modulus) := by
      have hleft' : index < forward.length := hleft
      have hright' : index < numeric.val.length := hright
      rw [List.getElem?_eq_getElem hleft',
        List.getElem?_eq_getElem hright'] at hcastD
      simpa using hcastD
    have hmod := (ZMod.natCast_eq_natCast_iff'
      forward[index] numeric.val[index] modulus).1 hcast
    simpa [Nat.mod_eq_of_lt hfw,
      Nat.mod_eq_of_lt hnum] using hmod

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
