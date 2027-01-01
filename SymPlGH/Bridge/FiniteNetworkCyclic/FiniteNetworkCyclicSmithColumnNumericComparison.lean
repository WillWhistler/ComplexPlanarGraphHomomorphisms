module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithColumnSystemProgram

/-!
# Canonical numeric coordinates for cyclic column addition

The finite modular shear from the column-step equivalence agrees at
every declared coordinate with the total-vector shear used in the
sparse row equation. The comparison respects the defaulted numeric
indexing in `SystemSolution` and requires only in-range row terms.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open scoped Classical

variable {modulus count : ℕ}

/-- The ring coordinate of a canonical numeric word is its defaulted
numeric entry cast to `ZMod`. -/
theorem canonicalVectorRingEquiv_coord
    [NeZero modulus]
    (word : CanonicalLabelWord modulus count)
    (index : Fin count) :
    (canonicalVectorRingEquiv modulus count
      ((canonicalLabelWordEquiv modulus count).symm word)) index =
      ((word.val[index.val]?.getD 0 : ℕ) : ZMod modulus) := by
  change (Equiv.piCongrRight
    (fun _ : Fin count => (ZMod.finEquiv modulus).toEquiv))
      ((canonicalLabelWordEquiv modulus count).symm word) index = _
  rw [Equiv.piCongrRight_apply, Pi.map_apply]
  cases modulus with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
      have hindex : index.val < word.val.length := by
        rw [word.property.1]
        exact index.isLt
      have hlt : word.val[index.val] < n + 1 :=
        word.property.2 _ (List.getElem_mem hindex)
      simp only [List.getElem?_eq_getElem hindex, Option.getD_some]
      apply Fin.ext
      change word.val[index.val] = word.val[index.val] % (n + 1)
      exact (Nat.mod_eq_of_lt hlt).symm

/-- The word equivalence has the forward shear at every numeric
coordinate, using the unchanged chosen input word. -/
theorem columnForwardNumericWordEquiv_coord
    (hpositive : 0 < modulus)
    (source target : Fin count) (scalar : ZMod modulus)
    (hdistinct : source ≠ target)
    (word : CanonicalLabelWord modulus count)
    (index : Fin count) :
    (((columnForwardNumericWordEquiv modulus count hpositive
        source target scalar hdistinct word).val[index.val]?.getD 0 : ℕ) :
      ZMod modulus) =
      (columnForwardVector source target scalar
        (fun j : Fin count =>
          ((word.val[j.val]?.getD 0 : ℕ) : ZMod modulus))) index := by
  letI : NeZero modulus := ⟨Nat.ne_of_gt hpositive⟩
  let E := canonicalLabelWordEquiv modulus count
  let R := canonicalVectorRingEquiv modulus count
  let S := columnForwardVectorEquiv source target scalar hdistinct
  have hcomp :
      R (E.symm (columnForwardNumericWordEquiv modulus count
        hpositive source target scalar hdistinct word)) =
      S (R (E.symm word)) := by
    simp [E, R, S, columnForwardNumericWordEquiv]
  rw [← canonicalVectorRingEquiv_coord
    (word := columnForwardNumericWordEquiv modulus count
      hpositive source target scalar hdistinct word) index]
  rw [hcomp]
  change (columnForwardVector source target scalar (R (E.symm word)))
    index = _
  congr 1
  funext j
  exact canonicalVectorRingEquiv_coord (word := word) j

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
