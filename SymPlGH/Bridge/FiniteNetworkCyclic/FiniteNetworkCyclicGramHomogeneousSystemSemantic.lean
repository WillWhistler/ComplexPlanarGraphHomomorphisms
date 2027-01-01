module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicGramHomogeneousSystemProgram
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicGramTypedSolutionCard

/-!
# Meaning of the paid sparse Gram system

The source-paid sparse Smith input has exactly the same typed kernel
as the original numeric Gram square at the fixed modulus. This
includes zero rows, missing equations, and the singleton modulus.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open scoped Classical BigOperators

/-- Every square numeric table becomes a valid sparse homogeneous
system after entrywise reduction at a positive fixed modulus. -/
theorem gramHomogeneousSystem_valid
    (modulus : ℕ) (hpositive : 0 < modulus)
    (rows : List (List ℕ))
    (hshape : ∀ row ∈ rows,
      row.length = rows.length) :
    SystemValid modulus (gramHomogeneousSystem modulus rows) := by
  refine ⟨hpositive, ?_⟩
  intro equation hequation
  obtain ⟨reduced, hred, rfl⟩ := List.mem_map.mp hequation
  obtain ⟨source, hsource, rfl⟩ := List.mem_map.mp hred
  constructor
  · exact hpositive
  · intro term hterm
    rw [List.mapIdx_eq_ofFn] at hterm
    obtain ⟨index, rfl⟩ := List.mem_ofFn.mp hterm
    have hlength : (source.map fun value =>
        value % modulus).length = rows.length := by
      simpa using hshape source hsource
    refine ⟨by simpa [gramHomogeneousSystem, hlength]
        using index.isLt, ?_⟩
    simpa using Nat.mod_lt source[index.val] hpositive

private theorem sparseGramRow_zero_iff
    (modulus count : ℕ) [NeZero modulus]
    (row : List ℕ) (hlength : row.length = count)
    (coefficients : Fin count → ZMod modulus) :
    (((row.mapIdx fun index entry => (index, entry)).map
        fun term => term.2 *
          ((List.ofFn fun i : Fin count =>
            (coefficients i).val)[term.1]?.getD 0)).sum %
        modulus = 0) ↔
      (∑ index : Fin count,
        ((row[index.val]?.getD 0 : ℕ) : ZMod modulus) *
          coefficients index) = 0 := by
  subst count
  let value : ℕ :=
    ((row.mapIdx fun index entry => (index, entry)).map
      fun term => term.2 *
        ((List.ofFn fun i : Fin row.length =>
          (coefficients i).val)[term.1]?.getD 0)).sum
  have hcast : (value : ZMod modulus) =
      ∑ index : Fin row.length,
        ((row[index.val]?.getD 0 : ℕ) : ZMod modulus) *
          coefficients index := by
    simp [value, List.mapIdx_eq_ofFn, List.map_ofFn,
      List.sum_ofFn]
  change value % modulus = 0 ↔ _
  rw [← hcast, ZMod.natCast_eq_zero_iff]
  exact (Nat.dvd_iff_mod_eq_zero).symm

private theorem gramComponentRows_typedRow_eq
    (modulus : ℕ) (hpositive : 0 < modulus)
    (rows : List (List ℕ))
    (index : Fin rows.length)
    (coefficients : Fin rows.length → ZMod modulus) :
    (∑ column : Fin rows.length,
      (((gramComponentRows modulus rows)[index.val]?.getD
          [])[column.val]?.getD 0 : ZMod modulus) *
        coefficients column) =
    (∑ column : Fin rows.length,
      ((rows[index.val]?.getD [])[column.val]?.getD 0 :
        ZMod modulus) * coefficients column) := by
  apply Finset.sum_congr rfl
  intro column _
  rw [gramComponentRows_read modulus hpositive rows
    index.val column.val]
  simp only [ZMod.natCast_mod]

/-- A canonical numeric coefficient word solves the actual sparse
Smith input exactly when the original typed Gram map annihilates it. -/
theorem gramHomogeneousSystem_solution_iff_gramKernel
    (modulus : ℕ) (hpositive : 0 < modulus)
    (rows : List (List ℕ))
    (hshape : ∀ row ∈ rows,
      row.length = rows.length)
    (coefficients : Fin rows.length → ZMod modulus) :
    SystemSolution modulus
      (gramHomogeneousSystem modulus rows)
      (List.ofFn fun i => (coefficients i).val) ↔
    gramTypedRowHom modulus rows.length rows
      coefficients = 0 := by
  letI : NeZero modulus := ⟨Nat.ne_of_gt hpositive⟩
  have hvalid := gramHomogeneousSystem_valid
    modulus hpositive rows hshape
  have hlabels :
      (List.ofFn fun i : Fin rows.length =>
        (coefficients i).val).length = rows.length := by simp
  have hcanonical : ∀ value ∈
      (List.ofFn fun i : Fin rows.length =>
        (coefficients i).val), value < modulus := by
    intro value hvalue
    obtain ⟨index, rfl⟩ := List.mem_ofFn.mp hvalue
    exact ZMod.val_lt _
  constructor
  · intro hsolution
    funext index
    have hindex : index.val <
        (gramComponentRows modulus rows).length := by
      simp [gramComponentRows]
    have hsource :
        (((gramComponentRows modulus rows)[index.val]).mapIdx
          fun column entry => (column, entry), 0) ∈
          (gramHomogeneousSystem modulus rows).2 := by
      change _ ∈ (gramComponentRows modulus rows).map
        (fun row => (row.mapIdx
          fun column entry => (column, entry), 0))
      exact List.mem_map.mpr
        ⟨(gramComponentRows modulus rows)[index.val],
          List.getElem_mem hindex, rfl⟩
    have hrow := hsolution.2.2.2 _ hsource
    have hrowlength :
        ((gramComponentRows modulus rows)[index.val]).length =
          rows.length := by
      simp [gramComponentRows,
        hshape rows[index.val]
          (List.getElem_mem index.isLt)]
    have hzero := (sparseGramRow_zero_iff
      modulus rows.length
      ((gramComponentRows modulus rows)[index.val])
      hrowlength coefficients).mp hrow
    have hsum :
        (∑ column : Fin rows.length,
          (((gramComponentRows modulus rows)[index.val]?.getD
              [])[column.val]?.getD 0 : ZMod modulus) *
            coefficients column) = 0 := by
      simpa [List.getElem?_eq_getElem hindex] using hzero
    rw [gramComponentRows_typedRow_eq
      modulus hpositive rows index coefficients] at hsum
    simpa [gramTypedRowHom] using hsum
  · intro hzero
    refine ⟨hvalid, hlabels, hcanonical, ?_⟩
    intro equation hequation
    obtain ⟨row, hrow, rfl⟩ :=
      List.mem_map.mp hequation
    obtain ⟨source, hsource, rfl⟩ :=
      List.mem_map.mp hrow
    have hrowlength :
        (source.map fun value => value % modulus).length =
          rows.length := by
      simpa using hshape source hsource
    apply (sparseGramRow_zero_iff
      modulus rows.length
      (source.map fun value => value % modulus)
      hrowlength coefficients).mpr
    obtain ⟨index, rfl⟩ := List.mem_iff_get.mp hsource
    have hentry := congrFun hzero index
    have hsum :
        (∑ column : Fin rows.length,
          (((gramComponentRows modulus rows)[index.val]?.getD
              [])[column.val]?.getD 0 : ZMod modulus) *
            coefficients column) = 0 := by
      rw [gramComponentRows_typedRow_eq
        modulus hpositive rows index coefficients]
      simpa [gramTypedRowHom] using hentry
    simpa [gramComponentRows,
      List.getElem?_eq_getElem index.isLt] using hsum

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
