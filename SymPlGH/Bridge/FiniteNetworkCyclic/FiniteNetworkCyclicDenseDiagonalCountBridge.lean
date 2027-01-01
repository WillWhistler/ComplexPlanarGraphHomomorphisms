module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicDiagonalAffineCount
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithReplayCardTransport
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDenseTraceDiagonalCountProgram
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithColumnNumericComparison

/-!
# Canonical numeric diagonal solutions as cyclic-ring fibres

The paid diagonal count is a cardinality of a fibre in a finite
cyclic-ring coordinate power. The checked dense solver states its
semantics with canonical numeric label words. These equivalences
identify the two carriers without enumerating either one.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open scoped Classical

/-- Canonical numeric words and cyclic-ring coordinate vectors are
the same finite carrier. -/
def canonicalWordRingEquiv
    (modulus count : ℕ) [NeZero modulus] :
    CanonicalLabelWord modulus count ≃
      (Fin count → ZMod modulus) :=
  (canonicalLabelWordEquiv modulus count).symm.trans
    (canonicalVectorRingEquiv modulus count)

/-- The ring equivalence of canonical words reads each coordinate as a residue. -/
theorem canonicalWordRingEquiv_coord
    (modulus count : ℕ) [NeZero modulus]
    (word : CanonicalLabelWord modulus count)
    (i : Fin count) :
    canonicalWordRingEquiv modulus count word i =
      ((word.val[i.val]?.getD 0 : ℕ) : ZMod modulus) :=
  canonicalVectorRingEquiv_coord word i

/-- Reading the canonical residues of the cyclic-ring vector prints
the original physical word exactly. -/
theorem canonicalWordRingEquiv_print
    (modulus count : ℕ) [NeZero modulus]
    (word : CanonicalLabelWord modulus count) :
    List.ofFn (fun i : Fin count =>
      (canonicalWordRingEquiv modulus count word i).val) =
        word.val := by
  apply List.ext_getElem
  · simp [word.property.1]
  · intro index hleft hright
    let i : Fin count := ⟨index, by simpa using hleft⟩
    have hbound : word.val[index] < modulus :=
      word.property.2 _ (List.getElem_mem hright)
    simp [canonicalWordRingEquiv_coord,
      List.getElem?_eq_getElem hright,
      Nat.mod_eq_of_lt hbound]

/-- The physical canonical word predicate and its typed cyclic-ring
vector form have equivalent finite solution carriers. -/
noncomputable def canonicalWordRingSolutionEquiv
    (modulus count : ℕ) [NeZero modulus]
    (predicate : List ℕ → Prop) :
    {word : CanonicalLabelWord modulus count //
      predicate word.val} ≃
    {coordinates : Fin count → ZMod modulus //
      predicate (List.ofFn fun i =>
        (coordinates i).val)} := by
  let E := canonicalWordRingEquiv modulus count
  refine {
    toFun := fun word =>
      ⟨E word.val, by
        rw [canonicalWordRingEquiv_print]
        exact word.property⟩
    invFun := fun coordinates =>
      ⟨E.symm coordinates.val, by
        have hprint := canonicalWordRingEquiv_print
          modulus count (E.symm coordinates.val)
        rw [E.apply_symm_apply] at hprint
        rw [← hprint]
        exact coordinates.property⟩
    left_inv := ?_
    right_inv := ?_
  }
  · intro word
    apply Subtype.ext
    exact E.symm_apply_apply word.val
  · intro coordinates
    apply Subtype.ext
    exact E.apply_symm_apply coordinates.val

private theorem diagonalEquation_numeric_iff_ring
    (modulus count : ℕ) [NeZero modulus]
    (equations : List (Fin modulus × Fin modulus))
    (hlen : equations.length = count)
    (word : CanonicalLabelWord modulus count)
    (i : Fin count) :
    (equations[i.val].1.val *
      (word.val[i.val]?.getD 0)) % modulus =
        equations[i.val].2.val ↔
      ((equations[i.val].1.val : ℕ) : ZMod modulus) *
        canonicalWordRingEquiv modulus count word i =
          ((equations[i.val].2.val : ℕ) : ZMod modulus) := by
  have hindex : i.val < equations.length := by
    rw [hlen]
    exact i.isLt
  rw [canonicalWordRingEquiv_coord]
  rw [← Nat.cast_mul]
  rw [ZMod.natCast_eq_natCast_iff']
  rw [Nat.mod_eq_of_lt equations[i.val].2.isLt]

/-- The same equivalence when a separately declared variable count
has been proved equal to the physical equation-list length. -/
theorem diagonalListSolution_iff_ring_of_length
    (modulus count : ℕ) [NeZero modulus]
    (equations : List (Fin modulus × Fin modulus))
    (hlen : equations.length = count)
    (word : CanonicalLabelWord modulus count) :
    DiagonalListSolution modulus equations word.val ↔
      ∀ i : Fin count,
        ((equations[i.val].1.val : ℕ) : ZMod modulus) *
          canonicalWordRingEquiv modulus count word i =
          ((equations[i.val].2.val : ℕ) : ZMod modulus) := by
  constructor
  · intro h i
    let j : Fin equations.length := Fin.cast hlen.symm i
    have hcoord := h.2.2 j
    exact (diagonalEquation_numeric_iff_ring
      modulus count equations hlen word i).mp
        (by simpa [j] using hcoord)
  · intro h
    refine ⟨word.property.1.trans hlen.symm,
      word.property.2, ?_⟩
    intro j
    let i : Fin count := Fin.cast hlen j
    have hcoord := (diagonalEquation_numeric_iff_ring
      modulus count equations hlen word i).mpr (h i)
    simpa [i] using hcoord

/-- On a valid, consistent physical Smith diagonal, every canonical
numeric dense solution is exactly one cyclic-ring vector in the
affine coordinate fibre. -/
theorem denseDiagonalSolution_iff_ring
    (modulus : ℕ) [NeZero modulus]
    (system : DenseSystemWord)
    (hvalid : DenseSystemValid modulus system)
    (hprofile : DenseDiagonalProfile system)
    (htail : DenseDiagonalZeroTail system)
    (word : CanonicalLabelWord modulus system.1) :
    DenseSystemSolution modulus system word.val ↔
      ∀ i : Fin system.1,
        (denseNumericDiagonal system i : ZMod modulus) *
          canonicalWordRingEquiv modulus system.1 word i =
          ((denseDiagonalEquationAt modulus hvalid.1
            system i).2.val : ZMod modulus) := by
  let equations :=
    denseDiagonalEquations modulus hvalid.1 system
  have hlen : equations.length = system.1 :=
    denseDiagonalEquations_length modulus hvalid.1 system
  have hscalar := diagonalListSolution_iff_ring_of_length
    modulus system.1 equations hlen word
  have hcoord (i : Fin system.1) :
      (((equations[i.val].1.val : ℕ) : ZMod modulus) *
        canonicalWordRingEquiv modulus system.1 word i =
          ((equations[i.val].2.val : ℕ) : ZMod modulus)) ↔
      ((denseNumericDiagonal system i : ZMod modulus) *
        canonicalWordRingEquiv modulus system.1 word i =
          ((denseDiagonalEquationAt modulus hvalid.1
            system i).2.val : ZMod modulus)) := by
    have heq : equations[i.val] =
        denseDiagonalEquationAt modulus hvalid.1 system i := by
      simp [equations, denseDiagonalEquations]
    rw [heq, denseNumericDiagonal_eq_equationAt
      modulus system hvalid i]
  rw [denseDiagonal_solution_iff modulus system
    hvalid hprofile word.val]
  simp only [htail, true_and]
  exact hscalar.trans (forall_congr' hcoord)

/-- The canonical numeric solution set and the cyclic-ring affine
fibre have exactly the same finite cardinality. -/
theorem denseDiagonalSolution_card_eq_ringFiber
    (modulus : ℕ) [NeZero modulus]
    (system : DenseSystemWord)
    (hvalid : DenseSystemValid modulus system)
    (hprofile : DenseDiagonalProfile system)
    (htail : DenseDiagonalZeroTail system) :
    Nat.card {word : CanonicalLabelWord modulus system.1 //
      DenseSystemSolution modulus system word.val} =
      Fintype.card
        {coordinates : Fin system.1 → ZMod modulus //
          ∀ i, (denseNumericDiagonal system i : ZMod modulus) *
            coordinates i =
              ((denseDiagonalEquationAt modulus hvalid.1
                system i).2.val : ZMod modulus)} := by
  classical
  letI : Fintype (CanonicalLabelWord modulus system.1) :=
    Fintype.ofEquiv (Fin system.1 → Fin modulus)
      (canonicalLabelWordEquiv modulus system.1)
  let E := canonicalWordRingEquiv modulus system.1
  let P : CanonicalLabelWord modulus system.1 → Prop :=
    fun word => DenseSystemSolution modulus system word.val
  let Q : (Fin system.1 → ZMod modulus) → Prop :=
    fun coordinates => ∀ i,
      (denseNumericDiagonal system i : ZMod modulus) *
        coordinates i =
          ((denseDiagonalEquationAt modulus hvalid.1
            system i).2.val : ZMod modulus)
  have hiff (word : CanonicalLabelWord modulus system.1) :
      P word ↔ Q (E word) :=
    denseDiagonalSolution_iff_ring modulus system
      hvalid hprofile htail word
  let solutionEquiv : {word // P word} ≃
      {coordinates // Q coordinates} := {
    toFun := fun word => ⟨E word.val,
      (hiff word.val).mp word.property⟩
    invFun := fun coordinates =>
      ⟨E.symm coordinates.val,
        (hiff (E.symm coordinates.val)).mpr (by
          simpa using coordinates.property)⟩
    left_inv := by
      intro word
      apply Subtype.ext
      exact E.symm_apply_apply word.val
    right_inv := by
      intro coordinates
      apply Subtype.ext
      exact E.apply_symm_apply coordinates.val
  }
  simpa only [P, Q, Nat.card_eq_fintype_card] using
    (Fintype.card_congr solutionEquiv)

/-- For a consistent physical Smith diagonal, the standard-TM2
scalar-kernel product is exactly its number of canonical numeric
solutions, even when row operations made the right-hand sides
nonzero. -/
theorem diagonalKernelCountProgram_dense_exact_of_solution
    (modulus : ℕ) [NeZero modulus]
    (system : DenseSystemWord)
    (hvalid : DenseSystemValid modulus system)
    (hprofile : DenseDiagonalProfile system)
    (htail : DenseDiagonalZeroTail system)
    (witness : CanonicalLabelWord modulus system.1)
    (hwitness : DenseSystemSolution modulus system
      witness.val) :
    (diagonalKernelCountProgram modulus).run
      (List.ofFn (denseNumericDiagonal system)) =
    Nat.card {word : CanonicalLabelWord modulus system.1 //
      DenseSystemSolution modulus system word.val} := by
  have hsolution :=
    (denseDiagonalSolution_iff_ring modulus system
      hvalid hprofile htail witness).mp hwitness
  have hcount := diagonalKernelCountProgram_affine_exact
    modulus system.1 (denseNumericDiagonal system)
      (denseNumericDiagonal_lt_of_valid modulus system hvalid)
      (fun i => ((denseDiagonalEquationAt modulus hvalid.1
        system i).2.val : ZMod modulus))
      (canonicalWordRingEquiv modulus system.1 witness)
      hsolution
  exact hcount.trans
    (denseDiagonalSolution_card_eq_ringFiber
      modulus system hvalid hprofile htail).symm

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
