module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicCosetTypedAffineSpan
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.NaturalListProduct

/-!
# Kernel counts from a fixed-modulus diagonal factorization

For a fixed cyclic modulus, each scalar multiplication kernel has a
fixed finite cardinality. A constant table lookup prints that count
from a canonical scalar residue. A framed row machine multiplies the
counts for a supplied diagonal factorization. The factorization of
a printed Smith generator map is an explicit hypothesis; the public
coset validity contract alone does not state one.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open scoped Classical BigOperators

abbrev FiniteNetworkCyclicSmithKernelCount.N := natBitEncoding
open FiniteNetworkCyclicSmithKernelCount
abbrev FiniteNetworkCyclicSmithKernelCount.LN := listBitEncoding N

/-- Cardinality of one fixed-cyclic scalar multiplication kernel. -/
noncomputable def scalarMultiplicationKernelCard
    (modulus : ℕ) [NeZero modulus] (scalar : ℕ) : ℕ :=
  Fintype.card {value : ZMod modulus //
    (scalar : ZMod modulus) * value = 0}

/-- Fixed finite lookup table for every canonical scalar. -/
noncomputable def scalarMultiplicationKernelCardTable
    (modulus : ℕ) [NeZero modulus] : List ℕ :=
  List.ofFn fun scalar : Fin modulus =>
    scalarMultiplicationKernelCard modulus scalar.val

/-- Read the fixed table at a physically encoded scalar residue. -/
noncomputable def scalarMultiplicationKernelCardProgram
    (modulus : ℕ) [NeZero modulus] :
    Program ℕ ℕ N N := by
  let table : Program ℕ (List ℕ) N LN :=
    constant N LN
      (scalarMultiplicationKernelCardTable modulus)
  exact (selectFramedListGetD N 0).comp
    ((Program.identity N).fanout table)

/-- The kernel size program reads the kernel size table. -/
@[simp] theorem scalarMultiplicationKernelCardProgram_run
    (modulus : ℕ) [NeZero modulus] (scalar : ℕ) :
    (scalarMultiplicationKernelCardProgram modulus).run scalar =
      ((scalarMultiplicationKernelCardTable modulus)[scalar]?).getD
        0 := by
  simp [scalarMultiplicationKernelCardProgram]

/-- On reduced scalars the kernel size program returns the kernel size of multiplication. -/
theorem scalarMultiplicationKernelCardProgram_of_lt
    (modulus : ℕ) [NeZero modulus]
    (scalar : ℕ) (hscalar : scalar < modulus) :
    (scalarMultiplicationKernelCardProgram modulus).run scalar =
      scalarMultiplicationKernelCard modulus scalar := by
  rw [scalarMultiplicationKernelCardProgram_run]
  simp [scalarMultiplicationKernelCardTable, hscalar]

/-- Multiply the fixed scalar-kernel counts in a physically framed
diagonal row. The result has polynomial bit length in the row size. -/
noncomputable def diagonalKernelCountProgram
    (modulus : ℕ) [NeZero modulus] :
    Program (List ℕ) ℕ LN N :=
  naturalListProduct.comp
    (mapFramedList
      (scalarMultiplicationKernelCardProgram modulus))

/-- The diagonal kernel count is the product of the kernel sizes. -/
@[simp] theorem diagonalKernelCountProgram_run
    (modulus : ℕ) [NeZero modulus]
    (diagonal : List ℕ) :
    (diagonalKernelCountProgram modulus).run diagonal =
      (diagonal.map fun scalar =>
        (scalarMultiplicationKernelCardProgram modulus).run
          scalar).prod := by
  rfl

/-- A diagonal kernel is the product of its scalar-coordinate
kernels. This equivalence includes zero diagonal entries. -/
def diagonalKernelEquiv
    (modulus count : ℕ) [NeZero modulus]
    (diagonal : Fin count → ℕ) :
    {coefficients : Fin count → ZMod modulus //
      ∀ i, (diagonal i : ZMod modulus) * coefficients i = 0} ≃
      ((i : Fin count) →
        {value : ZMod modulus //
          (diagonal i : ZMod modulus) * value = 0}) where
  toFun coefficients i :=
    ⟨coefficients.val i, coefficients.property i⟩
  invFun coordinates :=
    ⟨fun i => (coordinates i).val,
      fun i => (coordinates i).property⟩
  left_inv := by
    intro coefficients
    apply Subtype.ext
    rfl
  right_inv := by
    intro coordinates
    funext i
    apply Subtype.ext
    rfl

/-- Exact cardinality of the kernel of a supplied diagonal map. -/
theorem diagonalKernel_card_eq_product
    (modulus count : ℕ) [NeZero modulus]
    (diagonal : Fin count → ℕ) :
    Fintype.card
      {coefficients : Fin count → ZMod modulus //
        ∀ i, (diagonal i : ZMod modulus) *
          coefficients i = 0} =
      ∏ i : Fin count,
        scalarMultiplicationKernelCard modulus (diagonal i) := by
  classical
  rw [Fintype.card_congr
    (diagonalKernelEquiv modulus count diagonal),
    Fintype.card_pi]
  rfl

/-- The framed diagonal program counts precisely the typed diagonal
kernel when every source scalar is canonical modulo the fixed
modulus. -/
theorem diagonalKernelCountProgram_ofFn_exact
    (modulus count : ℕ) [NeZero modulus]
    (diagonal : Fin count → ℕ)
    (hcanonical : ∀ i, diagonal i < modulus) :
    (diagonalKernelCountProgram modulus).run
        (List.ofFn diagonal) =
      Fintype.card
        {coefficients : Fin count → ZMod modulus //
          ∀ i, (diagonal i : ZMod modulus) *
            coefficients i = 0} := by
  rw [diagonalKernelCountProgram_run]
  simp only [List.map_ofFn, List.prod_ofFn]
  rw [diagonalKernel_card_eq_product]
  apply Finset.prod_congr rfl
  intro i _
  exact scalarMultiplicationKernelCardProgram_of_lt
    modulus (diagonal i) (hcanonical i)

/-- A supplied standard-TM2 diagonal-word printer followed by the
fixed-modulus count machine. The printer is a resource, not inferred
from a public `CosetValid` proof. -/
noncomputable def cosetKernelCountFromDiagonalProgram
    (modulus : ℕ) [NeZero modulus]
    (diagonalPrinter : Program CosetWord (List ℕ)
      cosetEncoding LN) :
    Program CosetWord ℕ cosetEncoding N :=
  (diagonalKernelCountProgram modulus).comp diagonalPrinter

/-- The coset kernel count is the diagonal kernel count of the printed diagonal. -/
@[simp] theorem cosetKernelCountFromDiagonalProgram_run
    (modulus : ℕ) [NeZero modulus]
    (diagonalPrinter : Program CosetWord (List ℕ)
      cosetEncoding LN)
    (coset : CosetWord) :
    (cosetKernelCountFromDiagonalProgram modulus
      diagonalPrinter).run coset =
      (diagonalKernelCountProgram modulus).run
        (diagonalPrinter.run coset) := rfl

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
