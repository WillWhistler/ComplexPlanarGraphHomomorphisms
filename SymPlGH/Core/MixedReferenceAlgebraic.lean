module

public import SymPlGH.Core.Code.CodeDiagramWordCrossingMatrix
public import SymPlGH.Core.GroupedReferenceCopyNaturality
public import SymPlGH.Core.Physical.PhysicalRegularProduct
public import SymPlGH.Core.AlgebraicEntries

/-!
# Algebraic coefficients in the ordered physical references

The fixed code cables only apply the original adjacent exchanges
and COPYs. Each mixed placement therefore stays over the
algebraic numbers in its occupied coordinates.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.HasAlgebraicEntries

open CopyPartition Matrix
open scoped Classical Matrix Kronecker

private theorem algebraic_identity (X : Type) [DecidableEq X] :
    HasAlgebraicEntries (1 : Matrix X X ℂ) := by
  intro x y
  simp only [Matrix.one_apply]
  split
  · exact isAlgebraic_one
  · exact isAlgebraic_zero

/-- An ordered cable only multiplies matrices of individual
occupied atom blocks. -/
theorem orderedCablePassage {A B : Type} [Fintype B] [DecidableEq B]
    {e : Matrix (B × A) (A × B) ℂ} (read : HasAlgebraicEntries e) (m : ℕ) :
    HasAlgebraicEntries (CopyPartition.orderedCablePassage e m) := by
  intro y x
  let seq := List.ofFn (fun i : Fin m => passageBlock e (y.2 i) (x.1 i))
  have compatible (v : Matrix B B ℂ) (mem : v ∈ seq) : HasAlgebraicEntries v := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
    exact read.submatrix (fun z => (z,y.2 i)) (fun z => (x.1 i,z))
  change IsAlgebraic ℚ (seq.prod y.1 x.2)
  have all (xs : List (Matrix B B ℂ)) (terms : ∀ v ∈ xs, HasAlgebraicEntries v) :
      HasAlgebraicEntries xs.prod := by
    induction xs with
    | nil => exact algebraic_identity B
    | cons v xs ih =>
      exact (terms _ (List.mem_cons_self ..)).mul (ih (fun w hw => terms _ (List.mem_cons_of_mem _ hw)))
  exact all seq compatible y.1 x.2

variable {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

omit [Fintype C] [DecidableEq C] in
/-- The algebraic grouped COPY uses the actual middle exchange. -/
theorem groupedReferenceCopy {a : Matrix (A × A) A ℂ} {b : Matrix (B × B) B ℂ}
    {e : Matrix (B × A) (A × B) ℂ} (left : HasAlgebraicEntries a) (right : HasAlgebraicEntries b)
    (cross : HasAlgebraicEntries e) :
    HasAlgebraicEntries (CopyPartition.groupedReferenceCopy a b e) := by
  unfold CopyPartition.groupedReferenceCopy
  exact ((((algebraic_identity A).kronecker cross).submatrix _ _).kronecker
    (algebraic_identity B)).submatrix _ _ |>.mul (left.kronecker right)

omit [DecidableEq A] in
/-- Successive carriers keep both actual exchanges over the
algebraic entries of their original fixed charts. -/
theorem referenceCarrierWordPass {e : Matrix (B × A) (A × B) ℂ} {f : Matrix (C × A) (A × C) ℂ}
    (left : HasAlgebraicEntries e) (right : HasAlgebraicEntries f) :
    HasAlgebraicEntries (CopyPartition.referenceCarrierWordPass e f) := by
  unfold CopyPartition.referenceCarrierWordPass referenceTrailingIdentity
  exact (((algebraic_identity B).kronecker right).submatrix _ _).mul
    ((left.kronecker (algebraic_identity C)).submatrix _ _)

omit [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] in
/-- Each physical permutation is algebraic once its adjacent
exchange is algebraic in the original labelled positions. -/
theorem physicalExchangeRepresentation {n : ℕ}
    {e : Matrix (Fin 2 → A) (Fin 2 → A) ℂ} (read : HasAlgebraicEntries e)
    (square : e * e = 1) (braid : SatisfiesAdjacentBraid e) (p : Equiv.Perm (Fin (n+1))) :
    HasAlgebraicEntries (CopyPartition.physicalExchangeRepresentation e square braid p) := by
  let ρ := CopyPartition.physicalExchangeRepresentation (n := n) e square braid
  let algebraic : Submonoid (Equiv.Perm (Fin (n+1))) :=
    { carrier := {s | HasAlgebraicEntries (ρ s)}
      one_mem' := by
        change HasAlgebraicEntries (ρ 1)
        rw [map_one]
        exact algebraic_identity _
      mul_mem' := by
        intro s t hs ht
        change HasAlgebraicEntries (ρ (s*t))
        rw [map_mul]
        exact HasAlgebraicEntries.mul hs ht }
  have generators : Set.range (adjacentSwap (n := n)) ⊆ algebraic := by
    rintro _ ⟨k,rfl⟩
    change HasAlgebraicEntries (ρ (adjacentSwap k))
    rw [show ρ (adjacentSwap k) = CopyPartition.placedExchange e k from
      physicalExchangeRepresentation_swap e square braid k]
    intro i j
    rw [CopyPartition.placedExchange,localizeMatrix_apply]
    split
    · exact read _ _
    · exact isAlgebraic_zero
  have cover := Submonoid.closure_le.mpr generators
  rw [adjacentSwap_closure] at cover
  exact cover (Submonoid.mem_top p)

omit [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] in
/-- The grouped wire COPY adds no coefficients beyond its
actual exchange and the zero-one interleaved COPY. -/
theorem physicalCableCopy {n : ℕ} {e : Matrix (Fin 2 → A) (Fin 2 → A) ℂ}
    (read : HasAlgebraicEntries e) (square : e * e = 1) (braid : SatisfiesAdjacentBraid e) :
    HasAlgebraicEntries (CopyPartition.physicalCableCopy (n := n) e square braid) := by
  have atom : HasAlgebraicEntries (interleavedCableCopy (C := A) (n+2)) := by
    intro i j
    rw [interleavedCableCopy_apply]
    split
    · exact isAlgebraic_one
    · exact isAlgebraic_zero
  exact ((read.physicalExchangeRepresentation square braid _).mul atom).submatrix _ _

end SymPlGH.HasAlgebraicEntries
