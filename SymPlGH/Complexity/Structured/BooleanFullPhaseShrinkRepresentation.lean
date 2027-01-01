module

public import SymPlGH.Complexity.Structured.BooleanFullPhasePacketReindex
public import SymPlGH.Complexity.Structured.BooleanFullPhaseAlternatingStep

/-!
# Semantic preservation by a physical full-phase pivot

The row and phase tables emitted by a selected physical shrink still
represent the same abstract mod-four quadratic phase on the residual
vectors. These statements use a family of represented vectors, not a
claim that the family is a basis or that the coordinate change is
bijective. Such coordinate facts are separate obligations for a sum
recurrence.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Core
open LinearMap (BilinForm)

/-- The hyperbolic pairing formula only needs the two pivot diagonal
entries to vanish; global alternation of the ambient form is not
needed when a previous diagonal pivot has already changed the
represented subspace. -/
private theorem localAlternatingPairRemainder_pairing
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (C : BilinForm (ZMod 2) V)
    (Q : BooleanModFourQuadratic C)
    (u v x y : V)
    (huu : C u u = 0)
    (hvv : C v v = 0)
    (huv : C u v = 1) :
    C (alternatingPairRemainder C u v x)
      (alternatingPairRemainder C u v y) =
        C x y + C x v * C u y +
          C x u * C v y := by
  have hvu : C v u = 1 := by
    rw [← Q.polar_symmetric u v]
    exact huv
  simp [alternatingPairRemainder, alternatingPairPart,
    huu, hvv, huv, hvu]
  simp only [sub_eq_add_neg, ZMod.neg_eq_self_mod_two]
  ring_nf
  simp [show (2 : ZMod 2) = 0 by decide]

private theorem representedPhaseTag_even
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {n : ℕ}
    (C : BilinForm (ZMod 2) V)
    (Q : BooleanModFourQuadratic C)
    (basis : Fin n → V)
    (phases : Fin n → Fin 4)
    (hPhases : ∀ i,
      ((phases i).val : ZMod 4) = Q (basis i))
    (i : Fin n)
    (hii : C (basis i) (basis i) = 0) :
    oddPhaseBit (phases i) = false := by
  have hbit : boolToF2 (oddPhaseBit (phases i)) = 0 := by
    rw [boolToF2_oddPhaseBit,
      ← phaseParity_fin4 (phases i),
      hPhases i,
      ← Q.polar_diagonal (basis i)]
    exact hii
  cases h : oddPhaseBit (phases i) <;>
    simp_all

/-- The physical pair-cell formula needs only zero diagonal on the
two selected pivot vectors. -/
theorem booleanFullPivotPair_local_sound
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {n : ℕ}
    (C : BilinForm (ZMod 2) V)
    (Q : BooleanModFourQuadratic C)
    (basis : Fin n → V)
    (matrix : Fin n → Fin n → Bool)
    (phases : Fin n → Fin 4)
    (hMatrix : ∀ i j,
      boolToF2 (matrix i j) = C (basis i) (basis j))
    (hPhases : ∀ i,
      ((phases i).val : ZMod 4) = Q (basis i))
    (p r i j : Fin n)
    (hpp : C (basis p) (basis p) = 0)
    (hrr : C (basis r) (basis r) = 0)
    (hpivot : C (basis p) (basis r) = 1) :
    boolToF2
      (booleanFullPivotPair
        (((p.val, r.val), booleanMatrixOfFn matrix),
          List.ofFn phases) (i.val, j.val)) =
      C (alternatingPairRemainder C
          (basis p) (basis r) (basis i))
        (alternatingPairRemainder C
          (basis p) (basis r) (basis j)) := by
  rw [booleanFullPivotPair_even
    (p.val, r.val) (booleanMatrixOfFn matrix)
      (List.ofFn phases)
      (by simpa using (representedPhaseTag_even
        C Q basis phases hPhases p hpp))
      (by simpa using (representedPhaseTag_even
        C Q basis phases hPhases r hrr))
      (i.val, j.val)]
  rw [booleanPivotCell_ofFn, boolToF2_pivotEntry]
  simp only [hMatrix]
  exact (localAlternatingPairRemainder_pairing
    C Q (basis p) (basis r) (basis i) (basis j)
      hpp hrr hpivot).symm

/-- A diagonal pivot preserves the exact matrix and unary-phase
representation on the surviving, explicitly changed vectors. -/
theorem booleanFullDiagonalShrink_represents
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {n : ℕ}
    (C : BilinForm (ZMod 2) V)
    (Q : BooleanModFourQuadratic C)
    (basis : Fin n → V)
    (matrix : Fin n → Fin n → Bool)
    (phases : Fin n → Fin 4)
    (hMatrix : ∀ i j,
      boolToF2 (matrix i j) = C (basis i) (basis j))
    (hPhases : ∀ i,
      ((phases i).val : ZMod 4) = Q (basis i))
    (pivot : Fin n)
    (hselected :
      (booleanFullDiagonalShrink
        (booleanMatrixOfFn matrix,
          List.ofFn phases)).1 =
        some (pivot.val, pivot.val))
    (hpivot : C (basis pivot) (basis pivot) = 1) :
    let old : Fin (n - 1) → Fin n := fun i =>
      ((SymPlGH.Encoding.FinRemoval.removeOneEquivOfIndex
        pivot).symm i).val
    let residual : Fin (n - 1) → V := fun i =>
      diagonalPivotRemainder C (basis pivot) (basis (old i))
    let nextMatrix : Fin (n - 1) → Fin (n - 1) → Bool :=
      fun i j => booleanFullDiagonalCell
        ((pivot.val, booleanMatrixOfFn matrix), List.ofFn phases)
          ((old i).val, (old j).val)
    let nextPhases : Fin (n - 1) → Fin 4 :=
      fun i => booleanFullDiagonalUnary
        ((pivot.val, booleanMatrixOfFn matrix), List.ofFn phases)
          (old i).val
    (booleanFullDiagonalShrink
      (booleanMatrixOfFn matrix, List.ofFn phases)).2 =
        (booleanMatrixOfFn nextMatrix, List.ofFn nextPhases) ∧
      (∀ i j,
        boolToF2 (nextMatrix i j) =
          C (residual i) (residual j)) ∧
      (∀ i,
        ((nextPhases i).val : ZMod 4) = Q (residual i)) := by
  dsimp only
  refine ⟨booleanFullDiagonalShrink_ofFn
    matrix phases pivot hselected, ?_, ?_⟩
  · intro i j
    exact booleanFullDiagonalCell_sound
      C Q basis matrix phases hMatrix
        pivot _ _ hpivot
  · intro i
    exact booleanFullDiagonalUnary_sound
      C Q basis matrix phases hMatrix hPhases
        pivot _

/-- A pair pivot preserves exact matrix and unary-phase representation
when the two pivot diagonals vanish. This local condition permits the
pair branch after earlier diagonal pivots in a nonalternating ambient
form. -/
theorem booleanFullPhasePairShrink_represents
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {n : ℕ}
    (C : BilinForm (ZMod 2) V)
    (Q : BooleanModFourQuadratic C)
    (basis : Fin n → V)
    (matrix : Fin n → Fin n → Bool)
    (phases : Fin n → Fin 4)
    (hMatrix : ∀ i j,
      boolToF2 (matrix i j) = C (basis i) (basis j))
    (hPhases : ∀ i,
      ((phases i).val : ZMod 4) = Q (basis i))
    (first second : Fin n)
    (hfirst : C (basis first) (basis first) = 0)
    (hsecond : C (basis second) (basis second) = 0)
    (hdistinct : first ≠ second)
    (hselected :
      (booleanFullPhasePairShrink
        (booleanMatrixOfFn matrix,
          List.ofFn phases)).1 =
        some (first.val, second.val))
    (hpivot : C (basis first) (basis second) = 1) :
    let old : Fin (n - 2) → Fin n := fun i =>
      ((SymPlGH.Encoding.FinRemoval.removeTwoEquivOfDistinct
        first second hdistinct).symm i).val
    let residual : Fin (n - 2) → V := fun i =>
      alternatingPairRemainder C
        (basis first) (basis second) (basis (old i))
    let nextMatrix : Fin (n - 2) → Fin (n - 2) → Bool :=
      fun i j => booleanFullPivotPair
        (((first.val, second.val), booleanMatrixOfFn matrix),
          List.ofFn phases)
          ((old i).val, (old j).val)
    let nextPhases : Fin (n - 2) → Fin 4 :=
      fun i => booleanFullPivotUnary
        (((first.val, second.val), booleanMatrixOfFn matrix),
          List.ofFn phases)
          (old i).val
    (booleanFullPhasePairShrink
      (booleanMatrixOfFn matrix, List.ofFn phases)).2 =
        (booleanMatrixOfFn nextMatrix, List.ofFn nextPhases) ∧
      (∀ i j,
        boolToF2 (nextMatrix i j) =
          C (residual i) (residual j)) ∧
      (∀ i,
        ((nextPhases i).val : ZMod 4) = Q (residual i)) := by
  dsimp only
  refine ⟨booleanFullPhasePairShrink_ofFn
    matrix phases first second hdistinct hselected, ?_, ?_⟩
  · intro i j
    exact booleanFullPivotPair_local_sound
      C Q basis matrix phases hMatrix hPhases
        first second _ _ hfirst hsecond hpivot
  · intro i
    exact booleanFullPivotUnary_sound
      C C Q basis matrix phases hMatrix hPhases
        first second _ rfl rfl hpivot

end SymPlGH.Complexity.Structured
