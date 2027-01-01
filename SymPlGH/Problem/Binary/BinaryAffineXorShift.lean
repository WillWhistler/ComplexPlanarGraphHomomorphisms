module

public import SymPlGH.Problem.Binary.BinaryAffineLinearSupport

/-!
# Affine class invariance under a Boolean input shift

A fixed XOR shift translates the right hand side of each support row
and the constant of each affine phase term. Applying the same shift
twice recovers the original ordered signature.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open SymPlGH.Statement SymPlGH.Core

noncomputable section

private theorem affineRowEval_xor {n : ℕ} (row : Fin n → ZMod 2)
    (x y : Fin n → Fin 2) :
    binaryAffineRowEval row (binaryXor x y) = binaryAffineRowEval row x + binaryAffineRowEval row y := by
  simp only [binaryAffineRowEval_eq_coefficientLinear, binaryWordBits_xor, map_add]

private theorem affineSupport_xor {n : ℕ}
    (rows : List ((Fin n → ZMod 2) × ZMod 2)) (x mask : Fin n → Fin 2) :
    BinaryAffineSupport rows (binaryXor x mask) ↔
      BinaryAffineSupport (rows.map fun row => (row.1, row.2 - binaryAffineRowEval row.1 mask)) x := by
  constructor
  · intro supported row member
    obtain ⟨original, present, rfl⟩ := List.mem_map.mp member
    have eval := supported original present
    rw [affineRowEval_xor] at eval
    exact eq_sub_of_add_eq eval
  · intro supported row member
    have eval : binaryAffineRowEval row.1 x = row.2 - binaryAffineRowEval row.1 mask :=
      supported _ (List.mem_map.mpr ⟨row, member, rfl⟩)
    rw [affineRowEval_xor, eval, sub_add_cancel]

private theorem rawExponent_cons {n : ℕ} (term : AffineParityCoefficientTerm n)
    (terms : List (AffineParityCoefficientTerm n)) (x : Fin n → ZMod 2) :
    affineCoefficientRawExponent (term :: terms) x =
      z4OfF2 (affineCoefficientLinear term.coeff x + term.offset) +
        affineCoefficientRawExponent terms x := by
  simp [affineCoefficientRawExponent, Fin.sum_univ_succ]

private theorem rawExponent_translateTerms {n : ℕ}
    (terms : List (AffineParityCoefficientTerm n)) (x mask : Fin n → ZMod 2) :
    affineCoefficientRawExponent (terms.map fun term =>
      { term with offset := affineCoefficientLinear term.coeff mask + term.offset }) x =
      affineCoefficientRawExponent terms (x + mask) := by
  induction terms with
  | nil => simp [affineCoefficientRawExponent]
  | cons term terms induction =>
    rw [List.map_cons, rawExponent_cons, rawExponent_cons, induction, map_add, add_assoc]

/-- The finite coefficient-row affine witness is preserved by any
fixed coordinatewise Boolean translation. -/
theorem IsCFGWBinaryAffine.xorShift {K : Type} [Field K] (ι : K)
    (g : Statement.Signature K 2) (affine : IsCFGWBinaryAffine ι g) (mask : Fin g.arity → Fin 2) :
    IsCFGWBinaryAffine ι (binaryXorShiftSignature g mask) := by
  obtain ⟨scalar, rows, terms, value⟩ := affine
  let shiftedRows := rows.map fun row => (row.1, row.2 - binaryAffineRowEval row.1 mask)
  let shiftedTerms := terms.map fun term =>
    { term with offset := affineCoefficientLinear term.coeff (binaryWordBits mask) + term.offset }
  refine ⟨scalar, shiftedRows, shiftedTerms, ?_⟩
  intro x
  change Fin g.arity → Fin 2 at x
  change g.table (binaryXor x mask) = _
  rw [value]
  rw [affineSupport_xor rows x mask, binaryWordBits_xor]
  rw [← rawExponent_translateTerms terms (binaryWordBits x) (binaryWordBits mask)]
  rfl

/-- Shifting a binary signature by the same mask twice recovers it. -/
@[simp] theorem binaryXorShiftSignature_twice {K : Type} (g : Statement.Signature K 2)
    (mask : Fin g.arity → Fin 2) :
    binaryXorShiftSignature (binaryXorShiftSignature g mask) mask = g := by
  cases g
  simp [binaryXorShiftSignature, binaryXor_right_self]

/-- A Boolean translation preserves membership and nonmembership in
Cai–Fu's affine signature class. -/
theorem isCFGWBinaryAffine_xorShift_iff {K : Type} [Field K] (ι : K)
    (g : Statement.Signature K 2) (mask : Fin g.arity → Fin 2) :
    IsCFGWBinaryAffine ι (binaryXorShiftSignature g mask) ↔ IsCFGWBinaryAffine ι g := by
  constructor
  · intro affine
    simpa only [binaryXorShiftSignature_twice] using
      affine.xorShift ι (binaryXorShiftSignature g mask) mask
  · intro affine
    exact affine.xorShift ι g mask

/-- A fixed translation of the source words translates the affine
support equations by the corresponding row values. -/
theorem IsBinaryAffineSupport.xorShift {K : Type} [Field K]
    (f : Statement.Signature K 2) (affine : IsBinaryAffineSupport f) (mask : Fin f.arity → Fin 2) :
    IsBinaryAffineSupport (binaryXorShiftSignature f mask) := by
  obtain ⟨rows, exactRows⟩ := affine
  refine ⟨rows.map (fun row => (row.1, row.2 - binaryAffineRowEval row.1 mask)), fun word => ?_⟩
  exact (exactRows (binaryXor word mask)).trans (affineSupport_xor rows word mask)

/-- Affine support is invariant under a fixed shift of source words. -/
theorem isBinaryAffineSupport_xorShift_iff {K : Type} [Field K]
    (f : Statement.Signature K 2) (mask : Fin f.arity → Fin 2) :
    IsBinaryAffineSupport (binaryXorShiftSignature f mask) ↔ IsBinaryAffineSupport f := by
  constructor
  · intro shifted
    simpa only [binaryXorShiftSignature_twice] using
      shifted.xorShift (binaryXorShiftSignature f mask) mask
  · intro affine
    exact affine.xorShift f mask

/-- A nonempty Boolean support closed under triple XOR is affine.
Shifting any supported point to zero makes the support XOR-closed. -/
theorem IsBinaryAffineSupport.of_tripleXor {K : Type} [Field K] (f : Statement.Signature K 2)
    (nonempty : ∃ x, f.table x ≠ 0)
    (closed : ∀ x y z, f.table x ≠ 0 → f.table y ≠ 0 → f.table z ≠ 0 →
      f.table (binaryXor (binaryXor x y) z) ≠ 0) : IsBinaryAffineSupport f := by
  obtain ⟨anchor, supported⟩ := nonempty
  let shifted := binaryXorShiftSignature f anchor
  have vacuum : shifted.table (fun _ => 0) ≠ 0 := by
    change f.table (binaryXor (fun _ => 0) anchor) ≠ 0
    rwa [binaryXor_zero_left]
  apply (isBinaryAffineSupport_xorShift_iff f anchor).mp
  apply IsBinaryAffineSupport.of_vacuum_xor shifted vacuum
  intro x y xIn yIn
  change Fin f.arity → Fin 2 at x y
  have translated := closed (binaryXor x anchor) (binaryXor y anchor) anchor xIn yIn supported
  have word : binaryXor (binaryXor (binaryXor x anchor) (binaryXor y anchor)) anchor =
      binaryXor (binaryXor x y) anchor := by
    calc
      _ = binaryXor (binaryXor x y) (binaryXor anchor (binaryXor anchor anchor)) := by
        funext i
        simp only [binaryXor]
        ac_rfl
      _ = _ := by rw [binaryXor_self_zero, binaryXor_zero_right]
  change f.table (binaryXor (binaryXor x y) anchor) ≠ 0
  rwa [word] at translated

/-- A nonaffine nonempty support has the three-word obstruction
used in the zero-vacuum Boolean tableau. -/
theorem exists_tripleXor_witness_of_nonaffineSupport {K : Type} [Field K]
    (f : Statement.Signature K 2) (nonempty : ∃ x, f.table x ≠ 0) (nonaffine : ¬ IsBinaryAffineSupport f) :
    ∃ a b c, f.table a ≠ 0 ∧ f.table b ≠ 0 ∧ f.table c ≠ 0 ∧
      f.table (binaryXor (binaryXor a b) c) = 0 := by
  by_contra! closed
  exact nonaffine (IsBinaryAffineSupport.of_tripleXor f nonempty closed)

/-- A constant divisor changes only the scalar of an affine
signature. This includes the zero result when the divisor is zero. -/
theorem IsCFGWBinaryAffine.divide {K : Type} [Field K] (ι : K)
    (g : Statement.Signature K 2) (affine : IsCFGWBinaryAffine ι g) (scale : K) :
    IsCFGWBinaryAffine ι ⟨g.arity, fun x => g.table x / scale⟩ := by
  obtain ⟨scalar, rows, terms, exactTable⟩ := affine
  refine ⟨scalar / scale, rows, terms, fun x => ?_⟩
  change g.table x / scale = _
  rw [exactTable]
  split_ifs
  · ring
  · simp

end

end SymPlGH.GHStatement
