module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuDoubleOnePairChordValue

/-!
# Parity masks through a paid pair chord

For iteration, a later pair chord must be eliminated while earlier
ones may already have changed the parity target at each left row.
This file proves the pointwise mask transport without assuming any
right-table identity or a virtual signature in the fixed palette.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped BigOperators

private theorem caiFuParityOdd_complement
    {F : Type} [Field F] (weight : ℕ) :
    (if (weight + 1) % 2 = 0 then (1 : F) else 0) =
      1 - (if weight % 2 = 0 then (1 : F) else 0) := by
  by_cases h : weight % 2 = 0
  · have hs : (weight + 1) % 2 ≠ 0 := by omega
    simp [h, hs]
  · have hs : (weight + 1) % 2 = 0 := by omega
    simp [h, hs]

/-- An independent Boolean target for the even-parity row reader. -/
def caiFuParityRowWithMask
    {F : Type} [Field F] {e : ℕ}
    (mask : Bool) (bits : Fin e → Fin 2) (row : Row e) : F :=
  if mask then 1 - caiFuEvenParityRowValue bits row
  else caiFuEvenParityRowValue bits row

/-- A pair chord changes an endpoint's even-parity row factor to
its complement, with no division or assumption on the field's
characteristic. -/
theorem caiFuPairChord_endpoint_complement
    {F : Type} [Field F]
    (base : RawCode) (sites : PairChordSelectedRows base)
    (old : Fin base.edgeCount → Fin 2)
    (row : Fin base.left.length)
    (hendpoint : row = sites.firstRow ∨ row = sites.secondRow) :
    caiFuEvenParityRowValue (F := F)
      (caiFuPairChordAssignmentEquiv base (old, fun _ => 1))
      (sites.rawCode.left[row.val]'(by
        simpa only [sites.rawCode_left_length] using row.isLt)) =
      1 - caiFuEvenParityRowValue old (base.left.get row) := by
  rw [caiFuPairChordLeftRow_value_one]
  rcases hendpoint with hfirst | hsecond
  · subst row
    have hne := sites.differentRows
    simp only [ite_true, ite_eq_right hne, Nat.add_zero]
    unfold caiFuEvenParityRowValue
    exact caiFuParityOdd_complement _
  · subst row
    have hne := sites.differentRows.symm
    simp only [ite_eq_right hne, ite_true, Nat.zero_add]
    unfold caiFuEvenParityRowValue
    exact caiFuParityOdd_complement _

/-- The same chord preserves every unselected left parity factor. -/
theorem caiFuPairChord_otherRow_evenValue
    {F : Type} [Field F]
    (base : RawCode) (sites : PairChordSelectedRows base)
    (old : Fin base.edgeCount → Fin 2)
    (row : Fin base.left.length)
    (hfirst : row ≠ sites.firstRow)
    (hsecond : row ≠ sites.secondRow) :
    caiFuEvenParityRowValue (F := F)
      (caiFuPairChordAssignmentEquiv base (old, fun _ => 1))
      (sites.rawCode.left[row.val]'(by
        simpa only [sites.rawCode_left_length] using row.isLt)) =
      caiFuEvenParityRowValue old (base.left.get row) := by
  rw [caiFuPairChordLeftRow_value_one]
  simp only [ite_eq_right hfirst, ite_eq_right hsecond, Nat.add_zero]
  rfl

/-- Toggle the parity target at exactly the two distinct left rows
joined by one binary pair chord. -/
def caiFuPairChordToggleMask
    (base : RawCode) (sites : PairChordSelectedRows base)
    (mask : Fin base.left.length → Bool) :
    Fin base.left.length → Bool :=
  fun row => if row = sites.firstRow ∨ row = sites.secondRow
    then !mask row else mask row

/-- Forced-one fresh bits update an arbitrary left parity mask by
the two selected endpoint toggles, pointwise on every physical row. -/
theorem caiFuPairChord_maskedRow_one
    {F : Type} [Field F]
    (base : RawCode) (sites : PairChordSelectedRows base)
    (mask : Fin base.left.length → Bool)
    (old : Fin base.edgeCount → Fin 2)
    (row : Fin base.left.length) :
    caiFuParityRowWithMask (F := F) (mask row)
      (caiFuPairChordAssignmentEquiv base (old, fun _ => 1))
      (sites.rawCode.left[row.val]'(by
        simpa only [sites.rawCode_left_length] using row.isLt)) =
    caiFuParityRowWithMask (caiFuPairChordToggleMask base sites mask row)
      old (base.left.get row) := by
  by_cases hendpoint : row = sites.firstRow ∨ row = sites.secondRow
  · simp only [caiFuParityRowWithMask]
    rw [caiFuPairChord_endpoint_complement base sites old row hendpoint]
    simp only [caiFuParityRowWithMask, caiFuPairChordToggleMask,
      ite_eq_left hendpoint]
    cases hmask : mask row <;> simp [hmask] <;> ring
  · have hfirst : row ≠ sites.firstRow := by
      intro h; exact hendpoint (Or.inl h)
    have hsecond : row ≠ sites.secondRow := by
      intro h; exact hendpoint (Or.inr h)
    simp only [caiFuParityRowWithMask]
    rw [caiFuPairChord_otherRow_evenValue base sites old row
      hfirst hsecond]
    simp only [caiFuParityRowWithMask,
      caiFuPairChordToggleMask, ite_eq_right hendpoint]

/-- The parity-target product of all left rows. The mask `false`
recovers the ordinary even-parity value. -/
def caiFuMaskedParityLeftProduct
    {F : Type} [Field F]
    (base : RawCode)
    (mask : Fin base.left.length → Bool)
    (bits : Fin base.edgeCount → Fin 2) : F :=
  (List.ofFn fun row : Fin base.left.length =>
    caiFuParityRowWithMask (mask row) bits
      (base.left.get row)).prod

/-- Once both fresh edges are forced to one, an arbitrary parity
target mask is toggled at precisely the chord's two endpoint rows. -/
theorem caiFuPairChord_maskedLeftProduct_one
    {F : Type} [Field F]
    (base : RawCode) (sites : PairChordSelectedRows base)
    (mask : Fin base.left.length → Bool)
    (old : Fin base.edgeCount → Fin 2) :
    (List.ofFn fun row : Fin sites.rawCode.left.length =>
      caiFuParityRowWithMask (F := F)
        (mask (finCongr sites.rawCode_left_length row))
        (caiFuPairChordAssignmentEquiv base (old, fun _ => 1))
        (sites.rawCode.left.get row)).prod =
    caiFuMaskedParityLeftProduct base
      (caiFuPairChordToggleMask base sites mask) old := by
  unfold caiFuMaskedParityLeftProduct
  rw [List.prod_ofFn, List.prod_ofFn]
  let equiv : Fin sites.rawCode.left.length ≃ Fin base.left.length :=
    finCongr sites.rawCode_left_length
  apply Fintype.prod_equiv equiv
  intro row
  convert caiFuPairChord_maskedRow_one base sites mask old
    (equiv row) using 1 <;> rfl

/-- A weighted physical pair chord. `rightWeight` may contain the
entire earlier right-shore product, including previous chord rows;
it is never assumed to arise from a new palette symbol. -/
def caiFuMaskedPairChordWeightedValue
    {F : Type} [Field F]
    (base : RawCode) (sites : PairChordSelectedRows base)
    (mask : Fin base.left.length → Bool)
    (rightWeight : (Fin base.edgeCount → Fin 2) → F)
    (scalar : F) : F :=
  ∑ assignment : Fin (base.edgeCount + 2) → Fin 2,
    (List.ofFn fun row : Fin sites.rawCode.left.length =>
      caiFuParityRowWithMask (F := F)
        (mask (finCongr sites.rawCode_left_length row))
        assignment (sites.rawCode.left.get row)).prod *
    rightWeight (fun edge => assignment (pairChordOldEdge base edge)) *
    (if assignment (pairChordFirstEdge base) = 1 ∧
        assignment (pairChordSecondEdge base) = 1 then scalar else 0)

/-- Eliminate one actual double-one row while preserving an arbitrary
previous right product and an arbitrary incoming left parity mask.
This is the semantic induction step for an ordered sequence of pair
chords; it has no flatness or palette-extension assumption. -/
theorem caiFuMaskedPairChordWeightedValue_eq
    {F : Type} [Field F]
    (base : RawCode) (sites : PairChordSelectedRows base)
    (mask : Fin base.left.length → Bool)
    (rightWeight : (Fin base.edgeCount → Fin 2) → F)
    (scalar : F) :
    caiFuMaskedPairChordWeightedValue base sites mask rightWeight scalar =
      scalar * (∑ old : Fin base.edgeCount → Fin 2,
        caiFuMaskedParityLeftProduct base
          (caiFuPairChordToggleMask base sites mask) old *
        rightWeight old) := by
  let term : (Fin (base.edgeCount + 2) → Fin 2) → F :=
    fun assignment =>
      (List.ofFn fun row : Fin sites.rawCode.left.length =>
        caiFuParityRowWithMask (F := F)
          (mask (finCongr sites.rawCode_left_length row))
          assignment (sites.rawCode.left.get row)).prod *
      rightWeight (fun edge => assignment (pairChordOldEdge base edge)) *
      (if assignment (pairChordFirstEdge base) = 1 ∧
          assignment (pairChordSecondEdge base) = 1 then scalar else 0)
  change (∑ assignment, term assignment) = _
  have hreindex : (∑ assignment, term assignment) =
      ∑ pair : (Fin base.edgeCount → Fin 2) × (Fin 2 → Fin 2),
        term (caiFuPairChordAssignmentEquiv base pair) := by
    exact Fintype.sum_equiv
      (caiFuPairChordAssignmentEquiv base).symm term
      (fun pair => term (caiFuPairChordAssignmentEquiv base pair))
      (by intro assignment; simp)
  rw [hreindex, Fintype.sum_prod_type]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro old _
  rw [Finset.sum_eq_single (fun _ : Fin 2 => (1 : Fin 2))]
  · change term (caiFuPairChordAssignmentEquiv base
        (old, fun _ => 1)) =
        scalar * (caiFuMaskedParityLeftProduct base
          (caiFuPairChordToggleMask base sites mask) old *
          rightWeight old)
    unfold term
    rw [caiFuPairChord_maskedLeftProduct_one base sites mask old]
    simp only [caiFuPairChordAssignmentEquiv_old,
      caiFuPairChordAssignmentEquiv_first,
      caiFuPairChordAssignmentEquiv_second,
      and_self, ↓reduceIte]
    ring
  · intro fresh _ hneq
    have hzero : ¬(fresh 0 = 1 ∧ fresh 1 = 1) := by
      intro h
      apply hneq
      funext i
      fin_cases i
      · exact h.1
      · exact h.2
    unfold term
    simp [caiFuPairChordAssignmentEquiv_first,
      caiFuPairChordAssignmentEquiv_second, hzero]
  · simp

end SymPlGH.Bridge
