module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPairChordMaskedParity
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuDoubleOneExistingLabel

/-!
# Masked value law for an actual fixed-label pair chord

The generic weighted elimination is instantiated
with the complete physical right shore. Its preexisting rows may
include earlier binary chords; the selected binary label stays in
the original finite palette.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped BigOperators

/-- The current right product on the enlarged physical code is its
old right product times the one new fixed-label double-one factor.
This holds for every assignment, not merely after summation. -/
theorem caiFuDoubleOneExistingLabel_rightProduct_factor
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (base : RawCode) (sites : PairChordSelectedRows base)
    (hvalid : ∀ row ∈ base.right, row.Valid right)
    (scalar : F) (binaryLabel : Fin right.length)
    (htable : right.get binaryLabel =
      caiFuScaledDoubleOneSignature scalar)
    (assignment : Fin (base.edgeCount + 2) → Fin 2) :
    ((caiFuDoubleOnePairChordCode base sites binaryLabel.val).right.map
      (rowValue right assignment)).prod =
    (base.right.map (rowValue right
      (fun edge => assignment (pairChordOldEdge base edge)))).prod *
      (if assignment (pairChordFirstEdge base) = 1 ∧
          assignment (pairChordSecondEdge base) = 1
       then scalar else 0) := by
  obtain ⟨⟨old, fresh⟩, rfl⟩ :=
    (caiFuPairChordAssignmentEquiv base).surjective assignment
  rw [caiFuDoubleOneExistingLabel_rightProduct_eq_fresh
    right base sites hvalid scalar binaryLabel htable]
  simp only [caiFuPairChordAssignmentEquiv_old,
    caiFuPairChordAssignmentEquiv_first,
    caiFuPairChordAssignmentEquiv_second]
  by_cases hforced : fresh 0 = 1 ∧ fresh 1 = 1
  · have hone : fresh = fun _ => (1 : Fin 2) := by
      funext i
      fin_cases i
      · exact hforced.1
      · exact hforced.2
    subst fresh
    rw [caiFuPairChordRightProduct_one right base sites
      hvalid scalar old]
    simp
    ring
  · rw [caiFuPairChordRightProduct_zero right base sites
      scalar old fresh hforced]
    simp [hforced]

/-- Full masked physical value, with the original fixed right
language and a separate parity target at each left row. -/
def caiFuMaskedRawValue
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (base : RawCode) (mask : Fin base.left.length → Bool) : F :=
  ∑ bits : Fin base.edgeCount → Fin 2,
    caiFuMaskedParityLeftProduct base mask bits *
      (base.right.map (rowValue right bits)).prod

/-- The masked raw value with the zero mask is the raw value. -/
theorem caiFuMaskedRawValue_zeroMask
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (input : CaiFuEQcRawSource right) :
    caiFuMaskedRawValue right input.val (fun _ => false) =
      caiFuEQcRawValue right input := by
  unfold caiFuMaskedRawValue caiFuEQcRawValue
  apply Finset.sum_congr rfl
  intro bits _
  congr 1
  unfold caiFuMaskedParityLeftProduct
  simp only [caiFuParityRowWithMask, Bool.false_eq_true,
    ite_false]
  simpa only [List.get_eq_getElem] using
    congrArg List.prod
      (List.ofFn_getElem_eq_map input.val.left
        (caiFuEvenParityRowValue bits))

/-- One literal fixed-label chord changes the arbitrary current
mask only at its two endpoint left rows and charges exactly one
scalar. This version remains valid after any earlier chords. -/
theorem caiFuDoubleOneExistingLabel_maskedValue
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (base : RawCode) (sites : PairChordSelectedRows base)
    (hvalid : ∀ row ∈ base.right, row.Valid right)
    (mask : Fin base.left.length → Bool)
    (scalar : F) (binaryLabel : Fin right.length)
    (htable : right.get binaryLabel =
      caiFuScaledDoubleOneSignature scalar) :
    let hlength :=
      (congrArg List.length
        (caiFuDoubleOnePairChordCode_left base sites binaryLabel.val)).trans
        sites.rawCode_left_length
    caiFuMaskedRawValue right
      (caiFuDoubleOnePairChordCode base sites binaryLabel.val)
      (fun row => mask
        (finCongr hlength row)) =
      scalar * caiFuMaskedRawValue right base
        (caiFuPairChordToggleMask base sites mask) := by
  have hcode :
      (caiFuDoubleOnePairChordCode base sites binaryLabel.val).left =
        sites.rawCode.left :=
    caiFuDoubleOnePairChordCode_left base sites binaryLabel.val
  have hmask (assignment : Fin (base.edgeCount + 2) → Fin 2) :
      caiFuMaskedParityLeftProduct
        (caiFuDoubleOnePairChordCode base sites binaryLabel.val)
        (fun row => mask (finCongr
          ((congrArg List.length hcode).trans
            sites.rawCode_left_length) row)) assignment =
      (List.ofFn fun row : Fin sites.rawCode.left.length =>
        caiFuParityRowWithMask (F := F)
          (mask (finCongr sites.rawCode_left_length row))
          assignment (sites.rawCode.left.get row)).prod := by
    simp only [caiFuMaskedParityLeftProduct, hcode]
    apply congrArg List.prod
    apply List.ofFn_inj.mpr
    funext row
    simp [hcode, finCongr]
    apply congrArg (fun bit =>
      caiFuParityRowWithMask bit assignment (sites.rawCode.left.get row))
    apply congrArg mask
    apply Fin.ext
    rfl
  have hweighted :
      (∑ assignment : Fin (base.edgeCount + 2) → Fin 2,
        (List.ofFn fun row : Fin sites.rawCode.left.length =>
          caiFuParityRowWithMask (F := F)
            (mask (finCongr sites.rawCode_left_length row))
            assignment (sites.rawCode.left.get row)).prod *
        ((caiFuDoubleOnePairChordCode base sites binaryLabel.val).right.map
          (rowValue right assignment)).prod) =
      caiFuMaskedPairChordWeightedValue base sites mask
        (fun old => (base.right.map (rowValue right old)).prod)
        scalar := by
    unfold caiFuMaskedPairChordWeightedValue
    apply Finset.sum_congr rfl
    intro assignment _
    rw [caiFuDoubleOneExistingLabel_rightProduct_factor right base
      sites hvalid scalar binaryLabel htable assignment]
    ring
  unfold caiFuMaskedRawValue
  change (∑ assignment : Fin (base.edgeCount + 2) → Fin 2,
      caiFuMaskedParityLeftProduct
        (caiFuDoubleOnePairChordCode base sites binaryLabel.val)
        (fun row => mask (finCongr
          ((congrArg List.length hcode).trans
            sites.rawCode_left_length) row)) assignment *
      ((caiFuDoubleOnePairChordCode base sites binaryLabel.val).right.map
        (rowValue right assignment)).prod) = _
  calc
    _ = ∑ assignment : Fin (base.edgeCount + 2) → Fin 2,
        (List.ofFn fun row : Fin sites.rawCode.left.length =>
          caiFuParityRowWithMask (F := F)
            (mask (finCongr sites.rawCode_left_length row))
            assignment (sites.rawCode.left.get row)).prod *
        ((caiFuDoubleOnePairChordCode base sites binaryLabel.val).right.map
          (rowValue right assignment)).prod := by
            apply Finset.sum_congr rfl
            intro assignment _
            rw [hmask]
    _ = caiFuMaskedPairChordWeightedValue base sites mask
        (fun old => (base.right.map (rowValue right old)).prod)
        scalar := hweighted
    _ = scalar * (∑ old : Fin base.edgeCount → Fin 2,
          caiFuMaskedParityLeftProduct base
            (caiFuPairChordToggleMask base sites mask) old *
          (base.right.map (rowValue right old)).prod) :=
      caiFuMaskedPairChordWeightedValue_eq base sites mask
        (fun old => (base.right.map (rowValue right old)).prod) scalar

end SymPlGH.Bridge
