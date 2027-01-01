module

public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerPhysicalPhaseSemantic

/-!
# Schur Gram entries as shifted pairings

The paid numeric Schur entry is the old entry plus the pairing with
the shifted pivot coordinate.  These identities are the arithmetic
part of the physical Gram-row semantic invariant. They hold even
when the total inverse is applied to a nonunit input; the selector's
unit premise is needed to make the shift orthogonal.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Core
open SymPlGH.Encoding.FinRemoval

/-- The cyclic numeric Schur entry equals the pairing obtained by
shifting the surviving row generator. -/
theorem primePowerSchurEntryValue_eq_shifted_pairing
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (b rowCross columnCross old : ℕ) :
    (primePowerSchurEntryValue p a hp ha
      b rowCross columnCross old : ZMod (p ^ a)) =
      (old : ZMod (p ^ a)) +
        (primePowerSchurShiftValue p a hp ha
          b rowCross : ZMod (p ^ a)) *
          (columnCross : ZMod (p ^ a)) := by
  rw [primePowerSchurEntryValue_cast,
    primePowerSchurShiftValue_cast]
  ring

/-- The pair numeric Schur entry equals the pairing obtained by
shifting the surviving row generator in both pivot directions. -/
theorem primePowerPairSchurEntryValue_eq_shifted_pairing
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (b c d rowFirst rowSecond
      columnFirst columnSecond old : ℕ) :
    (primePowerPairSchurEntryValue p a hp ha
      b c d rowFirst rowSecond
      columnFirst columnSecond old : ZMod (p ^ a)) =
      (old : ZMod (p ^ a)) +
        (primePowerPairSchurShiftValue p a hp ha
          b c d rowFirst rowSecond).1 •
          (columnFirst : ZMod (p ^ a)) +
        (primePowerPairSchurShiftValue p a hp ha
          b c d rowFirst rowSecond).2 •
          (columnSecond : ZMod (p ^ a)) := by
  rw [primePowerPairSchurEntryValue_cast]
  obtain ⟨hfirst, hsecond⟩ :=
    primePowerPairSchurShiftValue_cast p a hp ha
      b c d rowFirst rowSecond
  simp only [nsmul_eq_mul]
  rw [hfirst, hsecond]
  ring

/-- The cyclic entry identity interpreted by the fixed field root. -/
theorem primePowerSchurEntryValue_root_pow
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : ℂ) (hroot : root ^ (p ^ a) = 1)
    (b rowCross columnCross old : ℕ) :
    root ^ (primePowerSchurEntryValue p a hp ha
      b rowCross columnCross old) =
      root ^ old *
        (root ^ columnCross) ^
          primePowerSchurShiftValue p a hp ha
            b rowCross := by
  letI : NeZero (p ^ a) :=
    ⟨Nat.ne_of_gt (pow_pos hp.pos a)⟩
  let χ : AddChar (ZMod (p ^ a)) ℂ :=
    AddChar.zmodChar (p ^ a) hroot
  have hresidue :
      (primePowerSchurEntryValue p a hp ha
        b rowCross columnCross old : ZMod (p ^ a)) =
        (old : ZMod (p ^ a)) +
          primePowerSchurShiftValue p a hp ha
            b rowCross • (columnCross : ZMod (p ^ a)) := by
    simpa only [nsmul_eq_mul] using
      primePowerSchurEntryValue_eq_shifted_pairing
        p a hp ha b rowCross columnCross old
  have hχ := congrArg χ hresidue
  rw [χ.map_add_eq_mul, χ.map_nsmul_eq_pow] at hχ
  simpa [χ, AddChar.zmodChar_apply'] using hχ

/-- The pair entry identity interpreted by the fixed field root. -/
theorem primePowerPairSchurEntryValue_root_pow
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : ℂ) (hroot : root ^ (p ^ a) = 1)
    (b c d rowFirst rowSecond
      columnFirst columnSecond old : ℕ) :
    root ^ (primePowerPairSchurEntryValue p a hp ha
      b c d rowFirst rowSecond
      columnFirst columnSecond old) =
      root ^ old *
        (root ^ columnFirst) ^
          (primePowerPairSchurShiftValue p a hp ha
            b c d rowFirst rowSecond).1 *
        (root ^ columnSecond) ^
          (primePowerPairSchurShiftValue p a hp ha
            b c d rowFirst rowSecond).2 := by
  letI : NeZero (p ^ a) :=
    ⟨Nat.ne_of_gt (pow_pos hp.pos a)⟩
  let χ : AddChar (ZMod (p ^ a)) ℂ :=
    AddChar.zmodChar (p ^ a) hroot
  have hresidue :
      (primePowerPairSchurEntryValue p a hp ha
        b c d rowFirst rowSecond
        columnFirst columnSecond old : ZMod (p ^ a)) =
        (old : ZMod (p ^ a)) +
          (primePowerPairSchurShiftValue p a hp ha
            b c d rowFirst rowSecond).1 •
              (columnFirst : ZMod (p ^ a)) +
          (primePowerPairSchurShiftValue p a hp ha
            b c d rowFirst rowSecond).2 •
              (columnSecond : ZMod (p ^ a)) :=
    primePowerPairSchurEntryValue_eq_shifted_pairing
      p a hp ha b c d rowFirst rowSecond
      columnFirst columnSecond old
  have hχ := congrArg χ hresidue
  rw [χ.map_add_eq_mul, χ.map_add_eq_mul,
    χ.map_nsmul_eq_pow, χ.map_nsmul_eq_pow] at hχ
  simpa [χ, AddChar.zmodChar_apply'] using hχ

/-- The paid cyclic Schur entry denotes the polarization of the two
shifted surviving generators. -/
theorem GroupCopyQuadraticPhase.polar_cyclic_schur_entry_of_root_gram
    {X : Type*} [AddCommGroup X]
    {L : AddSubgroup X} {phase : L → ℂ}
    (hphase : GroupCopyQuadraticPhase L phase)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : ℂ) (hroot : root ^ (p ^ a) = 1)
    (pivot row column : L)
    (b rowCross columnCross old : ℕ)
    (hb : IsUnit (b : ZMod (p ^ a)))
    (hself : groupCopyPolarization L phase pivot pivot =
      root ^ b)
    (hrow : groupCopyPolarization L phase pivot row =
      root ^ rowCross)
    (hcolumn : groupCopyPolarization L phase pivot column =
      root ^ columnCross)
    (hold : groupCopyPolarization L phase row column =
      root ^ old) :
    let rowShift := primePowerSchurShiftValue
      p a hp ha b rowCross
    let columnShift := primePowerSchurShiftValue
      p a hp ha b columnCross
    groupCopyPolarization L phase
      (row + rowShift • pivot)
      (column + columnShift • pivot) =
        root ^ (primePowerSchurEntryValue
          p a hp ha b rowCross columnCross old) := by
  letI : NeZero (p ^ a) :=
    ⟨Nat.ne_of_gt (pow_pos hp.pos a)⟩
  let χ : AddChar (ZMod (p ^ a)) ℂ :=
    AddChar.zmodChar (p ^ a) hroot
  have hselfχ : groupCopyPolarization L phase pivot pivot =
      χ (b : ZMod (p ^ a)) := by
    simpa [χ, AddChar.zmodChar_apply'] using hself
  have hrowχ : groupCopyPolarization L phase pivot row =
      χ (rowCross : ZMod (p ^ a)) := by
    simpa [χ, AddChar.zmodChar_apply'] using hrow
  have horth := primePowerSchurShiftValue_polar_orthogonal
    hphase p a hp ha χ χ.map_zero_eq_one
    (fun x y => χ.map_add_eq_mul x y)
    (fun k x => χ.map_nsmul_eq_pow k x)
    pivot row b rowCross hb hselfχ hrowχ
  let rowShift := primePowerSchurShiftValue
    p a hp ha b rowCross
  let columnShift := primePowerSchurShiftValue
    p a hp ha b columnCross
  have horth' : groupCopyPolarization L phase
      (row + rowShift • pivot) pivot = 1 := by
    rw [groupCopyPolarization_symm]
    exact horth
  dsimp only
  calc
    groupCopyPolarization L phase
        (row + rowShift • pivot)
        (column + columnShift • pivot) =
      groupCopyPolarization L phase
        (row + rowShift • pivot) column := by
      rw [hphase.polar_add_right,
        hphase.polar_nsmul_right, horth', one_pow,
        mul_one]
    _ = root ^ old * (root ^ columnCross) ^ rowShift := by
      rw [hphase.polar_add_left,
        hphase.polar_nsmul_left, hold, hcolumn]
    _ = root ^ (primePowerSchurEntryValue
          p a hp ha b rowCross columnCross old) :=
      (primePowerSchurEntryValue_root_pow
        p a hp ha root hroot
        b rowCross columnCross old).symm

/-- The paid pair Schur entry denotes the polarization of the two
doubly shifted surviving generators. -/
theorem GroupCopyQuadraticPhase.polar_pair_schur_entry_of_root_gram
    {X : Type*} [AddCommGroup X]
    {L : AddSubgroup X} {phase : L → ℂ}
    (hphase : GroupCopyQuadraticPhase L phase)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : ℂ) (hroot : root ^ (p ^ a) = 1)
    (first second row column : L)
    (b c d rowFirst rowSecond
      columnFirst columnSecond old : ℕ)
    (hdelta : IsUnit
      ((b : ZMod (p ^ a)) * d -
        (c : ZMod (p ^ a)) * c))
    (hfirstFirst : groupCopyPolarization L phase
      first first = root ^ b)
    (hfirstSecond : groupCopyPolarization L phase
      first second = root ^ c)
    (hsecondSecond : groupCopyPolarization L phase
      second second = root ^ d)
    (hfirstRow : groupCopyPolarization L phase
      first row = root ^ rowFirst)
    (hsecondRow : groupCopyPolarization L phase
      second row = root ^ rowSecond)
    (hfirstColumn : groupCopyPolarization L phase
      first column = root ^ columnFirst)
    (hsecondColumn : groupCopyPolarization L phase
      second column = root ^ columnSecond)
    (hold : groupCopyPolarization L phase
      row column = root ^ old) :
    let rowShift := primePowerPairSchurShiftValue
      p a hp ha b c d rowFirst rowSecond
    let columnShift := primePowerPairSchurShiftValue
      p a hp ha b c d columnFirst columnSecond
    groupCopyPolarization L phase
      (row + rowShift.1 • first + rowShift.2 • second)
      (column + columnShift.1 • first +
        columnShift.2 • second) =
        root ^ (primePowerPairSchurEntryValue p a hp ha
          b c d rowFirst rowSecond
          columnFirst columnSecond old) := by
  letI : NeZero (p ^ a) :=
    ⟨Nat.ne_of_gt (pow_pos hp.pos a)⟩
  let χ : AddChar (ZMod (p ^ a)) ℂ :=
    AddChar.zmodChar (p ^ a) hroot
  have hfirstFirstχ : groupCopyPolarization L phase
      first first = χ (b : ZMod (p ^ a)) := by
    simpa [χ, AddChar.zmodChar_apply'] using hfirstFirst
  have hfirstSecondχ : groupCopyPolarization L phase
      first second = χ (c : ZMod (p ^ a)) := by
    simpa [χ, AddChar.zmodChar_apply'] using hfirstSecond
  have hsecondSecondχ : groupCopyPolarization L phase
      second second = χ (d : ZMod (p ^ a)) := by
    simpa [χ, AddChar.zmodChar_apply'] using hsecondSecond
  have hfirstRowχ : groupCopyPolarization L phase
      first row = χ (rowFirst : ZMod (p ^ a)) := by
    simpa [χ, AddChar.zmodChar_apply'] using hfirstRow
  have hsecondRowχ : groupCopyPolarization L phase
      second row = χ (rowSecond : ZMod (p ^ a)) := by
    simpa [χ, AddChar.zmodChar_apply'] using hsecondRow
  obtain ⟨horthFirst, horthSecond⟩ :=
    primePowerPairSchurShiftValue_polar_orthogonal
      hphase p a hp ha χ χ.map_zero_eq_one
      (fun x y => χ.map_add_eq_mul x y)
      (fun k x => χ.map_nsmul_eq_pow k x)
      first second row b c d rowFirst rowSecond
      hdelta hfirstFirstχ hfirstSecondχ
      hsecondSecondχ hfirstRowχ hsecondRowχ
  let rowShift := primePowerPairSchurShiftValue
    p a hp ha b c d rowFirst rowSecond
  let columnShift := primePowerPairSchurShiftValue
    p a hp ha b c d columnFirst columnSecond
  have horthFirst' : groupCopyPolarization L phase
      (row + rowShift.1 • first + rowShift.2 • second)
      first = 1 := by
    rw [groupCopyPolarization_symm]
    exact horthFirst
  have horthSecond' : groupCopyPolarization L phase
      (row + rowShift.1 • first + rowShift.2 • second)
      second = 1 := by
    rw [groupCopyPolarization_symm]
    exact horthSecond
  dsimp only
  calc
    groupCopyPolarization L phase
        (row + rowShift.1 • first + rowShift.2 • second)
        (column + columnShift.1 • first +
          columnShift.2 • second) =
      groupCopyPolarization L phase
        (row + rowShift.1 • first + rowShift.2 • second)
        column := by
      rw [hphase.polar_add_right,
        hphase.polar_add_right,
        hphase.polar_nsmul_right,
        hphase.polar_nsmul_right,
        horthFirst', horthSecond']
      simp
    _ = root ^ old *
        (root ^ columnFirst) ^ rowShift.1 *
        (root ^ columnSecond) ^ rowShift.2 := by
      rw [hphase.polar_add_left,
        hphase.polar_add_left,
        hphase.polar_nsmul_left,
        hphase.polar_nsmul_left,
        hold, hfirstColumn, hsecondColumn]
    _ = root ^ (primePowerPairSchurEntryValue
          p a hp ha b c d rowFirst rowSecond
          columnFirst columnSecond old) :=
      (primePowerPairSchurEntryValue_root_pow
        p a hp ha root hroot
        b c d rowFirst rowSecond
        columnFirst columnSecond old).symm

/-- Every numeric entry of the paid cyclic matrix update denotes
the polarization of its two surviving shifted generators. -/
theorem GroupCopyQuadraticPhase.physical_cyclic_schur_gram_entry
    {X : Type*} [AddCommGroup X]
    {L : AddSubgroup X} {phase : L → ℂ}
    (hphase : GroupCopyQuadraticPhase L phase)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : ℂ) (hroot : root ^ (p ^ a) = 1)
    (width : ℕ) (gram : List (List ℕ))
    (hgram : PrimePowerSquareGramWord
      (p ^ a) width gram)
    (hsymm : PrimePowerSymmetricGramWord gram)
    (pivot : Fin width)
    (hb : IsUnit (primePowerGramRead gram pivot.val
      pivot.val : ZMod (p ^ a)))
    (generator : ℕ → L)
    (hpolarization : ∀ i j,
      i < width → j < width →
      groupCopyPolarization L phase
        (generator i) (generator j) =
        root ^ primePowerGramRead gram i j)
    (row column : Fin (width - 1)) :
    let rowIndex :=
      ((removeOneEquivOfIndex pivot).symm row).val
    let columnIndex :=
      ((removeOneEquivOfIndex pivot).symm column).val
    let b := primePowerGramRead gram pivot.val pivot.val
    let rowCross := primePowerGramRead gram rowIndex pivot.val
    let columnCross := primePowerGramRead gram pivot.val columnIndex
    groupCopyPolarization L phase
      (generator rowIndex +
        primePowerSchurShiftValue p a hp ha
          b rowCross • generator pivot.val)
      (generator columnIndex +
        primePowerSchurShiftValue p a hp ha
          b columnCross • generator pivot.val) =
      root ^ primePowerGramRead
        ((primePowerSchurMatrixProgram
          p a hp ha).run (pivot.val, gram))
        row.val column.val := by
  let rowIndex :=
    ((removeOneEquivOfIndex pivot).symm row).val
  let columnIndex :=
    ((removeOneEquivOfIndex pivot).symm column).val
  let b := primePowerGramRead gram pivot.val pivot.val
  let rowCross := primePowerGramRead gram rowIndex pivot.val
  let columnCross := primePowerGramRead gram pivot.val columnIndex
  have hrowIndex : rowIndex < width :=
    (((removeOneEquivOfIndex pivot).symm row).val).isLt
  have hcolumnIndex : columnIndex < width :=
    (((removeOneEquivOfIndex pivot).symm column).val).isLt
  have hphysical :
      primePowerGramRead
        ((primePowerSchurMatrixProgram
          p a hp ha).run (pivot.val, gram))
        row.val column.val =
      primePowerSchurEntryValue p a hp ha
        b rowCross columnCross
          (primePowerGramRead gram rowIndex columnIndex) := by
    rw [primePowerSchurMatrixProgram_survivorOfFn
      p a width hp ha gram hgram pivot]
    simp [primePowerGramRead, rowIndex,
      columnIndex, b, rowCross, columnCross]
  have hrow : groupCopyPolarization L phase
      (generator pivot.val) (generator rowIndex) =
        root ^ rowCross := by
    rw [hpolarization pivot.val rowIndex
      pivot.isLt hrowIndex]
    exact congrArg (fun k : ℕ => root ^ k)
      (hsymm pivot.val rowIndex)
  have hself := hpolarization pivot.val pivot.val
    pivot.isLt pivot.isLt
  have hcolumn := hpolarization pivot.val columnIndex
    pivot.isLt hcolumnIndex
  have hold := hpolarization rowIndex columnIndex
    hrowIndex hcolumnIndex
  dsimp only
  rw [hphysical]
  exact GroupCopyQuadraticPhase.polar_cyclic_schur_entry_of_root_gram
    hphase
    p a hp ha root hroot
    (generator pivot.val)
    (generator rowIndex) (generator columnIndex)
    b rowCross columnCross
      (primePowerGramRead gram rowIndex columnIndex)
    hb hself hrow hcolumn hold

/-- Every numeric entry of the paid pair matrix update denotes the
polarization of its two surviving doubly shifted generators. -/
theorem GroupCopyQuadraticPhase.physical_pair_schur_gram_entry
    {X : Type*} [AddCommGroup X]
    {L : AddSubgroup X} {phase : L → ℂ}
    (hphase : GroupCopyQuadraticPhase L phase)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : ℂ) (hroot : root ^ (p ^ a) = 1)
    (width : ℕ) (gram : List (List ℕ))
    (hgram : PrimePowerSquareGramWord
      (p ^ a) width gram)
    (hsymm : PrimePowerSymmetricGramWord gram)
    (first second : Fin width)
    (hdistinct : first ≠ second)
    (hdelta : IsUnit
      ((primePowerGramRead gram first.val first.val :
          ZMod (p ^ a)) *
        primePowerGramRead gram second.val second.val -
        (primePowerGramRead gram first.val second.val :
          ZMod (p ^ a)) *
        primePowerGramRead gram first.val second.val))
    (generator : ℕ → L)
    (hpolarization : ∀ i j,
      i < width → j < width →
      groupCopyPolarization L phase
        (generator i) (generator j) =
        root ^ primePowerGramRead gram i j)
    (row column : Fin (width - 2)) :
    let rowIndex :=
      ((removeTwoEquivOfDistinct
        first second hdistinct).symm row).val
    let columnIndex :=
      ((removeTwoEquivOfDistinct
        first second hdistinct).symm column).val
    let b := primePowerGramRead gram first.val first.val
    let c := primePowerGramRead gram first.val second.val
    let d := primePowerGramRead gram second.val second.val
    let rowShift := primePowerPairSchurShiftValue
      p a hp ha b c d
        (primePowerGramRead gram rowIndex first.val)
        (primePowerGramRead gram rowIndex second.val)
    let columnShift := primePowerPairSchurShiftValue
      p a hp ha b c d
        (primePowerGramRead gram first.val columnIndex)
        (primePowerGramRead gram second.val columnIndex)
    groupCopyPolarization L phase
      (generator rowIndex +
        rowShift.1 • generator first.val +
        rowShift.2 • generator second.val)
      (generator columnIndex +
        columnShift.1 • generator first.val +
        columnShift.2 • generator second.val) =
      root ^ primePowerGramRead
        ((primePowerPairSchurMatrixProgram
          p a hp ha).run ((first.val, second.val), gram))
        row.val column.val := by
  let rowIndex :=
    ((removeTwoEquivOfDistinct
      first second hdistinct).symm row).val
  let columnIndex :=
    ((removeTwoEquivOfDistinct
      first second hdistinct).symm column).val
  let b := primePowerGramRead gram first.val first.val
  let c := primePowerGramRead gram first.val second.val
  let d := primePowerGramRead gram second.val second.val
  let rowFirst := primePowerGramRead gram rowIndex first.val
  let rowSecond := primePowerGramRead gram rowIndex second.val
  let columnFirst := primePowerGramRead gram first.val columnIndex
  let columnSecond := primePowerGramRead gram second.val columnIndex
  have hrowIndex : rowIndex < width :=
    (((removeTwoEquivOfDistinct
      first second hdistinct).symm row).val).isLt
  have hcolumnIndex : columnIndex < width :=
    (((removeTwoEquivOfDistinct
      first second hdistinct).symm column).val).isLt
  have hphysical :
      primePowerGramRead
        ((primePowerPairSchurMatrixProgram
          p a hp ha).run ((first.val, second.val), gram))
        row.val column.val =
      primePowerPairSchurEntryValue p a hp ha
        b c d rowFirst rowSecond
        columnFirst columnSecond
          (primePowerGramRead gram rowIndex columnIndex) := by
    rw [primePowerPairSchurMatrixProgram_survivorOfFn
      p a width hp ha gram hgram
      first second hdistinct]
    simp [primePowerGramRead, rowIndex,
      columnIndex, b, c, d, rowFirst, rowSecond,
      columnFirst, columnSecond]
  have hfirstRow : groupCopyPolarization L phase
      (generator first.val) (generator rowIndex) =
        root ^ rowFirst := by
    rw [hpolarization first.val rowIndex
      first.isLt hrowIndex]
    exact congrArg (fun k : ℕ => root ^ k)
      (hsymm first.val rowIndex)
  have hsecondRow : groupCopyPolarization L phase
      (generator second.val) (generator rowIndex) =
        root ^ rowSecond := by
    rw [hpolarization second.val rowIndex
      second.isLt hrowIndex]
    exact congrArg (fun k : ℕ => root ^ k)
      (hsymm second.val rowIndex)
  have hfirstFirst := hpolarization first.val first.val
    first.isLt first.isLt
  have hfirstSecond := hpolarization first.val second.val
    first.isLt second.isLt
  have hsecondSecond := hpolarization second.val second.val
    second.isLt second.isLt
  have hfirstColumn := hpolarization first.val columnIndex
    first.isLt hcolumnIndex
  have hsecondColumn := hpolarization second.val columnIndex
    second.isLt hcolumnIndex
  have hold := hpolarization rowIndex columnIndex
    hrowIndex hcolumnIndex
  dsimp only
  rw [hphysical]
  exact GroupCopyQuadraticPhase.polar_pair_schur_entry_of_root_gram
    hphase p a hp ha root hroot
    (generator first.val) (generator second.val)
    (generator rowIndex) (generator columnIndex)
    b c d rowFirst rowSecond
    columnFirst columnSecond
      (primePowerGramRead gram rowIndex columnIndex)
    hdelta hfirstFirst hfirstSecond hsecondSecond
    hfirstRow hsecondRow hfirstColumn hsecondColumn hold

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
