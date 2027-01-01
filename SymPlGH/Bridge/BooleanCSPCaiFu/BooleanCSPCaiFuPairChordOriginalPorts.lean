module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuAdjacentPairChordSites
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuDoubleOneExistingLabel
/-!
# Original right port order after a binary pair chord

The pair chord appends a new right row while every original row
retains its index, label, arity, and numeric ordered ports. The
numeric formulation is exactly what the repeated source printer
uses; old edge IDs preserve their numeric values in the injection.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

/-- The exact numeric writer gives a field-independent
right-row readout, including the old row prefix. -/
theorem caiFuPairChord_rightNumericRows
    (base : RawCode) (sites : PairChordSelectedRows base)
    (binaryLabel : ℕ) :
    (caiFuDoubleOnePairChordCode base sites binaryLabel).right.map
        Row.toNumeric =
      base.right.map Row.toNumeric ++
        [(binaryLabel, [base.edgeCount, base.edgeCount + 1])] := by
  have h := caiFuDoubleOnePairChordNumericProgram_exact
    base sites binaryLabel
  rw [caiFuDoubleOnePairChordNumericProgram_run] at h
  have hr := congrArg (fun code : NumericCode => code.2.2) h
  simpa only [RawCode.toNumeric] using hr.symm

/-- The pair chord code has one more right row than the base code. -/
theorem caiFuPairChord_rightLength
    (base : RawCode) (sites : PairChordSelectedRows base)
    (binaryLabel : ℕ) :
    (caiFuDoubleOnePairChordCode base sites binaryLabel).right.length =
      base.right.length + 1 := by
  have h := congrArg List.length
    (caiFuPairChord_rightNumericRows base sites binaryLabel)
  simpa using h

/-- Every original right row remains at the same numeric index with
the same fixed label and ordered port IDs. -/
theorem caiFuPairChord_originalRightNumericRow
    (base : RawCode) (sites : PairChordSelectedRows base)
    (binaryLabel : ℕ) (row : Fin base.right.length) :
    ((caiFuDoubleOnePairChordCode base sites binaryLabel).right.map
      Row.toNumeric)[row.val]? =
      some (base.right.get row).toNumeric := by
  have h := congrArg
    (fun rows : List NumericRow => rows[row.val]?)
    (caiFuPairChord_rightNumericRows base sites binaryLabel)
  simpa [List.get_eq_getElem, row.isLt] using h

end SymPlGH.Bridge
