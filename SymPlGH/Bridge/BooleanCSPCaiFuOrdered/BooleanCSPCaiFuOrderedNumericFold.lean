module

public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedNumericStepPhysical
public import SymPlGH.Complexity.Structured.CappedThreadFold

/-!
# Capped standard-TM2 fold over original ordered port entries

The complete input contains a unary intermediate-code cap and a
physically framed list of selected original right-row port pairs.
The cap keeps the total machine polynomial on malformed inputs.
On certified inputs the numeric state agrees with the whole
source-certified planar physical path.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev N_booleanCSPCaiFuOrderedNumericFold := natBitEncoding
abbrev BooleanCSPCaiFuOrderedNumericFold.NN := prodBitEncoding N_booleanCSPCaiFuOrderedNumericFold N_booleanCSPCaiFuOrderedNumericFold
open BooleanCSPCaiFuOrderedNumericFold
abbrev Entry_booleanCSPCaiFuOrderedNumericFold := prodBitEncoding N_booleanCSPCaiFuOrderedNumericFold NN
abbrev BooleanCSPCaiFuOrderedNumericFold.Code := numericCodeBitEncoding
noncomputable abbrev FoldInput :=
  inputEncoding (cappedThreadStateEncoding Code) Entry_booleanCSPCaiFuOrderedNumericFold

/-- Public numeric triple for one original adjacent pair. The
right-row and port addresses remain stable after earlier chords. -/
def caiFuOriginalAdjacentNumericEntry
    (base : RawCode)
    (pair : CaiFuOriginalAdjacentRightPair base) :
    ℕ × (ℕ × ℕ) :=
  (pair.first.1.val, (pair.first.2.val, pair.second.2.val))

/-- The numeric entries of the original adjacent right pairs. -/
def caiFuOriginalAdjacentNumericEntries
    (base : RawCode)
    (pairs : List (CaiFuOriginalAdjacentRightPair base)) :
    List (ℕ × (ℕ × ℕ)) :=
  pairs.map (caiFuOriginalAdjacentNumericEntry base)

/-- Total ordinary numeric fold, used to state the exact cap premise. -/
noncomputable def caiFuOrderedNumericFold
    (binaryLabel : ℕ)
    (source : NumericCode)
    (entries : List (ℕ × (ℕ × ℕ))) : NumericCode :=
  stateAfter (caiFuOrderedNumericStepProgram binaryLabel).run
    source entries

/-- The cap is a proof-side check on every actual prefix. For inputs
failing it, the machine still runs in polynomial time and resets. -/
def CaiFuOrderedNumericPrefixFits
    (binaryLabel cap : ℕ)
    (source : NumericCode)
    (entries : List (ℕ × (ℕ × ℕ))) : Prop :=
  ∀ consumed remaining,
    entries = consumed ++ remaining →
      Code.size
        (caiFuOrderedNumericFold binaryLabel source consumed) ≤ cap

def emptyNumericCode : NumericCode := (0, ([], []))

/-- One standard TM2 program for every framed adjacent-sector list.
Its unary cap pays for every intermediate complete numeric code. -/
noncomputable def caiFuOrderedNumericCappedFold
    (binaryLabel : ℕ) :
    Program ((ℕ × NumericCode) × List (ℕ × (ℕ × ℕ)))
      NumericCode FoldInput Code :=
  (projectSecond unaryNatBitEncoding Code).comp
    (cappedThreadFold Code Entry_booleanCSPCaiFuOrderedNumericFold
      (caiFuOrderedNumericStepProgram binaryLabel)
      emptyNumericCode)

/-- The capped numeric fold computes the numeric fold when the cap suffices. -/
theorem caiFuOrderedNumericCappedFold_exact
    (binaryLabel cap : ℕ) (source : NumericCode)
    (entries : List (ℕ × (ℕ × ℕ)))
    (hcap : CaiFuOrderedNumericPrefixFits
      binaryLabel cap source entries) :
    (caiFuOrderedNumericCappedFold binaryLabel).run
      ((cap, source), entries) =
      caiFuOrderedNumericFold binaryLabel source entries := by
  have h := cappedThreadFold_run_of_prefixBound Code Entry_booleanCSPCaiFuOrderedNumericFold
    (caiFuOrderedNumericStepProgram binaryLabel)
    emptyNumericCode source cap entries hcap
  change
    ((cappedThreadFold Code Entry_booleanCSPCaiFuOrderedNumericFold
      (caiFuOrderedNumericStepProgram binaryLabel)
      emptyNumericCode).run ((cap, source), entries)).2 =
      caiFuOrderedNumericFold binaryLabel source entries
  rw [h]
  rfl

/-- The ordinary numeric fold erases the full certified physical
path, not just its first step. Every selected numeric triple is taken
from the original indexed right occurrence. -/
theorem caiFuOrderedNumericFold_physical
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (original : CaiFuEQcRawSource right)
    (scalar : F) (binaryLabel : Fin right.length)
    (htable : right.get binaryLabel =
      caiFuScaledDoubleOneSignature scalar)
    (pairs : List (CaiFuOriginalAdjacentRightPair original.val)) :
    caiFuOrderedNumericFold binaryLabel.val original.val.toNumeric
      (caiFuOriginalAdjacentNumericEntries original.val pairs) =
    (caiFuOrderedPhysicalPath right original scalar binaryLabel
      htable pairs).1.val.toNumeric := by
  let advance := caiFuOrderedPhysicalStateStep right original scalar
    binaryLabel htable
  have hfold : ∀ (state : CaiFuOrderedPhysicalState right original)
      (rest : List (CaiFuOriginalAdjacentRightPair original.val)),
      caiFuOrderedNumericFold binaryLabel.val state.1.val.toNumeric
        (caiFuOriginalAdjacentNumericEntries original.val rest) =
      (rest.foldl advance state).1.val.toNumeric := by
    intro state rest
    induction rest generalizing state with
    | nil => rfl
    | cons pair tail ih =>
        have hstep := caiFuOrderedNumericStepProgram_physical
          right original state.1 state.2.1 pair scalar
          binaryLabel htable
        change (caiFuOrderedNumericStepProgram binaryLabel.val).run
            (state.1.val.toNumeric,
              caiFuOriginalAdjacentNumericEntry original.val pair) =
          (advance state pair).1.val.toNumeric at hstep
        change caiFuOrderedNumericFold binaryLabel.val
            ((caiFuOrderedNumericStepProgram binaryLabel.val).run
              (state.1.val.toNumeric,
                caiFuOriginalAdjacentNumericEntry original.val pair))
            (caiFuOriginalAdjacentNumericEntries original.val tail) =
          (tail.foldl advance (advance state pair)).1.val.toNumeric
        rw [hstep]
        exact ih (advance state pair)
  simpa [caiFuOrderedPhysicalPath, advance] using
    hfold ⟨original, CaiFuOriginalRightPortTransport.refl right original,
      []⟩ pairs

/-- The capped TM2 fold prints the exact final physical code under
its explicit unary prefix-size certificate. -/
theorem caiFuOrderedNumericCappedFold_physical
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (original : CaiFuEQcRawSource right)
    (scalar : F) (binaryLabel : Fin right.length)
    (htable : right.get binaryLabel =
      caiFuScaledDoubleOneSignature scalar)
    (pairs : List (CaiFuOriginalAdjacentRightPair original.val))
    (cap : ℕ)
    (hcap : CaiFuOrderedNumericPrefixFits binaryLabel.val cap
      original.val.toNumeric
      (caiFuOriginalAdjacentNumericEntries original.val pairs)) :
    (caiFuOrderedNumericCappedFold binaryLabel.val).run
      ((cap, original.val.toNumeric),
        caiFuOriginalAdjacentNumericEntries original.val pairs) =
      (caiFuOrderedPhysicalPath right original scalar binaryLabel
        htable pairs).1.val.toNumeric := by
  rw [caiFuOrderedNumericCappedFold_exact
    binaryLabel.val cap original.val.toNumeric
    (caiFuOriginalAdjacentNumericEntries original.val pairs) hcap]
  exact caiFuOrderedNumericFold_physical right original scalar
    binaryLabel htable pairs

end SymPlGH.Bridge
