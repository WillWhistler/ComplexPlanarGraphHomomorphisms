module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityCountFoldComplete
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.Constant

/-!
# Capped standard-TM2 equality scanner

The original constraint frames print the marker clock. A unary cap
guards the complete numeric state on arbitrary inputs. On a certified
prefix-size bound, the machine prints the exact counted scan and hence
removes every occurrence of the fixed equality label.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev BooleanCSPRightEqualityCappedCountFold.R := RawInstance.complexityBitEncoding
open BooleanCSPRightEqualityCappedCountFold
abbrev N_booleanCSPRightEqualityCappedCountFold := natBitEncoding
abbrev BooleanCSPRightEqualityCappedCountFold.S := prodBitEncoding R N_booleanCSPRightEqualityCappedCountFold
abbrev U_booleanCSPRightEqualityCappedCountFold := unaryNatBitEncoding
abbrev BooleanCSPRightEqualityCappedCountFold.M := listBitEncoding unitBitEncoding

/-- Every physical source right-row frame contributes one unit marker. -/
noncomputable def rightEqualityRawMarkersProgram :
    Program RawInstance (List Unit) R M :=
  (mapFramedList
    (constant RawConstraint.bitEncoding unitBitEncoding ())).comp
      RawInstance.constraintsFrameProgram

/-- The markers program writes one marker per right equality. -/
@[simp] theorem rightEqualityRawMarkersProgram_run
    (code : RawInstance) :
    rightEqualityRawMarkersProgram.run code =
      List.replicate code.constraints.length () := by
  have hfun :
      (constant RawConstraint.bitEncoding unitBitEncoding ()).run =
        (fun _ : RawConstraint => ()) := by
    funext row
    rfl
  simp [rightEqualityRawMarkersProgram, mapFramedList_run,
    hfun]

/-- A certified cap for this particular original numeric source.
The capped machine itself is total even when this premise fails. -/
def RightEqualityCountPrefixFits
    (equalityLabel cap : ℕ) (code : RawInstance) : Prop :=
  ∀ consumed remaining,
    List.replicate code.constraints.length () =
        consumed ++ remaining →
      S.size (rightEqualityCountTrace equalityLabel (code, 0)
        consumed) ≤ cap

def emptyCountState : RawInstance × ℕ :=
  (⟨0, []⟩, 0)

/-- The capped fold is a standard-TM2 program with a unary size cap.
It records both the final numeric CSP and the exact isolate count. -/
noncomputable def rightEqualityCappedCountFoldProgram
    (equalityLabel : ℕ) :
    Program ((ℕ × (RawInstance × ℕ)) × List Unit)
      (RawInstance × ℕ)
      (inputEncoding (cappedThreadStateEncoding S)
        unitBitEncoding) S :=
  (projectSecond U_booleanCSPRightEqualityCappedCountFold S).comp
    (cappedThreadFold S unitBitEncoding
      (rightEqualityCountMarkerStepProgram equalityLabel)
      emptyCountState)

/-- A matching prefix-size certificate prevents every reset branch. -/
theorem rightEqualityCappedCountFoldProgram_exact
    (equalityLabel cap : ℕ) (code : RawInstance)
    (hcap : RightEqualityCountPrefixFits equalityLabel cap code) :
    (rightEqualityCappedCountFoldProgram equalityLabel).run
      ((cap, (code, 0)), List.replicate code.constraints.length ()) =
      rightEqualityCountTrace equalityLabel (code, 0)
        (List.replicate code.constraints.length ()) := by
  have h := cappedThreadFold_run_of_prefixBound
    S unitBitEncoding
    (rightEqualityCountMarkerStepProgram equalityLabel)
    emptyCountState (code, 0) cap
    (List.replicate code.constraints.length ()) hcap
  change
    ((cappedThreadFold S unitBitEncoding
      (rightEqualityCountMarkerStepProgram equalityLabel)
      emptyCountState).run
      ((cap, (code, 0)), List.replicate code.constraints.length ())).2 = _
  rw [h]
  rfl

end SymPlGH.Bridge
