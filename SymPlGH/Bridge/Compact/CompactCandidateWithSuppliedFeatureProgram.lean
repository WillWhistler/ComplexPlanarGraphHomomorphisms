module

public import SymPlGH.Bridge.Compact.CompactReducedCandidateStepRun
public import SymPlGH.Statement.FieldFirstNonzeroIndexProgram
public import SymPlGH.Core.ExactPivotSearch
public import SymPlGH.Bridge.Compact.CompactCanonicalTranscriptFunction
public import SymPlGH.Bridge.FieldNormalizedRemainderWitnessProgram
public import SymPlGH.Bridge.Compact.CompactRawWitnessRowsProgram
public import SymPlGH.Bridge.FieldWitnessPivotStepProgram
public import SymPlGH.Bridge.CoordinateOrderedPivotFoldCorrect
public import SymPlGH.Core.ExactPivotWitnessReduction
public import SymPlGH.Core.ExactPivotCompactBasis
public import SymPlGH.Complexity.Structured.ThreadedListFold

/-!
# One compact candidate from a supplied feature row

The raw state and candidate's physical feature row are explicit
inputs. A standard TM2 reconstructs the stored witnessed rows,
folds them against the candidate row, then uses the exact post-fold
branch/append connector. The global all-input bound required by the
generic threaded-list `Program` is an explicit hypothesis. The
source-paid bounds for actual compact states do not establish this
stronger arbitrary-input hypothesis.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

/-- An accepted state together with a candidate and its feature row. -/
abbrev RawCompactCandidateFeatureInput (A K : Type) :=
  RawCompactAcceptedState A K × (A × List K)

/-- The bit encoding of `RawCompactCandidateFeatureInput A K`. -/
def rawCompactCandidateFeatureInputEncoding
    {A K : Type} (aEncoding : BitEncoding A)
    (fieldEncoding : BitEncoding K) :
    BitEncoding (RawCompactCandidateFeatureInput A K) :=
  prodBitEncoding
    (rawCompactAcceptedStateEncoding aEncoding fieldEncoding)
    (prodBitEncoding aEncoding (listBitEncoding fieldEncoding))

end SymPlGH.Bridge
