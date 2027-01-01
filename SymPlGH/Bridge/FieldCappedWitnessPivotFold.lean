module

public import SymPlGH.Bridge.FieldCappedWitnessPivotPrefix

/-!
# Uniformly costed capped witnessed row fold

The capped client has a proved all-input prefix envelope, so the
generic threaded-list host yields a genuine standard-TM2
`Program`. A separate exactness theorem states precisely the
per-prefix semantic size resource under which no cap fires.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

/-- Total standard-TM2 witnessed fold with a unary input-paid size
cap. The result retains the cap beside the reduced row and weights. -/
noncomputable def cappedWitnessPivotFoldProgram
    {d : ℕ} (P : Presentation d)
    {A : Type} (aEncoding : BitEncoding A) :
    Program
      ((ℕ × (List P.K × List (A × P.K))) ×
        List (ℕ × (List P.K × List (A × P.K))))
      (ℕ × (List P.K × List (A × P.K)))
      (inputEncoding
        (cappedWitnessStateEncoding P aEncoding)
        (cappedWitnessEntryEncoding P aEncoding))
      (cappedWitnessStateEncoding P aEncoding) :=
  threadedListFold
    (cappedWitnessStateEncoding P aEncoding)
    (cappedWitnessEntryEncoding P aEncoding)
    (cappedWitnessPivotStepProgram P aEncoding)
    16 1 (cappedWitnessPivotStep_prefixBound P aEncoding)

/-- The capped witness pivot fold folds the pivot steps over the rows within the cap. -/
@[simp] theorem cappedWitnessPivotFoldProgram_run
    {d : ℕ} (P : Presentation d)
    {A : Type} (aEncoding : BitEncoding A)
    (cap : ℕ) (initial : List P.K × List (A × P.K))
    (rows : List (ℕ × (List P.K × List (A × P.K)))) :
    (cappedWitnessPivotFoldProgram P aEncoding).run
        ((cap, initial), rows) =
      foldWords (cappedWitnessPivotStepProgram P aEncoding).run
        ((cap, initial), rows) :=
  rfl

end SymPlGH.Bridge
