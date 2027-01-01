module

public import SymPlGH.Bridge.FieldWitnessPivotStepProgram
public import SymPlGH.Complexity.Structured.PhysicalEncodingSize
public import SymPlGH.Complexity.Structured.UnaryConversion
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.Conditional

/-!
# A unary-length-capped physical witnessed pivot step

One arbitrary physical pivot step can enlarge a malformed row. This
standard TM2 carries an input-paid unary size cap through the fold.
After each pivot step, it measures the complete encoded result and
replaces it by a fixed empty state if its length exceeds the cap.
The cap itself remains in the state. Exactness on a genuine compact
builder trace is a later theorem using the proved prefix height.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- The bit encoding of `ℕ × (List P.K × List (A × P.K))`. -/
noncomputable def cappedWitnessStateEncoding
    {d : ℕ} (P : Presentation d)
    {A : Type} (aEncoding : BitEncoding A) :
    BitEncoding (ℕ × (List P.K × List (A × P.K))) :=
  prodBitEncoding unaryNatBitEncoding
    (prodBitEncoding (listBitEncoding P.bitEncoding)
      (listBitEncoding
        (prodBitEncoding aEncoding P.bitEncoding)))

/-- The bit encoding of `ℕ × (List P.K × List (A × P.K))`. -/
noncomputable def cappedWitnessEntryEncoding
    {d : ℕ} (P : Presentation d)
    {A : Type} (aEncoding : BitEncoding A) :
    BitEncoding (ℕ × (List P.K × List (A × P.K))) :=
  prodBitEncoding natBitEncoding
    (prodBitEncoding (listBitEncoding P.bitEncoding)
      (listBitEncoding
        (prodBitEncoding aEncoding P.bitEncoding)))

/-- A standard-TM2 pivot client with a literal unary cap. The empty
reset state makes the client total and keeps subsequent prefix states
small even if its input row is malformed. -/
noncomputable def cappedWitnessPivotStepProgram
    {d : ℕ} (P : Presentation d)
    {A : Type} (aEncoding : BitEncoding A) :
    Program
      ((ℕ × (List P.K × List (A × P.K))) ×
        (ℕ × (List P.K × List (A × P.K))))
      (ℕ × (List P.K × List (A × P.K)))
      (prodBitEncoding
        (cappedWitnessStateEncoding P aEncoding)
        (cappedWitnessEntryEncoding P aEncoding))
      (cappedWitnessStateEncoding P aEncoding) := by
  let E := P.bitEncoding
  let L := listBitEncoding E
  let W := listBitEncoding (prodBitEncoding aEncoding E)
  let S := prodBitEncoding L W
  let R := cappedWitnessEntryEncoding P aEncoding
  let C := cappedWitnessStateEncoding P aEncoding
  let Input := prodBitEncoding C R
  let old : Program _ _ Input C := projectFirst C R
  let stored : Program _ _ Input R := projectSecond C R
  let cap : Program _ _ Input unaryNatBitEncoding :=
    (projectFirst unaryNatBitEncoding S).comp old
  let current : Program _ _ Input S :=
    (projectSecond unaryNatBitEncoding S).comp old
  let next : Program _ _ Input S :=
    (fieldWitnessPivotStepProgram P aEncoding).comp
      (current.fanout stored)
  let size : Program _ _ Input unaryNatBitEncoding :=
    (physicalEncodingSizeUnary S).comp next
  let tooLarge : Program _ _ Input boolBitEncoding :=
    lessThan.comp
      ((unaryToBinary.comp cap).fanout
        (unaryToBinary.comp size))
  let reset : Program _ _ Input S :=
    constant Input S ([], [])
  let selected : Program _ _ Input S :=
    (selectByBool S).comp
      (tooLarge.fanout (reset.fanout next))
  exact cap.fanout selected

/-- The capped witness pivot step program computes one pivot step. -/
@[simp] theorem cappedWitnessPivotStepProgram_run
    {d : ℕ} (P : Presentation d)
    {A : Type} (aEncoding : BitEncoding A)
    (cap : ℕ) (current : List P.K × List (A × P.K))
    (stored : ℕ × (List P.K × List (A × P.K))) :
    let S := prodBitEncoding (listBitEncoding P.bitEncoding)
      (listBitEncoding
        (prodBitEncoding aEncoding P.bitEncoding))
    let next := (fieldWitnessPivotStepProgram P aEncoding).run
      (current, stored)
    (cappedWitnessPivotStepProgram P aEncoding).run
        ((cap, current), stored) =
      (cap, if cap < S.size next then ([], []) else next) := by
  simp [cappedWitnessPivotStepProgram,
    cappedWitnessStateEncoding,
    cappedWitnessEntryEncoding]

end SymPlGH.Bridge
