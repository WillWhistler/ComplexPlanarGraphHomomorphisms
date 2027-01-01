module

public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerAutomaticStep
public import SymPlGH.Complexity.Structured.CappedThreadFold
public import SymPlGH.Complexity.Structured.FramedListLength

/-!
# Costed capped iteration of homogeneous prime-power Gram steps

The physical initial Gram rows supply one unit clock marker per
coordinate. Each tick leaves an empty state fixed and otherwise runs
the automatic cyclic-or-pair Gram and phase transition. The generic
unary payload cap protects every intermediate physical state, so the
framed fold is an unconditional standard-TM2 program. Exactness of
the ordinary fold is exposed under an explicit prefix-size bound.
Semantic nondegeneracy, symmetry preservation, and block-value
accumulation are separate obligations.
-/

@[expose] public section

namespace SymPlGH.Statement

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev PresentedQuadraticPrimePowerAutomaticCappedFold.N := natBitEncoding
open PresentedQuadraticPrimePowerAutomaticCappedFold
abbrev PresentedQuadraticPrimePowerAutomaticCappedFold.NL := listBitEncoding N
abbrev PresentedQuadraticPrimePowerAutomaticCappedFold.NLL := listBitEncoding NL
abbrev PresentedQuadraticPrimePowerAutomaticCappedFold.UL := listBitEncoding unitBitEncoding
noncomputable abbrev PresentedQuadraticPrimePowerAutomaticCappedFold.EL {d : ℕ} (P : Presentation d) :=
  listBitEncoding P.bitEncoding
noncomputable abbrev PresentedQuadraticPrimePowerAutomaticCappedFold.State {d : ℕ} (P : Presentation d) :=
  prodBitEncoding NLL (EL P)
noncomputable abbrev PresentedQuadraticPrimePowerAutomaticCappedFold.CappedState {d : ℕ}
    (P : Presentation d) :=
  cappedThreadStateEncoding (State P)

/-- One physical clock marker per initial Gram row. -/
noncomputable def primePowerGramRowMarkersProgram :
    Program (List (List ℕ)) (List Unit) NLL UL :=
  mapFramedList (constant NL unitBitEncoding ())

/-- The row markers program writes one marker per Gram row. -/
@[simp] theorem primePowerGramRowMarkersProgram_run
    (rows : List (List ℕ)) :
    primePowerGramRowMarkersProgram.run rows =
      rows.map fun _ => () := by
  simp only [primePowerGramRowMarkersProgram,
    mapFramedList_run]

/-- A tick keeps an empty Gram state fixed and otherwise invokes the
paid automatic pivot and coupled Schur writers. -/
noncomputable def Presentation.quadraticAutomaticTickProgram
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K) :
    Program
      ((List (List ℕ) × List P.K) × Unit)
      (List (List ℕ) × List P.K)
      (prodBitEncoding (State P) unitBitEncoding)
      (State P) := by
  let input := prodBitEncoding (State P) unitBitEncoding
  let state : Program _ _ input (State P) :=
    projectFirst (State P) unitBitEncoding
  let gram : Program _ (List (List ℕ)) input NLL :=
    (projectFirst NLL (EL P)).comp state
  let length : Program _ ℕ input N :=
    (lengthFramedList NL).comp gram
  let zero : Program _ ℕ input N :=
    constant input N 0
  let empty : Program _ Bool input boolBitEncoding :=
    equal.comp (length.fanout zero)
  let next : Program _ _ input (State P) :=
    (P.quadraticAutomaticStepProgram
      p a hp ha root).comp state
  exact (selectByBool (State P)).comp
    (empty.fanout (state.fanout next))

/-- One tick of the capped fold performs one automatic homogeneous Gram step. -/
@[simp] theorem Presentation.quadraticAutomaticTickProgram_run
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K)
    (gram : List (List ℕ)) (phases : List P.K)
    (tick : Unit) :
    (P.quadraticAutomaticTickProgram
      p a hp ha root).run ((gram, phases), tick) =
      if decide (gram.length = 0) then
        (gram, phases)
      else
        (P.quadraticAutomaticStepProgram
          p a hp ha root).run (gram, phases) := by
  simp only [Presentation.quadraticAutomaticTickProgram,
    Program.comp_run, Program.fanout_run,
    projectFirst_run, lengthFramedList_run,
    constant_run, equal_run, selectByBool_run]

/-- The initial physical row count pays for the number of
transitions; the unary cap is checked after each transition. -/
noncomputable def Presentation.quadraticAutomaticCappedFoldProgram
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K) :
    Program
      (ℕ × (List (List ℕ) × List P.K))
      (ℕ × (List (List ℕ) × List P.K))
      (CappedState P) (CappedState P) := by
  let input : Program _ _ (CappedState P)
      (CappedState P) := Program.identity (CappedState P)
  let state : Program _ _ (CappedState P)
      (State P) :=
    projectSecond unaryNatBitEncoding (State P)
  let gram : Program _ (List (List ℕ))
      (CappedState P) NLL :=
    (projectFirst NLL (EL P)).comp state
  let markers : Program _ (List Unit)
      (CappedState P) UL :=
    primePowerGramRowMarkersProgram.comp gram
  exact (cappedThreadFold (State P) unitBitEncoding
    (P.quadraticAutomaticTickProgram p a hp ha root)
    ([], [])).comp (input.fanout markers)

/-- The capped fold program iterates the automatic steps within the cap. -/
@[simp] theorem Presentation.quadraticAutomaticCappedFoldProgram_run
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K)
    (cap : ℕ) (gram : List (List ℕ))
    (phases : List P.K) :
    (P.quadraticAutomaticCappedFoldProgram
      p a hp ha root).run (cap, (gram, phases)) =
      (cappedThreadFold (State P) unitBitEncoding
        (P.quadraticAutomaticTickProgram
          p a hp ha root)
        ([], [])).run
        ((cap, (gram, phases)),
          gram.map fun _ => ()) := by
  simp only [Presentation.quadraticAutomaticCappedFoldProgram,
    Program.comp_run, Program.fanout_run,
    Program.identity_run,
    primePowerGramRowMarkersProgram_run]
  rfl

end SymPlGH.Statement
