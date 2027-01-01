module

public import SymPlGH.Problem.Fielded.FieldedZeroState
public import SymPlGH.Problem.Fielded.FieldedConnectedRouting

/-!
# The connected solver receives only nonzero states

A zero state at any original site gives value zero. The paid
test uses the original field words and leaves the connected
checkerboard input with all its marks in the other branch.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.TwoSorted
open SymPlGH SymPlGH.Bridge SymPlGH.Complexity SymPlGH.Complexity.Structured

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

abbrev F_fieldedNonzeroRouting := P.field.toValueCodecPresentation
abbrev FieldedNonzeroRouting.V := valueBitEncoding (F_fieldedNonzeroRouting (P := P))
open FieldedNonzeroRouting
abbrev Input_fieldedNonzeroRouting := FieldedEvenConnectedInput R
abbrev I_fieldedNonzeroRouting := fieldedEvenConnectedInputBits R

abbrev FieldedNonzeroRouting.dead (input : Input_fieldedNonzeroRouting R) := input.val.val.val.HasZeroMarkState
abbrev FieldedNonzeroRouting.supported (input : Input_fieldedNonzeroRouting R) := ¬dead R input

/-- The connected checkerboard language after the zero-state test. -/
abbrev FieldedNonzeroConnectedInput := Subtype (supported R)

/-- The bit encoding of `FieldedNonzeroConnectedInput R`. -/
abbrev fieldedNonzeroConnectedInputBits : BitEncoding (FieldedNonzeroConnectedInput R) :=
  BitEncoding.restrict (I_fieldedNonzeroRouting R) (supported R)

/-- Every original fielded state given to the connected solver is
nonzero on its declared shore. -/
theorem fieldedNonzeroConnectedInput_states (input : FieldedNonzeroConnectedInput R) :
    let old := input.val.val.val.val
    (∀ v, (fun x => ((old.leftMarks v).map (fun a => P.leftFields.get a x)).prod) ≠ 0) ∧
    (∀ v, (fun x => ((old.rightMarks v).map (fun a => P.rightFields.get a x)).prod) ≠ 0) := by
  refine ⟨?_,?_⟩
  · intro v zero
    exact input.property (.inl ⟨v,fun x => congrFun zero x⟩)
  · intro v zero
    exact input.property (.inr ⟨v,fun x => congrFun zero x⟩)

def FieldedNonzeroRouting.test : Program (Input_fieldedNonzeroRouting R) Bool (I_fieldedNonzeroRouting R) boolBitEncoding :=
  (((fieldedZeroStateProgram P).restrictInput (predicate := FieldedEvenLaw R)).restrictInput
    (predicate := fun input => 0 < input.val.graph.val.edges.length)).restrictInput

theorem FieldedNonzeroRouting.readTest (input : Input_fieldedNonzeroRouting R) : (test R).run input = true ↔ dead R input :=
  fieldedZeroStateProgram_exact input.val.val.val

theorem FieldedNonzeroRouting.allowed (input : Input_fieldedNonzeroRouting R) : dead R input ∨ supported R input :=
  Classical.em _

def FieldedNonzeroRouting.branch :=
  checkerboardTaggedProgram (Program.identity (I_fieldedNonzeroRouting R)) (test R) (dead R) (supported R)
    (readTest R) (allowed R)

def zeroValue : Program (Subtype (dead R)) (F_fieldedNonzeroRouting (P := P)).K (BitEncoding.restrict (I_fieldedNonzeroRouting R) (dead R)) V :=
  constant _ _ 0

variable (solve : Program (FieldedNonzeroConnectedInput R) (F_fieldedNonzeroRouting (P := P)).K
  (fieldedNonzeroConnectedInputBits R) V)

/-- Compute the exact zero value in the removed branch. The other
branch receives the original connected fielded instance intact. -/
def fieldedConnectedFromNonzeroProgram : Program (Input_fieldedNonzeroRouting R) (F_fieldedNonzeroRouting (P := P)).K (I_fieldedNonzeroRouting R) V :=
  (twoWaySumProgram (zeroValue R) solve).comp (branch R)

/-- Given a solver for nonzero connected inputs, the routing program computes the fielded value. -/
theorem fieldedConnectedFromNonzeroProgram_exact
    (correct : ∀ x : FieldedNonzeroConnectedInput R, solve.run x = fieldedValue P x.val.val.val.val)
    (input : Input_fieldedNonzeroRouting R) :
    (fieldedConnectedFromNonzeroProgram R solve).run input = fieldedValue P input.val.val.val := by
  change (twoWaySumProgram (zeroValue R) solve).run ((branch R).run input) = _
  by_cases zero : dead R input
  · have tag : (branch R).run input = .inl ⟨input,zero⟩ :=
      checkerboardTaggedProgram_run_inl (Program.identity (I_fieldedNonzeroRouting R)) (test R) (dead R) (supported R)
        (readTest R) (allowed R) input ((readTest R input).mpr zero)
    rw [tag,twoWaySumProgram_run_inl]
    exact (fieldedValue_eq_zero_of_zeroMarkState input.val.val.val zero).symm
  · have tag : (branch R).run input = .inr ⟨input,zero⟩ :=
      checkerboardTaggedProgram_run_inr (Program.identity (I_fieldedNonzeroRouting R)) (test R) (dead R) (supported R)
        (readTest R) (allowed R) input (fun yes => zero ((readTest R input).mp yes))
    rw [tag,twoWaySumProgram_run_inr]
    exact correct ⟨input,zero⟩

/-- A solver for connected edgeful nonzero states gives a solver for
every even marked public input, with exact isolated and zero branches. -/
theorem fieldedEvenValue_polytime_of_nonzero_connected
    (solve : PolytimeComputable (fieldedNonzeroConnectedInputBits R) V
      (fun x => fieldedValue P x.val.val.val.val)) :
    PolytimeComputable (fieldedEvenInputBits R) V (fun x => fieldedValue P x.val) := by
  let value (x : FieldedNonzeroConnectedInput R) : (F_fieldedNonzeroRouting (P := P)).K := fieldedValue P x.val.val.val.val
  let solver := Program.ofPolytime (fieldedNonzeroConnectedInputBits R) V value solve
  let all := fieldedConnectedFromNonzeroProgram R solver
  have exactResult : all.run = (fun x : Input_fieldedNonzeroRouting R => fieldedValue P x.val.val.val) :=
    funext (fieldedConnectedFromNonzeroProgram_exact R solver (fun _ => rfl))
  apply fieldedEvenValue_polytime_of_connected R
  rw [← exactResult]
  exact all.polytime

end SymPlGH.Record
