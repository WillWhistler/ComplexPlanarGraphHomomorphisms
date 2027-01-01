module

public import SymPlGH.Problem.Fielded.FieldedComponentProgram
public import SymPlGH.Problem.BlackFace.BlackFaceEdgelessRouting
public import SymPlGH.Bridge.Challenge.ChallengeFieldListProduct

/-!
# Evaluate connected marked components and isolated sites separately

Read the empty-edge response from each emitted word. Only the
edgeful branch uses the connected solver. The fixed-field product
of the replies is the exact original marked value.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.TwoSorted
open SymPlGH SymPlGH.Bridge SymPlGH.Complexity SymPlGH.Complexity.Structured

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

abbrev F_fieldedConnectedRouting := P.field.toValueCodecPresentation
abbrev FieldedConnectedRouting.V := valueBitEncoding (F_fieldedConnectedRouting (P := P))
open FieldedConnectedRouting
abbrev C_fieldedConnectedRouting := fieldedComponentInputBits R
abbrev I_fieldedConnectedRouting := fieldedInputBits P
abbrev Inp := FieldedComponentInput R

abbrev Empty_fieldedConnectedRouting (input : Inp R) := input.val.val.graph.val.edges = []
abbrev FieldedConnectedRouting.Used (input : Inp R) := 0 < input.val.val.graph.val.edges.length

def FieldedConnectedRouting.view : Program (Inp R) (FieldedInput P) (C_fieldedConnectedRouting R) (I_fieldedConnectedRouting (P := P)) :=
  (Program.eraseSubtype (I_fieldedConnectedRouting (P := P)) (FieldedEvenLaw R)).comp
    (Program.eraseSubtype (fieldedEvenInputBits R) _)

def FieldedConnectedRouting.edgeless : Program (Inp R) Bool (C_fieldedConnectedRouting R) boolBitEncoding :=
  (fieldedCheckerboardEdgelessTest P).comp (view R)

theorem FieldedConnectedRouting.readEdgeless (input : Inp R) :
    (edgeless R).run input = true ↔ Empty_fieldedConnectedRouting R input :=
  fieldedCheckerboardEdgelessTest_run P input.val.val

theorem FieldedConnectedRouting.empty_or_used (input : Inp R) : Empty_fieldedConnectedRouting R input ∨ Used R input := by
  by_cases empty : Empty_fieldedConnectedRouting R input
  · exact Or.inl empty
  · exact Or.inr (Nat.pos_of_ne_zero (fun zero => empty (List.length_eq_zero_iff.mp zero)))

def FieldedConnectedRouting.classify :
    Program (Inp R) ({x // Empty_fieldedConnectedRouting R x} ⊕ {x // Used R x}) (C_fieldedConnectedRouting R)
      (sumBitEncoding (BitEncoding.restrict (C_fieldedConnectedRouting R) (Empty_fieldedConnectedRouting R)) (BitEncoding.restrict (C_fieldedConnectedRouting R) (Used R))) :=
  checkerboardTaggedProgram (Program.identity (C_fieldedConnectedRouting R)) (edgeless R) (Empty_fieldedConnectedRouting R) (Used R)
    (readEdgeless R) (empty_or_used R)

def FieldedConnectedRouting.connectedInput (input : Subtype (Used R)) : FieldedEvenConnectedInput R :=
  ⟨⟨input.val.val,input.property⟩,input.val.property input.property⟩

def FieldedConnectedRouting.connectedInputProgram :
    Program (Subtype (Used R)) (FieldedEvenConnectedInput R)
      (BitEncoding.restrict (C_fieldedConnectedRouting R) (Used R)) (fieldedEvenConnectedInputBits R) :=
  Program.ofPolytime _ _ (connectedInput R) (by
    apply PolytimeComputable.transport_encoding (inputMap := id) (function := connectedInput R)
      (raw := (Program.identity (BitEncoding.restrict (C_fieldedConnectedRouting R) (Used R))).polytime)
    · intro _; rfl
    · intro _; rfl)

/-- Choose the black seed of this exact connected input. The plane
certificate travels with the original word as proof-only data. -/
def fieldedConnectedSeedProgram :
    Program (FieldedEvenConnectedInput R) (EvenCheckerboardInput R)
      (fieldedEvenConnectedInputBits R) (evenCheckerboardInputBits R) :=
  (fieldedEvenCheckerboardSeedProgram R).comp (Program.eraseSubtype (fieldedEvenEdgefulInputBits R) _)

variable (solve : Program (FieldedEvenConnectedInput R) (F_fieldedConnectedRouting (P := P)).K (fieldedEvenConnectedInputBits R) V)

def FieldedConnectedRouting.isolatedValue :
    Program (Subtype (Empty_fieldedConnectedRouting R)) (F_fieldedConnectedRouting (P := P)).K (BitEncoding.restrict (C_fieldedConnectedRouting R) (Empty_fieldedConnectedRouting R)) V :=
  ((fieldedIsolatedRowsProgram P).comp (view R)).restrictInput

def FieldedConnectedRouting.oneValue : Program (Inp R) (F_fieldedConnectedRouting (P := P)).K (C_fieldedConnectedRouting R) V :=
  (twoWaySumProgram (isolatedValue R) (solve.comp (connectedInputProgram R))).comp (classify R)

private theorem oneValue_exact
    (correct : ∀ x : FieldedEvenConnectedInput R, solve.run x = fieldedValue P x.val.val.val)
    (input : Inp R) :
    (oneValue R solve).run input = fieldedValue P input.val.val := by
  change (twoWaySumProgram (isolatedValue R) (solve.comp (connectedInputProgram R))).run
    ((classify R).run input) = _
  by_cases empty : Empty_fieldedConnectedRouting R input
  · have tag : (classify R).run input = .inl ⟨input,empty⟩ :=
      checkerboardTaggedProgram_run_inl (Program.identity (C_fieldedConnectedRouting R)) (edgeless R) (Empty_fieldedConnectedRouting R) (Used R)
        (readEdgeless R) (empty_or_used R) input ((readEdgeless R input).mpr empty)
    rw [tag,twoWaySumProgram_run_inl]
    exact fieldedIsolatedRowsProgram_exact P input.val.val empty
  · have used : Used R input := (empty_or_used R input).resolve_left empty
    have tag : (classify R).run input = .inr ⟨input,used⟩ :=
      checkerboardTaggedProgram_run_inr (Program.identity (C_fieldedConnectedRouting R)) (edgeless R) (Empty_fieldedConnectedRouting R) (Used R)
        (readEdgeless R) (empty_or_used R) input (fun yes => empty ((readEdgeless R input).mp yes))
    rw [tag,twoWaySumProgram_run_inr]
    exact correct (connectedInput R ⟨input,used⟩)

/-- Polynomial-time reduction of the whole marked even input to
connected edgeful marked evaluations and exact isolated factors. -/
def fieldedEvenFromConnectedProgram :
    Program (FieldedEvenInput R) (F_fieldedConnectedRouting (P := P)).K (fieldedEvenInputBits R) V :=
  (bitizedFieldListProductProgram (F_fieldedConnectedRouting (P := P))).comp
    ((mapFramedList (oneValue R solve)).comp (fieldedEvenComponentsProgram R))

/-- Given a solver for connected components, the routing program computes the fielded value. -/
theorem fieldedEvenFromConnectedProgram_exact
    (correct : ∀ x : FieldedEvenConnectedInput R, solve.run x = fieldedValue P x.val.val.val)
    (input : FieldedEvenInput R) :
    (fieldedEvenFromConnectedProgram R solve).run input = fieldedValue P input.val := by
  change (bitizedFieldListProductProgram (F_fieldedConnectedRouting (P := P))).run
    (((fieldedEvenComponentsProgram R).run input).map (oneValue R solve).run) = _
  rw [bitizedFieldListProductProgram_run,funext (oneValue_exact R solve correct)]
  exact (fieldedValue_eq_paidComponentsProduct R input).symm

/-- A polynomial-time algorithm for connected edgeful marked
instances suffices for the original marked even-degree language. -/
theorem fieldedEvenValue_polytime_of_connected
    (solve : PolytimeComputable (fieldedEvenConnectedInputBits R) V
      (fun x => fieldedValue P x.val.val.val)) :
    PolytimeComputable (fieldedEvenInputBits R) V (fun x => fieldedValue P x.val) := by
  let value (x : FieldedEvenConnectedInput R) : (F_fieldedConnectedRouting (P := P)).K := fieldedValue P x.val.val.val
  let solver := Program.ofPolytime (fieldedEvenConnectedInputBits R) V value solve
  have exactResult : (fieldedEvenFromConnectedProgram R solver).run =
      (fun x : FieldedEvenInput R => fieldedValue P x.val) :=
    funext (fieldedEvenFromConnectedProgram_exact R solver (fun _ => rfl))
  rw [← exactResult]
  exact (fieldedEvenFromConnectedProgram R solver).polytime

end SymPlGH.Record
