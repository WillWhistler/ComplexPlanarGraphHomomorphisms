module

public import SymPlGH.Problem.BlackFace.BlackFacePublicSeed
public import SymPlGH.Problem.BlackFace.BlackFaceEdgeless
public import SymPlGH.Problem.TwoSorted.TwoSortedConnectedBranchMachine
public import SymPlGH.Problem.TwoSorted.TwoSortedFlaggedPlaneInput
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery
public import SymPlGH.Complexity.Structured.SumTwoWay

/-!
# Route the edgeless checkerboard branch without an oracle call

The original public edge row determines the branch at bit cost.
The two proof-erased branches receive exactly the same public
words, and only the edgeful branch invokes the placed compiler.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Bridge SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact SymPlGH.TwoSorted
open scoped Classical

abbrev N_blackFaceEdgelessRouting := natBitEncoding
abbrev E_blackFaceEdgelessRouting := prodBitEncoding N_blackFaceEdgelessRouting N_blackFaceEdgelessRouting

variable {l r : ℕ} (P : Presentation l r)
abbrev I_blackFaceEdgelessRouting := fieldedInputBits P
abbrev F_blackFaceEdgelessRouting := P.field.toValueCodecPresentation
abbrev BlackFaceEdgelessRouting.V := valueBitEncoding (F_blackFaceEdgelessRouting P)
open BlackFaceEdgelessRouting

/-- Test whether the original marked graph has an empty edge word. -/
def fieldedCheckerboardEdgelessTest : Program (FieldedInput P) Bool (I_blackFaceEdgelessRouting P) boolBitEncoding :=
  let graph := PlaneInput.publicToNumericProgram.comp (fieldedGraphProgram P)
  let count := (lengthFramedList E_blackFaceEdgelessRouting).comp (GraphCode.edgeRowsProgram.comp graph)
  equal.comp (count.fanout (constant (I_blackFaceEdgelessRouting P) N_blackFaceEdgelessRouting 0))

/-- The edgeless test accepts exactly the sources whose graph has no edges. -/
theorem fieldedCheckerboardEdgelessTest_run (source : FieldedInput P) :
    (fieldedCheckerboardEdgelessTest P).run source = true ↔ source.graph.val.edges = [] := by
  change decide (source.graph.val.edges.length = 0) = true ↔ _
  rw [decide_eq_true_eq,List.length_eq_zero_iff]

/-- The checkerboard entrance accepts edgeless inputs directly. -/
def HasCheckerboardOrEdgeless (source : FieldedInput P) : Prop :=
  source.graph.val.edges = [] ∨ HasEdgefulCheckerboard P source

/-- Sources that have a checkerboard or are edgeless. -/
abbrev CheckerboardPublicInput := {source // HasCheckerboardOrEdgeless P source}
/-- The bit encoding of `CheckerboardPublicInput P`. -/
abbrev checkerboardPublicInputBits : BitEncoding (CheckerboardPublicInput P) :=
  BitEncoding.restrict (I_blackFaceEdgelessRouting P) (HasCheckerboardOrEdgeless P)

private abbrev edgelessPred (source : FieldedInput P) := source.graph.val.edges = []
private abbrev edgelessBits := BitEncoding.restrict (I_blackFaceEdgelessRouting P) (edgelessPred P)
abbrev edgefulBits := BitEncoding.restrict (I_blackFaceEdgelessRouting P) (HasEdgefulCheckerboard P)

def BlackFaceEdgelessRouting.taggedValue {Input A : Type} {src : BitEncoding Input} {B : BitEncoding A}
    (parse : Program Input A src B) (test : Program A Bool B boolBitEncoding)
    (empty live : A → Prop) (reads : ∀ a, test.run a = true ↔ empty a)
    (allowed : ∀ x, empty (parse.run x) ∨ live (parse.run x)) (input : Input) :
    Subtype empty ⊕ Subtype live :=
  if yes : test.run (parse.run input) = true then .inl ⟨_,(reads _).mp yes⟩
  else .inr ⟨_,(allowed input).resolve_left (fun h => yes ((reads _).mpr h))⟩

private theorem taggedValue_inl {Input A : Type} {src : BitEncoding Input} {B : BitEncoding A}
    (parse : Program Input A src B) (test : Program A Bool B boolBitEncoding)
    (empty live : A → Prop) (reads : ∀ a, test.run a = true ↔ empty a)
    (allowed : ∀ x, empty (parse.run x) ∨ live (parse.run x)) (input : Input)
    (yes : test.run (parse.run input) = true) :
    taggedValue parse test empty live reads allowed input = .inl ⟨_,(reads _).mp yes⟩ :=
  dite_eq_left yes

private theorem taggedValue_inr {Input A : Type} {src : BitEncoding Input} {B : BitEncoding A}
    (parse : Program Input A src B) (test : Program A Bool B boolBitEncoding)
    (empty live : A → Prop) (reads : ∀ a, test.run a = true ↔ empty a)
    (allowed : ∀ x, empty (parse.run x) ∨ live (parse.run x)) (input : Input)
    (no : ¬test.run (parse.run input) = true) :
    taggedValue parse test empty live reads allowed input =
      .inr ⟨_,(allowed input).resolve_left (fun h => no ((reads _).mpr h))⟩ :=
  dite_eq_right no

/-- Attach a proof-erased branch tag computed from the input word. -/
def checkerboardTaggedProgram {Input A : Type} {src : BitEncoding Input} {B : BitEncoding A}
    (parse : Program Input A src B) (test : Program A Bool B boolBitEncoding)
    (empty live : A → Prop) (reads : ∀ a, test.run a = true ↔ empty a)
    (allowed : ∀ x, empty (parse.run x) ∨ live (parse.run x)) :
    Program Input (Subtype empty ⊕ Subtype live) src
      (sumBitEncoding (BitEncoding.restrict B empty) (BitEncoding.restrict B live)) := by
  let chosen := taggedValue parse test empty live reads allowed
  let full := sumBitEncoding B B
  let raw := ((selectByBool full).comp (test.fanout ((sumInl B B).fanout (sumInr B B)))).comp parse
  have output (input : Input) : full.encode (raw.run input) =
      (sumBitEncoding (BitEncoding.restrict B empty) (BitEncoding.restrict B live)).encode (chosen input) := by
    by_cases yes : test.run (parse.run input) = true
    · simp only [raw,Program.comp_run,Program.fanout_run,selectByBool_run,sumInl_run,sumInr_run,
        ite_eq_left yes,chosen,taggedValue,dite_eq_left yes]
      rfl
    · simp only [raw,Program.comp_run,Program.fanout_run,selectByBool_run,sumInl_run,sumInr_run,
        ite_eq_right yes,chosen,taggedValue,dite_eq_right yes]
      rfl
  exact Program.ofPolytime _ _ chosen (PolytimeComputable.transport_encoding
    (inputMap := id) (function := chosen) (fun _ => rfl) (fun input => output input) raw.polytime)

/-- When the test fails, the tagged program takes the parsed branch. -/
theorem checkerboardTaggedProgram_run_inl {Input A : Type} {src : BitEncoding Input} {B : BitEncoding A}
    (parse : Program Input A src B) (test : Program A Bool B boolBitEncoding)
    (empty live : A → Prop) (reads : ∀ a, test.run a = true ↔ empty a)
    (allowed : ∀ x, empty (parse.run x) ∨ live (parse.run x)) (input : Input)
    (yes : test.run (parse.run input) = true) :
    (checkerboardTaggedProgram parse test empty live reads allowed).run input = .inl ⟨_,(reads _).mp yes⟩ :=
  taggedValue_inl parse test empty live reads allowed input yes

/-- When the test fails, the tagged program takes the live branch. -/
theorem checkerboardTaggedProgram_run_inr {Input A : Type} {src : BitEncoding Input} {B : BitEncoding A}
    (parse : Program Input A src B) (test : Program A Bool B boolBitEncoding)
    (empty live : A → Prop) (reads : ∀ a, test.run a = true ↔ empty a)
    (allowed : ∀ x, empty (parse.run x) ∨ live (parse.run x)) (input : Input)
    (no : ¬test.run (parse.run input) = true) :
    (checkerboardTaggedProgram parse test empty live reads allowed).run input =
      .inr ⟨_,(allowed input).resolve_left (fun h => no ((reads _).mpr h))⟩ :=
  taggedValue_inr parse test empty live reads allowed input no

private abbrev erase := Program.eraseSubtype (I_blackFaceEdgelessRouting P) (HasCheckerboardOrEdgeless P)

private def chooseQuery : Program (CheckerboardPublicInput P)
    (Subtype (edgelessPred P) ⊕ Subtype (HasEdgefulCheckerboard P))
    (checkerboardPublicInputBits P) (sumBitEncoding (edgelessBits P) (edgefulBits P)) :=
  checkerboardTaggedProgram (erase P) (fieldedCheckerboardEdgelessTest P) (edgelessPred P) (HasEdgefulCheckerboard P)
    (fieldedCheckerboardEdgelessTest_run P) (fun input => input.property)

variable {Q : Type} {qbits : BitEncoding Q} {oracle : Q → (F_blackFaceEdgelessRouting P).K}
variable (paid : ProgramRecovery (edgefulBits P) qbits (V P) (V P) (fun source => fieldedValue P source.val) oracle)

private abbrev Answers := listBitEncoding (V P)
private abbrev RawAnswer := prodBitEncoding (I_blackFaceEdgelessRouting P) (Answers P)
private abbrev PairedInput := prodBitEncoding (checkerboardPublicInputBits P) (Answers P)
private abbrev ep (data : FieldedInput P × List (F_blackFaceEdgelessRouting P).K) := edgelessPred P data.1
private abbrev fp (data : FieldedInput P × List (F_blackFaceEdgelessRouting P).K) := HasEdgefulCheckerboard P data.1

private def chooseRecovery : Program (CheckerboardPublicInput P × List (F_blackFaceEdgelessRouting P).K)
    (Subtype (ep P) ⊕ Subtype (fp P)) (PairedInput P)
    (sumBitEncoding (BitEncoding.restrict (RawAnswer P) (ep P)) (BitEncoding.restrict (RawAnswer P) (fp P))) :=
  checkerboardTaggedProgram ((erase P).mapFirst (Answers P)) ((fieldedCheckerboardEdgelessTest P).comp (projectFirst (I_blackFaceEdgelessRouting P) (Answers P)))
    (ep P) (fp P) (fun data => fieldedCheckerboardEdgelessTest_run P data.1) (fun input => input.1.property)

private def recoverEdgeless : Program (Subtype (ep P)) (F_blackFaceEdgelessRouting P).K (BitEncoding.restrict (RawAnswer P) (ep P)) (V P) :=
  ((fieldedIsolatedRowsProgram P).comp (projectFirst (I_blackFaceEdgelessRouting P) (Answers P))).restrictInput

private def recoverEdgeful : Program (Subtype (fp P)) (F_blackFaceEdgelessRouting P).K (BitEncoding.restrict (RawAnswer P) (fp P)) (V P) := by
  let inner := (paid.toStructuredFiniteQuery 0).recoveryProgram
  let pack (input : Subtype (fp P)) : Subtype (HasEdgefulCheckerboard P) × List (F_blackFaceEdgelessRouting P).K :=
    (⟨input.val.1,input.property⟩,input.val.2)
  exact Program.ofPolytime _ _ (inner.run ∘ pack) (PolytimeComputable.transport_encoding
    (inputMap := pack) (function := inner.run ∘ pack) (fun _ => rfl) (fun _ => rfl) inner.polytime)

private def query : Program (CheckerboardPublicInput P) (List Q) (checkerboardPublicInputBits P) (listBitEncoding qbits) :=
  (twoWaySumProgram (constant (edgelessBits P) (listBitEncoding qbits) [])
    (paid.toStructuredFiniteQuery 0).queryProgram).comp (chooseQuery P)

private def recover : Program (CheckerboardPublicInput P × List (F_blackFaceEdgelessRouting P).K) (F_blackFaceEdgelessRouting P).K (PairedInput P) (V P) :=
  (twoWaySumProgram (recoverEdgeless P) (recoverEdgeful P paid)).comp (chooseRecovery P)

end SymPlGH.Record
