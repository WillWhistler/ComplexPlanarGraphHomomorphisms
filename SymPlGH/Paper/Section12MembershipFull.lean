module

public import SymPlGH.Complexity.Structured.MalTsevFrameNormalizedTableSemantic
public import SymPlGH.Complexity.Structured.OptionTag
public import SymPlGH.Complexity.Structured.Option
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Problem.Record.RecordProductFrame

/-!
# Lemma 12.3: membership from an arbitrary witness set

A witness set of a preserved set is given as a list of tuples (`RecordFrameCode`, as in Lemmas 12.4
and 12.5). The program `witnessSetMembershipProgram` first normalises the witness set into the table
of one tuple per position and label, and then scans the tuple to be tested against that table. Both
steps are polynomial-time programs, so their composite is one.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Membership

open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record
open MalTsevFrameNormalizedTableProgram

/-- Membership in a preserved set from a witness set: normalise the witness set into a witness
table, then scan the input tuple. The input is the witness set and the tuple. -/
def witnessSetMembershipProgram (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program (RecordFrameCode d × List (Fin d)) Bool
      (prodBitEncoding (recordFrameCodeBits d) (listBitEncoding (finBitEncoding d)))
      boolBitEncoding := by
  let C := recordFrameCodeBits d
  let Rw := listBitEncoding (finBitEncoding d)
  let code : Program _ (RecordFrameCode d) (prodBitEncoding C Rw) C := projectFirst C Rw
  let target : Program _ (List (Fin d)) (prodBitEncoding C Rw) Rw := projectSecond C Rw
  let printed := (malTsevFrameNormalizedShortTableProgram d operation).comp code
  let markers := (projectFirst (listBitEncoding unitBitEncoding) (listBitEncoding Rw)).comp code
  let arity := (lengthFramedList unitBitEncoding).comp markers
  let table := (projectFirst (prodBitEncoding (Keys d) (Rows d)) (optionBitEncoding Rw)).comp printed
  let base := (projectSecond (prodBitEncoding (Keys d) (Rows d)) (optionBitEncoding Rw)).comp printed
  let payload := ((optionIsSome Rw).comp base).fanout ((optionGetD Rw []).comp base)
  exact (malTsevWitnessPhysicalScanProgram d default operation).comp
    ((arity.fanout (target.fanout table)).fanout payload)

private theorem exists_tuples {d n : ℕ} :
    ∀ rows : List (List (Fin d)), (∀ row ∈ rows, row.length = n) →
      ∃ frames : List (Fin n → Fin d), frames.map List.ofFn = rows
  | [], _ => ⟨[], rfl⟩
  | row :: rows, h => by
    obtain ⟨frames, hframes⟩ := exists_tuples rows fun r hr => h r (List.mem_cons_of_mem _ hr)
    have hrow : row.length = n := h row List.mem_cons_self
    refine ⟨(fun i : Fin n => row[i.val]'(by rw [hrow]; exact i.isLt)) :: frames, ?_⟩
    simp only [List.map_cons, hframes, List.cons.injEq, and_true]
    apply List.ext_getElem
    · simp [hrow]
    · intro i h₁ h₂
      simp

/-- **Lemma 12.3** (membership). Let `relation` be a set of tuples preserved by a Mal'tsev
operation `operation`, and let `code` be any witness set of it (a list of tuples of the set with
the fork property, `RecordFrameFor`). The program `witnessSetMembershipProgram`, which runs in
polynomial time, accepts the witness set together with a tuple exactly when the tuple lies in the
set. -/
theorem lemma_12_3_full {d n : ℕ} (default : Fin d) (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation) {relation : (Fin n → Fin d) → Prop}
    (hpreserves : PreservesRelation operation relation)
    {code : RecordFrameCode d} (hcode : RecordFrameFor relation code) :
    PolytimeComputable
      (prodBitEncoding (recordFrameCodeBits d) (listBitEncoding (finBitEncoding d)))
      boolBitEncoding (witnessSetMembershipProgram d default operation).run ∧
    ∀ target : Fin n → Fin d,
      (witnessSetMembershipProgram d default operation).run (code, List.ofFn target) = true ↔
        relation target := by
  refine ⟨(witnessSetMembershipProgram d default operation).polytime, fun target => ?_⟩
  obtain ⟨markers, rows⟩ := code
  obtain ⟨frames, rfl⟩ := exists_tuples rows hcode.rowLength
  have hmarkers : markers = List.replicate n () :=
    List.eq_replicate_iff.mpr ⟨hcode.markers, fun _ _ => rfl⟩
  subst hmarkers
  have hframe : MalTsevFrame relation (fun tuple => tuple ∈ frames) := by
    have h := hcode.frame
    have e : (fun a : Fin n → Fin d => List.ofFn a ∈ frames.map List.ofFn) =
        fun a => a ∈ frames := by
      funext a
      apply propext
      rw [List.mem_map]
      constructor
      · rintro ⟨b, hb, e⟩
        rw [← List.ofFn_injective e]
        exact hb
      · intro ha
        exact ⟨a, ha, rfl⟩
    rw [e] at h
    exact h
  have main := malTsevFrameNormalizedPrinter_scan_eq_true_iff relation frames hframe operation
    hmalTsev hpreserves default target
  simp only [witnessSetMembershipProgram, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, lengthFramedList_run, optionIsSome_run,
    optionGetD_run, List.length_replicate]
  exact main

/-- **Lemma 12.3 (membership).** The printed statement: `SymPlGH.Paper.Membership.lemma_12_3_full`. -/
alias _root_.SymPlGH.Complexity.Structured.malTsevWitnessPhysicalScanProgram_eq_true_iff := SymPlGH.Paper.Membership.lemma_12_3_full

end SymPlGH.Paper.Membership
