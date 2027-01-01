module

public import SymPlGH.Problem.CaiChenClass.CaiChenClassExtensionStepCorrectness
public import SymPlGH.Complexity.Structured.ThreadedListFold
public import SymPlGH.Encoding.FinListUniformSize
public import Mathlib.Tactic

/-!
# Marker-threaded class-extension client

The retained source, type cache, and class identifier remain fixed.
Each marker invokes one source-paid physical prefix extension. Its
prefix grows by at most one element on every input.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold


abbrev Row_caiChenClassExtensionFoldClient (d : ℕ) :=
  listBitEncoding (finBitEncoding d)
abbrev Rows_caiChenClassExtensionFoldClient (d : ℕ) :=
  listBitEncoding (Row_caiChenClassExtensionFoldClient d)
abbrev CaiChenClassExtensionFoldClient.Cache (d : ℕ) :=
  listBitEncoding (Rows_caiChenClassExtensionFoldClient d)
open CaiChenClassExtensionFoldClient
abbrev Markers_caiChenClassExtensionFoldClient :=
  listBitEncoding unitBitEncoding
abbrev CaiChenClassExtensionFoldClient.Source (d : ℕ) :=
  prodBitEncoding Markers_caiChenClassExtensionFoldClient (Rows_caiChenClassExtensionFoldClient d)
abbrev Retained_caiChenClassExtensionFoldClient {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) :=
  prodBitEncoding
    (prodBitEncoding
      (prodBitEncoding contextEncoding (Source d))
      (Cache d))
    (finBitEncoding d)
abbrev State_caiChenClassExtensionFoldClient {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) :=
  prodBitEncoding (Retained_caiChenClassExtensionFoldClient contextEncoding d)
    (Row_caiChenClassExtensionFoldClient d)

/-- Costed class-extension client with an immutable context and a
mutable prefix. The unit entry is one physical fuel marker. -/
noncomputable def classExtensionFoldClient
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d)
    (oracle : CostedClassLabelOracle
      Context contextEncoding d arity support label) :
    Program
      ((((((Context ×
          (List Unit × List (List (Fin d)))) ×
        List (List (List (Fin d)))) × Fin d) ×
        List (Fin d)) × Unit))
      (((((Context ×
          (List Unit × List (List (Fin d)))) ×
        List (List (List (Fin d)))) × Fin d) ×
        List (Fin d)))
      (prodBitEncoding
        (State_caiChenClassExtensionFoldClient contextEncoding d) unitBitEncoding)
      (State_caiChenClassExtensionFoldClient contextEncoding d) := by
  let S := State_caiChenClassExtensionFoldClient contextEncoding d
  let R := Retained_caiChenClassExtensionFoldClient contextEncoding d
  let current : Program _ _
      (prodBitEncoding S unitBitEncoding) S :=
    projectFirst S unitBitEncoding
  let retained : Program _ _
      (prodBitEncoding S unitBitEncoding) R :=
    (projectFirst R (Row_caiChenClassExtensionFoldClient d)).comp current
  let next : Program _ _
      (prodBitEncoding S unitBitEncoding)
      (Row_caiChenClassExtensionFoldClient d) :=
    (classExtensionStepProgram contextEncoding d
      default operation arity support label
        oracle).comp current
  exact retained.fanout next

/-- The class extension fold client computes one fold step. -/
@[simp] theorem classExtensionFoldClient_run
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d)
    (oracle : CostedClassLabelOracle
      Context contextEncoding d arity support label)
    (retained :
      (((Context ×
          (List Unit × List (List (Fin d)))) ×
        List (List (List (Fin d)))) × Fin d))
    (pre : List (Fin d)) (marker : Unit) :
    (classExtensionFoldClient contextEncoding d
      default operation arity support label
        oracle).run ((retained, pre), marker) =
      (retained,
        (classExtensionStepProgram contextEncoding d
          default operation arity support label
            oracle).run (retained, pre)) := by
  simp only [classExtensionFoldClient,
    Program.fanout_run, Program.comp_run,
    projectFirst_run]

attribute [local irreducible]
  classExtensionFoldClient classExtensionStepProgram

/-- Every physical step appends at most one domain symbol. -/
theorem classExtensionStepProgram_length_le
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d)
    (oracle : CostedClassLabelOracle
      Context contextEncoding d arity support label)
    (context : Context)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (cache : List (List (List (Fin d))))
    (classId : Fin d) (pre : List (Fin d)) :
    ((classExtensionStepProgram contextEncoding d
      default operation arity support label
        oracle).run
          (((((context, (markers, rows)), cache),
            classId), pre))).length ≤
      pre.length + 1 := by
  rw [classExtensionStepProgram_run]
  dsimp only
  split <;> simp

private theorem stateAfter_pair_length
    {RetainedValue Element : Type}
    (step : ((RetainedValue × List Element) × Unit) →
      (RetainedValue × List Element))
    (hstep : ∀ retained pre marker,
      (step ((retained, pre), marker)).1 = retained ∧
      (step ((retained, pre), marker)).2.length ≤
        pre.length + 1)
    (retained : RetainedValue)
    (pre : List Element) (consumed : List Unit) :
    let final := stateAfter step (retained, pre) consumed
    final.1 = retained ∧
      final.2.length ≤ pre.length + consumed.length := by
  induction consumed generalizing retained pre with
  | nil => simp [stateAfter]
  | cons marker remaining ih =>
      let next := step ((retained, pre), marker)
      have hs := hstep retained pre marker
      have ht := ih next.1 next.2
      change next.1 = retained ∧
        next.2.length ≤ pre.length + 1 at hs
      change (stateAfter step next remaining).1 = next.1 ∧
        (stateAfter step next remaining).2.length ≤
          next.2.length + remaining.length at ht
      change
        (stateAfter step next remaining).1 = retained ∧
          (stateAfter step next remaining).2.length ≤
            pre.length + (marker :: remaining).length
      constructor
      · exact ht.1.trans hs.1
      · have hlen := ht.2
        simp only [List.length_cons]
        omega

/-- The retained context is fixed, and each consumed marker adds at
most one domain symbol to the physical prefix. -/
theorem classExtensionFoldClient_stateAfter
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d)
    (oracle : CostedClassLabelOracle
      Context contextEncoding d arity support label)
    (retained :
      (((Context ×
          (List Unit × List (List (Fin d)))) ×
        List (List (List (Fin d)))) × Fin d))
    (pre : List (Fin d)) (consumed : List Unit) :
    let final := stateAfter
      (classExtensionFoldClient contextEncoding d
        default operation arity support label
          oracle).run (retained, pre) consumed
    final.1 = retained ∧
      final.2.length ≤ pre.length + consumed.length := by
  let step := (classExtensionFoldClient
    contextEncoding d default operation arity
      support label oracle).run
  have hstep : ∀ retained pre marker,
      (step ((retained, pre), marker)).1 = retained ∧
      (step ((retained, pre), marker)).2.length ≤
        pre.length + 1 := by
    intro retained pre marker
    rcases retained with
      ⟨⟨⟨context, ⟨markers, rows⟩⟩, cache⟩,
        classId⟩
    dsimp only [step]
    rw [classExtensionFoldClient_run]
    exact ⟨rfl,
      classExtensionStepProgram_length_le
        contextEncoding d default operation
        arity support label oracle context
        markers rows cache classId pre⟩
  exact stateAfter_pair_length step hstep
    retained pre consumed

/-- A linear all-input state envelope charges every retained byte to
the public input and every added domain symbol to one fuel marker. -/
theorem classExtensionFoldClient_prefixBound
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d)
    (oracle : CostedClassLabelOracle
      Context contextEncoding d arity support label) :
    IntermediateStateSizeBound
      (State_caiChenClassExtensionFoldClient contextEncoding d) unitBitEncoding
      (classExtensionFoldClient contextEncoding d
        default operation arity support label
          oracle).run
      (monomialMajorant
        (16 * (finBitEncodingUniformBound d + 2)) 1) := by
  intro initial entries consumed remaining hsplit
  rcases initial with ⟨retained, pre⟩
  let final := stateAfter
    (classExtensionFoldClient contextEncoding d
      default operation arity support label
        oracle).run (retained, pre) consumed
  let B := (inputEncoding
    (State_caiChenClassExtensionFoldClient contextEncoding d) unitBitEncoding).size
      ((retained, pre), entries)
  have hfold := classExtensionFoldClient_stateAfter
    contextEncoding d default operation arity
      support label oracle retained pre consumed
  have hretained :
      (Retained_caiChenClassExtensionFoldClient contextEncoding d).size retained ≤ B := by
    simp only [B, prodBitEncoding_size]
    omega
  have hpre : pre.length ≤ B := by
    have hlist := length_le_listBitEncodingSize
      (finBitEncoding d) pre
    change pre.length ≤ (Row_caiChenClassExtensionFoldClient d).size pre at hlist
    have hsize : (Row_caiChenClassExtensionFoldClient d).size pre ≤ B := by
      simp only [B, prodBitEncoding_size]
      omega
    omega
  have hentries : entries.length ≤ B := by
    have hlist := length_le_listBitEncodingSize
      unitBitEncoding entries
    simp only [B, prodBitEncoding_size]
    omega
  have hconsumed : consumed.length ≤ entries.length := by
    have h := congrArg List.length hsplit
    simp only [List.length_append] at h
    omega
  have hfinalLength : final.2.length ≤ 2 * B := by
    have hlen : final.2.length ≤
        pre.length + consumed.length := hfold.2
    omega
  have hrow := finListBitEncoding_size_le_uniformBound
    d final.2
  have hmul := Nat.mul_le_mul_right
    (finBitEncodingUniformBound d + 1) hfinalLength
  have hstate :
      (State_caiChenClassExtensionFoldClient contextEncoding d).size final =
        2 * (Retained_caiChenClassExtensionFoldClient contextEncoding d).size
            final.1 + 1 +
          (Row_caiChenClassExtensionFoldClient d).size final.2 := by
    simp only [State_caiChenClassExtensionFoldClient, prodBitEncoding_size]
  rw [hfold.1] at hstate
  change (State_caiChenClassExtensionFoldClient contextEncoding d).size final ≤
    (monomialMajorant
      (16 * (finBitEncodingUniformBound d + 2))
        1).eval B
  rw [hstate]
  simp only [monomialMajorant_eval, pow_one]
  nlinarith

/-- The framed-marker fold is polynomial time for every encoded
input, including arbitrary unsupported prefixes. -/
noncomputable def classExtensionFoldProgram
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d)
    (oracle : CostedClassLabelOracle
      Context contextEncoding d arity support label) :
    Program
      ((((((Context ×
          (List Unit × List (List (Fin d)))) ×
        List (List (List (Fin d)))) × Fin d) ×
        List (Fin d)) × List Unit))
      (((((Context ×
          (List Unit × List (List (Fin d)))) ×
        List (List (List (Fin d)))) × Fin d) ×
        List (Fin d)))
      (inputEncoding
        (State_caiChenClassExtensionFoldClient contextEncoding d) unitBitEncoding)
      (State_caiChenClassExtensionFoldClient contextEncoding d) :=
  threadedListFold
    (State_caiChenClassExtensionFoldClient contextEncoding d) unitBitEncoding
    (classExtensionFoldClient contextEncoding d
      default operation arity support label
        oracle)
    (16 * (finBitEncodingUniformBound d + 2)) 1
    (classExtensionFoldClient_prefixBound
      contextEncoding d default operation
      arity support label oracle)

/-- The class extension fold program computes the class extensions. -/
@[simp] theorem classExtensionFoldProgram_run
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d)
    (oracle : CostedClassLabelOracle
      Context contextEncoding d arity support label)
    (initial :
      ((((Context ×
          (List Unit × List (List (Fin d)))) ×
        List (List (List (Fin d)))) × Fin d) ×
        List (Fin d)))
    (fuel : List Unit) :
    (classExtensionFoldProgram contextEncoding d
      default operation arity support label
        oracle).run (initial, fuel) =
      stateAfter
        (classExtensionFoldClient contextEncoding d
          default operation arity support label
            oracle).run initial fuel := by
  rfl

end SymPlGH.Problem.CaiChen
