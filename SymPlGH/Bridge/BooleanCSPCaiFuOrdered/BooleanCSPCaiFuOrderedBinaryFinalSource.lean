module

public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedBinaryGuardedSize
public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedBinarySemanticFold
public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedBinaryInitialHost
public import SymPlGH.Complexity.Structured.FramedListFilter

/-!
# Uniform physical replacement of a named right binary in a raw EQc source

The input has arbitrary old left parity degrees. A proof-only bound covers
those degrees and the fixed actual binary gadget. The standard-TM2 program
prints the initial closed host, counts the literal appended right labels,
and performs exactly that many actual insertions. Its type contains no
input-dependent palette or maximum arity.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev BooleanCSPCaiFuOrderedBinaryFinalSource.Code := LabelledCode (fun _ => Bool × ℕ)
open BooleanCSPCaiFuOrderedBinaryFinalSource
noncomputable abbrev BooleanCSPCaiFuOrderedBinaryFinalSource.CodeBits := closedLabelledRawBackedBitEncoding
abbrev BooleanCSPCaiFuOrderedBinaryFinalSource.LabelBits : BitEncoding (Bool × ℕ) :=
  prodBitEncoding boolBitEncoding natBitEncoding

/-- The initial raw host as a bound-erased certified state. -/
noncomputable def caiFuEQcBinaryInitialState
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    (small : ℕ)
    (input : CaiFuEQcRawSource
      (P.palette.right ++ [caiFuBinaryCoreSignature table])) :
    CaiFuEQcBinaryHost P table small :=
  CaiFuEQcBinaryHost.ofClosed P table
    (caiFuEQcBinarySharedBound_gadget_le P table small input)
    (canonicalExtendedHost
      (caiFuBoundedEQcPresentation P
        (caiFuEQcBinarySharedBound P table small input)) []
      [caiFuBinaryCoreSignature table]
      (caiFuEQcBinaryInitialPlaneInput P table small input))

/-- The paid initial code printer, transported to the erased-bound
state with exactly the same output bytes. -/
noncomputable def caiFuEQcBinaryInitialStateProgram
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    (small : ℕ) :
    Program
      (CaiFuEQcRawSource
        (P.palette.right ++ [caiFuBinaryCoreSignature table]))
      (CaiFuEQcBinaryHost P table small)
      (caiFuEQcRawSourceBitEncoding
        (P.palette.right ++ [caiFuBinaryCoreSignature table]))
      (caiFuEQcBinaryHostBitEncoding P table small) := by
  let raw := caiFuEQcBinaryInitialHostProgram P table small
  let output := caiFuEQcBinaryInitialState P table small
  have houtput : ∀ input,
      CodeBits.encode (raw.run input) =
        (caiFuEQcBinaryHostBitEncoding P table small).encode
          (output input) := by
    intro input
    rfl
  exact {
    run := output
    outputSize := PolynomialOutputSize.transport_encoding
      id output (by intro input; rfl) houtput raw.outputSize
    polytime := PolytimeComputable.transport_encoding
      id output (by intro input; rfl) houtput raw.polytime }

/-- The initial state program computes the initial state. -/
@[simp] theorem caiFuEQcBinaryInitialStateProgram_run
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    (small : ℕ)
    (input : CaiFuEQcRawSource
      (P.palette.right ++ [caiFuBinaryCoreSignature table])) :
    (caiFuEQcBinaryInitialStateProgram P table small).run input =
      caiFuEQcBinaryInitialState P table small input := rfl

/-- The appended right symbol has a fixed literal index even though
old left parity rows have unbounded degrees. -/
noncomputable def caiFuEQcBinaryLiteralMarkerProgram
    (P : Presentation 2) :
    Program Code (List Unit) CodeBits
      (listBitEncoding unitBitEncoding) :=
  (mapFramedList
    (constant LabelBits unitBitEncoding ())).comp
      ((filterFramedList
        (caiFuActualAppendedRightLabelProgram P)).comp
          paletteLabelsCodeProgram)

/-- The marker program lists one marker per foreign vertex of the code. -/
@[simp] theorem caiFuEQcBinaryLiteralMarkerProgram_run
    (P : Presentation 2) (code : Code) :
    (caiFuEQcBinaryLiteralMarkerProgram P).run code =
      List.replicate (caiFuEQcBinaryForeignCount P code) () := by
  let selected := (paletteLabels code).filter
    (fun label => decide (label = (true, P.palette.right.length)))
  have hconstant :
      (constant LabelBits unitBitEncoding ()).run =
        fun _ => () := by
    funext label
    rfl
  have hpredicate :
      (caiFuActualAppendedRightLabelProgram P).run =
        fun label => decide (label =
          (true, P.palette.right.length)) := by
    funext label
    rfl
  have hrun : (caiFuEQcBinaryLiteralMarkerProgram P).run code =
      selected.map (fun _ => ()) := by
    simp [caiFuEQcBinaryLiteralMarkerProgram, paletteLabelsCodeProgram,
      selected, hconstant, hpredicate]
  have hunit : ∀ words : List Unit,
      words = List.replicate words.length () := by
    intro words
    induction words with
    | nil => rfl
    | cons head tail ih =>
        cases head
        exact congrArg (List.cons ()) ih
  have hcount : selected.length = caiFuEQcBinaryForeignCount P code := by
    unfold selected caiFuEQcBinaryForeignCount
    rw [List.count_eq_countP, List.countP_eq_length_filter]
    congr 1
  calc
    _ = selected.map (fun _ => ()) := hrun
    _ = List.replicate selected.length () := by
      simpa only [List.length_map] using
        hunit (selected.map (fun _ => ()))
    _ = List.replicate (caiFuEQcBinaryForeignCount P code) () := by
      rw [hcount]

noncomputable def caiFuEQcBinaryHostCodeProgram
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    (small : ℕ) :
    Program (CaiFuEQcBinaryHost P table small) Code
      (caiFuEQcBinaryHostBitEncoding P table small) CodeBits :=
  Program.eraseSubtype CodeBits (fun code : Code =>
    ∃ large : ℕ, small ≤ large ∧
      ∃ host : ClosedPalettePlaneCode
        ((caiFuBoundedEQcPresentation P large).palette.extend []
          [caiFuBinaryCoreSignature table]),
        host.code = code)

/-- One fixed standard-TM2 program replaces every named binary row
using the fixed actual gadget. Its output is the literal physical
closed code after all insertions, also for an empty occurrence list. -/
noncomputable def caiFuEQcBinaryFinalPhysicalSourceProgram
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    {small : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedEQcPalette P.palette.right small)
      (fun _ : Fin 2 => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 2 → Fin 2,
      actual.sourceValue ports = scalar * table ports) :
    Program
      (CaiFuEQcRawSource
        (P.palette.right ++ [caiFuBinaryCoreSignature table])) Code
      (caiFuEQcRawSourceBitEncoding
        (P.palette.right ++ [caiFuBinaryCoreSignature table]))
      CodeBits := by
  let initial := caiFuEQcBinaryInitialStateProgram P table small
  let code := caiFuEQcBinaryHostCodeProgram P table small
  let markers := (caiFuEQcBinaryLiteralMarkerProgram P).comp
    (code.comp initial)
  let folded := (caiFuEQcBinaryGuardedFoldProgram
    P table actual scalar hscalar htable).comp
      (initial.fanout markers)
  exact code.comp folded

/-- The binary final physical source program computes the physical source. -/
@[simp] theorem caiFuEQcBinaryFinalPhysicalSourceProgram_run
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    {small : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedEQcPalette P.palette.right small)
      (fun _ : Fin 2 => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 2 → Fin 2,
      actual.sourceValue ports = scalar * table ports)
    (input : CaiFuEQcRawSource
      (P.palette.right ++ [caiFuBinaryCoreSignature table])) :
    (caiFuEQcBinaryFinalPhysicalSourceProgram
      P table actual scalar hscalar htable).run input =
      (caiFuEQcBinaryStateAfter P table actual scalar hscalar htable
        (caiFuEQcBinaryInitialState P table small input)
        (List.replicate
          (caiFuEQcBinaryForeignCount P
            (caiFuEQcBinaryInitialState P table small input).val)
          ())).val := by
  simp only [caiFuEQcBinaryFinalPhysicalSourceProgram,
    Program.comp_run, Program.fanout_run,
    caiFuEQcBinaryInitialStateProgram_run,
    caiFuEQcBinaryLiteralMarkerProgram_run,
    caiFuEQcBinaryGuardedFoldProgram_run]
  rfl

/-- The costed program prints literally the official semantic final
physical code at the source-paid EQc bound. -/
theorem caiFuEQcBinaryFinalPhysicalSourceProgram_eliminate
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    {small : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedEQcPalette P.palette.right small)
      (fun _ : Fin 2 => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 2 → Fin 2,
      actual.sourceValue ports = scalar * table ports)
    (input : CaiFuEQcRawSource
      (P.palette.right ++ [caiFuBinaryCoreSignature table])) :
    let large := caiFuEQcBinarySharedBound P table small input
    let Q := caiFuBoundedEQcPresentation P large
    let source := caiFuEQcBinaryInitialPlaneInput P table small input
    let hle := caiFuEQcBinarySharedBound_gadget_le P table small input
    let actualWide : PaletteFormalBoundary Q.palette
      (fun _ : Fin 2 => false) := actual.widenCaiFuEQcBound hle
    let htableWide : ∀ ports : Fin 2 → Fin 2,
      actualWide.sourceValue ports = scalar * table ports := by
      intro ports
      change (actual.widenCaiFuEQcBound hle).sourceValue ports = _
      rw [PaletteFormalBoundary.widenCaiFuEQcBound_sourceValue]
      exact htable ports
    let family := caiFuBinaryCoreSubstitutionFamily Q table actualWide
      scalar hscalar htableWide
    (caiFuEQcBinaryFinalPhysicalSourceProgram
      P table actual scalar hscalar htable).run input =
      (eliminateForeignLabels Q [] [caiFuBinaryCoreSignature table]
        family (canonicalExtendedHost Q []
          [caiFuBinaryCoreSignature table] source)).final.code := by
  dsimp only
  let large := caiFuEQcBinarySharedBound P table small input
  let Q := caiFuBoundedEQcPresentation P large
  let source := caiFuEQcBinaryInitialPlaneInput P table small input
  let hle := caiFuEQcBinarySharedBound_gadget_le P table small input
  let host := canonicalExtendedHost Q []
    [caiFuBinaryCoreSignature table] source
  have hinitial : caiFuEQcBinaryInitialState P table small input =
      CaiFuEQcBinaryHost.ofClosed P table hle host := rfl
  rw [caiFuEQcBinaryFinalPhysicalSourceProgram_run, hinitial]
  exact caiFuEQcBinaryStateAfter_eliminate_finalCode
    P table actual hle scalar hscalar htable host

end SymPlGH.Bridge
