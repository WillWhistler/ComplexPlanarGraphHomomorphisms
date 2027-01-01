module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuFixedActualGuardedSize
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuFixedActualSemanticFold
public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedSharedBoundPhysicalSource
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuForwardIncidencePrinter
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuUniformEQcLabelPrinter
public import SymPlGH.Bridge.Challenge.ChallengeClosedRawProgram
public import SymPlGH.Complexity.Structured.FramedListFilter

/-!
# Uniform final physical code from a mixed public CSP source

The source-dependent copy bound is erased before the guarded actual
insertion machine runs. All source-to-host bytes are printed by fixed
standard-TM2 programs. The output is the exact semantic elimination
code, including the case with no exceptional ternary occurrences.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Encoding

abbrev BooleanCSPCaiFuFixedActualFinalSourceProgram.Code := LabelledCode (fun _ => Bool × ℕ)
open BooleanCSPCaiFuFixedActualFinalSourceProgram
noncomputable abbrev BooleanCSPCaiFuFixedActualFinalSourceProgram.CodeBits :=
  closedLabelledRawBackedBitEncoding

noncomputable abbrev BooleanCSPCaiFuFixedActualFinalSourceProgram.SourceBits
    (P : Presentation 2) (table : (Fin 3 → Fin 2) → P.K) :=
  fixedLanguageRawPlanarIncidenceSourceBitEncoding P
    (caiFuCor76MixedLanguage P table)

/-- The initial host code of a mixed public CSP source. -/
noncomputable def caiFuActualInitialHost
    (P : Presentation 2) (table : (Fin 3 → Fin 2) → P.K)
    (small : ℕ)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table)) :
    CaiFuActualHost P table small := by
  let extended := (caiFuMixedExtendedSourceCastProgram P table).run input
  let large := caiFuForwardCopySharedBound
    (P.extend [] [caiFuActualTernarySignature table]) extended small
  let source := caiFuMixedForwardCopySharedPlaneInput P table input small
  exact CaiFuActualHost.ofClosed P table
    (caiFuForwardCopySharedBound_gadget_le
      (P.extend [] [caiFuActualTernarySignature table]) extended small)
    (canonicalExtendedHost
      (caiFuBoundedCopyPresentation P large) []
      [caiFuActualTernarySignature table] source)

/-- The source's exact physical query, with copy arities in the left
labels, has a bound-independent raw-code printer. -/
noncomputable def caiFuActualInitialRawProgram
    (P : Presentation 2) (table : (Fin 3 → Fin 2) → P.K) :
    Program
      (FixedLanguageRawPlanarIncidenceSource P
        (caiFuCor76MixedLanguage P table)) RawCode
      (SourceBits P table) rawCodeBitEncoding := by
  let extended := caiFuMixedExtendedSourceCastProgram P table
  let Q := P.extend [] [caiFuActualTernarySignature table]
  let forward := (caiFuForwardIncidenceSourceProgram Q).comp extended
  let raw := (Program.eraseSubtype rawCodeBitEncoding
    (CaiFuEQcRawCodeValid
      (Q.palette.right.map
        (SymPlGH.Problem.Holographic.rightSignature
          (caiFuHadamardMatrix (F := P.K)))))).comp forward
  exact caiFuLeftArityRelabelProgram.comp raw

theorem caiFuActualInitialRawProgram_run
    (P : Presentation 2) (table : (Fin 3 → Fin 2) → P.K)
    (small : ℕ)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table)) :
    (caiFuActualInitialRawProgram P table).run input =
      (caiFuMixedForwardCopySharedPlaneInput P table input small).val := by
  rfl

/-- Print the initial closed host from the public mixed incidence word.
The dependent copy bound is erased from its encoded state. -/
noncomputable def caiFuActualInitialHostProgram
    (P : Presentation 2) (table : (Fin 3 → Fin 2) → P.K)
    (small : ℕ) :
    Program
      (FixedLanguageRawPlanarIncidenceSource P
        (caiFuCor76MixedLanguage P table))
      (CaiFuActualHost P table small)
      (SourceBits P table)
      (caiFuActualHostBitEncoding P table small) := by
  let function := caiFuActualInitialHost P table small
  let raw := ClosedRawProgram.wordProgram.comp
    (caiFuActualInitialRawProgram P table)
  have houtput : ∀ input,
      bitstringEncoding.encode (raw.run input) =
        (caiFuActualHostBitEncoding P table small).encode
          (function input) := by
    intro input
    let extended := (caiFuMixedExtendedSourceCastProgram P table).run input
    let large := caiFuForwardCopySharedBound
      (P.extend [] [caiFuActualTernarySignature table]) extended small
    let Q := caiFuBoundedCopyPresentation P large
    let source := caiFuMixedForwardCopySharedPlaneInput P table input small
    change ClosedRawProgram.candidateWord
        ((caiFuActualInitialRawProgram P table).run input) =
      closedLabelledRawBackedBitEncoding.encode
        (canonicalExtendedHost Q []
          [caiFuActualTernarySignature table] source).code
    rw [caiFuActualInitialRawProgram_run P table small input]
    rw [ClosedRawProgram.candidateWord_eq_closedRawBackedLabelledWord
      source.val source.property.1.2.2.1 source.property.1.2.2.2]
    exact closedRawBackedLabelledWord_planeInput
      (Q.extend [] [caiFuActualTernarySignature table]) source
  exact {
    run := function
    outputSize := PolynomialOutputSize.transport_encoding
      id function (by intro input; rfl) houtput raw.outputSize
    polytime := PolytimeComputable.transport_encoding
      id function (by intro input; rfl) houtput raw.polytime }

/-- The initial host program computes the initial host. -/
@[simp] theorem caiFuActualInitialHostProgram_run
    (P : Presentation 2) (table : (Fin 3 → Fin 2) → P.K)
    (small : ℕ)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table)) :
    (caiFuActualInitialHostProgram P table small).run input =
      caiFuActualInitialHost P table small input := rfl

abbrev BooleanCSPCaiFuFixedActualFinalSourceProgram.LabelBits : BitEncoding (Bool × ℕ) :=
  prodBitEncoding boolBitEncoding natBitEncoding

/-- One unit marker per literal appended ternary label, without
constructing a source-dependent palette in the machine type. -/
noncomputable def caiFuActualLiteralMarkerProgram
    (P : Presentation 2) :
    Program Code (List Unit) CodeBits
      (listBitEncoding unitBitEncoding) :=
  (mapFramedList
    (constant LabelBits unitBitEncoding ())).comp
      ((filterFramedList
        (caiFuActualAppendedRightLabelProgram P)).comp
          paletteLabelsCodeProgram)

/-- The marker program lists one marker per foreign vertex of the code. -/
@[simp] theorem caiFuActualLiteralMarkerProgram_run
    (P : Presentation 2) (code : Code) :
    (caiFuActualLiteralMarkerProgram P).run code =
      List.replicate (caiFuActualForeignCount P code) () := by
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
  have hrun : (caiFuActualLiteralMarkerProgram P).run code =
      selected.map (fun _ => ()) := by
    simp [caiFuActualLiteralMarkerProgram, paletteLabelsCodeProgram,
      selected, hconstant, hpredicate]
  have hunit : ∀ words : List Unit,
      words = List.replicate words.length () := by
    intro words
    induction words with
    | nil => rfl
    | cons head tail ih =>
        cases head
        exact congrArg (List.cons ()) ih
  have hcount : selected.length = caiFuActualForeignCount P code := by
    unfold selected caiFuActualForeignCount
    rw [List.count_eq_countP, List.countP_eq_length_filter]
    congr 1
  calc
    _ = selected.map (fun _ => ()) := hrun
    _ = List.replicate selected.length () := by
      simpa only [List.length_map] using
        hunit (selected.map (fun _ => ()))
    _ = List.replicate (caiFuActualForeignCount P code) () := by
      rw [hcount]

noncomputable def caiFuActualHostCodeProgram
    (P : Presentation 2) (table : (Fin 3 → Fin 2) → P.K)
    (small : ℕ) :
    Program (CaiFuActualHost P table small) Code
      (caiFuActualHostBitEncoding P table small) CodeBits :=
  Program.eraseSubtype CodeBits (fun code : Code =>
    ∃ large : ℕ, small ≤ large ∧
      ∃ host : ClosedPalettePlaneCode
        ((caiFuBoundedCopyPresentation P large).palette.extend []
          [caiFuActualTernarySignature table]),
        host.code = code)

/-- One standard costed machine starts from the public mixed planar
CSP source, prints its closed physical host, runs the fixed actual
guarded fold, and returns the complete final labelled code. -/
noncomputable def caiFuActualFinalPhysicalSourceProgram
    (P : Presentation 2) (table : (Fin 3 → Fin 2) → P.K)
    {small : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedCopyPalette P.palette.right small)
      (fun _ : Fin 3 => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 3 → Fin 2,
      actual.sourceValue ports = scalar * table ports) :
    Program
      (FixedLanguageRawPlanarIncidenceSource P
        (caiFuCor76MixedLanguage P table)) Code
      (SourceBits P table) CodeBits := by
  let initial := caiFuActualInitialHostProgram P table small
  let code := caiFuActualHostCodeProgram P table small
  let markers := (caiFuActualLiteralMarkerProgram P).comp
    (code.comp initial)
  let folded := (caiFuActualGuardedFoldProgram
    P table actual scalar hscalar htable).comp
      (initial.fanout markers)
  exact code.comp folded

/-- The final physical source program computes the physical source of the actual boundary. -/
@[simp] theorem caiFuActualFinalPhysicalSourceProgram_run
    (P : Presentation 2) (table : (Fin 3 → Fin 2) → P.K)
    {small : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedCopyPalette P.palette.right small)
      (fun _ : Fin 3 => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 3 → Fin 2,
      actual.sourceValue ports = scalar * table ports)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table)) :
    (caiFuActualFinalPhysicalSourceProgram
      P table actual scalar hscalar htable).run input =
      (caiFuActualStateAfter P table actual scalar hscalar htable
        (caiFuActualInitialHost P table small input)
        (List.replicate
          (caiFuActualForeignCount P
            (caiFuActualInitialHost P table small input).val)
          ())).val := by
  simp only [caiFuActualFinalPhysicalSourceProgram,
    Program.comp_run, Program.fanout_run,
    caiFuActualInitialHostProgram_run,
    caiFuActualLiteralMarkerProgram_run,
    caiFuActualGuardedFoldProgram_run]
  rfl

/-- The costed source wrapper prints literally the official final
physical code of the source-bound-specific actual substitution. -/
theorem caiFuActualFinalPhysicalSourceProgram_eliminate
    (P : Presentation 2) (table : (Fin 3 → Fin 2) → P.K)
    {small : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedCopyPalette P.palette.right small)
      (fun _ : Fin 3 => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 3 → Fin 2,
      actual.sourceValue ports = scalar * table ports)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table)) :
    let extended := (caiFuMixedExtendedSourceCastProgram P table).run input
    let large := caiFuForwardCopySharedBound
      (P.extend [] [caiFuActualTernarySignature table]) extended small
    let Q := caiFuBoundedCopyPresentation P large
    let source := caiFuMixedForwardCopySharedPlaneInput P table input small
    let hle := caiFuForwardCopySharedBound_gadget_le
      (P.extend [] [caiFuActualTernarySignature table]) extended small
    let actualWide : PaletteFormalBoundary Q.palette
      (fun _ : Fin 3 => false) :=
        actual.widenCaiFuCopyBound hle
    let htableWide : ∀ ports : Fin 3 → Fin 2,
        actualWide.sourceValue ports = scalar * table ports := by
      intro ports
      change (actual.widenCaiFuCopyBound hle).sourceValue ports = _
      rw [PaletteFormalBoundary.widenCaiFuCopyBound_sourceValue]
      exact htable ports
    let family := caiFuActualTernaryPhysicalFamily Q table actualWide
      scalar hscalar htableWide
    (caiFuActualFinalPhysicalSourceProgram
      P table actual scalar hscalar htable).run input =
      (eliminateForeignLabels Q [] [caiFuActualTernarySignature table]
        family (canonicalExtendedHost Q []
          [caiFuActualTernarySignature table] source)).final.code := by
  dsimp only
  let extended := (caiFuMixedExtendedSourceCastProgram P table).run input
  let large := caiFuForwardCopySharedBound
    (P.extend [] [caiFuActualTernarySignature table]) extended small
  let Q := caiFuBoundedCopyPresentation P large
  let source := caiFuMixedForwardCopySharedPlaneInput P table input small
  let hle := caiFuForwardCopySharedBound_gadget_le
    (P.extend [] [caiFuActualTernarySignature table]) extended small
  let host := canonicalExtendedHost Q []
    [caiFuActualTernarySignature table] source
  let actualWide : PaletteFormalBoundary Q.palette
      (fun _ : Fin 3 => false) :=
    actual.widenCaiFuCopyBound hle
  let htableWide : ∀ ports : Fin 3 → Fin 2,
      actualWide.sourceValue ports = scalar * table ports := by
    intro ports
    change (actual.widenCaiFuCopyBound hle).sourceValue ports = _
    rw [PaletteFormalBoundary.widenCaiFuCopyBound_sourceValue]
    exact htable ports
  have hinitial : caiFuActualInitialHost P table small input =
      CaiFuActualHost.ofClosed P table hle host := rfl
  rw [caiFuActualFinalPhysicalSourceProgram_run, hinitial]
  exact caiFuActualStateAfter_eliminate_finalCode
    P table actual hle scalar hscalar htable host

end SymPlGH.Bridge
