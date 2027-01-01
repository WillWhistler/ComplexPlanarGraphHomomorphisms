module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBoundedCopyTernaryResources
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuForwardIncidencePrinter
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBoundedCopyReverseIncidence
public import SymPlGH.Bridge.Challenge.ChallengeOfficialOutputEncoding
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery

/-!
# Fixed-degree direct-copy compiler

When every source variable has degree at most a fixed constant, its
existing planar incidence code can be relabelled with a *fixed* finite
copy palette. This uses the original right language and no right equality
connector or unit unary marker. The degree restriction remains explicit;
the unrestricted Cai–Fu source has no such bound.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact
open scoped Classical

/-- The variable-side degree restriction on a checked planar CSP source. -/
abbrev CaiFuFixedDegreeIncidenceSource
    (P : Presentation 2) (bound : ℕ) :=
  { input : FixedLanguageRawPlanarIncidenceSource P
      (languageOfList P.palette.right) //
    ∀ row ∈ (caiFuForwardIncidenceSource P input).val.left,
      row.ports.length < bound + 2 }

/-- The bit encoding of `CaiFuFixedDegreeIncidenceSource P bound`. -/
noncomputable def caiFuFixedDegreeIncidenceSourceBitEncoding
    (P : Presentation 2) (bound : ℕ) :
    SymPlGH.BitEncoding (CaiFuFixedDegreeIncidenceSource P bound) :=
  SymPlGH.BitEncoding.restrict
    (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
      (languageOfList P.palette.right))
    (fun input =>
      ∀ row ∈ (caiFuForwardIncidenceSource P input).val.left,
        row.ports.length < bound + 2)

/-- A degree bound, rather than a bound on the total number of edges,
is enough to interpret the relabelled code in a fixed copy palette. -/
theorem caiFuLeftArityRelabel_copyWellFormed_degree
    (P : Presentation 2) (bound : ℕ)
    (input : CaiFuFixedDegreeIncidenceSource P bound) :
    (caiFuLeftArityRelabel
      (caiFuForwardIncidenceSource P input.val).val).WellFormed
        (caiFuBoundedCopyPalette P.palette.right bound) := by
  let forward := caiFuForwardIncidenceSource P input.val
  have hsmall := caiFuLeftArityRelabel_copyWellFormed
    P.palette.right forward
  rcases hsmall with ⟨_hleftValid, hrightValid,
    hleftOnce, hrightOnce⟩
  refine ⟨?_, ?_, hleftOnce, hrightOnce⟩
  · intro row hrow
    obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hrow
    have hbound := input.property old hold
    refine ⟨?_, ?_⟩
    · simpa [caiFuLeftArityRelabel, caiFuBoundedCopyPalette,
        RawCode.mapRowLabels, Row.mapLabel] using hbound
    · change old.ports.length =
        ((caiFuBoundedCopyPalette P.palette.right bound).left.get
          ⟨old.ports.length, by
            simp [caiFuBoundedCopyPalette]; omega⟩).arity
      simp [caiFuBoundedCopyPalette, List.get_eq_getElem,
        List.getElem_map, List.getElem_range,
        caiFuCopySignature]
  · intro row hrow
    exact hrightValid row hrow

/-- The literal source incidence remains plane with fixed copy labels. -/
noncomputable def caiFuFixedDegreeCopyPlaneInput
    (P : Presentation 2) (bound : ℕ)
    (input : CaiFuFixedDegreeIncidenceSource P bound) :
    PlaneInput (caiFuBoundedCopyPresentation P bound) :=
  ⟨caiFuLeftArityRelabel
      (caiFuForwardIncidenceSource P input.val).val,
    ⟨caiFuLeftArityRelabel_copyWellFormed_degree P bound input,
      caiFuLeftArityRelabel_isPlane _
        (caiFuForwardIncidenceSource P input.val).property.plane⟩⟩

/-- Copy-row tensor values do not depend on the finite palette bound
once every printed left arity fits. -/
theorem caiFuBoundedCopy_holant_fixedDegree
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (bound : ℕ)
    (hbound : ∀ row ∈ code.left,
      row.ports.length < bound + 2) :
    holant (caiFuBoundedCopyPalette right bound)
        (caiFuLeftArityRelabel code) =
      holant (caiFuBoundedCopyPalette right code.edgeCount)
        (caiFuLeftArityRelabel code) := by
  classical
  have hdegree := code.row_degree_le_edgeCount hleft hright
  unfold holant
  apply Finset.sum_congr rfl
  intro assignment _
  congr 1
  change
    (((caiFuLeftArityRelabel code).left).map
      (rowValue (caiFuBoundedCopyPalette right bound).left
        assignment)).prod =
    (((caiFuLeftArityRelabel code).left).map
      (rowValue (caiFuBoundedCopyPalette right code.edgeCount).left
        assignment)).prod
  simp only [caiFuLeftArityRelabel, RawCode.mapRowLabels,
    List.map_map]
  congr 1
  apply List.map_congr_left
  intro row hrow
  have hwide := hbound row hrow
  have hnarrow : row.ports.length < code.edgeCount + 2 := by
    have hd := hdegree.1 row hrow
    omega
  change rowValue (caiFuBoundedCopyPalette right bound).left
      assignment (row.mapLabel (fun _ => row.ports.length)) =
    rowValue (caiFuBoundedCopyPalette right code.edgeCount).left
      assignment (row.mapLabel (fun _ => row.ports.length))
  exact (caiFuBoundedCopy_row_eq_unitIncidenceCopyWeight
    right bound assignment row hwide).trans
      (caiFuBoundedCopy_row_eq_unitIncidenceCopyWeight
        right code.edgeCount assignment row hnarrow).symm

/-- The fixed-degree public plane query has exactly the original CSP
partition value. -/
theorem caiFuFixedDegreeCopyPlaneInput_value
    (P : Presentation 2) (bound : ℕ)
    (input : CaiFuFixedDegreeIncidenceSource P bound) :
    planarHolantTarget (caiFuBoundedCopyPresentation P bound)
        (caiFuFixedDegreeCopyPlaneInput P bound input) =
      fixedLanguageRawPlanarIncidenceCSPValue P
        (languageOfList P.palette.right) input.val := by
  let forward := caiFuForwardIncidenceSource P input.val
  change holant (caiFuBoundedCopyPalette P.palette.right bound)
    (caiFuLeftArityRelabel forward.val) = _
  rw [caiFuBoundedCopy_holant_fixedDegree P.palette.right
    forward.val forward.property.leftOnce forward.property.rightOnce
    bound input.property]
  exact caiFuForwardCopyPlaneInput_value P input.val

/-- The same fixed-target query is printed by one standard two-tape
machine. Its encoded output is a public `PlaneInput` word, and its
left labels depend only on the source's ordered row degrees. -/
noncomputable def caiFuFixedDegreeCopyPlaneInputProgram
    (P : Presentation 2) (bound : ℕ) :
    Program (CaiFuFixedDegreeIncidenceSource P bound)
      (PlaneInput (caiFuBoundedCopyPresentation P bound))
      (caiFuFixedDegreeIncidenceSourceBitEncoding P bound)
      (planeInputBitEncoding
        (caiFuBoundedCopyPresentation P bound)) := by
  let source := Program.eraseSubtype
    (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
      (languageOfList P.palette.right))
    (fun input =>
      ∀ row ∈ (caiFuForwardIncidenceSource P input).val.left,
        row.ports.length < bound + 2)
  let forward := (caiFuForwardIncidenceSourceProgram P).comp source
  let raw := Program.eraseSubtype rawCodeBitEncoding
    (CaiFuEQcRawCodeValid
      (P.palette.right.map
        (Holographic.rightSignature
          (caiFuHadamardMatrix (F := P.K)))))
  let printed := caiFuLeftArityRelabelProgram.comp
    (raw.comp forward)
  let function := caiFuFixedDegreeCopyPlaneInput P bound
  have hrun : ∀ input, printed.run input = (function input).val := by
    intro input
    simp [printed, raw, forward, source, function,
      caiFuFixedDegreeCopyPlaneInput, Program.comp,
      Program.eraseSubtype_run,
      caiFuForwardIncidenceSourceProgram_run,
      caiFuLeftArityRelabelProgram_run]
  have houtput : ∀ input,
      rawCodeBitEncoding.encode (printed.run input) =
        (planeInputRawBackedBitEncoding
          (caiFuBoundedCopyPresentation P bound)).encode
            (function input) := by
    intro input
    rw [hrun]
    rfl
  let packed : Program (CaiFuFixedDegreeIncidenceSource P bound)
      (PlaneInput (caiFuBoundedCopyPresentation P bound))
      (caiFuFixedDegreeIncidenceSourceBitEncoding P bound)
      (planeInputRawBackedBitEncoding
        (caiFuBoundedCopyPresentation P bound)) :=
    { run := function
      outputSize := PolynomialOutputSize.transport_encoding
        (inputMap := id) (function := function)
        (fun _ => rfl) houtput printed.outputSize
      polytime := PolytimeComputable.transport_encoding
        (inputMap := id) (function := function)
        (fun _ => rfl) houtput printed.polytime }
  exact (planeInputRawBackedToOfficialProgram
    (caiFuBoundedCopyPresentation P bound)).comp packed

/-- The fixed-degree copy program computes the plane input with each variable replaced by a direct
    copy gadget. -/
@[simp] theorem caiFuFixedDegreeCopyPlaneInputProgram_run
    (P : Presentation 2) (bound : ℕ)
    (input : CaiFuFixedDegreeIncidenceSource P bound) :
    (caiFuFixedDegreeCopyPlaneInputProgram P bound).run input =
      caiFuFixedDegreeCopyPlaneInput P bound input := by
  apply Subtype.ext
  rfl

/-- The fixed-degree `#CSP(F)` source has one costed public Holant
query, with exact value and no auxiliary right-side resources. -/
noncomputable def caiFuFixedDegreeCopyFiniteQuery
    (P : Presentation 2) (bound : ℕ) :
    StructuredFiniteQuery
      (caiFuFixedDegreeIncidenceSourceBitEncoding P bound)
      (planeInputBitEncoding
        (caiFuBoundedCopyPresentation P bound))
      (valueBitEncoding P) (valueBitEncoding P)
      (fun input : CaiFuFixedDegreeIncidenceSource P bound =>
        fixedLanguageRawPlanarIncidenceCSPValue P
          (languageOfList P.palette.right) input.val)
      (planarHolantTarget (caiFuBoundedCopyPresentation P bound)) :=
  ({ transformProgram :=
       caiFuFixedDegreeCopyPlaneInputProgram P bound
     recoverProgram := projectSecond
       (caiFuFixedDegreeIncidenceSourceBitEncoding P bound)
       (valueBitEncoding P)
     correct := fun input => by
       rw [caiFuFixedDegreeCopyPlaneInputProgram_run]
       change planarHolantTarget
         (caiFuBoundedCopyPresentation P bound)
           (caiFuFixedDegreeCopyPlaneInput P bound input) =
             fixedLanguageRawPlanarIncidenceCSPValue P
               (languageOfList P.palette.right) input.val
       exact caiFuFixedDegreeCopyPlaneInput_value P bound input } :
    ProgramRecovery
      (caiFuFixedDegreeIncidenceSourceBitEncoding P bound)
      (planeInputBitEncoding
        (caiFuBoundedCopyPresentation P bound))
      (valueBitEncoding P) (valueBitEncoding P)
      (fun input : CaiFuFixedDegreeIncidenceSource P bound =>
        fixedLanguageRawPlanarIncidenceCSPValue P
          (languageOfList P.palette.right) input.val)
      (planarHolantTarget
        (caiFuBoundedCopyPresentation P bound))).toStructuredFiniteQuery 0

end SymPlGH.Bridge
