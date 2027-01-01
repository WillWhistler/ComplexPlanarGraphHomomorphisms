module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWDiagonalFinisherExceptional
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWFixedDegreeModelTransport
public import SymPlGH.Bridge.Palette.PaletteLabelTableProgram
public import SymPlGH.Statement.RawCodeLabelRenamingValue

/-!
# Fixed-degree binary source to one adjoined target row

A fixed-degree binary source has equality rows labelled by their
arity and one right signature. On a fixed-degree model
only one equality label occurs. This file maps that label to an
explicit named equality row of the target palette, maps the binary row
to one adjoined right label, and preserves the literal planar code.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

variable (P : Presentation 2) (M : Matrix (Fin 2) (Fin 2) P.K)

abbrev coverSignature (P : Presentation 2) (M : Matrix (Fin 2) (Fin 2) P.K) :=
  caiFuBinaryCoreSignature (fun p : Fin 2 → Fin 2 => M (p 0) (p 1))

noncomputable abbrev BooleanCSPCaiFuGWCoverFixedDegreeLabelBridge.coverSingle (P : Presentation 2) (M : Matrix (Fin 2) (Fin 2) P.K) :=
  caiFuGWBinarySinglePresentation P M
open BooleanCSPCaiFuGWCoverFixedDegreeLabelBridge

abbrev coverAdjoined (P : Presentation 2) (M : Matrix (Fin 2) (Fin 2) P.K) :=
  P.extend [] [coverSignature P M]

noncomputable abbrev coverFixedInput (P : Presentation 2)
    (M : Matrix (Fin 2) (Fin 2) P.K) (k : ℕ) :=
  CaiFuGWBinaryPlaneFixedDegreeModel (coverSingle P M) k

/-- The bounded-copy source labels every fixed-degree left row by
exactly its degree, and every singleton right row by zero. -/
theorem guo_williams_fixed_binary_source_labels
    (k : ℕ) (input : coverFixedInput P M k) :
    (∀ row ∈ input.val.val.val.left, row.label = k) ∧
    (∀ row ∈ input.val.val.val.right, row.label = 0) := by
  constructor
  · intro row hrow
    obtain ⟨hlabel, harity⟩ :=
      input.val.val.property.1.1 row hrow
    have hcopy :
        ((caiFuBoundedCopyPalette (coverSingle P M).palette.right 4).left.get
          ⟨row.label, hlabel⟩).arity = row.label := by
      simp [caiFuBoundedCopyPalette, List.get_eq_getElem,
        List.getElem_map, List.getElem_range, caiFuCopySignature]
    have hdegree := harity.trans hcopy
    exact (hdegree.symm.trans (input.property row hrow))
  · intro row hrow
    obtain ⟨hlabel, _⟩ := input.val.val.property.1.2.1 row hrow
    have : row.label < 1 := by
      simpa [coverSingle, caiFuGWBinarySinglePresentation,
        caiFuGWBinarySinglePalette, caiFuBoundedCopyPresentation,
        caiFuBoundedCopyPalette, Presentation.withPalette] using hlabel
    omega

/-- A row value is unchanged when its actual source signature is
copied to one new fixed target label. -/
private theorem rowValue_mapLabel_of_sameSignature
    {e : ℕ} (source target : List (Statement.Signature P.K 2))
    (assignment : Fin e → Fin 2) (row : Row e)
    (hvalid : row.Valid source) (newLabel : Fin target.length)
    (hsig : target.get newLabel =
      source.get ⟨row.label, hvalid.choose⟩) :
    rowValue target assignment
      (row.mapLabel (fun _ => newLabel.val)) =
      rowValue source assignment row := by
  obtain ⟨hlabel, harity⟩ := hvalid
  let value (sig : Statement.Signature P.K 2) : P.K :=
    if h : row.ports.length = sig.arity then
      sig.table (fun i => assignment
        (row.ports.get ⟨i.val, by simp [h, i.isLt]⟩))
    else 0
  have heq := congrArg value hsig
  change (if h : newLabel.val < target.length then
      value (target.get ⟨newLabel.val, h⟩) else 0) =
    (if h : row.label < source.length then
      value (source.get ⟨row.label, h⟩) else 0)
  simp only [dite_eq_left newLabel.isLt, dite_eq_left hlabel]
  exact heq

/-- The fixed-degree model uses the actual `k`th equality signature,
including its nullary and repeated-port cases. -/
theorem coverFixed_leftSignature
    (k : ℕ) (input : coverFixedInput P M k)
    (row : Row input.val.val.val.edgeCount)
    (hrow : row ∈ input.val.val.val.left)
    (hvalid : row.Valid
      (caiFuBoundedCopyPresentation (coverSingle P M) 4).palette.left) :
    (caiFuBoundedCopyPresentation (coverSingle P M) 4).palette.left.get
      ⟨row.label, hvalid.choose⟩ =
        caiFuCopySignature (F := P.K) k := by
  have hlabel := (guo_williams_fixed_binary_source_labels P M k input).1 row hrow
  simp [caiFuBoundedCopyPresentation, caiFuBoundedCopyPalette,
    hlabel, List.get_eq_getElem, List.getElem_map, List.getElem_range]
  rfl

theorem coverFixed_rightSignature
    (k : ℕ) (input : coverFixedInput P M k)
    (row : Row input.val.val.val.edgeCount)
    (hrow : row ∈ input.val.val.val.right)
    (hvalid : row.Valid
      (caiFuBoundedCopyPresentation (coverSingle P M) 4).palette.right) :
    (caiFuBoundedCopyPresentation (coverSingle P M) 4).palette.right.get
      ⟨row.label, hvalid.choose⟩ = coverSignature P M := by
  have hlabel := (guo_williams_fixed_binary_source_labels P M k input).2 row hrow
  simp [coverSingle, caiFuGWBinarySinglePresentation,
    caiFuGWBinarySinglePalette, caiFuBoundedCopyPresentation,
    caiFuBoundedCopyPalette, Presentation.withPalette,
    hlabel, coverSignature, List.get_eq_getElem]
  rfl

theorem rowValid_mapLabel_of_sameSignature
    {e : ℕ} (source target : List (Statement.Signature P.K 2))
    (row : Row e) (hvalid : row.Valid source)
    (newLabel : Fin target.length)
    (hsig : target.get newLabel =
      source.get ⟨row.label, hvalid.choose⟩) :
    (row.mapLabel (fun _ => newLabel.val)).Valid target := by
  obtain ⟨hlabel, harity⟩ := hvalid
  refine ⟨newLabel.isLt, ?_⟩
  change row.ports.length =
    (target.get ⟨newLabel.val, newLabel.isLt⟩).arity
  rw [hsig]
  exact harity

def coverFixedLeftImages (eqIndex : ℕ) : List ℕ :=
  List.replicate 6 eqIndex

def coverFixedRightImages : List ℕ :=
  [P.palette.right.length]

theorem cover_fixed_left_image
    (eqIndex : Fin P.palette.left.length) (k : ℕ)
    (input : coverFixedInput P M k)
    (row : Row input.val.val.val.edgeCount)
    (hrow : row ∈ input.val.val.val.left) :
    numericImage (coverFixedLeftImages eqIndex.val) row.label =
      eqIndex.val := by
  have hlabel := (guo_williams_fixed_binary_source_labels P M k input).1 row hrow
  have hvalid := input.val.val.property.1.1 row hrow
  have hk : k < 6 := by
    simpa [caiFuBoundedCopyPresentation, caiFuBoundedCopyPalette,
      hlabel] using hvalid.choose
  rw [hlabel]
  interval_cases k <;> simp [coverFixedLeftImages, numericImage]

theorem cover_fixed_right_image
    (k : ℕ) (input : coverFixedInput P M k)
    (row : Row input.val.val.val.edgeCount)
    (hrow : row ∈ input.val.val.val.right) :
    numericImage (coverFixedRightImages P) row.label =
      P.palette.right.length := by
  have hlabel := (guo_williams_fixed_binary_source_labels P M k input).2 row hrow
  simp [coverFixedRightImages, numericImage, hlabel]

theorem cover_fixed_left_target_signature
    (eqIndex : Fin P.palette.left.length) (k : ℕ)
    (heq : P.palette.left.get eqIndex =
      caiFuCopySignature (F := P.K) k) :
    (coverAdjoined P M).palette.left.get
      ⟨eqIndex.val, by simpa [coverAdjoined, Presentation.extend,
        Palette.extend] using eqIndex.isLt⟩ =
      caiFuCopySignature (F := P.K) k := by
  simpa [coverAdjoined, Presentation.extend, Palette.extend] using heq

theorem cover_fixed_right_target_signature :
    (coverAdjoined P M).palette.right.get
      ⟨P.palette.right.length, by
        simp [coverAdjoined, Presentation.extend, Palette.extend]⟩ =
      coverSignature P M := by
  simp [coverAdjoined, Presentation.extend, Palette.extend,
    List.get_eq_getElem]

/-- The fixed-degree copy/cover source is relabelled into one named
same-shore equality row and one appended cover row. The raw ports,
edge names and cyclic orders are unchanged. -/
noncomputable def guoWilliamsFixedBinaryToAdjoined
    (eqIndex : Fin P.palette.left.length) (k : ℕ)
    (heq : P.palette.left.get eqIndex =
      caiFuCopySignature (F := P.K) k)
    (input : coverFixedInput P M k) :
    PlaneInput (coverAdjoined P M) := by
  let code := input.val.val.val
  let left := numericImage (coverFixedLeftImages eqIndex.val)
  let right := numericImage (coverFixedRightImages P)
  let printed := code.mapLabels left right
  have hwell : printed.WellFormed (coverAdjoined P M).palette := by
    obtain ⟨hl, hr, hle, hre⟩ := input.val.val.property.1
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro row hrow
      obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hrow
      have hvalid := hl old hold
      have hsig : (coverAdjoined P M).palette.left.get
          ⟨eqIndex.val, by simpa [coverAdjoined, Presentation.extend,
            Palette.extend] using eqIndex.isLt⟩ =
          (caiFuBoundedCopyPresentation (coverSingle P M) 4).palette.left.get
            ⟨old.label, hvalid.choose⟩ := by
        rw [cover_fixed_left_target_signature P M eqIndex k heq]
        exact (coverFixed_leftSignature P M k input old hold hvalid).symm
      have hrowMap : old.mapLabel left =
          old.mapLabel (fun _ => eqIndex.val) := by
        simp [Row.mapLabel, left,
          cover_fixed_left_image P M eqIndex k input old hold]
      rw [hrowMap]
      exact rowValid_mapLabel_of_sameSignature P _ _ old hvalid _ hsig
    · intro row hrow
      obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hrow
      have hvalid := hr old hold
      have hsig : (coverAdjoined P M).palette.right.get
          ⟨P.palette.right.length, by
            simp [coverAdjoined, Presentation.extend, Palette.extend]⟩ =
          (caiFuBoundedCopyPresentation (coverSingle P M) 4).palette.right.get
            ⟨old.label, hvalid.choose⟩ := by
        rw [cover_fixed_right_target_signature P]
        exact (coverFixed_rightSignature P M k input old hold hvalid).symm
      have hrowMap : old.mapLabel right =
          old.mapLabel (fun _ => P.palette.right.length) := by
        simp [Row.mapLabel, right,
          cover_fixed_right_image P M k input old hold]
      rw [hrowMap]
      exact rowValid_mapLabel_of_sameSignature P _ _ old hvalid _ hsig
    · change ∀ edge : Fin code.edgeCount,
        (sidePorts (code.left.map (Row.mapLabel left))).count edge = 1
      simpa only [sidePorts_mapLabel] using hle
    · change ∀ edge : Fin code.edgeCount,
        (sidePorts (code.right.map (Row.mapLabel right))).count edge = 1
      simpa only [sidePorts_mapLabel] using hre
  exact ⟨printed, hwell, code.isPlane_mapLabels left right input.val.val.property.2⟩

/-- Exact source value is preserved by the literal fixed-degree label
table, without a scalar factor. -/
theorem guoWilliamsFixedBinaryToAdjoined_value
    (eqIndex : Fin P.palette.left.length) (k : ℕ)
    (heq : P.palette.left.get eqIndex =
      caiFuCopySignature (F := P.K) k)
    (input : coverFixedInput P M k) :
    planarHolantTarget (coverAdjoined P M)
        (guoWilliamsFixedBinaryToAdjoined P M eqIndex k heq input) =
      planarHolantTarget
        (caiFuBoundedCopyPresentation (coverSingle P M) 4)
        input.val.val := by
  let code := input.val.val.val
  let left := numericImage (coverFixedLeftImages eqIndex.val)
  let right := numericImage (coverFixedRightImages P)
  change holant (coverAdjoined P M).palette
    (code.mapLabels left right) =
      holant (caiFuBoundedCopyPresentation (coverSingle P M) 4).palette code
  apply code.holant_mapLabels _ _ left right
  · intro assignment row hrow
    have hvalid := input.val.val.property.1.1 row hrow
    have hsig : (coverAdjoined P M).palette.left.get
        ⟨eqIndex.val, by simpa [coverAdjoined, Presentation.extend,
          Palette.extend] using eqIndex.isLt⟩ =
        (caiFuBoundedCopyPresentation (coverSingle P M) 4).palette.left.get
          ⟨row.label, hvalid.choose⟩ := by
      rw [cover_fixed_left_target_signature P M eqIndex k heq]
      exact (coverFixed_leftSignature P M k input row hrow hvalid).symm
    have hrowMap : row.mapLabel left =
        row.mapLabel (fun _ => eqIndex.val) := by
      simp [Row.mapLabel, left,
        cover_fixed_left_image P M eqIndex k input row hrow]
    rw [hrowMap]
    exact rowValue_mapLabel_of_sameSignature P _ _ assignment row hvalid _ hsig
  · intro assignment row hrow
    have hvalid := input.val.val.property.1.2.1 row hrow
    have hsig : (coverAdjoined P M).palette.right.get
        ⟨P.palette.right.length, by
          simp [coverAdjoined, Presentation.extend, Palette.extend]⟩ =
        (caiFuBoundedCopyPresentation (coverSingle P M) 4).palette.right.get
          ⟨row.label, hvalid.choose⟩ := by
      rw [cover_fixed_right_target_signature P]
      exact (coverFixed_rightSignature P M k input row hrow hvalid).symm
    have hrowMap : row.mapLabel right =
        row.mapLabel (fun _ => P.palette.right.length) := by
      simp [Row.mapLabel, right,
        cover_fixed_right_image P M k input row hrow]
    rw [hrowMap]
    exact rowValue_mapLabel_of_sameSignature P _ _ assignment row hvalid _ hsig

/-- Standard TM2 source printer for the literal fixed-degree label
table. Both subtype certificates are erased at zero cost; the finite
table is printed by `fixedPaletteLabelRawProgram`, and the official
target byte encoding is restored after validation. -/
noncomputable def guoWilliamsFixedBinaryToAdjoinedProgram
    (eqIndex : Fin P.palette.left.length) (k : ℕ)
    (heq : P.palette.left.get eqIndex =
      caiFuCopySignature (F := P.K) k) :
    Program (coverFixedInput P M k) (PlaneInput (coverAdjoined P M))
      (caiFuGWBinaryPlaneFixedDegreeModelBitEncoding (coverSingle P M) k)
      (planeInputBitEncoding (coverAdjoined P M)) := by
  let source := caiFuBoundedCopyPresentation (coverSingle P M) 4
  let target := coverAdjoined P M
  let eraseDegree := Program.eraseSubtype
    (planeInputBitEncoding source)
    (fun input : PlaneInput source =>
      ∀ row ∈ input.val.left,
        row.ports.length = 3 ∨ row.ports.length = 4)
  let eraseFixed := caiFuGWBinaryPlaneFixedToDegree34Program (coverSingle P M) k
  let eraseSource := (erasePlaneInputProgram source).comp
    (eraseDegree.comp eraseFixed)
  let raw := (fixedPaletteLabelRawProgram
    (coverFixedLeftImages eqIndex.val)
    (coverFixedRightImages P)).comp eraseSource
  let translated : Program (coverFixedInput P M k) (PlaneInput target)
      (caiFuGWBinaryPlaneFixedDegreeModelBitEncoding (coverSingle P M) k)
      (planeInputRawBackedBitEncoding target) :=
    { run := guoWilliamsFixedBinaryToAdjoined P M eqIndex k heq
      outputSize := by
        exact PolynomialOutputSize.transport_encoding
          (inputMap := id)
          (rawFunction := raw.run)
          (function := guoWilliamsFixedBinaryToAdjoined P M eqIndex k heq)
          (fun _ => rfl) (fun _ => rfl) raw.outputSize
      polytime := by
        exact PolytimeComputable.transport_encoding
          (inputMap := id)
          (rawFunction := raw.run)
          (function := guoWilliamsFixedBinaryToAdjoined P M eqIndex k heq)
          (fun _ => rfl) (fun _ => rfl) raw.polytime }
  exact (planeInputRawBackedToOfficialProgram target).comp translated

/-- The program to the adjoined presentation computes the adjoined input. -/
@[simp] theorem guoWilliamsFixedBinaryToAdjoinedProgram_run
    (eqIndex : Fin P.palette.left.length) (k : ℕ)
    (heq : P.palette.left.get eqIndex =
      caiFuCopySignature (F := P.K) k)
    (input : coverFixedInput P M k) :
    (guoWilliamsFixedBinaryToAdjoinedProgram P M eqIndex k heq).run input =
      guoWilliamsFixedBinaryToAdjoined P M eqIndex k heq input := by
  apply Subtype.ext
  rfl

/-- One paid query changes the fixed-degree binary source's physical
labels while retaining all ports and the exact partition value. -/
noncomputable def guoWilliamsFixedBinaryToAdjoinedFiniteQuery
    (eqIndex : Fin P.palette.left.length) (k : ℕ)
    (heq : P.palette.left.get eqIndex =
      caiFuCopySignature (F := P.K) k) :
    StructuredFiniteQuery
      (caiFuGWBinaryPlaneFixedDegreeModelBitEncoding (coverSingle P M) k)
      (planeInputBitEncoding (coverAdjoined P M))
      (valueBitEncoding P) (valueBitEncoding P)
      (fun input : coverFixedInput P M k =>
        planarHolantTarget
          (caiFuBoundedCopyPresentation (coverSingle P M) 4)
          input.val.val)
      (planarHolantTarget (coverAdjoined P M)) :=
  ({ transformProgram :=
       guoWilliamsFixedBinaryToAdjoinedProgram P M eqIndex k heq
     recoverProgram := projectSecond
       (caiFuGWBinaryPlaneFixedDegreeModelBitEncoding (coverSingle P M) k)
       (valueBitEncoding P)
     correct := fun input => by
       simpa only [projectSecond_run,
         guoWilliamsFixedBinaryToAdjoinedProgram_run,
         coverAdjoined, Presentation.extend] using
         (guoWilliamsFixedBinaryToAdjoined_value P M eqIndex k heq input) } :
    ProgramRecovery
      (caiFuGWBinaryPlaneFixedDegreeModelBitEncoding (coverSingle P M) k)
      (planeInputBitEncoding (coverAdjoined P M))
      (valueBitEncoding P) (valueBitEncoding P)
      (fun input : coverFixedInput P M k =>
        planarHolantTarget
          (caiFuBoundedCopyPresentation (coverSingle P M) 4)
          input.val.val)
      (planarHolantTarget (coverAdjoined P M))).toStructuredFiniteQuery 0

abbrev coverMatrix (P : Presentation 2) := guoWilliamsGenerator (0 : P.K) 1

/-- The fixed-degree to adjoined-row map for the cover matrix. -/
noncomputable abbrev guoWilliamsCoverFixedToAdjoined :=
  guoWilliamsFixedBinaryToAdjoined P (coverMatrix P)

/-- The program of the fixed-degree to adjoined-row map for the cover matrix. -/
noncomputable abbrev guoWilliamsCoverFixedToAdjoinedProgram :=
  guoWilliamsFixedBinaryToAdjoinedProgram P (coverMatrix P)

/-- The cover program computes the adjoined input. -/
@[simp] theorem guoWilliamsCoverFixedToAdjoinedProgram_run
    (eqIndex : Fin P.palette.left.length) (k : ℕ)
    (heq : P.palette.left.get eqIndex = caiFuCopySignature (F := P.K) k)
    (input : coverFixedInput P (coverMatrix P) k) :
    (guoWilliamsCoverFixedToAdjoinedProgram P eqIndex k heq).run input =
      guoWilliamsCoverFixedToAdjoined P eqIndex k heq input :=
  guoWilliamsFixedBinaryToAdjoinedProgram_run P (coverMatrix P) eqIndex k heq input

/-- The finite-query reduction of the fixed-degree to adjoined-row map for the cover matrix. -/
noncomputable abbrev guoWilliamsCoverFixedToAdjoinedFiniteQuery :=
  guoWilliamsFixedBinaryToAdjoinedFiniteQuery P (coverMatrix P)

end SymPlGH.Bridge
