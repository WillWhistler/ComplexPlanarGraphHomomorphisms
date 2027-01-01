module

public import SymPlGH.Bridge.SingleRightDynamicCostedFinal
public import SymPlGH.Bridge.Challenge.ChallengePaletteRawRecoveryOfficialMachine

/-!
# Official query writer for a completed dynamic short-row fold

The public input contains the complete encoded host, actual gadget,
and one marker per foreign row. The costed fold emits a zero-foreign
code; palette reinterpretation changes no bytes. The official
recovery machine then writes a planar source-palette Holant query.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Encoding

variable {d : ℕ} {width : ℕ} (P : Presentation d)

/-- The marker list is physically present and has exactly the current
foreign-row count. The equality proof has no encoded bytes. -/
abbrev SingleRightCompleteDynamicInput (width : ℕ) :=
  { pair : SingleRightDynamicState P width × List Unit //
    pair.2.length = foreignVertexCount P.palette pair.1.val.1 }

/-- The bit encoding of `SingleRightCompleteDynamicInput P width`. -/
noncomputable def singleRightCompleteDynamicInputBitEncoding :
    BitEncoding (SingleRightCompleteDynamicInput P width) :=
  BitEncoding.restrict
    (inputEncoding (singleRightDynamicStateBitEncoding P width)
      unitBitEncoding)
    (fun pair => pair.2.length =
      foreignVertexCount P.palette pair.1.val.1)

private theorem dynamicStateAfter_foreignCount
    (initial : SingleRightDynamicState P width)
    (markers : List Unit) :
    foreignVertexCount P.palette
      (stateAfter
        (fun pair : SingleRightDynamicState P width × Unit => pair.1.step)
        initial markers).val.1 =
      foreignVertexCount P.palette initial.val.1 - markers.length := by
  induction markers generalizing initial with
  | nil => simp [stateAfter]
  | cons marker rest ih =>
      change foreignVertexCount P.palette
        (stateAfter
          (fun pair : SingleRightDynamicState P width × Unit => pair.1.step)
          initial.step rest).val.1 = _
      rw [ih, SingleRightDynamicState.step_foreignCount]
      simp only [List.length_cons]
      omega

theorem completeFold_zeroForeign
    (input : SingleRightCompleteDynamicInput P width) :
    foreignVertexCount P.palette
      ((singleRightDynamicFoldProgram P).run input.val).val.1 = 0 := by
  have hcount := dynamicStateAfter_foreignCount P
    input.val.1 input.val.2
  change foreignVertexCount P.palette
    ((singleRightDynamicFoldProgram P).run input.val).val.1 =
      foreignVertexCount P.palette input.val.1.val.1 -
        input.val.2.length at hcount
  rw [input.property] at hcount
  simpa using hcount

/-- The final fold code is certified over the original palette. -/
noncomputable def singleRightCompleteSourceCode
    (input : SingleRightCompleteDynamicInput P width) :
    ClosedPaletteCode P := by
  let final := (singleRightDynamicFoldProgram P).run input.val
  let short := Classical.choose final.property.1
  have hdata := Classical.choose_spec final.property.1
  have hplane := hdata.2
  have hzero : foreignVertexCount P.palette final.val.1 = 0 :=
    completeFold_zeroForeign P input
  have hbase : PalettePlaneCode P.palette final.val.1 :=
    { wellFormed := hplane.wellFormed
      planar := hplane.planar
      colorConsistent :=
        ⟨PaletteSupported.of_extend_of_foreignVertexCount_zero
            P.palette [] [short] final.val.1
            hplane.colorConsistent.1 hzero,
          hplane.colorConsistent.2⟩ }
  exact ⟨final.val.1, hbase, final.property.2.1⟩

noncomputable def completeUnderlyingProgram :
    Program (SingleRightCompleteDynamicInput P width)
      (SingleRightDynamicState P width × List Unit)
      (singleRightCompleteDynamicInputBitEncoding P)
      (inputEncoding (singleRightDynamicStateBitEncoding P width)
        unitBitEncoding) where
  run := Subtype.val
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := id) (function := Subtype.val)
      (raw := (Program.identity
        (singleRightCompleteDynamicInputBitEncoding P)).outputSize)
    · intro _; rfl
    · intro _; rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id) (function := Subtype.val)
      (raw := (Program.identity
        (singleRightCompleteDynamicInputBitEncoding P)).polytime)
    · intro _; rfl
    · intro _; rfl

noncomputable def dynamicStateHostProgram :
    Program (SingleRightDynamicState P width)
      (LabelledCode (fun _ => Bool × ℕ))
      (singleRightDynamicStateBitEncoding P width)
      closedLabelledRawBackedBitEncoding where
  run := fun state => state.val.1
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := Subtype.val)
      (function := fun state : SingleRightDynamicState P width => state.val.1)
      (raw := (projectFirst closedLabelledRawBackedBitEncoding
        closedLabelledRawBackedBitEncoding).outputSize)
    · intro _; rfl
    · intro _; rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := Subtype.val)
      (function := fun state : SingleRightDynamicState P width => state.val.1)
      (raw := (projectFirst closedLabelledRawBackedBitEncoding
        closedLabelledRawBackedBitEncoding).polytime)
    · intro _; rfl
    · intro _; rfl

noncomputable def completeRawHostProgram :
    Program (SingleRightCompleteDynamicInput P width)
      (LabelledCode (fun _ => Bool × ℕ))
      (singleRightCompleteDynamicInputBitEncoding P)
      closedLabelledRawBackedBitEncoding :=
  (dynamicStateHostProgram P).comp
    ((singleRightDynamicFoldProgram P).comp
      (completeUnderlyingProgram P))

/-- The source-palette certificate has exactly the bytes output by the
complete raw-host machine. -/
noncomputable def singleRightCompleteSourceCodeProgram :
    Program (SingleRightCompleteDynamicInput P width)
      (ClosedPaletteCode P)
      (singleRightCompleteDynamicInputBitEncoding P)
      (closedPaletteCodeRawBackedBitEncoding P) where
  run := singleRightCompleteSourceCode P
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := id)
      (function := singleRightCompleteSourceCode P)
      (raw := (completeRawHostProgram P).outputSize)
    · intro _; rfl
    · intro input; rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := singleRightCompleteSourceCode P)
      (raw := (completeRawHostProgram P).polytime)
    · intro _; rfl
    · intro input; rfl

/-- A costed official planar source-palette query writer. -/
noncomputable def singleRightCompleteOfficialQueryProgram :
    Program (SingleRightCompleteDynamicInput P width)
      (PlaneInput P)
      (singleRightCompleteDynamicInputBitEncoding P)
      (planeInputBitEncoding P) :=
  (recoverClosedPaletteInputOfficialProgram P).comp
    (singleRightCompleteSourceCodeProgram P)

/-- `singleRightCompleteOfficialQueryProgram` computes `recoverClosedPaletteInput`. -/
@[simp] theorem singleRightCompleteOfficialQueryProgram_run
    (input : SingleRightCompleteDynamicInput P width) :
    (singleRightCompleteOfficialQueryProgram P).run input =
      recoverClosedPaletteInput P
        (singleRightCompleteSourceCode P input) := rfl

/-- The initial actual host and its exact physical marker list meet
the public input subtype of the official query writer. -/
noncomputable def singleRightCompleteInputOfHost
    (short : Statement.Signature P.K d)
    (hwidth : short.arity = width)
    (host : ClosedPalettePlaneCode
      (P.palette.extend [] [short]))
    (gadget : AdjoinedGadgetRealization P [] [short] width
      (true, P.palette.right.length)) :
    SingleRightCompleteDynamicInput P width :=
  ⟨(singleRightDynamicStateOfHost P short hwidth host gadget,
      List.replicate (foreignVertexCount P.palette host.code) ()),
    by simp⟩

/-- On a certified actual host, the costed writer's source code is
exactly the physical code of the bounded marker fold. -/
theorem singleRightCompleteSourceCodeOfHost_code
    (short : Statement.Signature P.K d)
    (hwidth : short.arity = width)
    (host : ClosedPalettePlaneCode
      (P.palette.extend [] [short]))
    (gadget : AdjoinedGadgetRealization P [] [short] width
      (true, P.palette.right.length)) :
    (singleRightCompleteSourceCode P
      (singleRightCompleteInputOfHost P short hwidth host gadget)).val =
        (singleRightMarkerFinal P short hwidth gadget host).code := by
  exact singleRightDynamicFoldProgram_finalCode
    P short hwidth host gadget

private theorem recoveredInput_eq_of_code_eq
    (first second : ClosedPaletteCode P)
    (hcode : first.val = second.val) :
    recoverClosedPaletteInput P first =
      recoverClosedPaletteInput P second := by
  rcases first with ⟨code, hfirst⟩
  rcases second with ⟨code', hsecond⟩
  simp only at hcode
  subst code'
  rfl

/-- The costed official writer returns the semantic final planar query
of the marker fold, including its raw code and validity certificate. -/
theorem singleRightCompleteOfficialQueryProgram_ofHost
    (short : Statement.Signature P.K d)
    (hwidth : short.arity = width)
    (host : ClosedPalettePlaneCode
      (P.palette.extend [] [short]))
    (gadget : AdjoinedGadgetRealization P [] [short] width
      (true, P.palette.right.length)) :
    (singleRightCompleteOfficialQueryProgram P).run
      (singleRightCompleteInputOfHost P short hwidth host gadget) =
        (singleRightMarkerFinal P short hwidth gadget host).recoveredInput P := by
  let final := singleRightMarkerFinal P short hwidth gadget host
  let finalCode : ClosedPaletteCode P :=
    ⟨final.code, final.plane, final.closed⟩
  have hcode := singleRightCompleteSourceCodeOfHost_code
    P short hwidth host gadget
  have hquery := recoveredInput_eq_of_code_eq P
    (singleRightCompleteSourceCode P
      (singleRightCompleteInputOfHost P short hwidth host gadget))
    finalCode hcode
  exact hquery

/-- The costed writer's official query has the marker fold's exact
projective value, with both free-circle powers explicit. -/
theorem singleRightCompleteOfficialQueryProgram_ofHost_value
    (short : Statement.Signature P.K d)
    (hwidth : short.arity = width)
    (host : ClosedPalettePlaneCode
      (P.palette.extend [] [short]))
    (gadget : AdjoinedGadgetRealization P [] [short] width
      (true, P.palette.right.length)) :
    (d : P.K) ^
        (singleRightMarkerFinal P short hwidth gadget host).code.shape.circles *
      planarHolantTarget P
        ((singleRightCompleteOfficialQueryProgram P).run
          (singleRightCompleteInputOfHost P short hwidth host gadget)) =
      gadget.scalar ^ (foreignVertexCount P.palette host.code) *
        ((d : P.K) ^ host.code.shape.circles *
          holant (P.palette.extend [] [short])
            (host.recoveredInput (P.extend [] [short])).val) := by
  rw [singleRightCompleteOfficialQueryProgram_ofHost]
  exact singleRightMarkerFinal_officialValue
    P short hwidth gadget host

end SymPlGH.Bridge
