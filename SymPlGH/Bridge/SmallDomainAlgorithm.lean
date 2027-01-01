module

public import SymPlGH.Bridge.SmallDomainWeightLookup
public import SymPlGH.Bridge.Challenge.ChallengeClosedOfficialEncoding
public import SymPlGH.Bridge.Challenge.ChallengeValueMachine
public import SymPlGH.Bridge.Challenge.ChallengeFramedEvaluator
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.Conditional

/-!
# A complete singleton-domain polynomial-time branch

The evaluator erases the checked planar input to its raw code, extracts side
labels, selects certified fixed-palette weights, multiplies them using the
globally bounded product fold, and converts exact coordinates to the public
value word. The semantic equation is the one-assignment Holant formula.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

noncomputable section

/-- A structured program for erasing the input certificate under the
challenge's Boolean bitization of its public word. -/
noncomputable def planeInputRawCodeProgram {d : ℕ}
    (P : Presentation d) :
    Program (PlaneInput P) RawCode
      (planeInputBitEncoding P) rawCodeBitEncoding where
  run := Subtype.val
  outputSize :=
    ClosedOfficialEncoding.planeInput_rawCode_outputSize P
  polytime :=
    ClosedOfficialEncoding.planeInput_rawCode_polytime P

/-- The singleton-domain evaluator under the two Boolean representations.
Its components are each explicit structured standard-machine programs. -/
noncomputable def oneDomainBitizedEvaluatorProgram
    (P : Presentation 1) :
    Program (PlaneInput P) P.K
      (planeInputBitEncoding P) (valueBitEncoding P) :=
  (((presentation_value_encoding_adapters P).toStatementProgram).comp
    ((oneDomainRawProductProgram P).comp
      (planeInputRawCodeProgram P))).transport
        (fun input => holant P.palette input.val)
        (fun input => by
          change
            ((input.val.left.map
              (fun row => oneDomainLabelWeight
                P.palette.left row.label)) ++
             (input.val.right.map
              (fun row => oneDomainLabelWeight
                P.palette.right row.label))).prod =
              holant P.palette input.val
          exact (P.holant_oneDomain_eq_label_product
            input.val input.property.1).symm)

/-- `oneDomainBitizedEvaluatorProgram` computes `holant`. -/
@[simp] theorem oneDomainBitizedEvaluatorProgram_run
    (P : Presentation 1) (input : PlaneInput P) :
    (oneDomainBitizedEvaluatorProgram P).run input =
      holant P.palette input.val := rfl

/-- Extract the physical edge count from the flattened raw-code word. -/
noncomputable def rawEdgeCountProgram :
    Program RawCode ℕ rawCodeBitEncoding natBitEncoding := by
  let raw := projectFirst natBitEncoding
    ClosedPortTableUniform.flatSidesEncoding
  refine {
    run := fun code => code.edgeCount
    outputSize := ?_
    polytime := ?_
  }
  · exact PolynomialOutputSize.transport_encoding
      ClosedPortTableUniform.flattenCode
      (fun code : RawCode => code.edgeCount)
      ClosedPortTableUniform.flattenCode_encode_eq
      (fun _ => rfl) raw.outputSize
  · exact PolytimeComputable.transport_encoding
      ClosedPortTableUniform.flattenCode
      (fun code : RawCode => code.edgeCount)
      ClosedPortTableUniform.flattenCode_encode_eq
      (fun _ => rfl) raw.polytime

/-- Test the edge count using the canonical binary-natural equality
machine. -/
noncomputable def rawEdgeCountZeroProgram :
    Program RawCode Bool rawCodeBitEncoding boolBitEncoding :=
  (equal.comp
    (rawEdgeCountProgram.fanout
      (constant rawCodeBitEncoding natBitEncoding 0))).transport
        (fun code => decide (code.edgeCount = 0))
        (fun _ => rfl)

/-- The zero edge test checks that the code has no edges. -/
@[simp] theorem rawEdgeCountZeroProgram_run
    (code : RawCode) :
    rawEdgeCountZeroProgram.run code =
      decide (code.edgeCount = 0) := rfl

/-- On a raw empty-domain code, return the nullary product if there are
zero edges and zero otherwise. -/
noncomputable def zeroDomainRawEvaluatorProgram
    (P : Presentation 0) :
    Program RawCode P.K rawCodeBitEncoding P.bitEncoding :=
  ((selectByBool P.bitEncoding).comp
    (rawEdgeCountZeroProgram.fanout
      ((zeroDomainRawProductProgram P).fanout
        (constant rawCodeBitEncoding P.bitEncoding 0)))).transport
          (fun code =>
            if code.edgeCount = 0 then
              ((code.left.map
                (fun row => zeroDomainLabelWeight
                  P.palette.left row.label)) ++
               (code.right.map
                (fun row => zeroDomainLabelWeight
                  P.palette.right row.label))).prod
            else 0)
          (fun code => by
            by_cases h : code.edgeCount = 0 <;>
              simp [h])

/-- The zero domain evaluator returns the product of the label weights when there are no edges and
    zero otherwise. -/
@[simp] theorem zeroDomainRawEvaluatorProgram_run
    (P : Presentation 0) (code : RawCode) :
    (zeroDomainRawEvaluatorProgram P).run code =
      if code.edgeCount = 0 then
        ((code.left.map
          (fun row => zeroDomainLabelWeight
            P.palette.left row.label)) ++
         (code.right.map
          (fun row => zeroDomainLabelWeight
            P.palette.right row.label))).prod
      else 0 := rfl

end

end SymPlGH.Bridge
