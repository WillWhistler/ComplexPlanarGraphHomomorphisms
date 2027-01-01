module

public import SymPlGH.Diagram.OrderedGadgetAnyWidthIdentitySize
public import SymPlGH.Complexity.Structured.ThreadedListFold
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# One standard machine for every identity row

The state word for a natural number is the complete identity gadget at
that width. A unary input provides one physical marker per strand. Each
fold step uses the uniform horizontal-product machine to append one strand.
The identity-size bound controls every prefix state, so the whole fold is a
single polynomial-time two-tape program independent of the width.
-/

@[expose] public section

namespace SymPlGH.Diagram.OrderedGadget

open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

variable {R : Type} {d : ℕ}

noncomputable def rawIdentityStep
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    Program (AnyWidthOperator R d × Unit) (AnyWidthOperator R d)
      (prodBitEncoding
        (anyWidthOperatorBitEncoding signatureEncoding)
        unitBitEncoding)
      (anyWidthOperatorBitEncoding signatureEncoding) := by
  let operatorEncoding := anyWidthOperatorBitEncoding signatureEncoding
  let first := projectFirst operatorEncoding unitBitEncoding
  let second := constant
    (prodBitEncoding operatorEncoding unitBitEncoding)
    operatorEncoding
    (⟨1, strand R d⟩ : AnyWidthOperator R d)
  exact (anyWidthHorizontalJuxtaposeProgramRawBacked
    signatureEncoding).comp (first.fanout second)

@[simp] theorem rawIdentityStep_run
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (operator : AnyWidthOperator R d) (marker : Unit) :
    (rawIdentityStep signatureEncoding).run (operator, marker) =
      operator.horizontalJuxtapose ⟨1, strand R d⟩ := by
  simp [rawIdentityStep]

def identityOperator (width : ℕ) : AnyWidthOperator R d :=
  ⟨width, identity R d width⟩

private theorem identityOperator_succ (width : ℕ) :
    (identityOperator (R := R) (d := d) width).horizontalJuxtapose
      ⟨1, strand R d⟩ =
    identityOperator (R := R) (d := d) (width + 1) := by
  rfl

theorem identityStep_input_encode
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (input : ℕ × Unit) :
    (prodBitEncoding
      (anyWidthOperatorBitEncoding signatureEncoding)
      unitBitEncoding).encode
        (identityOperator input.1, input.2) =
      (prodBitEncoding
        (identityWordEncoding signatureEncoding)
        unitBitEncoding).encode input := by
  rfl

theorem identityStep_output_encode
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (input : ℕ × Unit) :
    (anyWidthOperatorBitEncoding signatureEncoding).encode
        ((rawIdentityStep signatureEncoding).run
          (identityOperator input.1, input.2)) =
      (identityWordEncoding signatureEncoding).encode
        (input.1 + 1) := by
  rw [rawIdentityStep_run, identityOperator_succ]
  rfl

noncomputable def identityStep
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    Program (ℕ × Unit) ℕ
      (prodBitEncoding
        (identityWordEncoding signatureEncoding)
        unitBitEncoding)
      (identityWordEncoding signatureEncoding) where
  run input := input.1 + 1
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := fun input : ℕ × Unit =>
        (identityOperator input.1, input.2))
      (function := fun input : ℕ × Unit => input.1 + 1)
      (raw := (rawIdentityStep signatureEncoding).outputSize)
    · exact identityStep_input_encode signatureEncoding
    · exact identityStep_output_encode signatureEncoding
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun input : ℕ × Unit =>
        (identityOperator input.1, input.2))
      (function := fun input : ℕ × Unit => input.1 + 1)
      (raw := (rawIdentityStep signatureEncoding).polytime)
    · exact identityStep_input_encode signatureEncoding
    · exact identityStep_output_encode signatureEncoding

theorem identityStep_stateAfter
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (initial : ℕ) (consumed : List Unit) :
    stateAfter (identityStep signatureEncoding).run
        initial consumed = initial + consumed.length := by
  induction consumed generalizing initial with
  | nil => simp [stateAfter]
  | cons marker rest induction =>
      change stateAfter (identityStep signatureEncoding).run
        (initial + 1) rest = _
      rw [induction]
      simp only [List.length_cons]
      omega

theorem identityStep_prefix_size
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    IntermediateStateSizeBound
      (identityWordEncoding signatureEncoding)
      unitBitEncoding
      (identityStep signatureEncoding).run
      (monomialMajorant
        ((4 * (1000 * 125001 ^ 3) + 9) * 2 ^ 9) 9) := by
  intro initial entries consumed remaining hprefix
  let inputSize :=
    (inputEncoding (identityWordEncoding signatureEncoding)
      unitBitEncoding).size (initial, entries)
  have hinputSize : inputSize =
      2 * (identityWordEncoding signatureEncoding).size initial + 1 +
        (listBitEncoding unitBitEncoding).size entries := by
    exact prodBitEncoding_size _ _ _
  have hinitial :=
    identityWordEncoding_size_atLeast_width
      signatureEncoding initial
  have hentries := length_le_listBitEncodingSize
    unitBitEncoding entries
  have hconsumed : consumed.length ≤ entries.length := by
    rw [hprefix]
    simp
  have hdimension : initial + consumed.length + 1 ≤
      2 * (inputSize + 1) := by
    omega
  have hpower :
      (initial + consumed.length + 1) ^ 9 ≤
        (2 * (inputSize + 1)) ^ 9 := by gcongr
  have hbound := identityWordEncoding_size_le
    signatureEncoding (initial + consumed.length)
  rw [identityStep_stateAfter]
  calc
    (identityWordEncoding signatureEncoding).size
        (initial + consumed.length) ≤
      (4 * (1000 * 125001 ^ 3) + 9) *
        (initial + consumed.length + 1) ^ 9 := hbound
    _ ≤ (4 * (1000 * 125001 ^ 3) + 9) *
        (2 * (inputSize + 1)) ^ 9 := by gcongr
    _ = (monomialMajorant
        ((4 * (1000 * 125001 ^ 3) + 9) * 2 ^ 9) 9).eval
          inputSize := by
      rw [monomialMajorant_eval]
      ring

noncomputable def identityStateToOperator
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    Program ℕ (AnyWidthOperator R d)
      (identityWordEncoding signatureEncoding)
      (anyWidthOperatorBitEncoding signatureEncoding) where
  run := identityOperator
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := id)
      (function := identityOperator (R := R) (d := d))
      (raw := (Program.identity
        (identityWordEncoding signatureEncoding)).outputSize)
    · intro _; rfl
    · intro _; rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := identityOperator (R := R) (d := d))
      (raw := (Program.identity
        (identityWordEncoding signatureEncoding)).polytime)
    · intro _; rfl
    · intro _; rfl

/-- A uniform standard two-tape printer for the complete planar identity
operator at every unary-specified width, including zero. -/
noncomputable def anyWidthIdentityProgramRawBacked
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    Program ℕ (AnyWidthOperator R d)
      unaryNatBitEncoding
      (anyWidthOperatorBitEncoding signatureEncoding) := by
  let stateEncoding := identityWordEncoding signatureEncoding
  let initial := constant unaryNatBitEncoding stateEncoding 0
  let markers := unaryMarkers
  let loop := threadedListFold stateEncoding unitBitEncoding
    (identityStep signatureEncoding)
    ((4 * (1000 * 125001 ^ 3) + 9) * 2 ^ 9) 9
    (identityStep_prefix_size signatureEncoding)
  exact ((identityStateToOperator signatureEncoding).comp
    (loop.comp (initial.fanout markers))).transport
      (fun width => identityOperator (R := R) (d := d) width)
      (by
        intro width
        change identityOperator (R := R) (d := d)
          ((threadedListFold stateEncoding unitBitEncoding
            (identityStep signatureEncoding)
            ((4 * (1000 * 125001 ^ 3) + 9) * 2 ^ 9) 9
            (identityStep_prefix_size signatureEncoding)).run
              (0, List.replicate width ())) =
          identityOperator (R := R) (d := d) width
        rw [threadedListFold_run, foldWords_eq_stateAfter,
          identityStep_stateAfter]
        simp)

/-- The identity program returns the identity gadget. -/
@[simp] theorem anyWidthIdentityProgramRawBacked_run
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (width : ℕ) :
    (anyWidthIdentityProgramRawBacked signatureEncoding).run width =
      (⟨width, identity R d width⟩ : AnyWidthOperator R d) :=
  rfl

end SymPlGH.Diagram.OrderedGadget
