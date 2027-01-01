module

public import SymPlGH.Problem.TwoSorted.TwoSortedTaggedFiniteQuery
public import SymPlGH.Problem.TwoSorted.TwoSortedMarkedComponents
public import SymPlGH.Complexity.Structured.FramedListProofErasedForall
public import SymPlGH.Bridge.Challenge.ChallengeFieldListProduct

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-!
# Bare two-sorted block graphs to public planar GH

Intrinsic shore records are computed from the public two-sorted input and
retained by component extraction. Each connected tagged component makes
the rooted public GH queries selected by its own root shore. The exact
component values are multiplied in the fixed presented field.
-/

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open SymPlGH.GHStatement
open PlanarHom.Complexity
open PlanarHom.HomogeneousSourceOrientation
open SymPlGH
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

noncomputable section

abbrev TwoSortedPublicForwardAll.answerBits {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours) :=
  SymPlGH.Bridge.valueBitEncoding
    P.symmetricBlockPresentation.field.toValueCodecPresentation
open TwoSortedPublicForwardAll

/-- Each computed component carries a proof-only connectedness and typing
certificate. Its encoded word still contains exactly the intrinsic shore
records written from the public input. -/
def certifiedMarkedComponentCodes (input : PlaneInput) :
    List TaggedComponent :=
  listSubtypeOfForall connectedTypedGraph
    (markedComponentCodes input)
    (markedComponentCodes_promises input)

/-- The certified component codes are the marked component codes. -/
@[simp] theorem certifiedMarkedComponentCodes_map_val
    (input : PlaneInput) :
    (certifiedMarkedComponentCodes input).map Subtype.val =
      markedComponentCodes input :=
  listSubtypeOfForall_map_val connectedTypedGraph _ _

/-- The component certificates are attached by an identity word map after
the physical component writer. -/
def certifiedMarkedComponentCodesProgram :
    Program PlaneInput (List TaggedComponent)
      publicInputBits
      (listBitEncoding taggedComponentBits) := by
  have hcert : ∀ input : PlaneInput,
      ∀ code ∈ markedComponentCodesProgram.run input,
        connectedTypedGraph code := by
    intro input code hcode
    exact markedComponentCodes_promises input code hcode
  exact (proofErasedForallListProgram connectedTypedGraph
    MixedCode.encoding.toFinEncoding).comp
      (markedComponentCodesProgram.certifyOutput hcert)

/-- Running `certifiedMarkedComponentCodesProgram` on `input` returns
    `certifiedMarkedComponentCodes input`. -/
@[simp] theorem certifiedMarkedComponentCodesProgram_run
    (input : PlaneInput) :
    certifiedMarkedComponentCodesProgram.run input =
      certifiedMarkedComponentCodes input := rfl

/-- Factor the declared bare block value over the certified connected
tagged components, including the empty input. -/
theorem bareValue_eq_certifiedMarkedComponentProduct
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (input : PlaneInput) :
    bareValue P input =
      ((certifiedMarkedComponentCodes input).map
        (fun code => taggedComponentValue P code.val)).prod := by
  rw [bareValue_eq_taggedComponentProduct P input]
  have h := congrArg
    (fun codes : List MixedCode =>
      (codes.map (taggedComponentValue P)).prod)
    (certifiedMarkedComponentCodes_map_val input)
  simpa only [List.map_map, Function.comp_def] using h.symm

/-- Multiply the connected answers by the fixed presentation's physical
field-product machine. -/
def bareComponentProductProgram
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours) :
    Program (PlaneInput × List P.field.K) P.field.K
      (prodBitEncoding publicInputBits
        (listBitEncoding (answerBits P)))
      (answerBits P) :=
  (SymPlGH.Bridge.bitizedFieldListProductProgram
    P.field.toValueCodecPresentation).comp
    (projectSecond publicInputBits
      (listBitEncoding (answerBits P)))

/-- Running `bareComponentProductProgram` on `input` returns `input.2.prod`. -/
@[simp] theorem bareComponentProductProgram_run
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (input : PlaneInput × List P.field.K) :
    (bareComponentProductProgram P).run input =
      input.2.prod := by
  change (SymPlGH.Bridge.bitizedFieldListProductProgram
    P.field.toValueCodecPresentation).run input.2 = input.2.prod
  exact SymPlGH.Bridge.bitizedFieldListProductProgram_run
    P.field.toValueCodecPresentation input.2

/-- Public bare two-sorted inputs reduce to their connected tagged
components, with exact product recovery. -/
def bareComponentFiniteQuery
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours) :
    StructuredFiniteQuery publicInputBits taggedComponentBits
      (answerBits P) (answerBits P)
      (bareValue P)
      (taggedComponentValue P ∘ Subtype.val) where
  queries := certifiedMarkedComponentCodes
  recover := fun _ answers => answers.prod
  correct input := by
    exact (bareValue_eq_certifiedMarkedComponentProduct P input).symm
  queryProgram := certifiedMarkedComponentCodesProgram
  recoveryProgram := bareComponentProductProgram P
  queryProgram_run _ := rfl
  recoveryProgram_run input := by
    exact bareComponentProductProgram_run P input

/-- A standard-TM2 nonadaptive finite-query reduction from bare planar
two-sorted block evaluation on every plane multigraph to the public
symmetric-block planar GH problem. Isolates and the empty graph are
included. -/
def publicBlockForwardFiniteQuery
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours) :
    StructuredFiniteQuery publicInputBits
      SymPlGH.GHStatement.publicInputBits.toFinEncoding
      (answerBits P) (answerBits P)
      (bareValue P)
      (value P.symmetricBlockPresentation) :=
  (taggedComponentFiniteQuery P).comp
    (bareComponentFiniteQuery P)

/-- The forward reduction asks the tagged component queries of every component. -/
@[simp] theorem publicBlockForwardFiniteQuery_queries
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (input : PlaneInput) :
    (publicBlockForwardFiniteQuery P).queries input =
      (certifiedMarkedComponentCodes input).flatMap
        (taggedComponentFiniteQuery P).queries := rfl

end
end SymPlGH.TwoSorted
