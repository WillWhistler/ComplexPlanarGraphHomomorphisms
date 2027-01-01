module

public import SymPlGH.Problem.TwoSorted.TwoSortedTaggedFiniteQuery
public import SymPlGH.Complexity.Structured.FramedListProofErasedForall
public import SymPlGH.Bridge.Challenge.ChallengeFieldListProduct
public import SymPlGH.Problem.AdaptivePublicInputParser
public import SymPlGH.Problem.AdaptivePublicAnswerWriter
public import SymPlGH.Reduction.StructuredFiniteQueryRecodeValues
public import PlanarHom.GraphComponentMachines
public import PlanarHom.LocalListRecode
public import PlanarHom.ListMapMachines

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-!
# Typed cross-shore GH to the public symmetric block

Every typed source word carries one intrinsic shore tag per vertex.
The checked component machine retains those tags and the planar
embedding. Each connected component is evaluated by the public
rooted-colour query, and the fixed-field answers are multiplied.
-/

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open SymPlGH.GHStatement
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains
open PlanarHom.HomogeneousSourceOrientation
open SymPlGH
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

noncomputable section

/-- A checked planar one-label mixed graph with intrinsic cross-shore
tags at every vertex. -/
abbrev CrossTypedInput :=
  {code : MixedCode // EncodedGraph sidePolicies emptyPolicies code}

/-- The bit encoding of `CrossTypedInput`. -/
def crossTypedBits : SymPlGH.BitEncoding CrossTypedInput :=
  SymPlGH.BitEncoding.restrict
    MixedCode.encoding.toFinEncoding
    (EncodedGraph sidePolicies emptyPolicies)

abbrev TwoSortedTypedPublicFiniteQuery.answerBits {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours) :=
  SymPlGH.Bridge.valueBitEncoding
    P.symmetricBlockPresentation.field.toValueCodecPresentation
open TwoSortedTypedPublicFiniteQuery

/-- The typed source evaluates the same fixed-domain sum as the
tagged-component machinery, before splitting into components. -/
def crossTypedValue {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (input : CrossTypedInput) : P.field.K :=
  taggedComponentValue P input.val

/-- Canonicalize the intrinsic tags in each computed graph component. -/
def crossTypedComponents (input : CrossTypedInput) : List MixedCode :=
  (PlanarHom.GraphComponentCode.components input.val).map canonicalDomains

/-- Every cross-typed component is a connected typed graph. -/
theorem crossTypedComponents_promises (input : CrossTypedInput) :
    ∀ code ∈ crossTypedComponents input, connectedTypedGraph code := by
  intro code hcode
  obtain ⟨raw, hraw, rfl⟩ := List.mem_map.mp hcode
  exact canonical_components_promises input.val input.property raw hraw

/-- The component writer preserves the mixed-code source word and
charges the canonicalization of every intrinsic shore record. -/
def crossTypedComponentsProgram :
    Program CrossTypedInput (List MixedCode)
      crossTypedBits
      (SymPlGH.listBitEncoding MixedCode.encoding.toFinEncoding) := by
  have hraw : FP MixedCode.encoding MixedCode.encoding.list
      (fun code : MixedCode =>
        (PlanarHom.GraphComponentCode.components code).map
          canonicalDomains) :=
    PlanarHom.GraphComponentMachines.fp_components.comp
      (PlanarHom.ListMapMachines.fp_map
        MixedCode.encoding MixedCode.encoding
        canonicalDomains fp_canonicalDomains)
  have htyped : FP
      (MixedCode.encoding.restrict
        (EncodedGraph sidePolicies emptyPolicies))
      MixedCode.encoding.list crossTypedComponents :=
    FP.transportInput Subtype.val (by intro _; rfl) hraw
  have hlocal := htyped.comp
    (PlanarHom.LocalListRecode.fp_recode MixedCode.encoding)
  have hpoly : SymPlGH.Complexity.PolytimeComputable
      crossTypedBits
      (SymPlGH.listBitEncoding MixedCode.encoding.toFinEncoding)
      crossTypedComponents := by
    exact hlocal
  exact Program.ofPolytime _ _ crossTypedComponents hpoly

/-- Attach the proved connectedness and typing certificates without
changing the encoded component words. -/
def certifiedCrossTypedComponents
    (input : CrossTypedInput) : List TaggedComponent :=
  listSubtypeOfForall connectedTypedGraph
    (crossTypedComponents input)
    (crossTypedComponents_promises input)

/-- The certified components are the cross-typed components. -/
@[simp] theorem certifiedCrossTypedComponents_map_val
    (input : CrossTypedInput) :
    (certifiedCrossTypedComponents input).map Subtype.val =
      crossTypedComponents input :=
  listSubtypeOfForall_map_val connectedTypedGraph _ _

/-- The polynomial-time program sending `input` to `certifiedCrossTypedComponents input`. -/
def certifiedCrossTypedComponentsProgram :
    Program CrossTypedInput (List TaggedComponent)
      crossTypedBits (SymPlGH.listBitEncoding taggedComponentBits) := by
  have hcert : ∀ input : CrossTypedInput,
      ∀ code ∈ crossTypedComponentsProgram.run input,
        connectedTypedGraph code := by
    intro input code hcode
    exact crossTypedComponents_promises input code hcode
  exact (proofErasedForallListProgram connectedTypedGraph
    MixedCode.encoding.toFinEncoding).comp
      (crossTypedComponentsProgram.certifyOutput hcert)

/-- Running `certifiedCrossTypedComponentsProgram` on `input` returns
    `certifiedCrossTypedComponents input`. -/
@[simp] theorem certifiedCrossTypedComponentsProgram_run
    (input : CrossTypedInput) :
    certifiedCrossTypedComponentsProgram.run input =
      certifiedCrossTypedComponents input := rfl

/-- Component values multiply to the typed source value, including
the empty graph and isolated vertices. -/
theorem crossTypedValue_eq_componentProduct
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (input : CrossTypedInput) :
    crossTypedValue P input =
      ((certifiedCrossTypedComponents input).map
        (fun code => taggedComponentValue P code.val)).prod := by
  have h := canonical_components_evaluate
    input.val input.property
    (fun _ : Fin 1 =>
      P.symmetricBlockPresentation.interaction.table)
    (extendedUnaries
      (fun u : Fin 0 => Fin.elim0 u)
      (PlanarHom.FixedRealRootRestrictions.Bipartite.domains
        (colourSide (leftColours := leftColours)
          (rightColours := rightColours))))
    (fun _ => (1 : P.field.K))
  rw [← MixedCode.totalEvaluation_valid
    (fun _ : Fin 1 => P.symmetricBlockPresentation.interaction.table)
    (extendedUnaries
      (fun u : Fin 0 => Fin.elim0 u)
      (PlanarHom.FixedRealRootRestrictions.Bipartite.domains
        (colourSide (leftColours := leftColours)
          (rightColours := rightColours))))
    (fun _ => (1 : P.field.K)) input.val
    input.property.planarValid.1] at h
  have hbase : crossTypedValue P input =
      ((crossTypedComponents input).map
        (taggedComponentValue P)).prod := by
    simpa only [crossTypedValue, crossTypedComponents,
      taggedComponentValue, List.map_map, Function.comp_def]
      using h.symm
  have hcert := congrArg
    (fun codes : List MixedCode =>
      (codes.map (taggedComponentValue P)).prod)
    (certifiedCrossTypedComponents_map_val input)
  simpa only [List.map_map, Function.comp_def] using
    hbase.trans hcert.symm

/-- Multiply the exact component answers in the fixed public field. -/
def crossTypedComponentProductProgram
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours) :
    Program (CrossTypedInput × List P.field.K) P.field.K
      (SymPlGH.prodBitEncoding crossTypedBits
        (SymPlGH.listBitEncoding (answerBits P)))
      (answerBits P) :=
  (SymPlGH.Bridge.bitizedFieldListProductProgram
    P.field.toValueCodecPresentation).comp
    (projectSecond crossTypedBits
      (SymPlGH.listBitEncoding (answerBits P)))

/-- Running `crossTypedComponentProductProgram` on `input` returns `input.2.prod`. -/
@[simp] theorem crossTypedComponentProductProgram_run
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (input : CrossTypedInput × List P.field.K) :
    (crossTypedComponentProductProgram P).run input =
      input.2.prod := by
  change (SymPlGH.Bridge.bitizedFieldListProductProgram
    P.field.toValueCodecPresentation).run input.2 = input.2.prod
  exact SymPlGH.Bridge.bitizedFieldListProductProgram_run
    P.field.toValueCodecPresentation input.2

/-- Split a typed planar source into connected tagged components. -/
def crossTypedComponentFiniteQuery
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours) :
    StructuredFiniteQuery crossTypedBits taggedComponentBits
      (answerBits P) (answerBits P)
      (crossTypedValue P)
      (taggedComponentValue P ∘ Subtype.val) where
  queries := certifiedCrossTypedComponents
  recover := fun _ answers => answers.prod
  correct input := (crossTypedValue_eq_componentProduct P input).symm
  queryProgram := certifiedCrossTypedComponentsProgram
  recoveryProgram := crossTypedComponentProductProgram P
  queryProgram_run _ := rfl
  recoveryProgram_run input := crossTypedComponentProductProgram_run P input

/-- Every cross-shore typed source graph has a costed nonadaptive
reduction to the official symmetric-block planar GH problem. -/
def crossTypedPublicFiniteQuery
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours) :
    StructuredFiniteQuery crossTypedBits
      SymPlGH.GHStatement.publicInputBits.toFinEncoding
      (answerBits P) (answerBits P)
      (crossTypedValue P)
      (value P.symmetricBlockPresentation) :=
  (taggedComponentFiniteQuery P).comp
    (crossTypedComponentFiniteQuery P)

/-- Recode the exact source and oracle answers into the canonical
rational-coordinate field words of the public GH challenge. -/
def crossTypedPublicFieldFiniteQuery
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours) :
    StructuredFiniteQuery crossTypedBits
      SymPlGH.GHStatement.publicInputBits.toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (crossTypedValue P)
      (value P.symmetricBlockPresentation) :=
  (crossTypedPublicFiniteQuery P).recodeValues
    (SymPlGH.GHStatement.ghPublicAnswerReader P.field)
    (SymPlGH.GHStatement.ghFieldAnswerToPublic P.field)
    (SymPlGH.GHStatement.ghPublicAnswerReader_run P.field)
    (SymPlGH.GHStatement.ghFieldAnswerToPublic_run P.field)

end
end SymPlGH.TwoSorted
