module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceSource
public import SymPlGH.Bridge.Challenge.ChallengeVertexIncidencePlane
public import SymPlGH.Statement.RawCodeArityPalette

/-!
# Geometry of the encoded planar CSP incidence source

The dummy-labelled physical incidence code has complete edge
incidence and a planar ordered-port rotation system. Relabeling
rows by arity gives a finite palette-valid representative of the
same physical map.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

/-- Every physical edge occurs once on each shore of a certified
planar CSP incidence source. -/
theorem FixedLanguageRawPlanarIncidenceSource.incidence_counts
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P language) :
    (∀ edge : Fin input.val.2.edgeCount,
      (sidePorts input.val.2.left).count edge = 1) ∧
    (∀ edge : Fin input.val.2.edgeCount,
      (sidePorts input.val.2.right).count edge = 1) := by
  let problem := input.val.1.denoteWeighted language
    input.property.wellFormed
  let numbered :=
    (physicalRawAcceptedPlanarIncidenceInput language input.val.1
      input.property.wellFormed
      (rawIncidenceCSPPhysicalWordProgram.run input.val).2
      input.property.rotationAccepted input.property.planar).numbering
  rw [input.code_eq_embedding P language]
  exact ⟨numbered.leftIncidence problem,
    numbered.rightIncidence problem⟩

/-- The complete dummy-labelled source code itself satisfies the
challenge's label-independent plane predicate. -/
theorem FixedLanguageRawPlanarIncidenceSource.code_is_plane
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P language) :
    input.val.2.IsPlane := by
  let problem := input.val.1.denoteWeighted language
    input.property.wellFormed
  let embedding := physicalRawAcceptedPlanarIncidenceInput
    language input.val.1 input.property.wellFormed
    (rawIncidenceCSPPhysicalWordProgram.run input.val).2
    input.property.rotationAccepted input.property.planar
  let numbered := embedding.numbering
  rw [input.code_eq_embedding P language]
  exact (isPlane_iff_canonicalMapIsPlanar_of_incidence
    (numbered.rawCode problem)
    (numbered.leftIncidence problem)
    (numbered.rightIncidence problem)).mpr
      embedding.baseMapPlane

end SymPlGH.Bridge
