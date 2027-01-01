module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWNandCubicGraphDegree
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWBinaryModelHardnessTransport
public import SymPlGH.Problem.Bipartite.BipartiteColoring

/-!
# Public cubic planar bipartite vertex-cover source to encoded NAND

Xia–Zhang–Zhao Theorem 9 concerns vertex covers of cubic bipartite
planar graphs. This module uses the repository's public graph word for
that exact graph class and pays for its conversion to the checked
one-binary planar incidence source. The paper's interpolation reduction
establishing hardness of the public graph class is a separate premise.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact
open PlanarHom.Complexity
open PlanarCounting.Statement
open SymPlGH.GHStatement
open SymPlGH.Problem.GraphMatrix

/-- Public graph words in the class used by Xia–Zhang–Zhao Theorem 9:
plane, degree three at every declared vertex, and a proper bipartition.
All edge occurrences and isolated vertices remain in the graph word. -/
abbrev CaiFuXZZCubicBipartitePlaneSource :=
  {input : PlaneGraphInput //
    (∀ vertex : Fin input.val.vertices,
      PlanarHom.GraphDegreeMachines.degree
        input.val.toPlanarHomMixedCode vertex.val = 3) ∧
      ∃ side : Fin input.val.vertices → Bool,
        SymPlGH.TwoSorted.IsProperSide input side }

/-- The bit encoding of `CaiFuXZZCubicBipartitePlaneSource`. -/
noncomputable def caiFuXZZCubicBipartitePlaneSourceBitEncoding :
    SymPlGH.BitEncoding CaiFuXZZCubicBipartitePlaneSource :=
  SymPlGH.BitEncoding.restrict
    SymPlGH.GHStatement.publicInputBits.toFinEncoding
    (fun input =>
      (∀ vertex : Fin input.val.vertices,
        PlanarHom.GraphDegreeMachines.degree
          input.val.toPlanarHomMixedCode vertex.val = 3) ∧
        ∃ side : Fin input.val.vertices → Bool,
          SymPlGH.TwoSorted.IsProperSide input side)

/-- Forget the public graph's fixed binary label into the paid
PlanarHom input. Its planarity proof is inherited from the public
plane promise; the paper's bipartition is retained in the source. -/
def CaiFuXZZCubicBipartitePlaneSource.toGraphCubic
    (input : CaiFuXZZCubicBipartitePlaneSource) :
    CaiFuGWNandGraphCubicSource := by
  let g := input.val.val.toPlanarHomMixedCode
  have hplane0 : g.PlanarValid 1 0 :=
    input.val.to_planar_hom_mixed_planar_valid
  have hplane1 : g.PlanarValid 1 1 := by
    refine ⟨⟨hplane0.1.1, ?_⟩, hplane0.2⟩
    intro unary hunary
    simp [g, GraphCode.toPlanarHomMixedCode] at hunary
  let mixed : CaiFuSignedNandPlanarSource := ⟨g, hplane1⟩
  exact CaiFuGWNandGraphCubicSource.ofDegree mixed rfl input.property.1

/-- The repository's paid public-graph writer, followed by two
proof-erased source certifications. It leaves the original graph's
vertex and edge occurrence bytes semantically unchanged. -/
noncomputable def caiFuXZZPublicToGraphCubicProgram :
    Program CaiFuXZZCubicBipartitePlaneSource
      CaiFuGWNandGraphCubicSource
      caiFuXZZCubicBipartitePlaneSourceBitEncoding
      caiFuGWNandGraphCubicSourceBitEncoding := by
  let publicBits := SymPlGH.GHStatement.publicInputBits.toFinEncoding
  let mixedBits := MixedCode.encoding.toFinEncoding
  let base : Program PlaneGraphInput MixedCode publicBits mixedBits :=
    SymPlGH.GHStatement.publicMixedCode_fp.toLocalProgram mixedBits
      (by intro _; rfl)
  let source := Program.eraseSubtype publicBits
    (fun input : PlaneGraphInput =>
      (∀ vertex : Fin input.val.vertices,
        PlanarHom.GraphDegreeMachines.degree
          input.val.toPlanarHomMixedCode vertex.val = 3) ∧
        ∃ side : Fin input.val.vertices → Bool,
          SymPlGH.TwoSorted.IsProperSide input side)
  let planar : Program PlaneGraphInput CaiFuSignedNandPlanarSource
      publicBits (SymPlGH.BitEncoding.restrict mixedBits
        (MixedCode.PlanarValid 1 1)) := base.certifyOutput (by
    intro input
    have hplane0 : input.val.toPlanarHomMixedCode.PlanarValid 1 0 :=
      input.to_planar_hom_mixed_planar_valid
    refine ⟨⟨hplane0.1.1, ?_⟩, hplane0.2⟩
    intro unary hunary
    obtain ⟨hvertex, hlabel⟩ := hplane0.1.2 unary hunary
    exact ⟨hvertex, by omega⟩)
  let typed := planar.comp source
  exact typed.certifyOutput (by
    intro input
    exact (CaiFuXZZCubicBipartitePlaneSource.toGraphCubic input).property)

/-- The public-to-cubic program computes the cubic graph source. -/
@[simp] theorem caiFuXZZPublicToGraphCubicProgram_run
    (input : CaiFuXZZCubicBipartitePlaneSource) :
    caiFuXZZPublicToGraphCubicProgram.run input =
      CaiFuXZZCubicBipartitePlaneSource.toGraphCubic input := by
  apply Subtype.ext
  apply Subtype.ext
  rfl

/-- A standard-TM2 query printer from the public 3-regular bipartite
planar graph word to the literal singleton-NAND degree-{3,4} source. -/
noncomputable def caiFuXZZPublicToNandDegree34Program :
    Program CaiFuXZZCubicBipartitePlaneSource
      (CaiFuGWBinaryDegree34Source caiFuGWNandSinglePresentation)
      caiFuXZZCubicBipartitePlaneSourceBitEncoding
      (caiFuGWBinaryDegree34SourceBitEncoding
        caiFuGWNandSinglePresentation) :=
  caiFuGWNandGraphCubicToDegree34Program.comp
    caiFuXZZPublicToGraphCubicProgram

/-- The source-to-query value is the original public graph's exact
vertex-cover count. No paper-level hardness is used in this equation. -/
theorem caiFuXZZPublicToNandDegree34_value
    (input : CaiFuXZZCubicBipartitePlaneSource) :
    fixedLanguageRawPlanarIncidenceCSPValue
        caiFuGWNandSinglePresentation
        (languageOfList caiFuGWNandSinglePresentation.palette.right)
        (caiFuXZZPublicToNandDegree34Program.run input).val =
      (Nat.card {cover : Finset
          (Fin (SymPlGH.Problem.GraphMatrix.GraphCode.toLocalCode
            input.val.val.toPlanarHomMixedCode.underlying
            (input.val.val.toPlanarHomMixedCode.underlying_valid
              (input.val.to_planar_hom_mixed_planar_valid).1)).val.variableCount) //
        GraphVertexCover
          (edgesOfCode
            (SymPlGH.Problem.GraphMatrix.GraphCode.toLocalCode
              input.val.val.toPlanarHomMixedCode.underlying
              (input.val.val.toPlanarHomMixedCode.underlying_valid
                (input.val.to_planar_hom_mixed_planar_valid).1))) cover} : ℚ) := by
  have h := caiFuGWNandGraphCubicToDegree34Program_value
    (CaiFuXZZCubicBipartitePlaneSource.toGraphCubic input)
  convert h using 1; rfl

/-- The public source's exact rational vertex-cover count, with its
ordered edge occurrences retained in the repository graph code. -/
noncomputable def caiFuXZZPublicVertexCoverValue
    (input : CaiFuXZZCubicBipartitePlaneSource) : ℚ :=
  (Nat.card {cover : Finset
      (Fin (SymPlGH.Problem.GraphMatrix.GraphCode.toLocalCode
        input.val.val.toPlanarHomMixedCode.underlying
        (input.val.val.toPlanarHomMixedCode.underlying_valid
          (input.val.to_planar_hom_mixed_planar_valid).1)).val.variableCount) //
    GraphVertexCover
      (edgesOfCode
        (SymPlGH.Problem.GraphMatrix.GraphCode.toLocalCode
          input.val.val.toPlanarHomMixedCode.underlying
          (input.val.val.toPlanarHomMixedCode.underlying_valid
            (input.val.to_planar_hom_mixed_planar_valid).1))) cover} : ℚ)

end SymPlGH.Bridge
