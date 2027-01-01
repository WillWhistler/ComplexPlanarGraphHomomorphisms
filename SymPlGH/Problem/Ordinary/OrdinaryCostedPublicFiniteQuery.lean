module

public import SymPlGH.Problem.RealLanguagePublicFiniteQuery
public import SymPlGH.Problem.Source.SourceOrdinaryCostedFamily
public import SymPlGH.Problem.Source.SourceCostedTypedSideAccess
public import SymPlGH.Problem.Source.SourceSingleSideBatch

/-! A matrix in the ordinary costed closed family is available as an
official public GH oracle query. The chain retains its typed one-sided
domain promise until the certified tag eraser, then converts exact
field coordinates and prints the public plane graph. -/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement
open PlanarCounting.Statement
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains
open PlanarHom.TypedBipartiteContext
open PlanarHom.TypedBipartiteSpectral
open PlanarHom.AlgebraicProductInterpolation
open PlanarHom.AlgebraicProductInterpolation.RealLanguage
open PlanarHom.TypedSideSourceAccess
open SymPlGH.Reduction.Exact

/-- Finite-query access to an available one-sided matrix through the
original public GH presentation. All intermediate queries are planar. -/
def ordinaryCostedFamilyToPublicFiniteQuery
    {q : ℕ} (P : Presentation q) (L : RealLanguage q 1 0)
    (φ : L.field →ₐ[ℚ] P.field.K)
    (hM : ∀ i j, φ (L.matricesK 0 i j) = P.interaction.table i j)
    (hw : ∀ i, φ (L.weightsK i) = 1)
    (hunit : ∀ i, L.weights i = 1)
    (N : Matrix (Fin q) (Fin q) ℝ)
    (hN : N ∈ L.ordinaryCostedFamily) :
    let U := unitLanguage (fun _ : Fin 1 => N)
      (fun _ => costed_xFamily_algebraic (x := q) (y := 0)
        L.matrices (fun _ : Fin 1 => sameX) N hN.2)
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid 1 0))
      publicInputBits.toFinEncoding
      (numberFieldEncoding U.basis).toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (fun input : {g : MixedCode // g.PlanarValid 1 0} =>
        totalEvaluation U.matricesK U.unariesK U.weightsK input.val)
      (value P) := by
  have hF : L.ContainsTypedMatrices
      (fun _ : Fin 1 => sameX) L.matrices (fun _ => sameX) :=
    ⟨id, fun _ => ⟨rfl, rfl⟩⟩
  let access := costedXFamilySingleStructuredFiniteQuery
    (x := q) (y := 0) L.matrices (fun _ : Fin 1 => sameX)
    L (fun _ : Fin 1 => sameX) (fun u : Fin 0 => u.elim0)
    hunit hF N hN.2
  let erase := PlanarHom.SingleSideSourceReduction.structuredFiniteQuery
    L.basis L.matricesK L.unariesK L.weightsK
    (fun _ : Fin 1 => sameX) (fun u : Fin 0 => u.elim0)
  let tail := realLanguageToPublicFiniteQuery P L φ hM hw
  exact tail.comp (erase.comp access)

/-- Public hardness follows when the selected matrix has charged
finite-query reductions from every counting problem in its generated field. -/
theorem isTuringHard_of_ordinaryCostedFamilyFiniteQueries
    {q : ℕ} (P : Presentation q) (L : RealLanguage q 1 0)
    (φ : L.field →ₐ[ℚ] P.field.K)
    (hM : ∀ i j, φ (L.matricesK 0 i j) = P.interaction.table i j)
    (hw : ∀ i, φ (L.weightsK i) = 1)
    (hunit : ∀ i, L.weights i = 1)
    (N : Matrix (Fin q) (Fin q) ℝ)
    (hN : N ∈ L.ordinaryCostedFamily) :
    let U := unitLanguage (fun _ : Fin 1 => N)
      (fun _ => costed_xFamily_algebraic (x := q) (y := 0)
        L.matrices (fun _ : Fin 1 => sameX) N hN.2)
    (∀ problem : CountingProblem,
      Nonempty (StructuredFiniteQuery
        SymPlGH.bitstringEncoding
        (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid 1 0))
        SymPlGH.natBitEncoding
        (numberFieldEncoding U.basis).toFinEncoding
        problem.count
        (fun input : {g : MixedCode // g.PlanarValid 1 0} =>
          totalEvaluation U.matricesK U.unariesK U.weightsK input.val))) →
      IsTuringHard P := by
  intro U hard
  apply isTuringHard_of_structuredGHFinite P
  intro problem
  obtain ⟨r⟩ := hard problem
  exact ⟨(ordinaryCostedFamilyToPublicFiniteQuery
    P L φ hM hw hunit N hN).comp r⟩

end SymPlGH.GHStatement
