module

public import SymPlGH.Problem.Source.SourceRealPresentationBatch
public import SymPlGH.Problem.Source.SourceActualTwinBatch
public import SymPlGH.Problem.Source.SourceConnectedRestrictionBatch
public import PlanarHom.MainSupportFiniteSource
public import PlanarHom.MainSourceColorTransport

/-!
# Costed real-language colour transport

The source's support-submatrix language and fixed colour chart each generate
their own exact number field. Presentation descent, colour reindexing and
rooted component restriction compose into typed reductions with planar queries.
-/

@[expose] public section

noncomputable section
open Classical
namespace PlanarHom.AlgebraicProductInterpolation.RealLanguage
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open SymPlGH.Reduction.Exact
variable {q : ℕ}

/-- Restrict a positive-weighted real language to a colour-closed set,
including disconnected planar inputs and isolated vertices. -/
def supportFiniteStructuredFiniteQuery
    (L : RealLanguage q 1 0)
    (hs : ∀ i j, L.matrices 0 i j = L.matrices 0 j i)
    (hw : ∀ i, 0 < L.weights i)
    (X : Set (Fin q)) [fX : Fintype X]
    (hX : PlanarHom.RootedRestriction.ColorClosed (L.matrices 0) X) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid 1 0))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid 1 0))
      (numberFieldEncoding (L.supportFiniteLanguage X).basis).toFinEncoding
      (numberFieldEncoding L.basis).toFinEncoding
      (fun g : {g : MixedCode // g.PlanarValid 1 0} =>
        totalEvaluation (L.supportFiniteLanguage X).matricesK
          (L.supportFiniteLanguage X).unariesK
          (L.supportFiniteLanguage X).weightsK g.val)
      (fun g : {g : MixedCode // g.PlanarValid 1 0} =>
        totalEvaluation L.matricesK L.unariesK L.weightsK g.val) := by
  let fcanon : Fintype X := @Subtype.fintype (Fin q) (fun i => i ∈ X)
    (fun i => Classical.propDecidable (i ∈ X)) (Fin.fintype q)
  have hi : fX = fcanon := Subsingleton.elim _ _
  subst fX
  letI : IsStrictOrderedRing L.field :=
    Subfield.toIsStrictOrderedRing L.field.toSubfield
  let e := (Fintype.equivFin X).symm
  let first := (L.supportFiniteLanguage X).presentationDescentStructuredFiniteQuery
    L.field L.basis
    (fun _ : Fin 1 => fun i j => L.matricesK 0 (e i) (e j))
    (fun u : Fin 0 => u.elim0)
    (fun i => L.weightsK (e i))
    (fun _ _ _ => rfl) (fun u => u.elim0) (fun _ => rfl)
  let second := PlanarHom.ActualTwins.reindexStructuredFiniteQuery L.basis
    (fun i j : X => L.matricesK 0 i.val j.val)
    (fun i : X => L.weightsK i.val) e
  have hsK : ∀ i j, L.matricesK 0 i j = L.matricesK 0 j i :=
    fun i j => Subtype.ext (hs i j)
  have hwK : ∀ i, 0 < L.weightsK i := hw
  have hXK : PlanarHom.RootedRestriction.ColorClosed (L.matricesK 0) X := by
    intro i hi j hn
    apply hX i hi j
    intro hz
    apply hn
    apply Subtype.ext
    exact hz
  let third := PlanarHom.RootedRestriction.submatrixStructuredFiniteQuery
    L.basis (L.matricesK 0) hsK L.weightsK hwK X hXK
  have hm : (fun _ : Fin 1 => L.matricesK 0) = L.matricesK := by
    funext label
    congr 1
    exact (Fin.eq_zero label).symm
  have hu : (fun label : Fin 0 => label.elim0) = L.unariesK := by
    funext label
    exact label.elim0
  simpa only [hm, hu] using (third.comp second).comp first

end PlanarHom.AlgebraicProductInterpolation.RealLanguage
