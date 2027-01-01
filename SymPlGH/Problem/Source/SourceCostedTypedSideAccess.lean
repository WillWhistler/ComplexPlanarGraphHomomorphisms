/-
The access proof adapts the typed source construction from
`planar-homomorphisms-lean/PlanarHom/TypedSideSourceAccessFamily.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/
module

public import SymPlGH.Problem.Source.SourceCostedTypedContextualAvailability
public import SymPlGH.Problem.Source.SourceCanonicalTypedSideBatch
public import PlanarHom.TypedSideSourceAccessFamily

/-! Same-side source access from costed contextual availability. Each
selected matrix is compiled through its exact generated number field and
then eliminated by a certified typed planar batch. -/

@[expose] public section

noncomputable section
open Classical
namespace PlanarHom.TypedSideSourceAccess
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains
open PlanarHom.TypedBipartiteContext
open PlanarHom.TypedBipartiteSpectral
open PlanarHom.FiniteLanguageAliases
open PlanarHom.AlgebraicProductInterpolation
open PlanarHom.AlgebraicProductInterpolation.RealLanguage
open SymPlGH.Reduction.Exact
variable {x y s n bt ut : ℕ}

/-- Entries of a costedly available same-side block are algebraic. -/
theorem costed_xFamily_algebraic
    (F : Fin s → Matrix (Fin (x+y)) (Fin (x+y)) ℝ)
    (FB : Fin s → Fin 2 → Fin 2 → Prop)
    (N : Matrix (Fin x) (Fin x) ℝ)
    (hN : CostedTypedContextuallyAvailable (domains x y) F FB
      (zeroExtendFin (y:=y) N) sameX) :
    ∀ i j, IsAlgebraic ℚ (N i j) := by
  intro i j
  simpa only [zeroExtend_castAdd] using
    hN.algebraic (Fin.castAdd y i) (Fin.castAdd y j)

/-- A costedly available same-side matrix has a certified planar access
batch through every retained typed context containing the generators. -/
def costedXFamilySingleStructuredFiniteQuery
    (F : Fin s → Matrix (Fin (x+y)) (Fin (x+y)) ℝ)
    (FB : Fin s → Fin 2 → Fin 2 → Prop)
    (L : RealLanguage (x+y) bt ut)
    (B : Fin bt → Fin 2 → Fin 2 → Prop)
    (T : Fin ut → Fin 2 → Prop)
    (hunit : ∀ i, L.weights i = 1)
    (hF : L.ContainsTypedMatrices B F FB)
    (N : Matrix (Fin x) (Fin x) ℝ)
    (hN : CostedTypedContextuallyAvailable (domains x y) F FB
      (zeroExtendFin (y:=y) N) sameX) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid 1 0))
      (typedSourceEncoding B T)
      (numberFieldEncoding
        (unitLanguage (fun _ : Fin 1 => N)
          (fun _ => costed_xFamily_algebraic F FB N hN)).basis).toFinEncoding
      (typedFieldEncoding L)
      (fun g : {g : MixedCode // PlanarValid 1 0 g} =>
        totalEvaluation
          (unitLanguage (fun _ : Fin 1 => N)
            (fun _ => costed_xFamily_algebraic F FB N hN)).matricesK
          (unitLanguage (fun _ : Fin 1 => N)
            (fun _ => costed_xFamily_algebraic F FB N hN)).unariesK
          (unitLanguage (fun _ : Fin 1 => N)
            (fun _ => costed_xFamily_algebraic F FB N hN)).weightsK g.val)
      (typedSourceValue L (domains x y) B T) := by
  let access := canonicalSingleStructuredFiniteQuery
    (L.appendBinary (zeroExtendFin N) hN.algebraic)
    (appendOne B sameX) T hunit (Fin.last bt)
    (by simp [appendOne_aux, sameX])
    N (costed_xFamily_algebraic F FB N hN)
    (by intro i j; simp only [appendBinary, appendOne_aux, zeroExtend_castAdd])
  let eliminate := Classical.choice (hN.reduction L B T hunit hF)
  exact eliminate.comp access


end PlanarHom.TypedSideSourceAccess
