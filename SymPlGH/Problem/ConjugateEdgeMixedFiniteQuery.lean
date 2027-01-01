module

public import SymPlGH.Problem.ConjugateEdgeMixedSemantics
public import SymPlGH.Reduction.StructuredFiniteQuery
public import SymPlGH.Complexity.Structured.OfPolytime
public import SymPlGH.Complexity.Structured.ProductRouting
public import PlanarHom.SourceListRecode
public import PlanarHom.LocalListRecode
public import PlanarHom.LocalProgramBridge


/-!
# Costed conjugate-edge interpolation on planar mixed inputs

The checked product preprocessor writes a polynomial-size batch of
positive parallel queries. The plane promise is preserved on every
query. Exact-field metadata and the ordered answer list feed the
checked Lagrange recovery machine.
-/

@[expose] public section

namespace SymPlGH.ConjugateInterpolation

open PlanarHom.Complexity
open PlanarHom.ProductInterpolationPreparationMachines
open SymPlGH
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

noncomputable section

variable {K : Type} [Field K] [Algebra ℚ K] [DecidableEq K]
variable {q u d : ℕ}

private def sourceBits (u : ℕ) :
    PlanarHom.Complexity.BitEncoding (MixedPlaneInput u) :=
  MixedCode.encoding.restrict
    (fun code => code.PlanarValid 2 u)

private abbrev FieldBits (basis : Module.Basis (Fin d) ℚ K) :=
  (numberFieldEncoding basis).toFinEncoding

private theorem fp_queries
    (basis : Module.Basis (Fin d) ℚ K)
    (A : Matrix (Fin q) (Fin q) K) (conj : K →+* K) :
    FP (sourceBits u) ((sourceBits u).list)
      (queries (u := u) A conj) := by
  let a := sourceAlphabet A
  let b := targetAlphabet A conj
  have hraw : FP (sourceBits u) MixedCode.encoding.list
      (fun input : MixedPlaneInput u =>
        (binaryPreparation a b 1 input.val).2) := by
    have h := PlanarHom.GraphInterpolationQueries.fp_binaryBatch
      basis a b 1
    exact (FP.transportInput Subtype.val (by intro _; rfl) h).congr
      (by intro _; rfl)
  apply hraw.transportOutput
  intro input
  have hcodes :
      (binaryPreparation a b 1 input.val).2 =
        (queries A conj input).map Subtype.val := by
    simp [queries, queryCount, parallelQuery, binaryPreparation,
      PlanarHom.GraphInterpolationQueries.queries, a, b]
  rw [hcodes]
  simp only [BitEncoding.list, BitEncoding.restrict, sourceBits,
    List.map_map, List.length_map, Function.comp_def]

end
end SymPlGH.ConjugateInterpolation
