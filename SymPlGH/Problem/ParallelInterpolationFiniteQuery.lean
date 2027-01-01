module

public import SymPlGH.Problem.ParallelInterpolationSemantics
public import SymPlGH.Reduction.StructuredFiniteQuery
public import SymPlGH.Complexity.Structured.OfPolytime
public import PlanarHom.SourceListRecode
public import PlanarHom.LocalListRecode
public import PlanarHom.LocalProgramBridge

/-!
# Costed public GH binary interpolation

The public parallel batch and Lagrange recovery become one structured
finite-query reduction. Query and recovery programs use the official
public graph words and the fixed-basis exact-field answer words.
-/

@[expose] public section

namespace SymPlGH.GHStatement

noncomputable section

open PlanarCounting.Statement
open PlanarHom.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

theorem fp_localBinaryRecover {q : ℕ}
    (P : Presentation q)
    (A B : Fin (q * q) → P.field.K) :
    FP (BitEncoding.ofLocal (SymPlGH.prodBitEncoding
        publicInputBits.toFinEncoding
        (SymPlGH.listBitEncoding
          (numberFieldEncoding P.field.planarHomBasis).toFinEncoding)))
      (numberFieldEncoding P.field.planarHomBasis)
      (publicBinaryRecover A B) := by
  classical
  let F := numberFieldEncoding P.field.planarHomBasis
  let L := SymPlGH.listBitEncoding F.toFinEncoding
  let E := BitEncoding.ofLocal
    (SymPlGH.prodBitEncoding publicInputBits.toFinEncoding L)
  have hgraph : FP E publicInputBits Prod.fst :=
    (FP.ofLocalProgram
      (projectFirst publicInputBits.toFinEncoding L)).transportOutput
        (fun _ => rfl)
  have hlistLocal : FP E (BitEncoding.ofLocal L) Prod.snd :=
    FP.ofLocalProgram
      (projectSecond publicInputBits.toFinEncoding L)
  have hlistSource : FP (BitEncoding.ofLocal L) F.list id :=
    (FP.ofLocalProgram (PlanarHom.SourceListRecode.program F)).transportOutput
      (fun _ => rfl)
  have hanswers : FP E F.list Prod.snd :=
    (hlistLocal.comp hlistSource).congr (fun _ => rfl)
  have hmeta := hgraph.comp
    (fp_publicBinaryMetadata P.field.planarHomBasis A B)
  have h := (hmeta.pair hanswers).comp
    (PlanarHom.ProductInterpolationPreparationMachines.fp_recover_context
      P.field.planarHomBasis A)
  exact h.congr (fun _ => rfl)

/-- The source-zero and equal-product conditions yield a direct
public-to-public finite-query reduction, with physical programs for
the ordered query batch and exact recovery. -/
noncomputable def publicBinaryInterpolationFiniteQuery {q : ℕ}
    (P : Presentation q)
    (N : SymmetricInteraction P.field.K q)
    (hzero : ∀ i j, P.interaction.table i j = 0 →
      N.table i j = 0)
    (hproducts : PlanarHom.ProductCompatibility.HasProductMaps
      (fun pair : Fin q × Fin q =>
        P.interaction.table pair.1 pair.2)
      (fun pair : Fin q × Fin q =>
        N.table pair.1 pair.2)) :
    StructuredFiniteQuery
      publicInputBits.toFinEncoding publicInputBits.toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (value { P with interaction := N }) (value P) := by
  classical
  let F := numberFieldEncoding P.field.planarHomBasis
  let A := MixedCode.binaryAlphabet P.interaction.table
  let B := MixedCode.binaryAlphabet N.table
  let querySource :=
    (fp_publicBinaryQueries P.field.planarHomBasis A B).toLocalProgram
      publicInputBits.list.toFinEncoding (fun _ => rfl)
  let queryProgram : Program PlaneGraphInput (List PlaneGraphInput)
      publicInputBits.toFinEncoding
      (SymPlGH.listBitEncoding publicInputBits.toFinEncoding) :=
    (PlanarHom.LocalListRecode.localProgram publicInputBits).comp
      querySource
  let recoveryProgram : Program
      (PlaneGraphInput × List P.field.K) P.field.K
      (SymPlGH.prodBitEncoding publicInputBits.toFinEncoding
        (SymPlGH.listBitEncoding F.toFinEncoding))
      F.toFinEncoding :=
    (fp_localBinaryRecover P A B).toLocalProgram
      F.toFinEncoding (fun _ => rfl)
  refine {
    toFiniteQuery := {
      queries := publicBinaryQueries A B
      recover := fun input answers =>
        publicBinaryRecover A B (input, answers)
      correct := ?_
    }
    queryProgram := queryProgram
    recoveryProgram := recoveryProgram
    queryProgram_run := ?_
    recoveryProgram_run := ?_
  }
  · intro input
    exact publicBinaryInterpolation_correct P N hzero hproducts input
  · intro input
    rfl
  · intro input
    rfl

end

end SymPlGH.GHStatement
