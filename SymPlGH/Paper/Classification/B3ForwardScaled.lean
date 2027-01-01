module

public import SymPlGH.Paper.Classification.B3Scaled
public import SymPlGH.Problem.TwoSorted.TwoSortedPublicForwardAll
public import SymPlGH.Problem.Bipartite.BipartitePublicReverseAll
public import SymPlGH.Problem.AdaptivePublicInputParser
public import SymPlGH.Problem.AdaptivePublicAnswerWriter
public import SymPlGH.Reduction.StructuredFiniteQueryRecodeValues

/-!
# A bipartite reduction that multiplies the answer by a computed scalar

The bipartite analogue of `nonempty_scaledQuery`. Let `P` and `P'` be
two-sorted presentations over possibly different exact fields, both embedded
in a third exact field `L`. If on every bipartite plane input with named sides
the bare value of `P`, read in `L`, is a scalar computed in polynomial time
from the input times the bare value of `P'`, read in `L`, then the problem of
the symmetric block of `P` reduces to that of the symmetric block of `P'`:
split a plane graph into its connected bipartite components (Theorem 2.3),
answer each through the scalar identity, and assemble the symmetric-block
values of `P'` from bare queries.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Classification

open PlanarCounting.Statement SymPlGH.GHStatement
open PlanarHom.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact

set_option backward.isDefEq.respectTransparency false in
/-- **A bipartite reduction through a computed scalar.** If
`ι (Z_P(G)) = s(G) · ι' (Z_{P'}(G))` in an exact field `L` on every bipartite
plane input `G` with named sides, with `s` computed in polynomial time, the
problem of the symmetric block of `P` reduces to that of `P'`. -/
theorem nonempty_sortedScaledQuery {l r l' r' : ℕ} (P : SymPlGH.TwoSorted.Presentation l r)
    (P' : SymPlGH.TwoSorted.Presentation l' r') (L : ExactFieldPresentation)
    (ι : P.field.K →ₐ[ℚ] L.K) (ι' : P'.field.K →ₐ[ℚ] L.K)
    (s : SymPlGH.TwoSorted.PlaneInput → L.K)
    (hs : FP (BitEncoding.ofLocal SymPlGH.TwoSorted.publicInputBits)
      (numberFieldEncoding L.planarHomBasis) s)
    (identity : ∀ input, ι (SymPlGH.TwoSorted.bareValue P input) =
      s input * ι' (SymPlGH.TwoSorted.bareValue P' input)) :
    Nonempty (PublicFiniteQuery P.symmetricBlockPresentation P'.symmetricBlockPresentation) := by
  obtain ⟨ret, inverse, fpRet⟩ := PlanarHom.FixedFieldEncodingTransport.exists_fp_leftInverse
    P.field.planarHomBasis L.planarHomBasis ι.toLinearMap ι.injective
  let I := SymPlGH.TwoSorted.publicInputBits
  let V := (numberFieldEncoding P'.field.planarHomBasis).toFinEncoding
  let E := BitEncoding.ofLocal (SymPlGH.prodBitEncoding I V)
  have hfirst : FP E (BitEncoding.ofLocal I)
      (Prod.fst : SymPlGH.TwoSorted.PlaneInput × P'.field.K → SymPlGH.TwoSorted.PlaneInput) :=
    FP.ofLocalProgram (projectFirst I V)
  have hsecond : FP E (numberFieldEncoding P'.field.planarHomBasis)
      (Prod.snd : SymPlGH.TwoSorted.PlaneInput × P'.field.K → P'.field.K) :=
    (FP.ofLocalProgram (projectSecond I V)).transportOutput (by intro _; rfl)
  have hrec : FP E (numberFieldEncoding P.field.planarHomBasis)
      (fun p : SymPlGH.TwoSorted.PlaneInput × P'.field.K => ret (s p.1 * ι' p.2)) :=
    ((((hfirst.comp hs).pair (hsecond.comp
      (PlanarHom.FixedFieldEncodingTransport.fp_fieldEmbedding _ _ ι'))).comp
        (PlanarHom.FixedFieldArithmetic.fp_multiplication L.planarHomBasis)).comp fpRet)
  let recover : Program (SymPlGH.TwoSorted.PlaneInput × P'.field.K) P.field.K
      (SymPlGH.prodBitEncoding I V) (numberFieldEncoding P.field.planarHomBasis).toFinEncoding :=
    Program.ofPolytime _ _ _ hrec
  let reduction : ProgramRecovery I I (numberFieldEncoding P.field.planarHomBasis).toFinEncoding V
      (SymPlGH.TwoSorted.bareValue P) (SymPlGH.TwoSorted.bareValue P') := {
    transformProgram := Program.identity I
    recoverProgram := recover
    correct := by
      intro input
      change ret (s input * ι' (SymPlGH.TwoSorted.bareValue P' input)) =
        SymPlGH.TwoSorted.bareValue P input
      rw [← identity input]
      exact inverse _ }
  let middle := (reduction.toStructuredFiniteQuery 0).recodeValues
    (ghFieldAnswerToPublic P.field) (ghPublicAnswerReader P'.field)
    (ghFieldAnswerToPublic_run P.field) (ghPublicAnswerReader_run P'.field)
  let chain := (SymPlGH.TwoSorted.publicBlockForwardFiniteQuery P').comp
    (middle.comp (publicBlockReverseFiniteQuery P))
  exact ⟨chain.recodeValues (ghPublicAnswerReader P.field) (ghFieldAnswerToPublic P'.field)
    (ghPublicAnswerReader_run P.field) (ghFieldAnswerToPublic_run P'.field)⟩

end SymPlGH.Classification
