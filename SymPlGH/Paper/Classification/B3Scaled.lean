module

public import SymPlGH.Problem.Public.PublicFiniteQueryDescent
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery
public import PlanarHom.LocalProgramBridge
public import PlanarHom.FixedFieldEncodingTransport
public import PlanarHom.FixedFieldArithmeticMachines

/-!
# A reduction that multiplies the answer by a computed scalar

Let `Q` and `Q'` be presentations over possibly different exact fields, both
embedded in a third exact field `L`. If on every plane graph the value of `Q`,
read in `L`, is a scalar computed in polynomial time from the graph times the
value of `Q'`, read in `L`, then the problem of `Q` reduces to that of `Q'` by
one query on the same graph: multiply the answer by the scalar in `L` and
return to the field of `Q` by a rational-linear retraction of its embedding.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Classification

open PlanarCounting.Statement SymPlGH.GHStatement
open PlanarHom.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact

/-- **A one-query reduction through a computed scalar.** If
`ιQ (Z_Q(G)) = s(G) · ιQ' (Z_{Q'}(G))` in an exact field `L`, with `s`
computed in polynomial time, the problem of `Q` reduces to that of `Q'`. -/
theorem nonempty_scaledQuery {n n' : ℕ} (Q : Presentation n) (Q' : Presentation n')
    (L : ExactFieldPresentation) (ιQ : Q.field.K →ₐ[ℚ] L.K) (ιQ' : Q'.field.K →ₐ[ℚ] L.K)
    (s : PlaneGraphInput → L.K)
    (hs : FP publicInputBits (numberFieldEncoding L.planarHomBasis) s)
    (identity : ∀ input, ιQ (value Q input) = s input * ιQ' (value Q' input)) :
    Nonempty (PublicFiniteQuery Q Q') := by
  obtain ⟨ret, inverse, fpRet⟩ := PlanarHom.FixedFieldEncodingTransport.exists_fp_leftInverse
    Q.field.planarHomBasis L.planarHomBasis ιQ.toLinearMap ιQ.injective
  let I := publicInputBits.toFinEncoding
  let V := (numberFieldEncoding Q'.field.planarHomBasis).toFinEncoding
  let E := BitEncoding.ofLocal (SymPlGH.prodBitEncoding I V)
  have hfirst : FP E publicInputBits (Prod.fst : PlaneGraphInput × Q'.field.K → PlaneGraphInput) :=
    (FP.ofLocalProgram (projectFirst I V)).transportOutput (by intro _; rfl)
  have hsecond : FP E (numberFieldEncoding Q'.field.planarHomBasis)
      (Prod.snd : PlaneGraphInput × Q'.field.K → Q'.field.K) :=
    (FP.ofLocalProgram (projectSecond I V)).transportOutput (by intro _; rfl)
  have hrec : FP E (numberFieldEncoding Q.field.planarHomBasis)
      (fun p : PlaneGraphInput × Q'.field.K => ret (s p.1 * ιQ' p.2)) :=
    ((((hfirst.comp hs).pair (hsecond.comp
      (PlanarHom.FixedFieldEncodingTransport.fp_fieldEmbedding _ _ ιQ'))).comp
        (PlanarHom.FixedFieldArithmetic.fp_multiplication L.planarHomBasis)).comp fpRet)
  let recover : Program (PlaneGraphInput × Q'.field.K) Q.field.K (SymPlGH.prodBitEncoding I V)
      (numberFieldEncoding Q.field.planarHomBasis).toFinEncoding :=
    Program.ofPolytime _ _ _ hrec
  let reduction : ProgramRecovery I I (numberFieldEncoding Q.field.planarHomBasis).toFinEncoding V
      (value Q) (value Q') := {
    transformProgram := Program.identity I
    recoverProgram := recover
    correct := by
      intro input
      change ret (s input * ιQ' (value Q' input)) = value Q input
      rw [← identity input]
      exact inverse _ }
  exact ⟨reduction.toStructuredFiniteQuery 0⟩

end SymPlGH.Classification
