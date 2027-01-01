module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuThreeProbeCyclicActual
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBinaryCoreSubstitution
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuFirstContractionActual

/-!
# The cube-root ternary base of Cai–Fu Theorem 7.11

For an actual non-product right ternary and the three published
cube-root right unaries, either one of its nine unary contractions
is already non-product or all nine are product type. A failed
contraction is an actual right binary by a physical unary collar;
in the all-product case Corollary 7.8 supplies a weighted two-copy
binary. The result is a costed exact substitution query for one
non-product right binary symbol in either branch.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical

/-- A physically realized right binary outside product type,
together with its costed one-symbol planar substitution query. -/
def CaiFuActualNonproductBinaryQuery
    (P : Presentation 2) : Prop :=
  ∃ binary : (Fin 2 → Fin 2) → P.K,
    binary ∈ actualBoundaryValues P.palette 2
      (fun _ : Fin 2 => false) ∧
    ¬ FixedLanguageProductType P
      (caiFuOneTableLanguage binary) ∧
    Nonempty
      (SymPlGH.Reduction.Exact.StructuredFiniteQuery
        (planeInputBitEncoding
          (P.extend []
            [caiFuBinaryCoreSignature binary]))
        (planeInputBitEncoding P)
        (valueBitEncoding P) (valueBitEncoding P)
        (planarHolantTarget
          (P.extend []
            [caiFuBinaryCoreSignature binary]))
        (planarHolantTarget P))

/-- Binary transpose is involutive on ordered Boolean tables. -/
theorem caiFuBinaryTranspose_involutive
    {K : Type} [Field K]
    (binary : (Fin 2 → Fin 2) → K) :
    caiFuBinaryTranspose
      (caiFuBinaryTranspose binary) = binary := by
  funext bits
  have hbits : bits = ![bits 0, bits 1] := by
    funext port
    fin_cases port <;> rfl
  rw [hbits]
  simp [caiFuBinaryTranspose]

end SymPlGH.Bridge
