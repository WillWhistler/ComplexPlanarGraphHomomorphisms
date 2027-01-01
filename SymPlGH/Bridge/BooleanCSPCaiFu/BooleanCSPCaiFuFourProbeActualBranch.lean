module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuCor710NamedTargetCoverage
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPlanarLabelEmbeddingProgram
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuFirstContractionActual
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuCubeTernaryBase
public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76OneUnaryPowers
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuFivePowerFixedCopies

/-!
# Physical fourth-root probe branch of Cai–Fu Theorem 7.11

All four projective weights `1,-1,ω,-ω` are supplied by positive
unary powers of one named right row and literal left copy corollas.
At any failed contraction, a planar collar gives a non-product binary.
Otherwise every contraction has product type, exactly the premise of
Corollary 7.6.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

/-- A fourth-root menu index uses between one and four physical
copies of the one named right unary. -/
def caiFuFourthProbePowerIndex (index : Fin 4) : Fin 5 :=
  ⟨caiFuCor76PowerCount index, by
    fin_cases index <;> decide⟩

/-- The power index of a probe is its power count. -/
@[simp] theorem caiFuFourthProbePowerIndex_val (index : Fin 4) :
    (caiFuFourthProbePowerIndex index).val =
      caiFuCor76PowerCount index := rfl

end SymPlGH.Bridge
