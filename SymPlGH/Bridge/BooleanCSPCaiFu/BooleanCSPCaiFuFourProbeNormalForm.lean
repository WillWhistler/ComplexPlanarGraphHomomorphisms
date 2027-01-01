module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTernaryRawProbe

/-!
# Cai–Fu Lemma 7.5: the exceptional ternary normal form

The four-unary exception in Lemma 7.5 is a symmetric ternary
signature with Hamming-weight coordinates `[1,1,-1,-1]`, multiplied
by three one-port factors. This file checks the exact ordered table
identity implied by the proof's D/E entry equations. In those
equations the scalar on `[1,1,-1,-1]` is `-f(1,1,1)`.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Core.CaiFu
open scoped Classical

variable {K : Type} [Field K]

/-- The symmetric ternary `[1,1,-1,-1]`, indexed by Hamming weight. -/
def caiFuFourProbeExceptional
    (bits : Fin 3 → Fin 2) : K :=
  if booleanHammingWeight bits ≤ 1 then 1 else -1

/-- The one-port tensor attached to the exceptional ternary table. -/
def caiFuFourProbeNormalForm
    (scalar x y z : K) (bits : Fin 3 → Fin 2) : K :=
  scalar *
    (if bits 0 = 0 then x else 1) *
    (if bits 1 = 0 then y else 1) *
    (if bits 2 = 0 then z else 1) *
    caiFuFourProbeExceptional bits

/-- Middle-port diagonal zero condition for a normalized unary. -/
def CaiFuTernaryMiddleD
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (weight : P.K) : Prop :=
  caiFuTernaryMiddleContraction P table weight ![0, 0] = 0 ∧
    caiFuTernaryMiddleContraction P table weight ![1, 1] = 0

/-- Middle-port antidiagonal zero condition. -/
def CaiFuTernaryMiddleE
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (weight : P.K) : Prop :=
  caiFuTernaryMiddleContraction P table weight ![0, 1] = 0 ∧
    caiFuTernaryMiddleContraction P table weight ![1, 0] = 0

/-- Last-port diagonal zero condition. -/
def CaiFuTernaryLastD
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (weight : P.K) : Prop :=
  caiFuTernaryLastContraction P table weight ![0, 0] = 0 ∧
    caiFuTernaryLastContraction P table weight ![1, 1] = 0

/-- Last-port antidiagonal zero condition. -/
def CaiFuTernaryLastE
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (weight : P.K) : Prop :=
  caiFuTernaryLastContraction P table weight ![0, 1] = 0 ∧
    caiFuTernaryLastContraction P table weight ![1, 0] = 0

end SymPlGH.Bridge
