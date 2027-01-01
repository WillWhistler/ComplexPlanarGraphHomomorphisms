module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBinaryTernaryProduct
/-!
# Cai–Fu Theorem 3.5: dependent unary contraction sections

Equation (3.12) in Cai–Fu reconstructs both first-coordinate
sections of a Boolean table from contractions by two distinct unary
weights `[1,a]` and `[1,b]`. If those contractions are linearly
dependent, the whole table is a unary tensor times one contraction.
This pure algebraic statement works at every remaining arity and
does not assume the contraction is nonzero.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical

/-- Contract the first coordinate of an arbitrary Boolean table
against the unary `[1,weight]`. The remaining ports retain their
original increasing order. -/
def caiFuFirstUnaryContraction
    {K : Type} [Field K] {n : ℕ}
    (table : (Fin (n + 1) → Fin 2) → K)
    (weight : K) (suffix : Fin n → Fin 2) : K :=
  table (Fin.cons 0 suffix) +
    weight * table (Fin.cons 1 suffix)

end SymPlGH.Bridge
