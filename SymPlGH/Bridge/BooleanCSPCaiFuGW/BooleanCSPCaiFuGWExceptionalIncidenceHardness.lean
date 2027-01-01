module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWFiniteDiagonalInterpolation
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWRegularIncidenceHardness

/-!
# Paid incidence hardness from the exceptional Figure 4.2 paths

When one generator endpoint is zero, or when (ab=-1), the source
first constructs a generator of product two. Every diagonal in the
extended palette is then removed through the same finite list of
structured queries.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem SymPlGH.Problem.CSP
open SymPlGH.Reduction.Exact

noncomputable section

variable (P : Presentation 2) (a b : P.K)

private abbrev single := caiFuGWBinarySinglePresentation P (guoWilliamsGenerator a b)

/-- The three literal Figure 4.2(c) diagonals in their query order. -/
def guoWilliamsRegularCoverRows (u v : P.K) : List (P.K × P.K) :=
  [((u * v + 1) / (1 - u * v), -(u ^ 2 * ((u * v + 1) / (1 - u * v)))),
   (-(u⁻¹ ^ 2), (v * (1 + u * v))⁻¹),
   (-(v / (u * v - 1)), u / (u * v - 1))]

/-- Named rows for every listed pair give the regular cover resources. -/
theorem guoWilliamsRegularCoverResources_of_named (u v : P.K)
    (named : ∀ x y : P.K, (x, y) ∈ guoWilliamsRegularCoverRows P u v →
      caiFuBinaryCoreSignature
        (fun p : Fin 2 → Fin 2 => guoWilliamsDiagonal x y (p 0) (p 1)) ∈ P.palette.left) :
    GuoWilliamsRegularDiagonalResources P u v := by
  constructor <;> apply named
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_cons_self)
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))

end

end SymPlGH.Bridge
