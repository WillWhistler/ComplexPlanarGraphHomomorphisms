module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWThreeM13Spectrum

/-!
# The six-generator spin network in Kowalczyk gadget 13

The four EQ₃ vertices carry top, left-middle, right-middle, and bottom
spins.  The six right binary generators are the top input edge, both
upper diagonals, the middle horizontal edge, and both lower diagonals.
The external bit order is top generator followed by bottom EQ₃.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Matrix

noncomputable section

variable {K : Type} [Field K]

/-- The value of the six-generator spin network of gadget 13 at the boundary bits. -/
def kowalczykDegreeThreeM13SpinNetwork
    (a b : K) (top bottom : Fin 2) : K :=
  ∑ t : Fin 2, ∑ left : Fin 2, ∑ right : Fin 2,
    guoWilliamsGenerator a b top t *
      guoWilliamsGenerator a b t left *
      guoWilliamsGenerator a b t right *
      guoWilliamsGenerator a b left right *
      guoWilliamsGenerator a b left bottom *
      guoWilliamsGenerator a b right bottom

/-- Exact table of the planar six-generator, four-EQ₃ network.  This
checks the orientation of every off-diagonal entry independently of
the matrix's trace and determinant. -/
theorem kowalczykDegreeThreeM13SpinNetwork_matrix
    (a b : K) (top bottom : Fin 2) :
    kowalczykDegreeThreeM13SpinNetwork a b top bottom =
      kowalczykDegreeThreeM13 a b top bottom := by
  fin_cases top <;> fin_cases bottom <;>
    simp [kowalczykDegreeThreeM13SpinNetwork,
      kowalczykDegreeThreeM13, guoWilliamsGenerator,
      Fin.sum_univ_two] <;> ring

end

end SymPlGH.Bridge
