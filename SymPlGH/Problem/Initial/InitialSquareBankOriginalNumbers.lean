module

public import SymPlGH.Problem.BlackFace.BlackFaceDeterministicRoster

/-!
# Original occurrence numbers for the expanded square entrance

The retained coupon, comparison and host bands use the exact
checkerboard occurrence numbers.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.TwoSorted

variable {l r : ℕ} {P : Presentation l r} (source : SeededCheckerboardInput P)

/-- The original signed square occurs at its compact negative-edge rank. -/
abbrev initialSquareBankSquareOrder :
    Fin (publicNegativeRoster source.source.graph).length ≃
      PublicNegativeEdge source.source.graph source.success :=
  (publicNegativeEdgeRank source.source.graph source.success).symm

/-- The two comparisons of one original square are consecutive and
keep their two directed names, including at parallel old edges. -/
def initialSquareBankComparisonOrder :
    Fin ((publicNegativeRoster source.source.graph).length*2) ≃
      PublicNegativeEdge source.source.graph source.success × Bool :=
  finProdFinEquiv.symm.trans ((initialSquareBankSquareOrder source).prodCongr finTwoEquiv)

/-- Each original black dart keeps its two physical host rail numbers. -/
def initialSquareBankHostNumber :
    PublicBlackDart source.source.graph × Fin 2 ≃ Fin (source.source.graph.val.edges.length*2) :=
  ((publicBlackDartEquiv source.source.graph source.success).prodCongr (Equiv.refl (Fin 2))).trans finProdFinEquiv

end SymPlGH.Record
