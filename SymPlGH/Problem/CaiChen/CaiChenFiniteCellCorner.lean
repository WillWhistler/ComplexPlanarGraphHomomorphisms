module

public import SymPlGH.Core.SingletonCoordinateOrder
public import SymPlGH.Problem.CaiChen.CaiChenSingletonProjectionCorner

/-!
# Fourth corners on arbitrary finite sets of generated-table cells

The singleton-column support theorem acts on the coordinate order
that places any chosen finite cell set first, one further cell next,
and all other cells in a hidden suffix.
-/

@[expose] public section

namespace SymPlGH.Problem

open scoped Classical

variable {d arity : ℕ}

/-- A primitive-positive generated support relation admits the
fourth-corner splice on any finite set of fixed coordinates and one
other coordinate, provided its language has block-rank-one
purifications. -/
theorem NonplanarPPRelation.finiteCellCorner_of_blockRankOne
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (hblock : HasBlockRankOnePurifications P L)
    {relation : (Fin arity → Fin d) → Prop}
    (hrelation : NonplanarPPRelation P L arity relation)
    (fixed : Finset (Fin arity))
    (cell : Fin arity)
    (hcell : cell ∉ fixed)
    (first second third : Fin arity → Fin d)
    (hfirst : relation first)
    (hsecond : relation second)
    (hthird : relation third)
    (hfixed : ∀ i ∈ fixed, second i = third i)
    (hsame : first cell = second cell) :
    ∃ fourth : Fin arity → Fin d,
      relation fourth ∧
      (∀ i ∈ fixed, fourth i = first i) ∧
      fourth cell = third cell := by
  let partition := singletonCellPartition fixed cell hcell
  let order := singletonCellOrder fixed cell hcell
  have hrow : orderedSingletonRow order second =
      orderedSingletonRow order third := by
    funext j
    exact hfixed
      (order
        (Fin.castAdd (Fintype.card partition.Hidden)
          (Fin.castAdd 1 j)))
      (singletonCellOrder_left_mem fixed cell hcell j)
  have hvalue : orderedSingletonValue order first =
      orderedSingletonValue order second := by
    simpa [orderedSingletonValue, order,
      singletonCellOrder_selected fixed cell hcell]
      using hsame
  obtain ⟨fourth, hfourth, hrowFourth,
      hvalueFourth⟩ :=
    hrelation.orderedSingletonCorner_of_blockRankOne
      P L hblock order first second third
      hfirst hsecond hthird hrow hvalue
  refine ⟨fourth, hfourth, ?_, ?_⟩
  · intro i hi
    obtain ⟨j, hj⟩ :=
      singletonCellOrder_left_surj fixed cell hcell i hi
    have h := congrFun hrowFourth j
    change fourth
        (order
          (Fin.castAdd
            (Fintype.card partition.Hidden)
            (Fin.castAdd 1 j))) =
      first
        (order
          (Fin.castAdd
            (Fintype.card partition.Hidden)
            (Fin.castAdd 1 j))) at h
    change order
      (Fin.castAdd
        (Fintype.card partition.Hidden)
        (Fin.castAdd 1 j)) = i at hj
    rw [hj] at h
    exact h
  · simpa [orderedSingletonValue, order,
      singletonCellOrder_selected fixed cell hcell]
      using hvalueFourth

end SymPlGH.Problem
