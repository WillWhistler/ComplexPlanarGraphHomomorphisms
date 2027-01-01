module

public import SymPlGH.Paper.Classification.B3Converse
public import SymPlGH.Paper.FiniteQueryReductions
/-!
# Lemma 20.5, ordinary mode, as reductions in both directions

The purified block `P` and its block without magnitudes reduce to each other by
costed public finite-query reductions (Lemmas 20.4 and 20.5), both for the
declared lift and for the block without magnitudes with any admissible
multiplicities.

* `OrdinaryLift.Input.blockFromLiftQuery`: the value of the block is computed from
  that of the declared lift by one query, dividing by the nonzero degree factors.
  The converse reduction is `OrdinaryLift.Input.liftQuery`.
* `OrdinaryLift.Input.transfersBoth_lift`, `OrdinaryLift.Input.transfersBoth_liftWith`:
  the transfers in the three ways.
* `SymPlGH.Paper.ordinaryLiftConverse`: the statement `OrdinaryLiftConverse`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Structure.OrdinaryLift.Input

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Assembly SymPlGH.Paper.FormHardness

variable {q : ℕ} (I : Input q)

/-- **Lemma 20.5, ordinary mode: the block from its lift.** The value of the
block is computed by one query to its declared block without magnitudes. -/
def blockFromLiftQuery : PublicFiniteQuery I.P I.lift :=
  I.data.toStructuredFiniteQuery I.P

/-- **Lemma 20.5, ordinary mode, as reductions both ways.** The block and its
declared lift reduce to each other. -/
theorem nonempty_liftQueries :
    Nonempty (PublicFiniteQuery I.P I.lift) ∧ Nonempty (PublicFiniteQuery I.lift I.P) :=
  ⟨⟨I.blockFromLiftQuery⟩, I.liftQuery⟩

/-- The transfers in the three ways between the block and its declared lift. -/
theorem transfersBoth_lift :
    SymPlGH.Paper.TransfersBoth (.ordinary I.P) (.ordinary I.lift) := by
  obtain ⟨reverse⟩ := I.liftQuery
  exact SymPlGH.Paper.TransfersBoth.of_queries (S := .ordinary I.P) (T := .ordinary I.lift)
    I.blockFromLiftQuery reverse

/-- The transfers in the three ways between the block and its block without
magnitudes with any admissible multiplicities. -/
theorem transfersBoth_liftWith (ν : Fin I.n → ℕ) (hν : AdmissibleProfileMultiplicity I.p ν) :
    SymPlGH.Paper.TransfersBoth (.ordinary I.P) (.ordinary (I.liftWith ν hν)) := by
  obtain ⟨reverse⟩ := I.liftWithQuery ν hν
  exact SymPlGH.Paper.TransfersBoth.of_queries (S := .ordinary I.P)
    (T := .ordinary (I.liftWith ν hν)) (I.blockQuery ν hν) reverse

end SymPlGH.Structure.OrdinaryLift.Input

namespace SymPlGH.Paper

/-- **Lemma 20.5, ordinary mode, read backwards.** The problem of the declared
lift is in FP if that of the purified block is. -/
theorem ordinaryLiftConverse : OrdinaryLiftConverse := fun I notHard fp =>
  I.transfersBoth_lift.2 notHard fp

end SymPlGH.Paper

end
