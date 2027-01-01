module

public import SymPlGH.Even.Direct.Replay.ReplayCircleCuts
public import SymPlGH.Even.Direct.Skeleton
public import SymPlGH.Complexity.SizeRelation

/-!
# The bound on the circle cuts of the replay

Lemmas 14.23 and 14.34 (the strands, circles included, are at most a constant times the
constructors, since no event copies a strand), Lemma 14.23 (the count) and Lemmas 14.23 and 14.34
(every circle inside an owner is cut at its first read).

The circle cuts of the final state of the replay, respelled, are polynomially many in the size of the input
(`CircleCutsPolynomial`): this bounds the read layers of the cuts in the compiled expression and the work of the
program that computes them.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record

variable {q d : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}
  {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

/-- **The circle cuts of a state of the replay**: the cuts of the circles inside the owners of the state respelled. -/
def circleCount (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool)
    (s : DirectState MacroState G k) : ℕ :=
  (circleCuts listOne tsrc rail (respellState s.1)).length

/-- **The circle cuts of the replay are polynomially many** (Lemmas 14.23 and 14.34): the number of the cuts
of the circles inside the owners of the respelled final state of the replay of an input is at most a fixed monomial
in the size of the input. -/
def CircleCutsPolynomial (design : DirectDesign D (G := G) (k := k) d MacroState macroStateBits)
    (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool) : Prop :=
  PolynomiallyBoundedBy (fun x => (circleCuts listOne tsrc rail (respellState (design.replay.run x).1)).length)
    (InputBits D).size

end SymPlGH.Record.Direct
