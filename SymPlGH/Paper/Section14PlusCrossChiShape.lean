module

public import SymPlGH.Paper.Section14CompositeRotationDisc
public import SymPlGH.Paper.Section14CompositeDetachedDisc
public import SymPlGH.Even.Direct.GateSel

/-!
# The crossing wraps of `D⁺` (Lemma 14.51)

A construction (C2) of the discs of `D⁺` with a port and crossings is one of two kinds: a string crossing the branch of
a subtree (`crossWrap`: the port `A^∨ A A` and the crossings `chiTerm`), or a wrap of a rotation by a port crossed by
the colour wires of its sides (`rotWrap`: the colour wires of the two sides and the crossings `rotChi`, for the four
cases of the sides). `PlusCrossChiShape p χ Y` says that the port `p`, the crossings `χ` and the string `Y` of a wrap
are of one of these kinds, with `Y` the string of the crossed port.

At a wrap by a string `Y` of several letters the gate reads the inner letters of `Y` (and their duals) at their
numbers, so the map `Ω` of the outer letter is injective on the rows whose selected words read the middle word at
those numbers (`wrapMap_injOn_rowsOn`): `CrossMidQ mid o σ` says that the selected word `σ` of the middle word `mid`
reads it at the positions `o` where these are given.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **The port, the crossings and the string of a crossing wrap of `D⁺`**: a string crossing the branch of a subtree
(the port `A^∨ A A` of the side `s`, the crossings `chiTerm` with the port `q`), or a wrap of a rotation by the port `q`
crossed by the colour wires of its sides `oR`, `oL` (the crossings `rotChi`); in both cases `Y` is the string of `q`. -/
def PlusCrossChiShape (p : Word) (chi : Term Letter (Piece P)) (Y : Word) : Prop :=
  (∃ (s : Bool) (q : ℕ × Bool), p = detPort Cat s ∧ chi = chiTerm Cat ws s [q] ∧ Cat.pws ws [q] = Y) ∨
    (∃ (oR oL : Option (RotSide P)) (q : ℕ × Bool), p = rotSideColours Cat oR ++ rotSideColours Cat oL ∧
      chi = rotChi Cat ws oR oL q ∧ Cat.pws ws [q] = Y)

/-- A string crossing the branch has the shape of a crossing wrap. -/
theorem plusCrossChiShape_crossWrap (s : Bool) (q : ℕ × Bool) :
    PlusCrossChiShape Cat ws (detPort Cat s) (chiTerm Cat ws s [q]) (Cat.pws ws [q]) :=
  Or.inl ⟨s, q, rfl, rfl, rfl⟩

/-- A wrap of a rotation has the shape of a crossing wrap. -/
theorem plusCrossChiShape_rotWrap (oR oL : Option (RotSide P)) (q : ℕ × Bool) :
    PlusCrossChiShape Cat ws (rotSideColours Cat oR ++ rotSideColours Cat oL) (rotChi Cat ws oR oL q)
      (Cat.pws ws [q]) :=
  Or.inr ⟨oR, oL, q, rfl, rfl, rfl⟩

end SymPlGH.Paper.Section14Composite

namespace SymPlGH.Paper.StepsDiscs

open SymPlGH.Evaluation.Odd.Record

/-- **The selected words of the middle word of a wrap read at given positions** (Lemma 14.51, at a wrap by a string of
several letters): the selected word `σ` reads the letter `k` of the middle word `mid` at `o k` wherever `o k` is given;
`o` gives the numbers of the inner letters of the string and of their duals, and nothing on the port. -/
def CrossMidQ {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} (mid : List (Fin R.letters))
    (o : ℕ → Option ℕ) (σ : SelWord R) : Prop :=
  R.SubPos mid (R.posOf σ) o

end SymPlGH.Paper.StepsDiscs
