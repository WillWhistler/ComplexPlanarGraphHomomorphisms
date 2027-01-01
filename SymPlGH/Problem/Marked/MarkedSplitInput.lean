module

public import SymPlGH.Problem.Marked.MarkedOppositeCut
public import SymPlGH.Problem.Marked.MarkedDecoderProduct
public import SymPlGH.Problem.Native.NativeMatrixHostProduct

/-!
# Split a common marked input onto two ordered arms

Two opposite cuts gather the inputs at their common vertex. The
final cut retains both exterior output words in their original order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
  {u : Fin a → Bool} {v : Fin b → Bool}
  {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent} {c d : R.PortCurrent}

local notation "one[" x "]" => (fun _ : Fin 1 => x)
local notation "Colour" => (Fin l ⊕ Fin r)

theorem twiceOpposite_append :
    -(Fin.append (-p) (-q)) = Fin.append p q := by
  funext i
  refine Fin.addCases (motive := fun j => (-(Fin.append (-p) (-q))) j = Fin.append p q j) (fun j => ?_) (fun j => ?_) i
  · simp only [Pi.neg_apply,Fin.append_left,neg_neg]
  · simp only [Pi.neg_apply,Fin.append_right,neg_neg]

/-- The common input has the sum current. Its two output words
retain all their original positions and currents. -/
def splitMarkedInput (G : MarkedRectangularOperator R one[side] u one[c] p)
    (H : MarkedRectangularOperator R one[side] v one[d] q) :
    MarkedRectangularOperator R one[side] (Fin.append u v) one[c+d] (Fin.append p q) :=
  (G.oppositeCut.mergeMarkedOutputs H.oppositeCut).oppositeCut.castWordsAndCurrents rfl rfl
    (by
      funext i
      change -(-c + -d) = c+d
      abel)
    twiceOpposite_append

/-- Each arm reads the same colour at the original common port. -/
theorem table_splitMarkedInput (G : MarkedRectangularOperator R one[side] u one[c] p)
    (H : MarkedRectangularOperator R one[side] v one[d] q) (x : Fin 1 → Colour)
    (y : Fin a → Colour) (z : Fin b → Colour) :
    (G.splitMarkedInput H).table (Fin.append y z) x = G.table y x * H.table z x := by
  rw [splitMarkedInput,table_castWordsAndCurrents,table_oppositeCut,table_mergeMarkedOutputs,
    table_oppositeCut,table_oppositeCut]

end SymPlGH.TwoSorted.MarkedRectangularOperator
