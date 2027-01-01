module

public import SymPlGH.Problem.Marked.MarkedBendTail
public import SymPlGH.Problem.Marked.MarkedRectangularAdjoint
public import SymPlGH.Problem.Native.NativeMatrixHostProduct

/-!
# Turn a final dual output back into an input

On a placed map this operation reads exactly the old
table at the rotated cut, with the tail in reversed order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open scoped Matrix Classical

variable {l r a b c : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool}
  {p : Fin a → R.PortCurrent} {s : Fin b → R.PortCurrent} {q : Fin c → R.PortCurrent}

local notation "Colour" => Fin l ⊕ Fin r

theorem reversed_twice {A : Type} (x : Fin c → A) :
    (x ∘ Fin.rev) ∘ Fin.rev = x := by
  funext i
  simp only [Function.comp_apply, Fin.rev_rev]

theorem reversed_current_twice :
    (fun i : Fin c => -(-q i.rev.rev)) = q := by
  funext i
  simp only [Fin.rev_rev, neg_neg]

variable
  (G : MarkedRectangularOperator R u (Fin.append v (w ∘ Fin.rev)) p (Fin.append s (fun i => -q i.rev)))
  (mirror : MarkedMirrorPlacement R)

/-- Read the negated reversed dual tail as the last input interval.
The two placed reflections keep the coefficient convention. -/
def unbendTail : MarkedRectangularOperator R (Fin.append u w) v (Fin.append p q) s :=
  ((G.adjoint mirror).bendTail.adjoint mirror).castWordsAndCurrents
    (congrArg (Fin.append u) (reversed_twice w)) rfl
    (congrArg (Fin.append p) reversed_current_twice) rfl

/-- Both reflections cancel on the coefficient in the original
exact field. All assignments on the straightened cut are free. -/
theorem table_unbendTail (embed : P.field.K →+* ℂ)
    (edges : ∀ x y, embed (P.block x y ^ (mirror.period - 1)) = star (embed (P.block x y)))
    (left : ∀ m x, embed (P.leftFields.get (mirror.leftLabel m) x) = star (embed (P.leftFields.get m x)))
    (right : ∀ m y, embed (P.rightFields.get (mirror.rightLabel m) y) = star (embed (P.rightFields.get m y)))
    (input : Fin a → Colour) (output : Fin b → Colour) (tail : Fin c → Colour) :
    (G.unbendTail mirror).table output (Fin.append input tail) =
      G.table (Fin.append output (tail ∘ Fin.rev)) input := by
  rw [unbendTail, table_castWordsAndCurrents]
  apply embed.injective
  let A := (G.adjoint mirror).bendTail
  have first : embed ((A.adjoint mirror).table output (Fin.append input tail)) =
      star (embed (A.table (Fin.append input tail) output)) :=
    congrFun (congrFun (A.table_map_adjoint mirror embed edges left right) output) (Fin.append input tail)
  rw [first]
  have bend := table_bendTail (G.adjoint mirror) output input (tail ∘ Fin.rev)
  have assignment := congrArg (fun t : Fin c → Colour => A.table (Fin.append input t) output) (reversed_twice tail)
  have straight : A.table (Fin.append input tail) output =
      (G.adjoint mirror).table input (Fin.append output (tail ∘ Fin.rev)) :=
    assignment.symm.trans bend
  rw [straight]
  have second : embed ((G.adjoint mirror).table input (Fin.append output (tail ∘ Fin.rev))) =
      star (embed (G.table (Fin.append output (tail ∘ Fin.rev)) input)) :=
    congrFun (congrFun (G.table_map_adjoint mirror embed edges left right) input) (Fin.append output (tail ∘ Fin.rev))
  rw [second, star_star]

end SymPlGH.TwoSorted.MarkedRectangularOperator
