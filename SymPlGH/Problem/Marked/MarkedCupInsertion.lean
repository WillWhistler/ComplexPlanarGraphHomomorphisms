module

public import SymPlGH.Problem.Marked.MarkedRectangularParallel
public import SymPlGH.Problem.Marked.MarkedOperatorAssociator

/-!
# Insert a native cup between the two base factors

The cup has no inputs. Its two output intervals sit between the
left and right operators, with all four words in their original
order. Reparenthesizing the cut keeps its numerical positions.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open scoped Classical

variable {l r a b c d e f : ℕ} {P : Presentation l r} {R : ResiduePalette P}

theorem MarkedCupInsertion.appendEmpty {S : Type} (x : Fin a → S) : Fin.append x Fin.elim0 = x := by
  rw [Fin.append_elim0]
  funext i
  rfl
open MarkedCupInsertion

theorem four_arity : (b+e)+(f+d) = (b+(e+f))+d := by omega

theorem cup_output_word {S : Type} (x : Fin b → S) (y : Fin e → S) (z : Fin f → S) (t : Fin d → S) :
    Fin.append (Fin.append x (Fin.append y z)) t ∘ Fin.cast four_arity =
      Fin.append (Fin.append x y) (Fin.append z t) := by
  have first : Fin.append x (Fin.append y z) =
      Fin.append (Fin.append x y) z ∘ Fin.cast (Nat.add_assoc b e f).symm := by
    rw [Fin.append_assoc]
    funext i
    rfl
  rw [first,Fin.append_cast_left,Fin.append_assoc]
  funext i
  rfl

variable {u : Fin a → Bool} {v : Fin c → Bool} {p : Fin a → R.PortCurrent} {s : Fin c → R.PortCurrent}
  {x : Fin b → Bool} {y : Fin d → Bool} {w : Fin e → Bool} {z : Fin f → Bool}
  {q : Fin b → R.PortCurrent} {t : Fin d → R.PortCurrent} {m : Fin e → R.PortCurrent} {n : Fin f → R.PortCurrent}

def MarkedCupInsertion.castInputWord {u₁ u₂ : Fin (a+c) → Bool} {p₁ p₂ : Fin (a+c) → R.PortCurrent}
    {width : ℕ} {out : Fin width → Bool} {curr : Fin width → R.PortCurrent}
    (A : MarkedRectangularOperator R u₁ out p₁ curr) (tags : u₁ = u₂) (currents : p₁ = p₂) :
    MarkedRectangularOperator R u₂ out p₂ curr := by
  subst u₂ p₂
  exact A

private theorem table_castInputWord {u₁ u₂ : Fin (a+c) → Bool} {p₁ p₂ : Fin (a+c) → R.PortCurrent}
    {width : ℕ} {out : Fin width → Bool} {curr : Fin width → R.PortCurrent}
    (A : MarkedRectangularOperator R u₁ out p₁ curr) (tags : u₁ = u₂) (currents : p₁ = p₂)
    (outputs : Fin width → Fin l ⊕ Fin r) (inputs : Fin (a+c) → Fin l ⊕ Fin r) :
    (castInputWord A tags currents).table outputs inputs = A.table outputs inputs := by
  subst u₂ p₂
  rfl

variable (left : MarkedRectangularOperator R u x p q)
  (right : MarkedRectangularOperator R v y s t)
  (cup : MarkedRectangularOperator R Fin.elim0 (Fin.append w z) Fin.elim0 (Fin.append m n))

/-- Place the only new pair between the two retained words. -/
def insertCupBetween : MarkedRectangularOperator R (Fin.append u v)
    (Fin.append (Fin.append x w) (Fin.append z y)) (Fin.append p s) (Fin.append (Fin.append q m) (Fin.append n t)) :=
  let raw := (left.parallel cup).parallel right
  let columns := castInputWord raw (congrArg (fun a => Fin.append a v) (appendEmpty u))
    (congrArg (fun a => Fin.append a s) (appendEmpty p))
  (columns.castOutputArity four_arity).castOutputWord (cup_output_word x w z y) (cup_output_word q m n t)

/-- The two original word reads and the inserted cup keep all
of their colours and actual scalar coefficients. -/
theorem table_insertCupBetween (u₀ : Fin a → Fin l ⊕ Fin r) (v₀ : Fin c → Fin l ⊕ Fin r)
    (x₀ : Fin b → Fin l ⊕ Fin r) (y₀ : Fin d → Fin l ⊕ Fin r)
    (w₀ : Fin e → Fin l ⊕ Fin r) (z₀ : Fin f → Fin l ⊕ Fin r) :
    (left.insertCupBetween right cup).table (Fin.append (Fin.append x₀ w₀) (Fin.append z₀ y₀))
        (Fin.append u₀ v₀) =
      (left.table x₀ u₀ * cup.table (Fin.append w₀ z₀) Fin.elim0) * right.table y₀ v₀ := by
  unfold insertCupBetween
  rw [table_castOutputWord,table_castOutputArity,table_castInputWord]
  have rawPins : Fin.append (Fin.append x₀ w₀) (Fin.append z₀ y₀) ∘ Fin.cast four_arity.symm =
      Fin.append (Fin.append x₀ (Fin.append w₀ z₀)) y₀ := by
    rw [← cup_output_word x₀ w₀ z₀ y₀]
    funext i
    rfl
  rw [rawPins]
  let raw := (left.parallel cup).parallel right
  let out := Fin.append (Fin.append x₀ (Fin.append w₀ z₀)) y₀
  have inPins : Fin.append (Fin.append u₀ Fin.elim0) v₀ = Fin.append u₀ v₀ := by rw [appendEmpty]
  change raw.table out (Fin.append u₀ v₀) = _
  refine (congrArg (raw.table out) inPins.symm).trans ?_
  rw [show raw = (left.parallel cup).parallel right from rfl,show out = _ from rfl,table_parallel,table_parallel]

end SymPlGH.TwoSorted.MarkedRectangularOperator
