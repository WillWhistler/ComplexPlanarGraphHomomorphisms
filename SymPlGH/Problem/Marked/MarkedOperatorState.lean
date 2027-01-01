module

public import SymPlGH.Problem.Marked.MarkedRectangularParallel

/-!
# State propagation on a placed, ordered cut

The state at a sewn cut is the ordinary matrix-vector action
of the actual marked operator. On two adjacent independent
cuts this action preserves the ordered tensor product.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open Matrix
open scoped BigOperators

variable {l r a b c d e : ℕ} {P : Presentation l r} {R : ResiduePalette P}

local notation "Colour" => Fin l ⊕ Fin r

/-- A vector on the whole ordered physical colour word. -/
abbrev PortState (P : Presentation l r) (a : ℕ) := (Fin a → Colour) → P.field.K

/-- Tensor product in the physical left-to-right order. -/
def appendState (x : PortState P a) (y : PortState P b) : PortState P (a+b) :=
  fun pins => x ((Fin.appendEquiv a b).symm pins).1 * y ((Fin.appendEquiv a b).symm pins).2

/-- The appended state at an appended word is the product of the states. -/
@[simp] theorem appendState_at (x : PortState P a) (y : PortState P b)
    (first : Fin a → Colour) (last : Fin b → Colour) :
    appendState x y (Fin.append first last) = x first * y last := by
  change appendState x y (Fin.appendEquiv a b (first,last)) = _
  simp [appendState]

variable {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool}
  {x : Fin d → Bool} {y : Fin e → Bool}
  {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent} {s : Fin c → R.PortCurrent}
  {h : Fin d → R.PortCurrent} {i : Fin e → R.PortCurrent}

/-- Read the action of an actual placed operator on an incoming
whole-word state. -/
def act (G : MarkedRectangularOperator R u v p q) (state : PortState P a) : PortState P b :=
  G.table.mulVec state

/-- The action of a series composite is the composite of the actions. -/
theorem act_series (G : MarkedRectangularOperator R u v p q) (H : MarkedRectangularOperator R v w q s)
    (state : PortState P a) : (G.series H).act state = H.act (G.act state) := by
  simp only [act,table_series,Matrix.mulVec_mulVec]

/-- The action of a scaled operator is the scaled action. -/
theorem act_smul (G : MarkedRectangularOperator R u v p q) (scale : P.field.K)
    (state : PortState P a) : G.act (scale • state) = scale • G.act state := by
  funext pins
  change (∑ p, G.table pins p * (scale * state p)) = scale * ∑ p, G.table pins p * state p
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun p _ => by ring)

/-- The action of a parallel composite is the tensor of the actions. -/
theorem act_parallel (G : MarkedRectangularOperator R u v p q) (H : MarkedRectangularOperator R x y h i)
    (first : PortState P a) (last : PortState P d) :
    (G.parallel H).act (appendState first last) = appendState (G.act first) (H.act last) := by
  funext pins
  obtain ⟨⟨lo,hi⟩,rfl⟩ := (Fin.appendEquiv b e).surjective pins
  change (G.parallel H).act (appendState first last) (Fin.append lo hi) =
    appendState (G.act first) (H.act last) (Fin.append lo hi)
  rw [appendState_at]
  change (∑ p, (G.parallel H).table (Fin.append lo hi) p * appendState first last p) =
    (∑ p, G.table lo p * first p) * ∑ p, H.table hi p * last p
  let left (p : Fin a → Colour) := G.table lo p * first p
  let right (p : Fin d → Colour) := H.table hi p * last p
  change _ = (∑ p, left p) * ∑ p, right p
  have factor : (∑ p, left p) * (∑ p, right p) =
      ∑ p : (Fin a → Colour) × (Fin d → Colour), left p.1 * right p.2 := by
    rw [Fintype.sum_prod_type,Finset.sum_mul]
    simp only [Finset.mul_sum]
  rw [factor]
  apply Fintype.sum_equiv (Fin.appendEquiv a d).symm
  intro p
  obtain ⟨⟨u,w⟩,rfl⟩ := (Fin.appendEquiv a d).surjective p
  rw [(Fin.appendEquiv a d).symm_apply_apply]
  change (G.parallel H).table (Fin.append lo hi) (Fin.append u w) *
    appendState first last (Fin.append u w) = _
  rw [table_parallel,appendState_at]
  dsimp only [left,right]
  ring

/-- A charged state concentrated at one physical word. -/
def portDelta (pin : Fin a → Colour) : PortState P a :=
  fun pins => if pins = pin then 1 else 0

/-- The action of an operator on a port delta is the column of its table. -/
@[simp] theorem act_portDelta (G : MarkedRectangularOperator R u v p q) (atWord : Fin a → Colour) :
    G.act (portDelta atWord) = fun out => G.table out atWord := by
  funext out
  change (∑ pins, G.table out pins * (if pins = atWord then 1 else 0)) = _
  rw [Finset.sum_eq_single atWord]
  · simp
  · intro pins _ other
    simp [other]
  · simp

end SymPlGH.TwoSorted.MarkedRectangularOperator
