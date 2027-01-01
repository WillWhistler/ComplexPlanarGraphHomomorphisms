module

public import SymPlGH.Problem.Marked.MarkedUnaryCurrent

/-!
# Graded fields realized by original unaries

A field records a literal unary, its fixed nonzero scale and
the grade that absorbs its compensated root current. Products
keep the original placement and multiply the known scales.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.TwoSorted.UnmarkedUnary (Colour)
open SymPlGH.TwoSorted.TwinPhaseCompletionData (boundaryVertexDegree)
open scoped Classical BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}

/-- One literal realization of a table as a scaled, charged unary. -/
structure PlacedUnaryField (R : ResiduePalette P) (side : Bool)
    (grade : ZMod (R.shoreOrder side)) (table : Colour l r side → P.field.K) where
  gadget : ResidueBoundaryGadget R (fun _ : Fin 1 => side)
  scale : P.field.K
  scaleLive : scale ≠ 0
  compensated : -gadget.unaryCurrent = grade
  read : ∀ x, gadget.tensor (fun _ => x.val) = scale * table x

namespace PlacedUnaryField

/-- One isolated root with no private sites. -/
def barePoint (R : ResiduePalette P) (side : Bool) : UnmarkedUnary R side :=
  UnmarkedUnary.wedge (fun i : Empty => i.elim)

/-- A bare point has degree zero. -/
theorem barePoint_degree : (barePoint R side).degree = 0 := by
  rw [barePoint,UnmarkedUnary.degree_wedge]
  exact Finset.sum_empty

/-- A bare point has value one. -/
theorem barePoint_value (x : Colour l r side) : (barePoint R side).value x = 1 := by
  rw [barePoint,UnmarkedUnary.value_wedge]
  exact Finset.prod_empty

/-- A literal word of old fields is realized at an isolated
ordered root. The grade is the sum of its actual old labels. -/
def ofWord (R : ResiduePalette P) (side : Bool) (word : List (ShoreMark P side)) :
    PlacedUnaryField R side (EffectiveProduct.markGrade R side word : ZMod (R.shoreOrder side))
      (shoreWordValue P side word) where
  gadget := (barePoint R side).gadget.withUnaryRootWord word
  scale := 1
  scaleLive := one_ne_zero
  compensated := by
    rw [ResidueBoundaryGadget.withUnaryRootWord_current]
    change -(((barePoint R side).degree : ZMod (R.shoreOrder side)) - _) = _
    rw [barePoint_degree,Nat.cast_zero,zero_sub,neg_neg]
  read x := by
    rw [ResidueBoundaryGadget.withUnaryRootWord_tensor _ (barePoint R side).unmarked]
    change shoreWordValue P side word x * (barePoint R side).value x = 1 * shoreWordValue P side word x
    rw [barePoint_value,mul_one,one_mul]

/-- Literal identification realizes the product of the two
tables, with both charges and both known constants accounted for. -/
def mul {a b : ZMod (R.shoreOrder side)} {f g : Colour l r side → P.field.K}
    (A : PlacedUnaryField R side a f) (B : PlacedUnaryField R side b g) :
    PlacedUnaryField R side (a+b) (fun x => f x*g x) where
  gadget := A.gadget.joinUnaryMarked B.gadget
  scale := A.scale*B.scale
  scaleLive := mul_ne_zero A.scaleLive B.scaleLive
  compensated := by
    rw [ResidueBoundaryGadget.joinUnaryMarked_current,neg_add,A.compensated,B.compensated]
  read x := by
    rw [ResidueBoundaryGadget.joinUnaryMarked_tensor,A.read,B.read]
    ac_rfl

end PlacedUnaryField

/-- A selected nonzero actual unary with its live original coordinate. -/
structure SelectedUnary (R : ResiduePalette P) (side : Bool) where
  gadget : ResidueBoundaryGadget R (fun _ : Fin 1 => side)
  base : Colour l r side
  live : gadget.tensor (fun _ => base.val) ≠ 0

namespace SelectedUnary

variable (U : SelectedUnary R side)

/-- The value of the unary gadget at a colour, divided by its value at the base colour. -/
def normalized (x : Colour l r side) : P.field.K :=
  U.gadget.tensor (fun _ => x.val) / U.gadget.tensor (fun _ => U.base.val)

/-- The grade of the unary gadget: minus its current. -/
def grade : ZMod (R.shoreOrder side) := -U.gadget.unaryCurrent

/-- The original graph pays exactly its normalized field
with the live original entry as its scalar. -/
def placement : PlacedUnaryField R side U.grade U.normalized where
  gadget := U.gadget
  scale := U.gadget.tensor (fun _ => U.base.val)
  scaleLive := U.live
  compensated := rfl
  read x := by
    unfold normalized
    rw [mul_comm,div_mul_cancel₀ _ U.live]

/-- Finite raw type gives a fixed root order on the whole selected
table. The original zero support is retained. -/
theorem exists_normalizedRoots
    (finite : (ResidueBoundaryGadget.rays R (fun _ : Fin 1 => side)).Finite) :
    ∃ period : ℕ, 0 < period ∧ ∀ x,
      (U.normalized x = 0 ↔ U.gadget.tensor (fun _ => x.val) = 0) ∧
      (U.normalized x = 0 ∨ U.normalized x^period=1) := by
  obtain ⟨period,pos,roots⟩ := U.gadget.exists_unary_rootNormalization finite (fun _ => U.base.val) U.live
  exact ⟨period,pos,fun x => ⟨(roots (fun _ => x.val)).1,(roots (fun _ => x.val)).2.1⟩⟩

end SelectedUnary
end SymPlGH.TwoSorted
