module

public import SymPlGH.Problem.Projecting.ProjectingSpiderChainValue

/-!
# Local colours of a spider chain

The graph's left colours and the internal colours at one right vertex
determine every corner and unary weight in that vertex's chain.
-/

@[expose] public section

namespace SymPlGH.ProjectingSpider

variable {L R E C : Type} (I : Incidence L R E) (legs : R → List E)

/-- A triangle's colours in terms of its two local assignment pieces. -/
def chainLocalCornerColour
    (x : L → C)
    (r : R) (yr : Fin (chainInternalCount legs r) → C)
    (t : Fin ((legs r).length - 1)) : Fin 3 → C :=
  ![yr ⟨t.val, by
      have ht := t.isLt
      have hpos : 0 < (legs r).length := by omega
      simp [chainInternalCount, Nat.ne_of_gt hpos, ht]⟩,
    x (I.left ((legs r).get ⟨t.val, by
      have ht := t.isLt
      omega⟩)),
    if hnext : t.val + 1 < (legs r).length - 1 then
      yr ⟨t.val + 1, by
        have hpos : 0 < (legs r).length := by omega
        simpa [chainInternalCount, Nat.ne_of_gt hpos] using hnext⟩
    else
      x (I.left ((legs r).get ⟨t.val + 1, by
        have ht := t.isLt
        omega⟩))]

/-- Every corner of one triangle uses only the assignment at its own
right vertex and the original left assignment. -/
theorem chainCorner_colour
    (colour : ChainVertex L legs → C)
    (r : R) (t : Fin ((legs r).length - 1))
    (e : Fin 3) :
    colour (chainCorner I legs ⟨r, t⟩ e) =
      chainLocalCornerColour I legs
        (fun v => colour (Sum.inl v)) r
        (fun i => colour (Sum.inr ⟨r, i⟩)) t e := by
  fin_cases e <;>
    simp [chainCorner, chainLocalCornerColour,
      chainInner, chainFirst, chainSecond]
  split_ifs <;> rfl

/-- The transformed right field is placed either on its lone left
neighbour or on the first internal vertex. -/
def chainLocalUnaryColour
    (x : L → C)
    (r : R) (yr : Fin (chainInternalCount legs r) → C) : C :=
  if hsingle : (legs r).length = 1 then
    x (I.left ((legs r).get ⟨0, by omega⟩))
  else
    yr ⟨0, by
      unfold chainInternalCount
      by_cases hempty : (legs r).length = 0
      · simp [hempty]
      · simp [hempty]
        omega⟩

/-- The colour of the chain unary vertex is the local unary colour. -/
theorem chainUnaryVertex_colour
    (colour : ChainVertex L legs → C) (r : R) :
    colour (chainUnaryVertex I legs r) =
      chainLocalUnaryColour I legs
        (fun v => colour (Sum.inl v)) r
        (fun i => colour (Sum.inr ⟨r, i⟩)) := by
  unfold chainUnaryVertex chainLocalUnaryColour
  split_ifs <;> rfl

open scoped BigOperators Classical

/-- One right vertex's complete triangle-chain weight with its
internal colours fixed. -/
def chainLocalWeight {q : ℕ}
    (H G : Matrix (Fin q) (Fin q) ℂ)
    (g : R → Fin q → ℂ)
    (x : L → Fin q)
    (r : R)
    (yr : Fin (chainInternalCount legs r) → Fin q) : ℂ :=
  (∏ t : Fin ((legs r).length - 1),
    physicalTriangle H
      (chainLocalCornerColour I legs x r yr t 0)
      (chainLocalCornerColour I legs x r yr t 1)
      (chainLocalCornerColour I legs x r yr t 2)) *
    transformedUnary G (g r)
      (chainLocalUnaryColour I legs x r yr)

/-- With the left colours fixed, the labelled edge and unary products
split into independent factors indexed by right vertices. -/
theorem chainFixedColour_factorization {q : ℕ} [Fintype R]
    (H G : Matrix (Fin q) (Fin q) ℂ)
    (hsymm : ∀ a b, H a b = H b a)
    (g : R → Fin q → ℂ)
    (x : L → Fin q)
    (y : (Σ r : R, Fin (chainInternalCount legs r)) → Fin q) :
    (∏ edge : ChainTriangle legs × Fin 3,
      chainEdgeWeight I legs H (Sum.elim x y) edge) *
      (∏ r : R, transformedUnary G (g r)
        ((Sum.elim x y) (chainUnaryVertex I legs r))) =
      ∏ r : R,
        chainLocalWeight I legs H G g x r (fun i => y ⟨r, i⟩) := by
  classical
  rw [chainGraph_edgeProduct I legs H hsymm (Sum.elim x y)]
  rw [Fintype.prod_sigma]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro r _
  unfold chainLocalWeight
  congr 1
  · apply Finset.prod_congr rfl
    intro t _
    simp only [chainCorner_colour, Sum.elim_inl, Sum.elim_inr]
  · simp only [chainUnaryVertex_colour, Sum.elim_inl, Sum.elim_inr]

/-- Summing the internal colours factors over the right vertices. -/
theorem chainFixedLeftValue_eq_prod_local {q : ℕ}
    [Fintype L] [Fintype R]
    (H G : Matrix (Fin q) (Fin q) ℂ)
    (hsymm : ∀ a b, H a b = H b a)
    (g : R → Fin q → ℂ)
    (x : L → Fin q) :
    chainFixedLeftValue I legs H G g x =
      ∏ r : R,
        ∑ yr : Fin (chainInternalCount legs r) → Fin q,
          chainLocalWeight I legs H G g x r yr := by
  classical
  unfold chainFixedLeftValue
  calc
    (∑ y : (Σ r : R, Fin (chainInternalCount legs r)) → Fin q,
      (∏ edge : ChainTriangle legs × Fin 3,
        chainEdgeWeight I legs H (Sum.elim x y) edge) *
        (∏ r : R, transformedUnary G (g r)
          ((Sum.elim x y) (chainUnaryVertex I legs r)))) =
        ∑ y : (Σ r : R, Fin (chainInternalCount legs r)) → Fin q,
          ∏ r : R,
            chainLocalWeight I legs H G g x r (fun i => y ⟨r, i⟩) := by
      apply Finset.sum_congr rfl
      intro y _
      exact chainFixedColour_factorization I legs H G hsymm g x y
    _ = ∑ ys : ∀ r : R,
          Fin (chainInternalCount legs r) → Fin q,
          ∏ r : R, chainLocalWeight I legs H G g x r (ys r) := by
      let e := Equiv.piCurry
        (fun r (_ : Fin (chainInternalCount legs r)) => Fin q)
      apply Fintype.sum_equiv e
      intro y
      rfl
    _ = _ := by
      exact (Fintype.prod_sum
        (fun r (yr : Fin (chainInternalCount legs r) → Fin q) =>
          chainLocalWeight I legs H G g x r yr)).symm

end SymPlGH.ProjectingSpider
