module

public import SymPlGH.Problem.Projecting.ProjectingSpiderSpectral

/-!
# Row sums of a regular unitary matrix

A square unitary matrix whose columns sum to one also has rows summing
to one. Thus the spider transform of the constant unary is neutral.
-/

@[expose] public section

namespace SymPlGH.ProjectingSpider

open scoped BigOperators

variable {q : ℕ}

/-- A unitary matrix with unit column sums has unit row sums. -/
theorem row_sum_of_left_unitary_column_sum
    (G : Matrix (Fin q) (Fin q) ℂ)
    (hunitary : G.conjTranspose * G = 1)
    (hcolumns : ∀ r : Fin q, (∑ c : Fin q, G c r) = 1)
    (a : Fin q) :
    (∑ r : Fin q, G a r) = 1 := by
  have hright : G * G.conjTranspose = 1 :=
    right_unitary_of_left G hunitary
  have hconj (r : Fin q) :
      (∑ c : Fin q, star (G c r)) = 1 := by
    have h := congrArg star (hcolumns r)
    simpa only [star_sum, star_one] using h
  have hGstar : G.conjTranspose.mulVec (fun _ => (1 : ℂ)) =
      (fun _ => 1) := by
    funext r
    simp only [Matrix.mulVec, dotProduct,
      Matrix.conjTranspose_apply, mul_one]
    exact hconj r
  have hG : G.mulVec (fun _ => (1 : ℂ)) = (fun _ => 1) := by
    calc
      G.mulVec (fun _ => (1 : ℂ)) =
          G.mulVec (G.conjTranspose.mulVec (fun _ => 1)) := by rw [hGstar]
      _ = (G * G.conjTranspose).mulVec (fun _ => 1) :=
        Matrix.mulVec_mulVec (fun _ => 1) G G.conjTranspose
      _ = (fun _ => 1) := by rw [hright]; simp
  have h := congrFun hG a
  simpa [Matrix.mulVec, dotProduct] using h

/-- For a unitary `G` with unit column sums, transforming the constant unary 1 gives 1. -/
theorem transformedUnary_one
    (G : Matrix (Fin q) (Fin q) ℂ)
    (hunitary : G.conjTranspose * G = 1)
    (hcolumns : ∀ r : Fin q, (∑ c : Fin q, G c r) = 1)
    (a : Fin q) :
    transformedUnary G (fun _ => 1) a = 1 := by
  simpa [transformedUnary] using
    row_sum_of_left_unitary_column_sum G hunitary hcolumns a

end SymPlGH.ProjectingSpider
