module

public import SymPlGH.Problem.Tied.TiedGridMatrixAlgebra

/-!
# Scalar normalization in a nonempty tied tensor

A root of the scalar can be inserted into an occupied tie group
at every occurrence. The zero-dimensional cube has one site and
its uniform-character law can be handled directly.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Boolean (Cube)
open scoped Classical BigOperators Matrix

/-- Absorb one outer scalar into a specified occupied group. -/
theorem exists_tiedGridMatrix_eq_smul {d : ℕ} {G K : Type} [Field K] [IsAlgClosed K]
    (group : Fin d → G) (j : Fin d) (a b : G → K) (c : K) :
    ∃ A B : G → K, tiedGridMatrix group A B = c • tiedGridMatrix group a b := by
  let g := group j
  let count := (Finset.univ.filter (fun i => group i = g)).card
  have live : 0 < count := Finset.card_pos.mpr ⟨j,by simp [g]⟩
  obtain ⟨z,root⟩ := IsAlgClosed.exists_pow_nat_eq c live
  let scale (h : G) := if h = g then z else 1
  refine ⟨fun g => scale g * a g,fun g => scale g * b g,?_⟩
  ext x y
  have exactRead (i : Fin d) :
      (if x i = y i then scale (group i) * a (group i) else scale (group i) * b (group i)) =
        scale (group i) * (if x i = y i then a (group i) else b (group i)) := by
    by_cases same : x i = y i <;> simp only [same,ite_true,ite_false]
  simp only [tiedGridMatrix,exactRead,Finset.prod_mul_distrib,Matrix.smul_apply,smul_eq_mul]
  have read : (∏ i, scale (group i)) = c := by
    change (∏ i, if group i = g then z else 1) = c
    rw [← Finset.prod_filter,Finset.prod_const,show (Finset.univ.filter (fun i => group i = g)).card = count from rfl,root]
  rw [read]

end SymPlGH.TwoSorted
