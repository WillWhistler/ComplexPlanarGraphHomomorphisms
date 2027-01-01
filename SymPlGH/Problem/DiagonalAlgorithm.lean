module

public import SymPlGH.Problem.SupportBlockAlgorithm
public import PlanarHom.SingletonColorEvaluationMachine

/-!
# Public planar GH evaluation for a diagonal matrix

Each connected graph component chooses one colour. Its contribution is
the corresponding diagonal entry raised to its edge count. The fixed
block program sums these values and multiplies over components, with
the original exact number-field presentation and public graph code.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarHom.Complexity

/-- An arbitrary fixed diagonal interaction has the public polynomial-time
branch. The diagonal entries may be zero or have no square roots in the
chosen field. Loops, repeated edges and isolates are included. -/
theorem diagonal_hasPolynomialTimeAlgorithm
    {q : ℕ} (P : Presentation q)
    (hdiag : ∀ i j : Fin q, i ≠ j →
      P.interaction.table i j = 0) :
    HasPolynomialTimeAlgorithm P := by
  classical
  apply fibers_hasPolynomialTimeAlgorithm P (id : Fin q → Fin q)
  · intro i j hne
    exact hdiag i j hne
  · intro b
    letI : DecidablePred
        (fun i : Fin q => (id : Fin q → Fin q) i = b) :=
      Classical.decPred _
    let C := {i : Fin q // (id : Fin q → Fin q) i = b}
    let e : C ≃ Fin 1 := {
      toFun := fun _ => 0
      invFun := fun _ => ⟨b, rfl⟩
      left_inv := by
        intro i
        apply Subtype.ext
        exact i.property.symm
      right_inv := by
        intro i
        exact Subsingleton.elim _ _
    }
    have hsource :=
      PlanarHom.Complexity.MixedCode.singleton_evaluation_inFP
        P.field.planarHomBasis (P.interaction.table b b)
    have hcol := PlanarHom.BooleanTensorFPClosure.color_inFP
      P.field.planarHomBasis e
      (fun _ _ : Fin 1 => P.interaction.table b b) hsource
    have hfamily :
        (fun _ : Fin 1 => fun i j : C =>
          P.interaction.table i.val j.val) =
        (fun _ : Fin 1 => fun _ _ : C =>
          P.interaction.table b b) := by
      funext _ i j
      have hi : i.val = b := i.property
      have hj : j.val = b := j.property
      rw [hi, hj]
    apply (PlanarHom.Complexity.MixedCode.evaluation_inFP_iff
      P.field.planarHomBasis _ _ _).mpr
    have hfp :=
      (PlanarHom.Complexity.MixedCode.evaluation_inFP_iff
        P.field.planarHomBasis _ _ _).mp hcol
    apply hfp.congr
    intro g
    rw [hfamily]
    rfl

end SymPlGH.GHStatement
