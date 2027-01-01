module

public import SymPlGH.Problem.RealNonnegativePublicDichotomy
public import SymPlGH.Problem.Public.PublicFiniteQueryHardnessTransfer
public import SymPlGH.Problem.Public.PublicFiniteQueryDescent
public import Mathlib.Order.Setoid.Basic

/-!
# Classification of the class-incidence grid

The two colour shores are the classes of two equivalence
relations. An edge exists when the classes meet. The nonnegative
planar classification forces complete incidence in each join
class once this matrix has a reduction to the nonhard host.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open Matrix PlanarHom.Structures
open scoped Classical Matrix

variable {C : Type}

open SymPlGH.GHStatement

/-- Apply the nonnegative public classification on any exact
numbering whose incidence oracle reduces to the given host. -/
theorem nonnegativeClass_of_paidNumberedMatrix
    {q h : ℕ} {I : Type} (A : Matrix I I ℝ) (nonnegative : ∀ i j, 0 ≤ A i j)
    (incidence : SymPlGH.GHStatement.Presentation q) (host : SymPlGH.GHStatement.Presentation h)
    (number : Fin q ≃ I)
    (read : ∀ i j, incidence.field.complexEmbedding (incidence.interaction.table i j) =
      (A (number i) (number j) : ℂ))
    (paid : PublicFiniteQuery incidence host) (nonhard : ¬ IsTuringHard host) :
    NonnegativeClass A := by
  have classified := realNonnegative_publicClass_of_notHard incidence
    (fun i j => ⟨A (number i) (number j),read i j⟩)
    (fun i j => by simpa only [read, Complex.ofReal_re] using nonnegative _ _)
    (notTuringHard_of_publicFiniteQuery incidence host paid nonhard)
  have table : (fun i j => (incidence.field.complexEmbedding (incidence.interaction.table i j)).re) =
      A.submatrix number number := by
    ext i j
    rw [read, Complex.ofReal_re, Matrix.submatrix_apply]
  rw [table] at classified
  obtain ⟨b, part, onto, across, blocks⟩ := classified
  let projection := part ∘ number.symm
  refine ⟨b,projection,onto.comp number.symm.surjective,?_,?_⟩
  · intro i j different
    have zero := across (number.symm i) (number.symm j) different
    simpa only [Matrix.submatrix_apply,Equiv.apply_symm_apply] using zero
  · intro r
    let e : {i // projection i = r} ≃ {i // part i = r} := Equiv.subtypeEquiv number.symm (fun _ => Iff.rfl)
    have lifted := (blocks r).equiv e
    simpa only [e, Matrix.submatrix_apply, Equiv.subtypeEquiv_apply, Equiv.apply_symm_apply] using lifted

end SymPlGH.TwoSorted
