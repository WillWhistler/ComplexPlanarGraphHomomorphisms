module

public import SymPlGH.Statement.FiniteQbarPresentation
public import SymPlGH.Statement.PlanarCountingCore
public import SymPlGH.Statement.QbarComplexEmbedding

/-!
# Exact presentations of algebraic complex matrices

For a fixed matrix and a chosen embedding of `Qbar` into `ℂ`, its
algebraic complex entries can be lifted to `Qbar`. The finitely many
lifts generate one number field with rational-coordinate output.
-/

@[expose] public section

namespace SymPlGH.Statement

open PlanarCounting.Statement

/-- A fixed algebraic complex matrix has a finite exact presentation
whose entries realize to that matrix under the chosen embedding. -/
theorem algebraicComplexMatrix_has_exactPresentation
    {q : ℕ} (embed : Qbar →+* ℂ)
    (M : Matrix (Fin q) (Fin q) ℂ)
    (hM : ∀ i j, IsAlgebraic ℚ (M i j)) :
    ∃ (F : ExactFieldPresentation)
      (B : Matrix (Fin q) (Fin q) F.K),
      ∀ i j, embed (F.intoQbar (B i j)) = M i j := by
  classical
  let lift : Matrix (Fin q) (Fin q) Qbar := fun i j =>
    Classical.choose (qbarEmbed_surjective_on_algebraic
      embed (M i j) (hM i j))
  have hlift (i j : Fin q) : embed (lift i j) = M i j :=
    Classical.choose_spec (qbarEmbed_surjective_on_algebraic
      embed (M i j) (hM i j))
  let constants : Finset Qbar :=
    Finset.univ.image (fun ij : Fin q × Fin q => lift ij.1 ij.2)
  have hmem (i j : Fin q) : lift i j ∈ constants := by
    exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩
  let K : IntermediateField ℚ Qbar := finiteQbarField constants
  let F : ExactFieldPresentation :=
    { K := K
      dimension := Module.finrank ℚ K
      coordinates := (Module.finBasis ℚ K).equivFun
      intoQbar := K.val.toRingHom }
  let B : Matrix (Fin q) (Fin q) K := fun i j =>
    ⟨lift i j, mem_finiteQbarField constants (lift i j) (hmem i j)⟩
  refine ⟨F, B, ?_⟩
  intro i j
  exact hlift i j

end SymPlGH.Statement
