module

public import SymPlGH.Literature.CompactOpeningDagger
public import SymPlGH.Literature.CompactOpeningSectors
public import SymPlGH.Literature.PhysicalPairCompression

/-!
# Dagger-compatible coordinates of a semisimple fibre

Use arbitrary bases on the simple fibres and transfer their orthogonal
direct sum to each object along its isometric sector decomposition.
In these bases a complex-linear fibre already preserves the dagger on
arrows, before any compatibility with tensorators is imposed.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.NeutralReconstruction

open CategoryTheory ModuleCat Matrix
open scoped Classical

variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
variable {ι : Type*} (γ : ι → C) (dC : ComplexDagger C)

/-- Simple sectors with isometric inclusions and orthogonal ranges. -/
structure OrthogonalSectorDecomposition extends CompactOpening.SectorDecomposition γ where
  out_adjoint : ∀ X j, out X j = dC.adjoint (into X j)
  into_out_self : ∀ X j, into X j ≫ out X j = 𝟙 _
  into_out_ne : ∀ X j k, j ≠ k → into X j ≫ out X k = 0

namespace OrthogonalSectorDecomposition

variable {γ dC} (D : OrthogonalSectorDecomposition γ dC)
variable (F : C ⥤ ModuleCat.{0} ℂ) [F.Additive]

variable {r : ι → ℕ} (B : ∀ j, Module.Basis (Fin (r j)) ℂ (F.obj (γ j)))

variable [F.Linear ℂ]

private theorem adjoint_block {X Y : C} (f : X ⟶ Y) (j : Fin (D.size X)) (k : Fin (D.size Y)) :
    D.into Y k ≫ dC.adjoint f ≫ D.out X j = dC.adjoint (D.into X j ≫ f ≫ D.out Y k) := by
  simp only [dC.adjoint_comp, D.out_adjoint, dC.adjoint_adjoint, Category.assoc]

end OrthogonalSectorDecomposition

end SymPlGH.NeutralReconstruction
