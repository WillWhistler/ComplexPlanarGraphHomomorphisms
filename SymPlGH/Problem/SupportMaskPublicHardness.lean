module

public import SymPlGH.Problem.ParallelInterpolationHardness

/-!
# Public support-mask interpolation for planar GH

The numerical support of a fixed symmetric interaction is the literal
zero-one matrix on the same colours. Every nonzero source entry maps
to one, so all equal-length source-product collisions are compatible
with the mask. The costed parallel-edge interpolation then
reduces the support-mask problem to the original public GH oracle.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open SymPlGH.Reduction.Exact
open Classical

/-- The zero-one numerical support over the original exact field. -/
def supportMaskInteraction {q : ℕ} (P : Presentation q) :
    SymmetricInteraction P.field.K q where
  table i j := if P.interaction.table i j = 0 then 0 else 1
  symmetric i j := by
    rw [P.interaction.symmetric i j]

/-- The support mask interaction is the zero-one support indicator. -/
@[simp] theorem supportMaskInteraction_table
    {q : ℕ} (P : Presentation q) (i j : Fin q) :
    (supportMaskInteraction P).table i j =
      if P.interaction.table i j = 0 then 0 else 1 := rfl

/-- On a list of nonzero source entries, the support-mask product is
one, independently of the numerical source product. -/
private theorem supportMask_product_one
    {q : ℕ} (P : Presentation q)
    (xs : List (Fin q × Fin q))
    (hnz : ∀ pair ∈ xs,
      P.interaction.table pair.1 pair.2 ≠ 0) :
    (xs.map (fun pair =>
      (supportMaskInteraction P).table pair.1 pair.2)).prod = 1 := by
  apply List.prod_eq_one
  intro x hx
  obtain ⟨pair, hpair, rfl⟩ := List.mem_map.mp hx
  simp [supportMaskInteraction, hnz pair hpair]

/-- The literal numerical support satisfies the exact product-map
resource required by fixed-table interpolation. -/
theorem supportMask_hasProductMaps {q : ℕ}
    (P : Presentation q) :
    PlanarHom.ProductCompatibility.HasProductMaps
      (fun pair : Fin q × Fin q =>
        P.interaction.table pair.1 pair.2)
      (fun pair : Fin q × Fin q =>
        (supportMaskInteraction P).table pair.1 pair.2) := by
  apply PlanarHom.ProductCompatibility.hasProductMaps_of_compatible
  intro xs ys _ hxs hys _
  rw [supportMask_product_one P xs hxs,
    supportMask_product_one P ys hys]

/-- Hardness of the literal numerical support mask transfers to the
original fixed GH presentation at the challenge's adaptive strength. -/
theorem supportMask_isTuringHard_of_mask {q : ℕ}
    (P : Presentation q)
    (hard : IsTuringHard
      { P with interaction := supportMaskInteraction P }) :
    IsTuringHard P :=
  binaryInterpolation_isTuringHard_of_target P
    (supportMaskInteraction P)
    (by intro i j hzero; simp [supportMaskInteraction, hzero])
    (supportMask_hasProductMaps P) hard

end SymPlGH.GHStatement
