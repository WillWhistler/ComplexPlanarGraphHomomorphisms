module

public import SymPlGH.Source.Map.MapModTwoPlanarFacePotential

/-!
A rotation map whose vertex orbits all have even size has a checkerboard face potential.
-/

@[expose] public section

namespace SymPlGH.Source.MapCode

open scoped Classical

noncomputable section

/-- A checkerboard face potential exists whenever each vertex-rotation
orbit has even size on a componentwise plane finite map. -/
theorem exists_checkerboard_of_even_vertex_orbits
    (code : MapCode) (hplanar : code.IsPlanar)
    (heven : ∀ d : Fin code.dartCount,
      Even ((Finset.univ.filter
        ((code.rotationPermutation hplanar.1).SameCycle d)).card)) :
    ∃ checker : Fin code.dartCount → ZMod 2,
      checker ∈ code.modTwoFaceSubmodule hplanar.1 ∧
        code.modTwoDelta checker = 1 := by
  have hedge : (fun _ : Fin code.dartCount => (1 : ZMod 2)) ∈
      code.modTwoEdgeSubmodule hplanar.1 := by
    intro d
    rfl
  have hbalanced : code.modTwoVertexBoundary hplanar.1
      (fun _ : Fin code.dartCount => (1 : ZMod 2)) = 0 := by
    funext d
    change (∑ other ∈ Finset.univ.filter
      ((code.rotationPermutation hplanar.1).SameCycle d),
        (1 : ZMod 2)) = 0
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one,
      ZMod.natCast_eq_zero_iff_even] using heven d
  exact code.exists_modTwoFacePotential_of_planar hplanar
    (fun _ => 1) hedge hbalanced

end
end SymPlGH.Source.MapCode
