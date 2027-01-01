module

public import SymPlGH.Statement.FiniteQbarPresentation
public import SymPlGH.Statement.CoordinateHeight

/-!
# Extending an exact presentation by finitely many algebraic constants

The rational basis images of an existing presentation form a finite
generating set for its embedded field. Adjoining those images together
with a finite new constant set gives a fixed exact presentation and a
coefficient-field embedding of the original one.
-/

@[expose] public section

namespace SymPlGH.Statement

open scoped Classical BigOperators

/-- The images of the chosen rational basis form a finite set in
`Qbar`. -/
noncomputable def Presentation.basisImages
    {d : ℕ} (P : Presentation d) : Finset Qbar :=
  Finset.univ.image fun j : Fin P.dimension =>
    P.intoQbar (P.basisVector j)

/-- A generated field containing the old presentation and the new
finite algebraic constant set. -/
noncomputable abbrev Presentation.extendedQbarField
    {d : ℕ} (P : Presentation d) (constants : Finset Qbar) :
    IntermediateField ℚ Qbar :=
  finiteQbarField (P.basisImages ∪ constants)

/-- Images of basis vectors lie in the extended field. -/
theorem Presentation.basisImage_mem_extendedQbarField
    {d : ℕ} (P : Presentation d)
    (constants : Finset Qbar) (j : Fin P.dimension) :
    P.intoQbar (P.basisVector j) ∈
      P.extendedQbarField constants := by
  apply mem_finiteQbarField
  exact Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)

/-- Each adjoined constant lies in the extended algebraic field of the presentation. -/
theorem Presentation.constant_mem_extendedQbarField
    {d : ℕ} (P : Presentation d)
    (constants : Finset Qbar) (value : Qbar)
    (hvalue : value ∈ constants) :
    value ∈ P.extendedQbarField constants := by
  apply mem_finiteQbarField
  exact Finset.mem_union_right _ hvalue

/-- Every old field element belongs to the extension, since its
chosen rational coordinates express it as a finite basis sum. -/
theorem Presentation.image_mem_extendedQbarField
    {d : ℕ} (P : Presentation d)
    (constants : Finset Qbar) (value : P.K) :
    P.intoQbar value ∈ P.extendedQbarField constants := by
  let basis := Module.Basis.ofEquivFun P.coordinates
  have hdecomp :
      value = ∑ j : Fin P.dimension,
        P.coordinates value j • P.basisVector j := by
    simpa [basis, Presentation.basisVector] using
      (basis.sum_repr value).symm
  rw [hdecomp, map_sum]
  apply IntermediateField.sum_mem
  intro j _
  have hj := P.basisImage_mem_extendedQbarField constants j
  have hmap :
      P.intoQbar (P.coordinates value j • P.basisVector j) =
        P.coordinates value j • P.intoQbar (P.basisVector j) := by
    simp only [Algebra.smul_def, map_mul]
    congr 1
    rw [eq_ratCast (algebraMap ℚ P.K)
      (P.coordinates value j),
      eq_ratCast (algebraMap ℚ Qbar)
        (P.coordinates value j)]
    exact map_ratCast P.intoQbar _
  rw [hmap]
  exact (P.extendedQbarField constants).smul_mem hj

/-- The original exact field embeds into its finite-constant
extension. The map is the original `Qbar` denotation with a restricted
codomain. -/
noncomputable def Presentation.intoExtendedQbarField
    {d : ℕ} (P : Presentation d)
    (constants : Finset Qbar) :
    P.K →ₐ[ℚ] P.extendedQbarField constants where
  toFun value :=
    ⟨P.intoQbar value,
      P.image_mem_extendedQbarField constants value⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' _ _ := by apply Subtype.ext; simp
  map_zero' := by apply Subtype.ext; simp
  map_add' _ _ := by apply Subtype.ext; simp
  commutes' q := by
    apply Subtype.ext
    exact (congrArg P.intoQbar
      (eq_ratCast (algebraMap ℚ P.K) q)).trans
      ((map_ratCast P.intoQbar q).trans
        (eq_ratCast (algebraMap ℚ Qbar) q).symm)

/-- The extension retains the original denotation of every field
element. -/
@[simp] theorem Presentation.intoExtendedQbarField_val
    {d : ℕ} (P : Presentation d)
    (constants : Finset Qbar) (value : P.K) :
    (P.intoExtendedQbarField constants value : Qbar) =
      P.intoQbar value :=
  rfl

/-- Equip the generated extension with exact rational coordinates
and any supplied finite palette over that field. -/
noncomputable def Presentation.extendFiniteQbarConstants
    {d n : ℕ} (P : Presentation d)
    (constants : Finset Qbar)
    (palette : Palette (P.extendedQbarField constants) n) :
    Presentation n :=
  finiteQbarPresentation (P.basisImages ∪ constants) palette

/-- The extension presentation's denotation agrees with the old
presentation after the field embedding. -/
@[simp] theorem Presentation.extendFiniteQbarConstants_intoQbar
    {d n : ℕ} (P : Presentation d)
    (constants : Finset Qbar)
    (palette : Palette (P.extendedQbarField constants) n)
    (value : P.K) :
    (P.extendFiniteQbarConstants constants palette).intoQbar
      (P.intoExtendedQbarField constants value) =
        P.intoQbar value :=
  rfl

end SymPlGH.Statement
