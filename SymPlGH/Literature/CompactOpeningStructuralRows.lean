module

public import SymPlGH.Core.ConcreteMatrixCategorySemisimple
public import SymPlGH.Literature.CompactOpeningFiniteRegularRows
public import SymPlGH.Literature.CompactOpeningStructuralHom
public import SymPlGH.Literature.CompactOpeningStructuralPointed
public import SymPlGH.Tensor.Category.LinearCategory
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.CategoryTheory.Preadditive.Schur
public import SymPlGH.Tensor.Symmetry.RegularDecomposition

/-!
# Finite structural sums and semisimplicity

The algebraic coend inherits the ambient finite sums on the same
objects. Faithful positive finite regular rows then provide
semisimplicity of its idempotent completion.
-/

@[expose] public section

namespace SymPlGH.CompactOpening

open CategoryTheory Limits Idempotents MonoidalCategory

universe u v uS vS

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [HasFiniteBiproducts C]
  {S : Type uS} [Category.{vS} S] [MonoidalCategory S] (I : S ⥤ C) [I.Monoidal]
  (F : S ⥤ ModuleCat.{0} ℂ) [F.Monoidal]

/-- The original finite direct sums are finite direct sums in the coend. -/
instance opened_hasFiniteBiproducts : HasFiniteBiproducts (Opened I F) := by
  constructor
  intro n
  constructor
  intro X
  let X' (i : Fin n) : C := X i
  let inc := inclusion I F
  change HasBiproduct (inc.obj ∘ X')
  apply hasBiproduct_of_total (inc.mapBicone (biproduct.bicone X'))
  change (∑ i, inc.map (biproduct.π X' i) ≫ inc.map (biproduct.ι X' i)) = 𝟙 (inc.obj (⨁ X'))
  simp only [← inc.map_comp, ← inc.map_sum, biproduct.total, inc.map_id]

omit [HasFiniteBiproducts C] in
/-- The structural coend with finite positive rows is semisimple after
idempotent completion, with actual scalar simple summands. -/
theorem opened_karoubi_semisimple (d : ComplexDagger (Opened I F))
    (rows : ∀ X, d.RowState X) (finite : SymPlGH.HasFinDimHom (Opened I F)) :
    letI := karoubiLinear (C := Opened I F) ℂ
    StructuralGrading.Semisimple (C := Karoubi (Opened I F)) := by
  let : Linear ℂ (Karoubi (Opened I F)) := karoubiLinear ℂ
  have gen : ∀ {X Y : Opened I F} (f : X ⟶ Y), ∃ g : Y ⟶ X, f ≫ g ≫ f = f :=
    fun {X _} f => (rows X).exists_generalizedInverse (finite X) f
  exact SymPlGH.Tensor.Symmetry.semisimple_of_regular
    (fun X => karoubi_hasFinDimHom finite X X) (karoubi_generalizedInverse (Opened I F) gen)

end SymPlGH.CompactOpening
