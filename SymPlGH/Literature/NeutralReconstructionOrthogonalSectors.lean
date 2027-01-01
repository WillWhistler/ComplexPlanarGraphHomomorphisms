module

public import SymPlGH.Literature.CompactOpeningOrthogonalSum
public import SymPlGH.Literature.CompactOpeningStructuralPointed
public import SymPlGH.Literature.NeutralReconstructionDaggerCoordinates

/-!
# Orthogonal sector coordinates from positive rows

Take one representative for each scalar-simple isomorphism class.
Positivity gives Schur separation and orthogonalizes the actual
finite decompositions through these representatives.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open CategoryTheory

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]

/-- Being scalar-simple is invariant under isomorphism. -/
theorem CompactOpening.ScalarSimple.ofIso {X Y : C} (h : CompactOpening.ScalarSimple X) (e : X ≅ Y) :
    CompactOpening.ScalarSimple Y where
  id_ne_zero := by
    intro hz
    apply h.id_ne_zero
    calc
      𝟙 X = e.hom ≫ 𝟙 Y ≫ e.inv := by rw [Category.id_comp, e.hom_inv_id]
      _ = 0 := by rw [hz, Limits.zero_comp, Limits.comp_zero]
  scalar f := by
    obtain ⟨c, hc⟩ := h.scalar (e.hom ≫ f ≫ e.inv)
    refine ⟨c, ?_⟩
    calc
      f = e.inv ≫ (e.hom ≫ f ≫ e.inv) ≫ e.hom := by
        simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
      _ = c • 𝟙 Y := by
        rw [hc, Linear.smul_comp, Linear.comp_smul, Category.id_comp, e.inv_hom_id]

namespace NeutralReconstruction

open CompactOpening

/-- One chosen representative in each isomorphism class of scalar-simple objects. -/
abbrev SimpleSector (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] :=
  {a : Skeleton C // ScalarSimple ((fromSkeleton C).obj a)}

namespace SimpleSector

/-- The object of a simple sector. -/
def obj (a : SimpleSector C) : C := (fromSkeleton C).obj a.val

/-- The object of a simple sector is scalar-simple. -/
theorem scalar_simple (a : SimpleSector C) : ScalarSimple a.obj := a.property

def NeutralReconstructionOrthogonalSectors.representativeIso (X : C) : X ≅ (fromSkeleton C).obj (toSkeleton X) :=
  Skeleton.isoOfEq (toSkeleton_fromSkeleton_obj (toSkeleton X)).symm
open NeutralReconstructionOrthogonalSectors

/-- Choose the sector label of a scalar-simple object. -/
def ofScalarSimple (X : C) (h : ScalarSimple X) : SimpleSector C :=
  ⟨toSkeleton X, h.ofIso (representativeIso X)⟩

/-- The original scalar-simple object is isomorphic to its chosen representative. -/
def ofScalarSimpleIso (X : C) (h : ScalarSimple X) : X ≅ (ofScalarSimple X h).obj :=
  representativeIso X

/-- Morphisms between distinct sectors vanish. -/
theorem hom_zero_of_ne {d : ComplexDagger C} (rows : ∀ X : C, d.RowState X)
    {a b : SimpleSector C} (ne : a ≠ b) (f : a.obj ⟶ b.obj) : f = 0 := by
  by_contra hf
  obtain ⟨c, _, eq⟩ := a.scalar_simple.exists_isometricMultiple (rows _) f hf
  have iso := a.scalar_simple.isoOfRetract b.scalar_simple (c • f) (d.adjoint (c • f)) eq
  have same := congr_toSkeleton_of_iso iso
  exact ne (Subtype.ext ((toSkeleton_fromSkeleton_obj a.val).symm.trans
    (same.trans (toSkeleton_fromSkeleton_obj b.val))))

end SimpleSector

def representativeDecomposition {X : C} {n : ℕ}
    (D : FiniteDecomposition (fun Y : {Y : C // ScalarSimple Y} => Y.val) X n) :
    FiniteDecomposition SimpleSector.obj X n := by
  let sector (j : Fin n) := SimpleSector.ofScalarSimple (D.label j).val (D.label j).property
  let e (j : Fin n) := SimpleSector.ofScalarSimpleIso (D.label j).val (D.label j).property
  refine ⟨sector, (fun j => (e j).inv ≫ D.into j), (fun j => D.out j ≫ (e j).hom), ?_, ?_, ?_⟩
  · intro j
    rw [Category.assoc, ← Category.assoc (D.into j), D.diagonal, Category.id_comp, Iso.inv_hom_id]
  · intro j k ne
    rw [Category.assoc, ← Category.assoc (D.into j), D.offDiagonal _ _ ne, Limits.zero_comp, Limits.comp_zero]
  · simpa only [Category.assoc, Iso.hom_inv_id_assoc] using D.total

def orthogonalResolution (d : ComplexDagger C) (rows : ∀ X : C, d.RowState X)
    (h : StructuralGrading.Semisimple (C := C)) (X : C) :
    Σ n : ℕ, {D : FiniteDecomposition SimpleSector.obj X n // ∀ j, D.out j = d.adjoint (D.into j)} :=
  Classical.choice (by
    obtain ⟨n, ⟨D⟩⟩ := h X
    obtain ⟨E, _, hE⟩ := (representativeDecomposition D).exists_orthogonal SimpleSector.scalar_simple rows
    exact ⟨⟨n, ⟨E, hE⟩⟩⟩)

namespace OrthogonalSectorDecomposition

/-- Finite scalar-simple decompositions and faithful positive rows give the orthogonal sectors
of the original category. The roster can be infinite, with finitely many occurrences per object. -/
def ofSemisimpleRows (d : ComplexDagger C) (rows : ∀ X : C, d.RowState X)
    (h : StructuralGrading.Semisimple (C := C)) : OrthogonalSectorDecomposition SimpleSector.obj d :=
  let R := orthogonalResolution d rows h
  { size := fun X => (R X).1
    sector := fun X => (R X).2.val.label
    into := fun X => (R X).2.val.into
    out := fun X => (R X).2.val.out
    total := fun X => (R X).2.val.total
    hom_scalar := fun a => a.scalar_simple.scalar
    hom_zero := fun _ _ ne => SimpleSector.hom_zero_of_ne rows ne
    out_adjoint := fun X => (R X).2.property
    into_out_self := fun X => (R X).2.val.diagonal
    into_out_ne := fun X => (R X).2.val.offDiagonal }

end OrthogonalSectorDecomposition

end NeutralReconstruction

end SymPlGH
