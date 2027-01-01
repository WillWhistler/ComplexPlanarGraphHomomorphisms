module

public import SymPlGH.Problem.CoefficientFieldBranches

/-!
# A common exact field for two GH presentations

The rational basis images of two fixed exact fields generate a finite
subfield of `Qbar`. Their union, together with its conjugates, gives one
exact coordinate presentation into which both fields embed. This construction
does not assume either original field is contained in the other.
-/

@[expose] public section

noncomputable section

namespace PlanarCounting.Statement.ExactFieldPresentation

open scoped Classical
open SymPlGH.GHStatement
open SymPlGH.Statement
  (conjugateClosedQbarField conjugateClosedQbarField_mem)

/-- A finite exact field embeds into any generated exact field whose
generators contain the images of its rational basis vectors. -/
theorem intoQbar_mem_generated
    (F : ExactFieldPresentation) (constants : Finset Qbar)
    (hcontain : F.extensionConstants ⊆ constants)
    (x : F.K) :
    F.intoQbar x ∈ conjugateClosedQbarField constants := by
  let K := conjugateClosedQbarField constants
  let b := F.planarHomBasis
  have hb (j : Fin F.dimension) : F.intoQbar (b j) ∈ K := by
    exact conjugateClosedQbarField_mem constants _
      (hcontain (Finset.mem_image.mpr
        ⟨j, Finset.mem_univ _, rfl⟩))
  have hdecomp :
      x = ∑ j : Fin F.dimension,
        F.coordinates x j • b j := by
    change x = ∑ j : Fin F.dimension, b.repr x j • b j
    exact (b.sum_repr x).symm
  rw [hdecomp, map_sum]
  apply K.sum_mem
  intro j _
  have hscalar :
      F.intoQbar (F.coordinates x j • b j) =
        algebraMap ℚ Qbar (F.coordinates x j) * F.intoQbar (b j) := by
    have h := map_rat_smul F.intoQbar.toAddMonoidHom
      (F.coordinates x j) (b j)
    change F.intoQbar (F.coordinates x j • b j) =
      (F.coordinates x j) • F.intoQbar (b j) at h
    simpa only [Algebra.smul_def] using h
  rw [hscalar]
  exact K.mul_mem (K.algebraMap_mem _) (hb j)

/-- Exact coefficient embedding into a sufficiently generated field. -/
def intoGenerated
    (F : ExactFieldPresentation) (constants : Finset Qbar)
    (hcontain : F.extensionConstants ⊆ constants) :
    F.K →ₐ[ℚ] (conjugateClosedExactField constants).K where
  toFun x := ⟨F.intoQbar x,
    F.intoQbar_mem_generated constants hcontain x⟩
  map_one' := Subtype.ext (map_one F.intoQbar)
  map_mul' x y := Subtype.ext (map_mul F.intoQbar x y)
  map_zero' := Subtype.ext (map_zero F.intoQbar)
  map_add' x y := Subtype.ext (map_add F.intoQbar x y)
  commutes' r := by
    apply Subtype.ext
    change F.intoQbar ((algebraMap ℚ F.K) r) =
      (algebraMap ℚ Qbar) r
    simp only [eq_ratCast, map_ratCast]

/-- When the extension constants of `F` lie in `constants`, embedding an element of `F.K` into the
    generated field and then into `Qbar` agrees with embedding it into `Qbar` directly. -/
@[simp] theorem intoGenerated_intoQbar
    (F : ExactFieldPresentation) (constants : Finset Qbar)
    (hcontain : F.extensionConstants ⊆ constants)
    (x : F.K) :
    (conjugateClosedExactField constants).intoQbar
      (F.intoGenerated constants hcontain x) = F.intoQbar x :=
  rfl

/-- One finite exact field containing both presentations. -/
def commonField (F G : ExactFieldPresentation) :
    ExactFieldPresentation :=
  conjugateClosedExactField (F.extensionConstants ∪ G.extensionConstants)

/-- The first coefficient field embeds into the common field. -/
def intoCommonLeft (F G : ExactFieldPresentation) :
    F.K →ₐ[ℚ] (F.commonField G).K :=
  F.intoGenerated (F.extensionConstants ∪ G.extensionConstants)
    (Finset.subset_union_left)

/-- The second coefficient field embeds into the common field. -/
def intoCommonRight (F G : ExactFieldPresentation) :
    G.K →ₐ[ℚ] (F.commonField G).K :=
  G.intoGenerated (F.extensionConstants ∪ G.extensionConstants)
    (Finset.subset_union_right)

/-- The embedding of the common field restricts on the left factor to the embedding of the first
    field. -/
@[simp] theorem intoCommonLeft_intoQbar
    (F G : ExactFieldPresentation) (x : F.K) :
    (F.commonField G).intoQbar (F.intoCommonLeft G x) =
      F.intoQbar x :=
  rfl

/-- Embedding an element of `G.K` into the common field and then into `Qbar` agrees with embedding
    it into `Qbar` directly. -/
@[simp] theorem intoCommonRight_intoQbar
    (F G : ExactFieldPresentation) (x : G.K) :
    (F.commonField G).intoQbar (F.intoCommonRight G x) =
      G.intoQbar x :=
  rfl

end PlanarCounting.Statement.ExactFieldPresentation
