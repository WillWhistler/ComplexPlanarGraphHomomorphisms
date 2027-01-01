module

public import SymPlGH.Statement.PlanarCountingExactFieldExtension
public import SymPlGH.Statement.QbarComplexEmbedding

/-!
# Common exact field for finite algebraic unary palettes

Two finite indexed families of algebraic complex unary fields can be
lifted through one chosen `Qbar` embedding and adjoined to an existing
exact presentation. The resulting fixed field preserves every old
denotation and realizes all supplied unary values.
-/

@[expose] public section

namespace PlanarCounting.Statement

open SymPlGH.Statement

/-- Adjoin two fixed finite families of algebraic unary values to an
exact field, preserving its `Qbar` denotation. -/
theorem ExactFieldPresentation.exists_extension_for_complex_unaries
    {q leftCount rightCount : ℕ}
    (E : ExactFieldPresentation)
    (embed : Qbar →+* ℂ)
    (left : Fin leftCount → Fin q → ℂ)
    (right : Fin rightCount → Fin q → ℂ)
    (hleft : ∀ i c, IsAlgebraic ℚ (left i c))
    (hright : ∀ i c, IsAlgebraic ℚ (right i c)) :
    ∃ (R : ExactFieldPresentation)
      (old : E.K →ₐ[ℚ] R.K)
      (leftLift : Fin leftCount → Fin q → R.K)
      (rightLift : Fin rightCount → Fin q → R.K),
      (∀ x, R.intoQbar (old x) = E.intoQbar x) ∧
      (∀ i c, embed (R.intoQbar (leftLift i c)) = left i c) ∧
      (∀ i c, embed (R.intoQbar (rightLift i c)) = right i c) := by
  classical
  let leftQbar : Fin leftCount → Fin q → Qbar := fun i c =>
    Classical.choose (qbarEmbed_surjective_on_algebraic
      embed (left i c) (hleft i c))
  let rightQbar : Fin rightCount → Fin q → Qbar := fun i c =>
    Classical.choose (qbarEmbed_surjective_on_algebraic
      embed (right i c) (hright i c))
  have hleftQbar (i c) : embed (leftQbar i c) = left i c :=
    Classical.choose_spec (qbarEmbed_surjective_on_algebraic
      embed (left i c) (hleft i c))
  have hrightQbar (i c) : embed (rightQbar i c) = right i c :=
    Classical.choose_spec (qbarEmbed_surjective_on_algebraic
      embed (right i c) (hright i c))
  let leftConstants : Finset Qbar :=
    Finset.univ.image
      (fun ic : Fin leftCount × Fin q => leftQbar ic.1 ic.2)
  let rightConstants : Finset Qbar :=
    Finset.univ.image
      (fun ic : Fin rightCount × Fin q => rightQbar ic.1 ic.2)
  let constants := leftConstants ∪ rightConstants
  have hleftMem (i c) : leftQbar i c ∈ constants := by
    exact Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨(i, c), Finset.mem_univ _, rfl⟩)
  have hrightMem (i c) : rightQbar i c ∈ constants := by
    exact Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(i, c), Finset.mem_univ _, rfl⟩)
  let R := E.extendFiniteQbarConstants constants
  let old := E.intoExtendedQbarField constants
  let leftLift : Fin leftCount → Fin q → R.K := fun i c =>
    ⟨leftQbar i c,
      E.constant_mem_extendedQbarField constants
        (leftQbar i c) (hleftMem i c)⟩
  let rightLift : Fin rightCount → Fin q → R.K := fun i c =>
    ⟨rightQbar i c,
      E.constant_mem_extendedQbarField constants
        (rightQbar i c) (hrightMem i c)⟩
  refine ⟨R, old, leftLift, rightLift, ?_, ?_, ?_⟩
  · intro x
    exact E.extendFiniteQbarConstants_intoQbar constants x
  · intro i c
    exact hleftQbar i c
  · intro i c
    exact hrightQbar i c

end PlanarCounting.Statement
