module

public import SymPlGH.Problem.ConjugateClosedExtension

/-!
# An exact coefficient field containing fixed roots

Choose the roots in the algebraic closure and adjoin their finite
list to the image of the original field's rational basis. The
inclusion preserves the original denotation in the algebraic closure.
-/

@[expose] public section

noncomputable section

namespace PlanarCounting.Statement.ExactFieldPresentation

open SymPlGH.Statement
open SymPlGH.GHStatement
  (conjugateClosedExactField conjugateClosedExactFieldConj conjugateClosedExactFieldConj_complex)
open scoped Classical

/-- Two finite families of fixed power equations have witnesses in
one fixed exact number-field extension closed under conjugation. -/
theorem exists_fixed_powerExtension_withConjugation (F : ExactFieldPresentation)
    {S T : Type} [Fintype S] [Fintype T]
    {a b : ℕ} (aPositive : 0 < a) (bPositive : 0 < b)
    (u : S → F.K) (v : T → F.K) :
    ∃ (L : ExactFieldPresentation) (embed : F.K →ₐ[ℚ] L.K),
      (∀ x, L.intoQbar (embed x) = F.intoQbar x) ∧
      (∃ conj : L.K →+* L.K, ∀ z, L.complexEmbedding (conj z) = star (L.complexEmbedding z)) ∧
      ∃ (liftU : S → L.K) (liftV : T → L.K),
        (∀ x, liftU x ^ a = embed (u x)) ∧ (∀ y, liftV y ^ b = embed (v y)) := by
  choose rootU eqU using fun x => IsAlgClosed.exists_pow_nat_eq (F.intoQbar (u x)) aPositive
  choose rootV eqV using fun y => IsAlgClosed.exists_pow_nat_eq (F.intoQbar (v y)) bPositive
  let constants := F.extensionConstants ∪ Finset.univ.image rootU ∪ Finset.univ.image rootV
  let L := conjugateClosedExactField constants
  have original : F.extensionConstants ⊆ constants := fun _ member =>
    Finset.mem_union_left _ (Finset.mem_union_left _ member)
  have compare : conjugateClosedQbarField F.extensionConstants ≤ conjugateClosedQbarField constants := by
    unfold conjugateClosedQbarField finiteQbarField
    rw [IntermediateField.adjoin_le_iff]
    refine Set.Subset.trans ?_ (IntermediateField.subset_adjoin _ _)
    simp only [Finset.coe_union,Finset.coe_image]
    exact Set.union_subset_union original (Set.image_mono original)
  let embed : F.K →ₐ[ℚ] L.K :=
    (IntermediateField.inclusion compare).comp F.conjugateExtensionMap
  let liftU (x : S) : L.K := ⟨rootU x,conjugateClosedQbarField_mem constants _
    (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩)))⟩
  let liftV (y : T) : L.K := ⟨rootV y,conjugateClosedQbarField_mem constants _
    (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y,Finset.mem_univ _,rfl⟩))⟩
  exact ⟨L,embed,fun _ => rfl,
    ⟨conjugateClosedExactFieldConj constants,conjugateClosedExactFieldConj_complex constants⟩,
    liftU,liftV,
    fun x => Subtype.ext (eqU x),fun y => Subtype.ext (eqV y)⟩

/-- Two fixed families of power equations in a common exact extension. -/
theorem exists_fixed_powerExtension (F : ExactFieldPresentation)
    {S T : Type} [Fintype S] [Fintype T]
    {a b : ℕ} (aPositive : 0 < a) (bPositive : 0 < b)
    (u : S → F.K) (v : T → F.K) :
    ∃ (L : ExactFieldPresentation) (embed : F.K →ₐ[ℚ] L.K),
      (∀ x, L.intoQbar (embed x) = F.intoQbar x) ∧
      ∃ (liftU : S → L.K) (liftV : T → L.K),
        (∀ x, liftU x ^ a = embed (u x)) ∧ (∀ y, liftV y ^ b = embed (v y)) := by
  obtain ⟨L,embed,denotes,_,powers⟩ := F.exists_fixed_powerExtension_withConjugation aPositive bPositive u v
  exact ⟨L,embed,denotes,powers⟩

end PlanarCounting.Statement.ExactFieldPresentation
