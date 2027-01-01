module

public import SymPlGH.Problem.SupportedTorsionInteraction

/-!
# Cross-minor preservation for torsion specialization

The character preserves equal products at every parameter tuple.
A single tuple avoids the nonzero source minors after clearing
Laurent exponents, so both implications hold simultaneously.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.ProductCompatibility
open SymPlGH

variable {q : ℕ} {J : Type} [Fintype J]

private theorem twoProduct_eq_of_hasProductMaps
    {I K : Type} [Field K] (A B : I → K)
    (support : ∀ i, B i = 0 ↔ A i = 0) (products : HasProductMaps A B)
    (p q r s : I) (h : A p * A q = A r * A s) : B p * B q = B r * B s := by
  have productZero (i j : I) : B i * B j = 0 ↔ A i * A j = 0 := by
    simp only [mul_eq_zero, support]
  by_cases zero : A p * A q = 0
  · rw [(productZero p q).mpr zero, (productZero r s).mpr (h.symm.trans zero)]
  · have right : A r * A s ≠ 0 := fun hz => zero (h.trans hz)
    have nonzeroLeft : ∀ i ∈ [p, q], A i ≠ 0 := by
      intro i membership
      simp only [List.mem_cons, List.not_mem_nil, or_false] at membership
      rcases membership with rfl | rfl
      · exact left_ne_zero_of_mul zero
      · exact right_ne_zero_of_mul zero
    have nonzeroRight : ∀ i ∈ [r, s], A i ≠ 0 := by
      intro i membership
      simp only [List.mem_cons, List.not_mem_nil, or_false] at membership
      rcases membership with rfl | rfl
      · exact left_ne_zero_of_mul right
      · exact right_ne_zero_of_mul right
    have h' := compatible_of_hasProductMaps A B products [p, q] [r, s] rfl
      nonzeroLeft nonzeroRight (by simpa only [List.map_cons, List.prod_cons, List.map_nil,
        List.prod_nil, mul_one] using h)
    simpa only [List.map_cons, List.prod_cons, List.map_nil, List.prod_nil, mul_one] using h'

/-- Every specialization preserves zero cross minors. -/
theorem supportedTorsionInteraction_preserves_minor_eq
    (P : Presentation q) (data : SupportedGeneratorData P J)
    (z : J → Qbar) (roots : ∀ j, IsOfFinOrder (z j)) (i j a b : Fin q)
    (matchSource : P.interaction.table i a * P.interaction.table j b =
      P.interaction.table i b * P.interaction.table j a) :
    let A := (supportedTorsionInteraction P data z roots).table
    A i a * A j b = A i b * A j a := by
  let φ := supportedTorsionFieldMap P.field z
  let old (p : Fin q × Fin q) := φ (P.interaction.table p.1 p.2)
  let newTable (p : Fin q × Fin q) := (supportedTorsionInteraction P data z roots).table p.1 p.2
  have src : old (i, a) * old (j, b) = old (i, b) * old (j, a) := by
    simp only [old, ← map_mul, matchSource]
  have support (p : Fin q × Fin q) : newTable p = 0 ↔ old p = 0 := by
    exact (supportedTorsionInteraction_zero_iff P data z roots p.1 p.2).trans
      (map_eq_zero_iff φ φ.injective).symm
  exact twoProduct_eq_of_hasProductMaps old newTable support
    (supportedTorsionInteraction_hasProductMaps P data z roots) (i,a) (j,b) (i,b) (j,a) src

/-- There is one tuple of torsion parameters preserving all
cross-minor tests simultaneously. -/
theorem exists_supportedTorsionInteraction_preserving_minors
    (P : Presentation q) (data : SupportedGeneratorData P J) :
    ∃ (z : J → Qbar) (roots : ∀ j, IsOfFinOrder (z j)),
      ∀ i j a b : Fin q,
        let A := (supportedTorsionInteraction P data z roots).table
        (A i a * A j b = A i b * A j a) ↔
          (P.interaction.table i a * P.interaction.table j b =
            P.interaction.table i b * P.interaction.table j a) := by
  obtain ⟨z, roots, keep⟩ := exists_torsionTuple_preserving_nonzero_LaurentMinors
    (supportedLaurentPhaseQbar P data) (supportedLaurentExponent P data)
    (originalLaurentParameters P data) (originalLaurentParameters_ne_zero P data)
  refine ⟨z, roots, fun i j a b => ?_⟩
  constructor
  · intro newEqual
    by_contra sourceUnequal
    have oldNonzero :
      finiteLaurentRowTable (supportedLaurentPhaseQbar P data) (supportedLaurentExponent P data)
          (originalLaurentParameters P data) i a *
        finiteLaurentRowTable (supportedLaurentPhaseQbar P data) (supportedLaurentExponent P data)
          (originalLaurentParameters P data) j b ≠
        finiteLaurentRowTable (supportedLaurentPhaseQbar P data) (supportedLaurentExponent P data)
          (originalLaurentParameters P data) i b *
        finiteLaurentRowTable (supportedLaurentPhaseQbar P data) (supportedLaurentExponent P data)
          (originalLaurentParameters P data) j a := by
      simp only [supportedLaurent_at_original, ← map_mul]
      exact fun h => sourceUnequal (P.field.intoQbar.injective h)
    have mapped := congrArg (supportedTorsionField P.field z).intoQbar newEqual
    simp only [map_mul, supportedTorsionInteraction_intoQbar P data z roots] at mapped
    exact keep i j a b oldNonzero mapped
  · exact supportedTorsionInteraction_preserves_minor_eq P data z roots i j a b

end SymPlGH.GHStatement
