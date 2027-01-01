module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuVirtualEqualityNonsingularPublicHard
public import SymPlGH.Bridge.PaletteActual.PaletteActualEqualityCapsCircleRemoval
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBinaryTerminalSymmetric

/-!
# Remove free circles from a nonproduct actual binary

A free circle multiplies every table entry by one common scalar. The
binary determinant of a nonproduct table is nonzero, so deleting all
circles leaves a circle-free actual binary with nonsingular Gram.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.GraphMatrix
open scoped Matrix

/-- A nonproduct actual binary supplies the complete circle-free
resource used by the finite/infinite Gram query. No nonzero-circle
factor hypothesis is needed: it follows from the source determinant. -/
noncomputable def CaiFuNonsingularGramResource.ofActualNonproduct
    (P : Presentation 2)
    (right : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))
    (binary : Fin 2 → Fin 2 → P.K)
    (htable : ∀ u v : Fin 2, right.sourceValue ![u,v] = binary u v)
    (hnot : ¬ FixedLanguageProductType P (matrixLanguage binary)) :
    CaiFuNonsingularGramResource P := by
  let core := right.withoutCircles
  let coreBinary : Fin 2 → Fin 2 → P.K :=
    fun u v => core.sourceValue ![u,v]
  let scalar : P.K := (2 : P.K) ^ right.gadget.shape.circles
  have hscale (u v : Fin 2) :
      binary u v = scalar * coreBinary u v := by
    exact (htable u v).symm.trans
      (right.sourceValue_eq_circleFactor ![u,v])
  have hdetSource : binary 0 0 * binary 1 1 -
      binary 0 1 * binary 1 0 ≠ 0 := by
    intro hz
    apply hnot
    apply (binaryProductType_iff_entrywise P binary).2
    left
    exact sub_eq_zero.mp hz
  have hdetCore : coreBinary 0 0 * coreBinary 1 1 -
      coreBinary 0 1 * coreBinary 1 0 ≠ 0 := by
    intro hz
    apply hdetSource
    have heq : binary 0 0 * binary 1 1 -
        binary 0 1 * binary 1 0 =
        scalar ^ 2 * (coreBinary 0 0 * coreBinary 1 1 -
          coreBinary 0 1 * coreBinary 1 0) := by
      rw [hscale 0 0, hscale 1 1, hscale 0 1, hscale 1 0]
      ring
    rw [heq, hz]
    ring
  refine ⟨core, coreBinary, ?_, core.withoutCircles_circles, ?_⟩
  · intro u v
    rfl
  · rw [Matrix.det_fin_two]
    change caiFuBinaryLeftGram coreBinary 0 0 *
      caiFuBinaryLeftGram coreBinary 1 1 -
      caiFuBinaryLeftGram coreBinary 0 1 *
      caiFuBinaryLeftGram coreBinary 1 0 ≠ 0
    rw [caiFuBinaryLeftGram_determinant]
    exact pow_ne_zero 2 hdetCore

/-- The checked actual nonproduct-binary query carries enough
semantic information to choose a circle-free Gram resource. Its
separate paid binary substitution query is not needed here. -/
theorem CaiFuActualNonproductBinaryQuery.exists_nonsingularGramResource
    (P : Presentation 2)
    (hbinary : CaiFuActualNonproductBinaryQuery P) :
    Nonempty (CaiFuNonsingularGramResource P) := by
  obtain ⟨binary, hactual, hnot, _query⟩ := hbinary
  rw [← PaletteFormalBoundary.range_sourceValue] at hactual
  obtain ⟨right, hright⟩ := hactual
  let matrix : Fin 2 → Fin 2 → P.K :=
    fun u v => binary ![u,v]
  have htable (u v : Fin 2) :
      right.sourceValue ![u,v] = matrix u v := by
    exact congrFun hright ![u,v]
  have hnotMatrix :
      ¬ FixedLanguageProductType P (matrixLanguage matrix) := by
    intro hp
    exact hnot ((caiFuBinaryTable_matrixLanguage_productType_iff P binary).mpr hp)
  exact ⟨CaiFuNonsingularGramResource.ofActualNonproduct
    P right matrix htable hnotMatrix⟩

/-- Appending fixed right labels preserves a normalized actual Gram
boundary, its table, circle count, and determinant. -/
noncomputable def CaiFuNonsingularGramResource.extendRight
    (P : Presentation 2)
    (resource : CaiFuNonsingularGramResource P)
    (extra : List (Statement.Signature P.K 2)) :
    CaiFuNonsingularGramResource (P.extend [] extra) where
  right := resource.right.extend [] extra
  binary := resource.binary
  table := resource.table
  circle_free := resource.circle_free
  determinant := resource.determinant

end SymPlGH.Bridge
