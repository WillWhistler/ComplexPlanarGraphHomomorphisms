module

public import SymPlGH.Problem.ConjugateSchurRealLanguage
public import SymPlGH.Problem.GraphMatrix.GraphMatrixRealQbarSubfield

/-!
# Exact field map for a real table over a complex coefficient field

Suppose a fixed exact field table has real values under its chosen complex
embedding. A real-algebraic, unit-weight language presenting those entries
generates a subfield that maps back to the original exact field. The map
preserves every table entry and the unit weights. The table need not be
symmetric, so this construction also applies to path matrices and their
entrywise products.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement

open PlanarCounting.Statement (ExactFieldPresentation)
open PlanarHom.AlgebraicProductInterpolation
open PlanarHom.AlgebraicProductInterpolation.RealLanguage
open SymPlGH.Statement
open SymPlGH.Bridge
open SymPlGH.Problem.GraphMatrix

def realTableIntoQbar (F : ExactFieldPresentation) :
    F.K →ₐ[ℚ] Qbar :=
  { F.intoQbar with commutes' := by intro r; simp }

def realTableConstants {q : ℕ} (F : ExactFieldPresentation)
    (B : Matrix (Fin q) (Fin q) F.K) : Finset Qbar := by
  classical
  exact Finset.univ.image (fun ij : Fin q × Fin q =>
    F.intoQbar (B ij.1 ij.2))

theorem realTableConstants_real {q : ℕ}
    (F : ExactFieldPresentation)
    (B : Matrix (Fin q) (Fin q) F.K)
    (hreal : ∀ i j, ∃ r : ℝ, F.complexEmbedding (B i j) = (r : ℂ))
    (x : Qbar) (hx : x ∈ realTableConstants F B) :
    ∃ r : ℝ, qbarComplexEmbedding x = (r : ℂ) := by
  classical
  unfold realTableConstants at hx
  obtain ⟨ij, _, rfl⟩ := Finset.mem_image.mp hx
  exact hreal ij.1 ij.2

abbrev realTableQbarField {q : ℕ}
    (F : ExactFieldPresentation)
    (B : Matrix (Fin q) (Fin q) F.K) :=
  finiteQbarField (realTableConstants F B)

def realTableQbarEntry {q : ℕ}
    (F : ExactFieldPresentation)
    (B : Matrix (Fin q) (Fin q) F.K) (i j : Fin q) :
    realTableQbarField F B := by
  classical
  exact ⟨F.intoQbar (B i j),
    mem_finiteQbarField (realTableConstants F B) _ (by
      unfold realTableConstants
      exact Finset.mem_image.mpr
        ⟨(i, j), Finset.mem_univ _, rfl⟩)⟩

def realTableRealHom {q : ℕ}
    (F : ExactFieldPresentation)
    (B : Matrix (Fin q) (Fin q) F.K)
    (hreal : ∀ i j, ∃ r : ℝ, F.complexEmbedding (B i j) = (r : ℂ)) :
    realTableQbarField F B →ₐ[ℚ] ℝ :=
  { finiteQbarFieldRealHom qbarComplexEmbedding
      (realTableConstants F B)
      (realTableConstants_real F B hreal) with
    commutes' := by intro r; simp [finiteQbarFieldRealHom] }

theorem realTableField_le_coefficientRange {q : ℕ}
    (F : ExactFieldPresentation)
    (B : Matrix (Fin q) (Fin q) F.K) :
    realTableQbarField F B ≤ (realTableIntoQbar F).fieldRange := by
  classical
  apply IntermediateField.adjoin_le_iff.mpr
  intro x hx
  change x ∈ realTableConstants F B at hx
  unfold realTableConstants at hx
  obtain ⟨ij, _, rfl⟩ := Finset.mem_image.mp hx
  exact ⟨B ij.1 ij.2, rfl⟩

def realTableQbarToCoefficient {q : ℕ}
    (F : ExactFieldPresentation)
    (B : Matrix (Fin q) (Fin q) F.K) :
    realTableQbarField F B →ₐ[ℚ] F.K :=
  (realTableIntoQbar F).equivFieldRange.symm.toAlgHom.comp
    (IntermediateField.inclusion
      (realTableField_le_coefficientRange F B))

private theorem realTableQbarToCoefficient_entry {q : ℕ}
    (F : ExactFieldPresentation)
    (B : Matrix (Fin q) (Fin q) F.K) (i j : Fin q) :
    realTableQbarToCoefficient F B (realTableQbarEntry F B i j) =
      B i j := by
  let e := (realTableIntoQbar F).equivFieldRange
  have he :
      IntermediateField.inclusion
        (realTableField_le_coefficientRange F B)
          (realTableQbarEntry F B i j) = e (B i j) := by
    apply Subtype.ext
    simp only [e, AlgHom.equivFieldRange_apply_coe]
    rfl
  change e.symm (IntermediateField.inclusion
    (realTableField_le_coefficientRange F B)
      (realTableQbarEntry F B i j)) = _
  rw [he]
  exact e.symm_apply_apply _

abbrev realTableRealField {q : ℕ}
    (F : ExactFieldPresentation)
    (B : Matrix (Fin q) (Fin q) F.K)
    (hreal : ∀ i j, ∃ r : ℝ, F.complexEmbedding (B i j) = (r : ℂ)) :=
  (realTableRealHom F B hreal).fieldRange

private def realTableRealEntry {q : ℕ}
    (F : ExactFieldPresentation)
    (B : Matrix (Fin q) (Fin q) F.K)
    (hreal : ∀ i j, ∃ r : ℝ, F.complexEmbedding (B i j) = (r : ℂ))
    (i j : Fin q) : realTableRealField F B hreal :=
  (realTableRealHom F B hreal).equivFieldRange
    (realTableQbarEntry F B i j)

private theorem realTableRealEntry_val {q : ℕ}
    (F : ExactFieldPresentation)
    (B : Matrix (Fin q) (Fin q) F.K)
    (hreal : ∀ i j, ∃ r : ℝ, F.complexEmbedding (B i j) = (r : ℂ))
    (i j : Fin q) :
    ((realTableRealEntry F B hreal i j :
      realTableRealField F B hreal) : ℝ) =
      (F.complexEmbedding (B i j)).re := by
  change ((realTableRealHom F B hreal).equivFieldRange
    (realTableQbarEntry F B i j) : ℝ) = _
  rw [AlgHom.equivFieldRange_apply_coe]
  rfl

theorem realTableLanguage_le_realField {q : ℕ}
    (F : ExactFieldPresentation)
    (B : Matrix (Fin q) (Fin q) F.K)
    (hreal : ∀ i j, ∃ r : ℝ, F.complexEmbedding (B i j) = (r : ℂ))
    (L : RealLanguage q 1 0)
    (hL : ∀ i j, L.matrices 0 i j = (F.complexEmbedding (B i j)).re)
    (hw : ∀ i, L.weights i = 1) :
    L.field ≤ realTableRealField F B hreal := by
  exact L.field_le_of_realization
    (realTableRealField F B hreal)
    (fun _ i j => realTableRealEntry F B hreal i j)
    (fun u : Fin 0 => u.elim0)
    (fun _ => 1)
    (by
      intro l i j
      have hl : l = 0 := Subsingleton.elim _ _
      subst l
      rw [realTableRealEntry_val, hL])
    (by intro u; exact u.elim0)
    (by intro i; exact (hw i).symm)

/-- The exact value field generated by the entries of the table.
Its output dimension can be used with any derived graph alphabet. -/
def realTableValuePresentation {q : ℕ} (d : ℕ) (F : ExactFieldPresentation)
    (B : Matrix (Fin q) (Fin q) F.K) : SymPlGH.Statement.Presentation d :=
  finiteQbarPresentation (realTableConstants F B) ⟨[],[]⟩

/-- A table entry in the generated exact value field. -/
def realTableValueEntry {q d : ℕ} (F : ExactFieldPresentation)
    (B : Matrix (Fin q) (Fin q) F.K) (i j : Fin q) :
    (realTableValuePresentation d F B).K :=
  realTableQbarEntry F B i j

/-- The exact field generated by a real table has a real realization
that agrees with the original complex embedding on its entries. -/
def realTableValueRealization {q d : ℕ} (F : ExactFieldPresentation)
    (B : Matrix (Fin q) (Fin q) F.K)
    (real : ∀ i j, ∃ r : ℝ, F.complexEmbedding (B i j) = (r : ℂ)) :
    (realTableValuePresentation d F B).K →+* ℝ :=
  (realTableRealHom F B real).toRingHom

/-- The realization of a table entry is the real part of its complex value. -/
@[simp] theorem realTableValueRealization_entry {q d : ℕ} (F : ExactFieldPresentation)
    (B : Matrix (Fin q) (Fin q) F.K)
    (real : ∀ i j, ∃ r : ℝ, F.complexEmbedding (B i j) = (r : ℂ)) (i j : Fin q) :
    realTableValueRealization (d := d) F B real (realTableValueEntry F B i j) =
      (F.complexEmbedding (B i j)).re :=
  rfl

/-- The generated field embeds back into the original coefficient
field, preserving each matrix entry. -/
def realTableValueToCoefficient {q d : ℕ} (F : ExactFieldPresentation)
    (B : Matrix (Fin q) (Fin q) F.K) :
    (realTableValuePresentation d F B).K →ₐ[ℚ] F.K :=
  realTableQbarToCoefficient F B

/-- A table entry maps to itself in the coefficient field. -/
@[simp] theorem realTableValueToCoefficient_entry {q d : ℕ} (F : ExactFieldPresentation)
    (B : Matrix (Fin q) (Fin q) F.K) (i j : Fin q) :
    realTableValueToCoefficient (d := d) F B (realTableValueEntry F B i j) = B i j :=
  realTableQbarToCoefficient_entry F B i j

/-- Embed the real language's generated field into the fixed coefficient
field through the algebraic-number field generated by the table entries. -/
def realTableLanguageIntoField {q : ℕ}
    (F : ExactFieldPresentation)
    (B : Matrix (Fin q) (Fin q) F.K)
    (hreal : ∀ i j, ∃ r : ℝ, F.complexEmbedding (B i j) = (r : ℂ))
    (L : RealLanguage q 1 0)
    (hL : ∀ i j, L.matrices 0 i j = (F.complexEmbedding (B i j)).re)
    (hw : ∀ i, L.weights i = 1) : L.field →ₐ[ℚ] F.K :=
  (realTableQbarToCoefficient F B).comp
    ((realTableRealHom F B hreal).equivFieldRange.symm.toAlgHom.comp
      (IntermediateField.inclusion
        (realTableLanguage_le_realField F B hreal L hL hw)))

/-- The field map of a real table language sends each matrix entry to the corresponding entry of
    `B`. -/
theorem realTableLanguage_intoField_matrix {q : ℕ}
    (F : ExactFieldPresentation)
    (B : Matrix (Fin q) (Fin q) F.K)
    (hreal : ∀ i j, ∃ r : ℝ, F.complexEmbedding (B i j) = (r : ℂ))
    (L : RealLanguage q 1 0)
    (hL : ∀ i j, L.matrices 0 i j = (F.complexEmbedding (B i j)).re)
    (hw : ∀ i, L.weights i = 1) (i j : Fin q) :
    realTableLanguageIntoField F B hreal L hL hw
      (L.matricesK 0 i j) = B i j := by
  have hentry :
      IntermediateField.inclusion
        (realTableLanguage_le_realField F B hreal L hL hw)
          (L.matricesK 0 i j) =
        realTableRealEntry F B hreal i j := by
    apply Subtype.ext
    exact (by rw [realTableRealEntry_val, ← hL]; rfl)
  change realTableQbarToCoefficient F B
    ((realTableRealHom F B hreal).equivFieldRange.symm
      (IntermediateField.inclusion
        (realTableLanguage_le_realField F B hreal L hL hw)
          (L.matricesK 0 i j))) = _
  rw [hentry]
  change realTableQbarToCoefficient F B
    ((realTableRealHom F B hreal).equivFieldRange.symm
      ((realTableRealHom F B hreal).equivFieldRange
        (realTableQbarEntry F B i j))) = _
  rw [AlgEquiv.symm_apply_apply]
  exact realTableQbarToCoefficient_entry F B i j

/-- The field map of a real table language sends each vertex weight to 1. -/
theorem realTableLanguage_intoField_weight {q : ℕ}
    (F : ExactFieldPresentation)
    (B : Matrix (Fin q) (Fin q) F.K)
    (hreal : ∀ i j, ∃ r : ℝ, F.complexEmbedding (B i j) = (r : ℂ))
    (L : RealLanguage q 1 0)
    (hL : ∀ i j, L.matrices 0 i j = (F.complexEmbedding (B i j)).re)
    (hw : ∀ i, L.weights i = 1) (i : Fin q) :
    realTableLanguageIntoField F B hreal L hL hw (L.weightsK i) = 1 := by
  have hunit : L.weightsK i = 1 := Subtype.ext (hw i)
  rw [hunit, map_one]

end SymPlGH.GHStatement
