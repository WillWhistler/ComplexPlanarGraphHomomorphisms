module

public import SymPlGH.Core.Code.CodeProjectionReaderVacuum

/-!
# Naturality of the adjacent code reader

The carrier cup supplies the adjacent cap by reflection. The
reader slide follows by retaining the first site of the code pair
and placing its range inclusion at the original two input sites.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Kronecker

variable {A V : Type*} [Fintype A] [Fintype V] [DecidableEq V]

omit [Fintype A] [Fintype V] in
/-- The ordinary identity cup in the ordered physical pair. -/
def codeCarrierCup : Matrix (V × V) Unit ℂ :=
  fun y _ => (1 : Matrix V V ℂ) y.1 y.2

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

omit [Fintype A] in
/-- The adjacent evaluation cap slides for any unitary passage
whose doubled form carries the original physical cup. -/
theorem codeEvaluationCap_natural
    (R : Matrix (Y × V) (V × Y) ℂ) (sourceUnit : Rᴴ * R = 1) (targetUnit : R * Rᴴ = 1)
    (cup : MatrixPassNatural unitCarrierPassage (successiveCablePassage R R) codeCarrierCup) :
    MatrixPassNatural (successiveCablePassage (successiveCablePassage R R) R)
      R (codeEvaluationCap (V := V)) := by
  let P := successiveCablePassage R R
  let U : Matrix (Y × Unit) (Unit × Y) ℂ := unitCarrierPassage
  let out : V ≃ V × Unit := (Equiv.prodUnique V Unit).symm
  let input := Equiv.prodAssoc V V V
  have source_read : reindexMatrixPassage input (successiveCablePassage R P) =
      successiveCablePassage P R := by
    ext ⟨x, ⟨a, b⟩, c⟩ ⟨⟨⟨d, e⟩, f⟩, y⟩
    change (passageBlock R a d * (passageBlock R b e * passageBlock R c f)) x y =
      ((passageBlock R a d * passageBlock R b e) * passageBlock R c f) x y
    rw [Matrix.mul_assoc]
  have targetRead : reindexMatrixPassage out (successiveCablePassage R U) = R := by
    ext ⟨x, a⟩ ⟨b, y⟩
    change (passageBlock R a b * (1 : Matrix Y Y ℂ)) x y = passageBlock R a b x y
    rw [Matrix.mul_one]
  have capRead : ((1 : Matrix V V ℂ) ⊗ₖ (codeCarrierCup (V := V))ᴴ).submatrix out input =
      codeEvaluationCap := by
    ext x ⟨⟨a, b⟩, y⟩
    change (1 : Matrix V V ℂ) x a * star ((1 : Matrix V V ℂ) b y) =
      if x = a ∧ b = y then 1 else 0
    by_cases left : x = a <;> by_cases right : b = y <;> simp [Matrix.one_apply, left, right]
  have cap := cup.adjoint (unitCarrierPassage_unitary (X := Y)).2
    (successiveCablePassage_unitary R R sourceUnit targetUnit sourceUnit targetUnit).1
  have adjacent := ((MatrixPassNatural.one R).kronecker cap).reindex input out
  change MatrixPassNatural (reindexMatrixPassage input (successiveCablePassage R P))
    (reindexMatrixPassage out (successiveCablePassage R U))
    (((1 : Matrix V V ℂ) ⊗ₖ (codeCarrierCup (V := V))ᴴ).submatrix out input) at adjacent
  rw [source_read, targetRead, capRead] at adjacent
  exact adjacent

/-- Naturality of the same adjacent reader across an arbitrary
host retaining the original physical cut and small chart. -/
theorem projectionCodeReader_natural_of_passage
    (R : Matrix (Y × V) (V × Y) ℂ) (C : Matrix (Y × A) (A × Y) ℂ)
    (J : Matrix (V × V) A ℂ)
    (sourceUnit : Rᴴ * R = 1) (targetUnit : R * Rᴴ = 1)
    (cup : MatrixPassNatural unitCarrierPassage (successiveCablePassage R R) codeCarrierCup)
    (inclusion : MatrixPassNatural C (successiveCablePassage R R) J) :
    MatrixPassNatural (successiveCablePassage C R) R (projectionCodeReader J) := by
  rw [projectionCodeReader_eq_cap]
  exact (codeEvaluationCap_natural R sourceUnit targetUnit cup).mul
    (inclusion.kronecker (MatrixPassNatural.one R))

/-- The adjacent reader inherits the carrier cup slide and the range
inclusion's two-site intertwining equation. -/
theorem projectionCodeReader_natural
    (R : Matrix (V × V) (V × V) ℂ) (C : Matrix (V × A) (A × V) ℂ)
    (J : Matrix (V × V) A ℂ)
    (sourceUnit : Rᴴ * R = 1) (targetUnit : R * Rᴴ = 1)
    (cup : MatrixPassNatural unitCarrierPassage (successiveCablePassage R R) codeCarrierCup)
    (inclusion : MatrixPassNatural C (successiveCablePassage R R) J) :
    MatrixPassNatural (successiveCablePassage C R) R (projectionCodeReader J) := by
  exact projectionCodeReader_natural_of_passage R C J sourceUnit targetUnit cup inclusion

end SymPlGH.CopyPartition
