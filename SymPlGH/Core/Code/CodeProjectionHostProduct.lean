module

public import SymPlGH.Core.Code.CodeProjectionReaderSlide
public import SymPlGH.Core.StaticHostActionMatrices

/-!
# Naturality of the matrix product on the code host

The host product caps the two inner sites of the ordered pair of
matrices. Its passage equation follows from the physical cup slide.
The isometric code charts of the inputs and output transport this
identity to the scaled product on the code.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Kronecker

variable {V A Y : Type*} [Fintype V] [DecidableEq V] [Fintype Y] [DecidableEq Y]

/-- The physical four-site product is the ordinary evaluation cap
on the middle two sites. -/
theorem staticHostComposition_natural
    (R : Matrix (Y × V) (V × Y) ℂ) (sourceUnit : Rᴴ * R = 1) (targetUnit : R * Rᴴ = 1)
    (cup : MatrixPassNatural unitCarrierPassage (successiveCablePassage R R) codeCarrierCup) :
    let D := successiveCablePassage R R
    MatrixPassNatural (successiveCablePassage D D) D (staticHostCompositionMatrix (D := V)) := by
  let D := successiveCablePassage R R
  let U : Matrix (Y × Unit) (Unit × Y) ℂ := unitCarrierPassage
  let input : ((V × V) × (V × V)) ≃ V × ((V × V) × V) :=
    ⟨fun z => (z.1.1, ((z.1.2, z.2.1), z.2.2)),
      fun z => ((z.1, z.2.1.1), (z.2.1.2, z.2.2)), fun _ => rfl, fun _ => rfl⟩
  let output : (V × V) ≃ V × (Unit × V) :=
    (Equiv.refl V).prodCongr (Equiv.uniqueProd V Unit).symm
  have source_read : reindexMatrixPassage input (successiveCablePassage R (successiveCablePassage D R)) =
      successiveCablePassage D D := by
    ext ⟨x, ⟨a, b⟩, c, d⟩ ⟨⟨⟨a', b'⟩, c', d'⟩, y⟩
    change (passageBlock R a a' * ((passageBlock R b b' * passageBlock R c c') * passageBlock R d d')) x y =
      ((passageBlock R a a' * passageBlock R b b') * (passageBlock R c c' * passageBlock R d d')) x y
    simp only [Matrix.mul_assoc]
  have targetRead : reindexMatrixPassage output (successiveCablePassage R (successiveCablePassage U R)) = D := by
    ext ⟨x, a, b⟩ ⟨⟨a', b'⟩, y⟩
    change (passageBlock R a a' * ((1 : Matrix Y Y ℂ) * passageBlock R b b')) x y =
      (passageBlock R a a' * passageBlock R b b') x y
    rw [Matrix.one_mul]
  let I := (1 : Matrix V V ℂ)
  have productRead : (I ⊗ₖ ((codeCarrierCup (V := V))ᴴ ⊗ₖ I)).submatrix output input =
      staticHostCompositionMatrix := by
    ext ⟨x, y⟩ ⟨⟨a, b⟩, c, d⟩
    change I x a * (star (I b c) * I y d) = if x = a ∧ b = c ∧ y = d then 1 else 0
    by_cases first : x = a <;> by_cases middle : b = c <;> by_cases last : y = d <;>
      simp [I, first, middle, last]
  have cap := cup.adjoint (unitCarrierPassage_unitary (X := Y)).2
    (successiveCablePassage_unitary R R sourceUnit targetUnit sourceUnit targetUnit).1
  have read := ((MatrixPassNatural.one R).kronecker (cap.kronecker (MatrixPassNatural.one R))).reindex input output
  change MatrixPassNatural (reindexMatrixPassage input (successiveCablePassage R (successiveCablePassage D R)))
    (reindexMatrixPassage output (successiveCablePassage R (successiveCablePassage U R)))
    ((I ⊗ₖ ((codeCarrierCup (V := V))ᴴ ⊗ₖ I)).submatrix output input) at read
  rw [source_read, targetRead, productRead] at read
  exact read

variable [Fintype A] [DecidableEq A]

/-- Compress the actual matrix product to the ordered pair of code
inputs and the single code output. -/
theorem projectionCodeProduct_natural
    (R : Matrix (Y × V) (V × Y) ℂ) (C : Matrix (Y × A) (A × Y) ℂ)
    (J : Matrix (V × V) A ℂ) (scale : ℂ)
    (sourceUnit : Rᴴ * R = 1) (targetUnit : R * Rᴴ = 1) (coisometry : C * Cᴴ = 1)
    (cup : MatrixPassNatural unitCarrierPassage (successiveCablePassage R R) codeCarrierCup)
    (inclusion : MatrixPassNatural C (successiveCablePassage R R) J) :
    MatrixPassNatural (successiveCablePassage C C) C
      (scale • (Jᴴ * (staticHostCompositionMatrix (D := V) (K := ℂ) * (J ⊗ₖ J)))) := by
  have adj := inclusion.adjoint coisometry
    (successiveCablePassage_unitary R R sourceUnit targetUnit sourceUnit targetUnit).1
  have mul := staticHostComposition_natural R sourceUnit targetUnit cup
  exact (adj.mul (mul.mul (inclusion.kronecker inclusion))).smul scale

end SymPlGH.CopyPartition
