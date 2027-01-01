module

public import SymPlGH.Evaluation.Odd.Record.Corner.CornerAverage

/-!
# Operator coordinates of tensor products

Lemma 15.24 (`H_T = H_1 ⊗_gr … ⊗_gr H_N`; `D_(IJ) ≤ D_I ⊗ D_J`).

The coordinates `opCoords` of an operator on the graded tensor product `S_U` carry the sign `τ` of
`spinorDensity`. For a concatenated word `U₁ U₂` the sign splits as
`τ(y) = τ(y₁) + τ(y₂) + |col y₁| |y₂|` (`signExp_append`). On an even second factor the cross term
vanishes on the support, so the tensor product of coordinates is the coordinate of the plain
tensor product of operators (`siteKron_opCoords`, in the form used by the routing lemmas: the plain tensor product is `kroneckerMap (· * ·)` reindexed by `appendEquiv`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix Equiv
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix siteKron WordSiteIdx siteAppendEquiv wordParity sgn)
open scoped BigOperators Kronecker

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

local notation "S" => pieceSites V.spin V.parity

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
local notation "S" => pieceSites V.spin V.parity

/-- The row of a concatenated index is the concatenation of the rows. -/
theorem rowOf_append :
    ∀ (U₁ U₂ : List (Fin V.pieces)) (y₁ : WordSiteIdx S U₁) (y₂ : WordSiteIdx S U₂),
      spinorDensity.rowOf ((siteAppendEquiv S U₁ U₂).symm (y₁, y₂)) =
        (appendEquiv V.spin U₁ U₂).symm (spinorDensity.rowOf y₁, spinorDensity.rowOf y₂)
  | [], _, _, _ => rfl
  | a :: U₁, U₂, y₁, y₂ => by
    have ih := rowOf_append U₁ U₂ y₁.2 y₂
    change (y₁.1.1, spinorDensity.rowOf ((siteAppendEquiv S U₁ U₂).symm (y₁.2, y₂))) = _
    rw [ih]
    rfl

/-- The column of a concatenated index is the concatenation of the columns. -/
theorem colOf_append :
    ∀ (U₁ U₂ : List (Fin V.pieces)) (y₁ : WordSiteIdx S U₁) (y₂ : WordSiteIdx S U₂),
      spinorDensity.colOf ((siteAppendEquiv S U₁ U₂).symm (y₁, y₂)) =
        (appendEquiv V.spin U₁ U₂).symm (spinorDensity.colOf y₁, spinorDensity.colOf y₂)
  | [], _, _, _ => rfl
  | a :: U₁, U₂, y₁, y₂ => by
    have ih := colOf_append U₁ U₂ y₁.2 y₂
    change (y₁.1.2, spinorDensity.colOf ((siteAppendEquiv S U₁ U₂).symm (y₁.2, y₂))) = _
    rw [ih]
    rfl

/-- The parity of a concatenated index is the sum of the parities. -/
theorem wordParity_append :
    ∀ (U₁ U₂ : List (Fin V.pieces)) (y₁ : WordSiteIdx S U₁) (y₂ : WordSiteIdx S U₂),
      wordParity S ((siteAppendEquiv S U₁ U₂).symm (y₁, y₂)) = wordParity S y₁ + wordParity S y₂
  | [], _, _, _ => by simp [wordParity]; rfl
  | a :: U₁, U₂, y₁, y₂ => by
    have ih := wordParity_append U₁ U₂ y₁.2 y₂
    change Overlap.siteParity S y₁.1 + wordParity S ((siteAppendEquiv S U₁ U₂).symm (y₁.2, y₂)) = _
    rw [ih]
    simp only [wordParity]
    ring

/-- **The sign of a concatenated coordinate**: `τ(y) = τ(y₁) + τ(y₂) + |col y₁| |y₂|`. -/
theorem signExp_append :
    ∀ (U₁ U₂ : List (Fin V.pieces)) (y₁ : WordSiteIdx S U₁) (y₂ : WordSiteIdx S U₂),
      spinorDensity.signExp (spin := V.spin) (parity := V.parity)
          ((siteAppendEquiv S U₁ U₂).symm (y₁, y₂)) =
        spinorDensity.signExp (spin := V.spin) (parity := V.parity) y₁ +
          spinorDensity.signExp (spin := V.spin) (parity := V.parity) y₂ +
          idxParity (spinorDensity.colOf y₁) * wordParity S y₂
  | [], _, _, _ => by simp [spinorDensity.signExp, idxParity]; rfl
  | a :: U₁, U₂, y₁, y₂ => by
    have ih := signExp_append U₁ U₂ y₁.2 y₂
    have hw := wordParity_append U₁ U₂ y₁.2 y₂
    change V.parity a y₁.1.2.val * wordParity S ((siteAppendEquiv S U₁ U₂).symm (y₁.2, y₂)) +
        spinorDensity.signExp (spin := V.spin) (parity := V.parity)
          ((siteAppendEquiv S U₁ U₂).symm (y₁.2, y₂)) = _
    rw [ih, hw]
    simp only [spinorDensity.signExp, spinorDensity.colOf, idxParity]
    ring

/-- **Coordinates of a tensor product with an even second factor.** -/
theorem siteKron_opCoords (U₁ U₂ : List (Fin V.pieces))
    (X₁ : Matrix (WordIdx V.spin U₁) (WordIdx V.spin U₁) ℂ)
    (X₂ : Matrix (WordIdx V.spin U₂) (WordIdx V.spin U₂) ℂ)
    (heven : ∀ r c, X₂ r c ≠ 0 → idxParity r = idxParity c) :
    siteKron (opCoords U₁ X₁) (opCoords U₂ X₂) = opCoords (U₁ ++ U₂)
      ((Matrix.kroneckerMap (· * ·) X₁ X₂).submatrix (appendEquiv V.spin U₁ U₂)
        (appendEquiv V.spin U₁ U₂)) := by
  ext y u
  obtain ⟨⟨y₁, y₂⟩, rfl⟩ := (siteAppendEquiv S U₁ U₂).symm.surjective y
  simp only [siteKron, Matrix.submatrix_apply, Equiv.apply_symm_apply, Matrix.kroneckerMap_apply,
    opCoords, Matrix.of_apply]
  rw [rowOf_append U₁ U₂ y₁ y₂, colOf_append U₁ U₂ y₁ y₂, signExp_append U₁ U₂ y₁ y₂,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  by_cases h : X₂ (spinorDensity.rowOf y₂) (spinorDensity.colOf y₂) = 0
  · simp [h]
  · have hp := heven _ _ h
    have hw : wordParity S y₂ = 0 := by
      rw [wordParity_eq_idxParity, hp]
      exact CharTwo.add_self_eq_zero _
    rw [hw, mul_zero, add_zero, sgn_add]
    ring

end VerShared

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}
local notation "S" => pieceSites V.spin V.parity

end VerificationData

end SymPlGH.Evaluation.Odd.Record
