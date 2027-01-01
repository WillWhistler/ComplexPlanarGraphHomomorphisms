module

public import SymPlGH.Problem.SymmetricPositiveBinaryPayment
public import SymPlGH.Problem.Selected.SelectedSheet
public import SymPlGH.Problem.CoefficientFieldBranches

/-!
# Costed sheet selectors from the binary graph closure

A positive rational distance probe can be adjoined from a closure
witness. Interpolation pays its zero-distance mask, and component
extraction queries the original interaction on a selected sheet.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.SheetSelector

open SymPlGH.GHStatement
open scoped Classical

variable {q : ℕ} {S : Type} (P : Presentation q) (sheet : Fin q → S)

private theorem maskedPresentation_mapField (G : PlanarCounting.Statement.ExactFieldPresentation)
    (φ : P.field.K →ₐ[ℚ] G.K) :
    (maskedPresentation P sheet).mapField G φ = maskedPresentation (P.mapField G φ) sheet := by
  let L := (maskedPresentation P sheet).mapField G φ
  let R := maskedPresentation (P.mapField G φ) sheet
  have equal : L.interaction = R.interaction := by
    apply SymmetricInteraction.ext_table
    intro a b
    change φ (if sheet a = sheet b then P.interaction.table a b else 0) =
      (if sheet a = sheet b then φ (P.interaction.table a b) else 0)
    split_ifs <;> simp
  change (⟨G, L.interaction⟩ : Presentation q) = ⟨G, R.interaction⟩
  rw [equal]

/-- A single positive nonconstant distance probe in the actual
binary graph closure suffices to pay the full-domain mask. -/
theorem nonempty_maskedQuery_of_sheetProbeClosure
    (distance : Fin q → Fin q → ℕ) (zero : ∀ i j, distance i j = 0 ↔ sheet i = sheet j)
    (base : ℚ) (positive : 0 < base) (active : base ≠ 1)
    (member : (fun i : Fin q × Fin q => ((base ^ distance i.1 i.2 : ℚ) : ℂ)) ∈
      P.binaryGraphClosure) :
    Nonempty (PublicFiniteQuery (maskedPresentation P sheet) P) := by
  obtain ⟨G, φ, b, M, B, original, probe, _, old_read, oldPlaced, probePlaced, read, ⟨paid⟩⟩ :=
    exists_paidPositiveRationalBinary P (fun i j => base ^ distance i j)
      (fun _ _ => pow_pos positive _) member
  let A := P.mapField G φ
  let Q := maskedPresentation P sheet
  obtain ⟨ret, left, cost⟩ := PlanarHom.FixedFieldEncodingTransport.exists_fp_leftInverse
    P.field.planarHomBasis G.planarHomBasis φ.toLinearMap φ.injective
  let fieldForward := P.originalToMapFieldFiniteQuery G φ ret left cost
  let fieldReverse := P.mapFieldToOriginalFiniteQuery G φ
  let query := maskedToOriginalFiniteQuery A sheet M Fin.elim0 B NoUnaryPlacement
    original probe oldPlaced probePlaced old_read distance zero base positive active read
    (fieldForward.comp paid)
  have toMask : PublicFiniteQuery Q (maskedPresentation A sheet) := by
    have fieldQuery : PublicFiniteQuery Q (Q.mapField G φ) :=
      Q.originalToMapFieldFiniteQuery G φ ret left cost
    rw [show Q.mapField G φ = maskedPresentation A sheet from maskedPresentation_mapField P sheet G φ] at fieldQuery
    exact fieldQuery
  exact ⟨fieldReverse.comp (query.comp toMask)⟩

/-- The queried sheet is the unmodified restriction of the original
matrix, with exactly the original coefficients and field. -/
theorem nonempty_selectedSheetQuery_of_sheetProbeClosure
    (live : ∀ i j, P.interaction.table i j ≠ 0) (root : Fin q)
    (distance : Fin q → Fin q → ℕ) (zero : ∀ i j, distance i j = 0 ↔ sheet i = sheet j)
    (base : ℚ) (positive : 0 < base) (active : base ≠ 1)
    (member : (fun i : Fin q × Fin q => ((base ^ distance i.1 i.2 : ℚ) : ℂ)) ∈
      P.binaryGraphClosure) :
    Nonempty (PublicFiniteQuery (selectedSheet P sheet root) P) := by
  obtain ⟨mask⟩ := nonempty_maskedQuery_of_sheetProbeClosure P sheet distance zero base positive active member
  exact ⟨selectedSheetToOriginalFiniteQuery P sheet root live mask⟩

end SymPlGH.SheetSelector
