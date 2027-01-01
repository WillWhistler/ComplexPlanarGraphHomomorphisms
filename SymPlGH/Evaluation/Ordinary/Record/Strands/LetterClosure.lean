module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LetterTables

@[expose] public section

attribute [local simp] Function.swap

/-!
# Letter tables closed under adjoint and conjugation

The witness reads the mirror of a template with the adjoint-conjugate and the conjugate of every letter
(`hadj`, `hconj`, `hadjTab`, `hconjTab`). For a ring involution `σ` and tables `tabL`, the closed tables
are indexed by a table and two flags: the letter of `(a, c, κ)` is the letter of `κ`, conjugated when
`c`, then adjoint-conjugated (`(·.map σ)ᵀ`) when `a` (`closeL`). Flipping `a` adjoint-conjugates the
letter and flipping `c` conjugates it (`closeL_adj`, `closeL_conj`), since `σ` is an involution and the
two operations commute.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open Matrix Strand

variable {K : Type} [CommRing K] {sd : ℕ} (σ : K →+* K) (hσ : ∀ x, σ (σ x) = x)

/-- The adjoint-conjugate of a matrix. -/
def adjM (A : Matrix (Fin sd) (Fin sd) K) : Matrix (Fin sd) (Fin sd) K := (A.map σ)ᵀ

/-- The conjugate of a matrix. -/
def conjM (A : Matrix (Fin sd) (Fin sd) K) : Matrix (Fin sd) (Fin sd) K := A.map σ

/-- The letter with the two flags applied. -/
def closeL (a c : Bool) (A : Matrix (Fin sd) (Fin sd) K) : Matrix (Fin sd) (Fin sd) K :=
  (if a then adjM σ else id) ((if c then conjM σ else id) A)

include hσ in
/-- Applying an involutive field map twice gives the matrix back. -/
theorem map_map_inv (A : Matrix (Fin sd) (Fin sd) K) : (A.map σ).map σ = A := by
  ext i j; simp [hσ]

include hσ in
/-- **Flipping the adjoint flag adjoint-conjugates the letter.** -/
theorem closeL_adj (a c : Bool) (A : Matrix (Fin sd) (Fin sd) K) :
    closeL σ (!a) c A = adjM σ (closeL σ a c A) := by
  cases a <;> cases c <;> simp [closeL, adjM, conjM, Matrix.transpose_map, map_map_inv σ hσ]

include hσ in
/-- **Flipping the conjugation flag conjugates the letter.** -/
theorem closeL_conj (a c : Bool) (A : Matrix (Fin sd) (Fin sd) K) :
    closeL σ a (!c) A = conjM σ (closeL σ a c A) := by
  cases a <;> cases c <;> simp [closeL, adjM, conjM, Matrix.transpose_map, map_map_inv σ hσ]

variable {R D : ℕ} (tabL : Fin R → Config D → Matrix (Fin sd) (Fin sd) K × ZMod 2)

/-- The closed tables are indexed by two flags and a table. -/
abbrev closedCount (R : ℕ) : ℕ := Fintype.card (Bool × Bool × Fin R)

/-- The closed tables. -/
def closedTab (κ : Fin (closedCount R)) (τ : Config D) : Matrix (Fin sd) (Fin sd) K × ZMod 2 :=
  let p := (Fintype.equivFin _).symm κ
  (closeL σ p.1 p.2.1 (tabL p.2.2 τ).1, (tabL p.2.2 τ).2)

/-- A closed table from its flags and table. -/
def closedKind (a c : Bool) (κ : Fin R) : Fin (closedCount R) := Fintype.equivFin _ (a, c, κ)

/-- Flip the adjoint flag. -/
def adjKind' (κ : Fin (closedCount R)) : Fin (closedCount R) :=
  let p := (Fintype.equivFin (Bool × Bool × Fin R)).symm κ
  closedKind (!p.1) p.2.1 p.2.2

/-- Flip the conjugation flag. -/
def conjKind' (κ : Fin (closedCount R)) : Fin (closedCount R) :=
  let p := (Fintype.equivFin (Bool × Bool × Fin R)).symm κ
  closedKind p.1 (!p.2.1) p.2.2

include hσ in
/-- The closed table of the adjoint kind is the adjoint table. -/
theorem closedTab_adj (κ : Fin (closedCount R)) (τ : Config D) :
    (closedTab σ tabL (adjKind' κ) τ).1 = adjM σ (closedTab σ tabL κ τ).1 ∧
      (closedTab σ tabL (adjKind' κ) τ).2 = (closedTab σ tabL κ τ).2 := by
  simp [closedTab, adjKind', closedKind, closeL_adj σ hσ]

include hσ in
/-- The closed table of the conjugate kind is the conjugate table. -/
theorem closedTab_conj (κ : Fin (closedCount R)) (τ : Config D) :
    (closedTab σ tabL (conjKind' κ) τ).1 = conjM σ (closedTab σ tabL κ τ).1 ∧
      (closedTab σ tabL (conjKind' κ) τ).2 = (closedTab σ tabL κ τ).2 := by
  simp [closedTab, conjKind', closedKind, closeL_conj σ hσ]

/-- The closed table of an original kind is the original table. -/
theorem closedTab_kind (κ : Fin R) (τ : Config D) :
    closedTab σ tabL (closedKind false false κ) τ = tabL κ τ := by
  simp [closedTab, closedKind, closeL]

/-! ## The letter table of the closed tables, with the identity constant -/

/-- The letter table: the identity, then the closed letters. -/
def closedLetters : Fin (lettersOf 1 (closedCount R) D) → Matrix (Fin sd) (Fin sd) K :=
  TabOf (fun _ : Fin 1 => (1 : Matrix (Fin sd) (Fin sd) K)) (closedTab σ tabL)

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
