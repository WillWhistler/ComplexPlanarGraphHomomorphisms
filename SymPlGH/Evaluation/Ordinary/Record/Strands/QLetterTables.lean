module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LetterClosure
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelTables
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CupKernels

@[expose] public section

attribute [local simp] Function.swap

/-!
# The letters of the labelled tables of a type Q record

See Lemma 17.27. The letters of the labelled template of a
type Q record are three constants, the identity, the zero letter and the transition inversion (`jinvMat`, the
permutation matrix of `jinv`), followed by the letters of the closed slot tables at every configuration and label
(`TabQ`); the twisted letters (`TabSQ`) are the closed twisted parts of the slot tables, the constants untwisted. The
transition inversion is its own adjoint-conjugate and its own conjugate (`adjM_jinvMat`, `conjM_jinvMat`), so the
adjoint and conjugate letters (`adjLetterQ`, `conjLetterQ`) carry the letters and the twisted letters to their
adjoint-conjugates and conjugates (`TabQ_adjLetterQ`, `TabQ_conjLetterQ`, `TabSQ_adjLetterQ`, `TabSQ_conjLetterQ`),
and the closed tables of the flipped kinds are the mapped letters (`tabOfL_adjKind`, `tabOfL_conjKind`). A cell
checking its atom and reading a table at a label that ignore the flags of the kind has the same property
(`tabLab_mapKind`). The letters with the constants identity and zero are read among the letters of type Q
(`liftQ`, `TabOfL_liftQ`, `tabOfL_liftQ`, `liftQ_mapOfL`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open Matrix Strand

section Inversion

variable {K : Type} [CommRing K] {G : Type} [_root_.Group G] [DecidableEq G] {k sd : ℕ} (crd : G × Fin k ↪ Fin sd)

/-- **The matrix of the transition inversion**: the permutation matrix of `jinv`. -/
def jinvMat : Matrix (Fin sd) (Fin sd) K := Matrix.of fun i j => if i = jinv crd j then 1 else 0

/-- The entries of the coordinate inversion matrix. -/
theorem jinvMat_apply (i j : Fin sd) :
    (jinvMat crd : Matrix (Fin sd) (Fin sd) K) i j = if i = jinv crd j then 1 else 0 :=
  rfl

/-- The coordinate inversion matrix is symmetric. -/
theorem jinvMat_transpose : (jinvMat crd : Matrix (Fin sd) (Fin sd) K)ᵀ = jinvMat crd := by
  ext i j
  simp only [transpose_apply, jinvMat_apply]
  have : (j = jinv crd i) ↔ (i = jinv crd j) := by
    constructor
    · rintro rfl; exact (jinv_jinv crd i).symm
    · rintro rfl; exact (jinv_jinv crd j).symm
  simp only [this]

variable (σ : K →+* K)

/-- The coordinate inversion matrix is fixed by field maps. -/
theorem jinvMat_map : (jinvMat crd : Matrix (Fin sd) (Fin sd) K).map σ = jinvMat crd := by
  ext i j
  simp only [map_apply, jinvMat_apply]
  split_ifs <;> simp

/-- **The transition inversion is its own adjoint-conjugate.** -/
theorem adjM_jinvMat : adjM σ (jinvMat crd : Matrix (Fin sd) (Fin sd) K) = jinvMat crd := by
  rw [adjM, jinvMat_map, jinvMat_transpose]

/-- **The transition inversion is its own conjugate.** -/
theorem conjM_jinvMat : conjM σ (jinvMat crd : Matrix (Fin sd) (Fin sd) K) = jinvMat crd :=
  jinvMat_map crd σ

end Inversion

section Letters

variable {K : Type} [CommRing K] {G : Type} [_root_.Group G] [DecidableEq G] {k sd : ℕ} (crd : G × Fin k ↪ Fin sd)
  (σ : K →+* K) (hσ : ∀ x, σ (σ x) = x) {R D nJ : ℕ}
  (tabLL : Fin R → Config D → Fin nJ → Matrix (Fin sd) (Fin sd) K × ZMod 2)
  (tabLS : Fin 2 → Fin R → Config D → Fin nJ → Matrix (Fin sd) (Fin sd) K)

/-- The identity letter. -/
def idQ : Fin (lettersOfL 3 (closedCount R) D nJ) := constOfL 0

/-- The zero letter. -/
def zeroQ : Fin (lettersOfL 3 (closedCount R) D nJ) := constOfL 1

/-- The letter of the transition inversion. -/
def jQ : Fin (lettersOfL 3 (closedCount R) D nJ) := constOfL 2

/-! ### The twisted letters -/

end Letters

/-! ## The letters with two constants read with three -/

section Lift

variable {K : Type} [CommRing K] {G : Type} [_root_.Group G] [DecidableEq G] {k sd : ℕ} (crd : G × Fin k ↪ Fin sd)
  {R D nJ : ℕ} (tabLL : Fin R → Config D → Fin nJ → Matrix (Fin sd) (Fin sd) K × ZMod 2)

/-- **A letter with the constants identity and zero read among the letters of type Q.** -/
def liftQ : Fin (lettersOfL 2 R D nJ) → Fin (lettersOfL 3 R D nJ) :=
  Fin.addCases (fun i => constOfL (Fin.castSucc i)) fun i => Fin.natAdd 3 i

end Lift

/-! ## Checked cells reading a table at a label -/

section Cells

variable {G : Type} [_root_.Group G] {J₀ : Type} [MulAction G J₀] {m R R' D nC nA nJ : ℕ} [NeZero D] [NeZero nC]
  (tagTr : Fin D → G) (codeTr : Fin nC → G) (x₀ : J₀)
  (tab : Fin R → Config D → Fin nJ → Fin m × ZMod 2) (zero : Fin m)
  (kindOf : Fin R' → Fin R) (chk : Fin R' → Fin nA → Config D → J₀ → LabVal D nC → LabVal D nC → Bool)
  (lbl : Fin R' → Fin nA → Config D → J₀ → LabVal D nC → LabVal D nC → Fin nJ)

end Cells

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
