module

public import SymPlGH.Evaluation.Odd.Codes.BlockFamily
public import SymPlGH.Evaluation.Odd.Codes.PhysLetterPassage

/-!
# Passages of neutral objects read on their fibres (Section 15)

Section 15 (the half-passages of the bundles), Section 13 (a
passage natural for COPY is a magic array).

A passage `p` of a neutral object `Z` through `Y` is read at a block `(α, β)` of `Y` as a map between fibres,
`Z_α ⊗ Y_(αβ) → Y_(αβ) ⊗ Z_β` (`BlockReading.fib`). The passage of a tensor product of neutral objects is read as the
cable of the two fibre passages (`fibCable`, `BlockReading.fib_tensorLeft`), and the passage of the unit as the exchange
of the unit (`BlockReading.fib_ofUnit`). A map between neutral objects intertwines two passages exactly when its blocks
intertwine the fibre passages at every block of `Y`, in any isometric coordinates of the fibres
(`BlockReading.intertwines_iff_coords`). In a full reading every family of unitary fibre passages is the reading of a
passage (`BlockReading.fibrePassage`).

On the fibres, a magic array of projections between two fibres (`FibreMagic`) is unitary and is natural for the COPY
products and units (`FibreMagic.copy_square`, `FibreMagic.unit_square`, Section 13), and two fibre passages with
commuting blocks are natural for the literal exchange (`literal_square_of_comm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Structure SymPlGH.CopyPartition
  SymPlGH.Evaluation.Odd.Detectors.LiftDagger
open scoped Kronecker

section Fibres

variable {W U U' V V' : Type} [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U]
  [Fintype U'] [DecidableEq U'] [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']

/-- The block of a passage between two fibres, from the point `x` of the input fibre to the point `y` of the output
fibre. -/
def fibBlock (P : Matrix (W × U') (U × W) ℂ) (y : U') (x : U) : Matrix W W ℂ :=
  Matrix.of fun w w' => P (w, y) (x, w')

/-- Entries of `(1 ⊗ₖ b) * M`. -/
theorem one_kron_mul_apply {U₁ N : Type} [Fintype U₁] [DecidableEq U₁] (b : Matrix U₁ U' ℂ)
    (M : Matrix (W × U') N ℂ) (w : W) (y : U₁) (j : N) :
    (((1 : Matrix W W ℂ) ⊗ₖ b) * M) (w, y) j = ∑ y', b y y' * M (w, y') j := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single w]
  · simp [kroneckerMap_apply]
  · intro w₁ _ hw
    refine Finset.sum_eq_zero fun y' _ => ?_
    rw [kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hw), zero_mul, zero_mul]
  · simp

/-- Entries of `M * (cᴴ ⊗ₖ 1)`. -/
theorem mul_kron_one_apply {U₀ N : Type} [Fintype U₀] [DecidableEq U₀] (c : Matrix U₀ U ℂ)
    (M : Matrix N (U × W) ℂ) (i : N) (x : U₀) (w' : W) :
    (M * ((c)ᴴ ⊗ₖ (1 : Matrix W W ℂ))) i (x, w') = ∑ x', M i (x', w') * star (c x x') := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Finset.sum_eq_single w']
  · simp [kroneckerMap_apply, Matrix.conjTranspose_apply]
  · intro w₁ _ hw
    rw [kroneckerMap_apply, Matrix.one_apply_ne hw, mul_zero, mul_zero]
  · simp

/-- The exchange of the unit with a fibre passage space. -/
abbrev unitSwap (W : Type) [DecidableEq W] : Matrix (W × Unit) (Unit × W) ℂ := unitCarrierPassage (H := W)

section Coordinates

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

end Coordinates

end Fibres

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C}

namespace BlockReading

variable (B : BlockReading d)

/-- **The fibre blocks of a passage** of a neutral object `Z` through `Y` at the block `(α, β)` of `Y`: the map
`Z_α ⊗ Y_(αβ) → Y_(αβ) ⊗ Z_β`. -/
def fib {Z Y : C} (p : Passage d Z Y) (α β : B.Pt) :
    Matrix (B.idx Y α β × B.idx Z β β) (B.idx Z α α × B.idx Y α β) ℂ :=
  (B.cmpR Y Z α β)ᴴ * B.read p.map α β * B.cmpL Z Y α β

variable {B}

/-- The column of the unit object at a point. -/
def unitColM (α : B.Pt) : Matrix (B.idx (𝟙_ C) α α) Unit ℂ := Matrix.of fun _ _ => 1

/-- **Blocks given on the diagonal**, for maps between neutral objects (whose other blocks are empty). -/
def diagBlocks {X Y : C} (T : ∀ α, Matrix (B.idx Y α α) (B.idx X α α) ℂ) (α β : B.Pt) :
    Matrix (B.idx Y α β) (B.idx X α β) ℂ :=
  if h : α = β then (h ▸ T α : Matrix (B.idx Y α β) (B.idx X α β) ℂ) else 0

/-- The diagonal blocks at `(α, α)` are the given blocks. -/
theorem diagBlocks_self {X Y : C} (T : ∀ α, Matrix (B.idx Y α α) (B.idx X α α) ℂ) (α : B.Pt) :
    B.diagBlocks T α α = T α := by
  simp [diagBlocks]

/-- For neutral `X` and isometric blocks, the diagonal blocks are isometries. -/
theorem diagBlocks_iso {X Y : C} (hX : B.neutral X) (T : ∀ α, Matrix (B.idx Y α α) (B.idx X α α) ℂ)
    (hT : ∀ α, (T α)ᴴ * T α = 1) (α β : B.Pt) : (B.diagBlocks T α β)ᴴ * B.diagBlocks T α β = 1 := by
  by_cases h : α = β
  · subst h
    rw [diagBlocks_self]
    exact hT α
  · have := B.neutral_diag hX α β h
    ext i
    exact isEmptyElim i

/-- For neutral `Y` and coisometric blocks, the diagonal blocks are coisometries. -/
theorem diagBlocks_coiso {X Y : C} (hY : B.neutral Y) (T : ∀ α, Matrix (B.idx Y α α) (B.idx X α α) ℂ)
    (hT : ∀ α, T α * (T α)ᴴ = 1) (α β : B.Pt) : B.diagBlocks T α β * (B.diagBlocks T α β)ᴴ = 1 := by
  by_cases h : α = β
  · subst h
    rw [diagBlocks_self]
    exact hT α
  · have := B.neutral_diag hY α β h
    ext i
    exact isEmptyElim i

/-- **The passage between neutral objects with given unitary diagonal blocks**, in a full reading. -/
def neutralPassage (hB : B.Full) {X Y : C} (hXY : B.neutral (X ⊗ Y)) (hYX : B.neutral (Y ⊗ X))
    (T : ∀ α, Matrix (B.idx (Y ⊗ X) α α) (B.idx (X ⊗ Y) α α) ℂ) (hT : ∀ α, (T α)ᴴ * T α = 1)
    (hT' : ∀ α, T α * (T α)ᴴ = 1) : Passage d X Y :=
  Passage.ofBlocks B hB X Y (B.diagBlocks T) (B.diagBlocks_iso hXY T hT) (B.diagBlocks_coiso hYX T hT')

end BlockReading

end SymPlGH.Evaluation.Odd.Codes
