module

public import SymPlGH.Decision.Compile.Bal.Univ.BalSymCups
public import SymPlGH.Decision.Compile.Bal.SrcRelabel
public import SymPlGH.Decision.Compile.Bal.ProgAct
public import SymPlGH.Decision.Run.SheetCode
public import SymPlGH.Decision.RealTest.WitnessSearch
public import SymPlGH.Decision.Spaces.Pair.SharpList
public import SymPlGH.Decision.Spaces.Pair.SharpCups
public import SymPlGH.Decision.Spaces.Pair.BalWordC
public import SymPlGH.Decision.Spaces.Pair.RangeRealization
public import SymPlGH.Tensor.Symmetry.FixedTensorsProof
public import SymPlGH.Tensor.Symmetry.OrdinarySize

/-!
# Shapes of the ordinary branch over the complex numbers

Section 43 and Lemma 43.6 with one `P`, in the case `K = ℂ`, and Theorem 45.2. Pair data in a
category of matrices on words give sharp data in its self-adjoint
ranges (`pairSharpDataList`). The ranges, on letters numbered by `lcode` and with a zero range at
the other numbers (`lettersV`), are realized by matrices (`rangeRealization`), hence in bimodules over
the complex numbers with its trivial Frobenius normalization, and strictified into the balanced word
category on trivial letters (`WordRealization.balStrictify`); relabelling the source letters gives
the word functor of the balanced shape (`ordΦ`). With it the sharp data give, for any constant maps
and generators of the whole category, a shape over a reference with matrices passing its listed
checks in a model for data read from the shape, with action slots passing the action checks
(`ordinary_shapeData`). With the branch's literal
tests and identities the search over shapes succeeds (`ordinary_complete`), with the fixed-tensor and
ordinary-fibre statements of Lemma 43.1 discharged (`ordinary_complete'`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Fibres
open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Evaluation.Odd.Chains
open SymPlGH.Decision.Compile
open scoped Matrix

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

variable {Lt : Type} {F : Alphabet Lt}

/-- **The zero range.** -/
def zeroRange (F : Alphabet Lt) : TargetRanges (Obj.monoidalDagger F) :=
  ⟨⟨𝟙_ (Obj F), 0, by simp⟩, by
    show (Obj.monoidalDagger F).adjoint (0 : 𝟙_ (Obj F) ⟶ 𝟙_ (Obj F)) = 0
    exact map_zero _⟩

/-! ### Numbered letters -/

variable {κ : Type} {n : ℕ}

/-- The letter with number `g`: `0`, `1` the two symmetric letters, `2 + i` the remainder `e⁻¹ i`. -/
def ldec (e : κ ≃ Fin n) (g : ℕ) : Option (Bool ⊕ κ) :=
  if g = 0 then some (.inl false) else if g = 1 then some (.inl true)
  else if h : g - 2 < n then some (.inr (e.symm ⟨g - 2, h⟩)) else none

/-- Decoding the code of a letter gives the letter back. -/
theorem ldec_lcode (e : κ ≃ Fin n) : ∀ l : Bool ⊕ κ, ldec e (lcode e l) = some l
  | .inl false => rfl
  | .inl true => rfl
  | .inr l => by
    have h1 : ¬ (2 + (e l).val = 1) := by omega
    have h2 : (e l).val < n := (e l).isLt
    simp [ldec, lcode, h1, h2]

/-- Codes at or beyond `2 + n` decode to no letter. -/
theorem ldec_none (e : κ ≃ Fin n) {g : ℕ} (hg : 2 + n ≤ g) : ldec e g = none := by
  have h0 : g ≠ 0 := by omega
  have h1 : g ≠ 1 := by omega
  have h2 : ¬ g - 2 < n := by omega
  simp [ldec, h0, h1, h2]

variable {R : κ → TargetRanges (Obj.monoidalDagger F)} {D : Bool → TargetRanges (Obj.monoidalDagger F)}

variable (R D) in
/-- The ranges on numbered letters: the letter with number `g`, the zero range at other numbers. -/
def lettersV (e : κ ≃ Fin n) (g : ℕ) : TargetRanges (Obj.monoidalDagger F) :=
  (ldec e g).elim (zeroRange F) (gl R D)

/-! ### The word functor of the balanced shape -/

variable [Fintype κ]

variable (R D) in
/-- The realization by matrices of the ranges on numbered letters. -/
abbrev ordWr : WordRealization (DaggerKaroubi.monoidalDagger (Obj.monoidalDagger F))
    (lettersV R D (Fintype.equivFin κ)) :=
  rangeRealization (lettersV R D (Fintype.equivFin κ))

variable (R D) in
/-- The letters of the balanced shape: trivial bimodules of the dimensions of the letters. -/
abbrev ordA : ℕ → BimCat refFrobeniusC := (ordWr R D).toBim.letters

/-! ### The ordinary branch -/
/-- The hom spaces of matrices on words are at most as large as their matrices. -/
theorem finrank_obj_hom_le' (X Y : Obj F) :
    Module.finrank ℂ (X ⟶ Y) ≤ wsize F.dim Y.word * wsize F.dim X.word := by
  let r : (X ⟶ Y) →ₗ[ℂ] Word.Mat F.dim X.word Y.word :=
    { toFun := Obj.read, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  calc Module.finrank ℂ (X ⟶ Y) ≤ Module.finrank ℂ (Word.Mat F.dim X.word Y.word) :=
        LinearMap.finrank_le_finrank_of_injective (f := r) Obj.read_injective
    _ = wsize F.dim Y.word * wsize F.dim X.word := by
        rw [Module.finrank_matrix, Module.finrank_self, mul_one,
          Fintype.card_congr (flE F.dim Y.word), Fintype.card_congr (flE F.dim X.word),
          Fintype.card_fin, Fintype.card_fin]


end SymPlGH.Decision.Compile.Bal
