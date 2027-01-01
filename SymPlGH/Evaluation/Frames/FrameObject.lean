module

public import SymPlGH.Evaluation.Frames.FrameLiteral
public import SymPlGH.Evaluation.Frames.PhysicalLinear

/-!
# The pointed regular frame of the code of the first opening

See Lemma 13.19 (the frame algebra: the regular part `K = OA` consists of bijective lists, and the
squared norm of `1_K` counts the regular lists and is positive), Theorem 43.4 (the pointed regular frame `K` of
`O` is used) and Section 17.

A physical rule of the literal code category (`PhysicalRule`, from `exists_linearPhysicalRule` for
every copy basis) realizes the literal pointed regular frame of `FrameLiteral` in the ranges of the
strand:
* the frame `K` (`frameObj`): the range on the physical word of `m + 1` code letters of the
  realized pointed regular projection;
* its unit `1_K` (`frameUnit`, with matrix `frameUnitMat`), a physical state of the frame fixed by
  its projection (`frameObj_p_unit`);
* the squared norm of the unit is the number of pointed injective tuples, `(k − 1)!` at full width
  `k = m + 1` (`frameUnit_norm`, `frameUnitMat_norm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames.CodeOpeningCoordinates

open CopyCoordinates
open CategoryTheory MonoidalCategory Idempotents
open Matrix SymPlGH.Decision.Spaces OrderedCoordinateMatrix
open SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Symmetric
open scoped Matrix Kronecker

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : CodeOpeningInput Φ.passage}
  {k : ℕ} {x₀ : Fin k}

local notation "Lit" => ordinary k (CodeGen k) (codeGenRead x₀)

/-- The word of the frame of `m + 1` letters. -/
abbrev frameWord (m : ℕ) : Word Bool := .tensor (.letter true) (frameLetters m)

variable (x₀) in
/-- **The literal pointed regular frame** on `m + 1` slots, as an object of the literal code
category. -/
def frameLitObj (m : ℕ) : CodeCategory k x₀ :=
  ⟨⟨⟨frameWord m⟩,
      Obj.ofMem (X := ⟨frameWord m⟩) (Y := ⟨frameWord m⟩) (diagonal (litFrameProj x₀ m))
        (litFrameProj_mem x₀ m),
      Obj.read_injective (by
        change diagonal (litFrameProj x₀ m) * diagonal (litFrameProj x₀ m) = diagonal (litFrameProj x₀ m)
        exact litFrameProj_idem x₀ m)⟩,
    Obj.read_injective (by
      change (diagonal (litFrameProj x₀ m))ᴴ = diagonal (litFrameProj x₀ m)
      exact litFrameProj_adjoint x₀ m)⟩

/-- **The frame** `K` of the code: the realization of the literal pointed regular frame, a range on
the physical word of `m + 1` code letters. -/
def frameObj (D : PhysicalRule Kin k x₀) (m : ℕ) : Φ.Ranges := D.rangeObj (frameLitObj x₀ m)

/-- The realized pointed regular projection. -/
abbrev frameProjMat (D : PhysicalRule Kin k x₀) (m : ℕ) :
    Word.Mat F₁.dim (physWord (frameWord m)) (physWord (frameWord m)) :=
  D.phys (X := frameWord m) (Y := frameWord m) (diagonal (litFrameProj x₀ m)) (litFrameProj_mem x₀ m)

/-- **The matrix of the unit of the frame**: the realized indicator of the pointed injective tuples. -/
def frameUnitMat (D : PhysicalRule Kin k x₀) (m : ℕ) :
    Word.Mat F₁.dim (physWord .empty) (physWord (frameWord m)) :=
  D.phys (X := .empty) (Y := frameWord m) (litFrameUnit x₀ m) (litFrameUnit_mem x₀ m)

/-- **The unit of the frame is physical.** -/
theorem frameUnitMat_mem (D : PhysicalRule Kin k x₀) (m : ℕ) :
    frameUnitMat D m ∈ F₁.homSpan (physWord .empty) (physWord (frameWord m)) :=
  D.phys_mem _ _

/-- The projection of the frame fixes its unit. -/
theorem frameObj_p_unit (D : PhysicalRule Kin k x₀) (m : ℕ) :
    frameProjMat D m * frameUnitMat D m = frameUnitMat D m := by
  rw [frameProjMat, frameUnitMat, ← D.phys_comp]
  exact D.phys_congr (litFrameProj_mul_unit x₀ m) _ _

/-- **The unit of the frame** `1_K : 𝟙 → K`. -/
def frameUnit (D : PhysicalRule Kin k x₀) (m : ℕ) : 𝟙_ Φ.Ranges ⟶ frameObj D m :=
  ObjectProperty.homMk
    ⟨Obj.ofMem (X := ⟨.empty⟩) (Y := (frameObj D m).obj.X) (frameUnitMat D m) (frameUnitMat_mem D m),
      Obj.read_injective (by
        change frameProjMat D m * frameUnitMat D m * (1 : Matrix Unit Unit ℂ) = frameUnitMat D m
        rw [Matrix.mul_one, frameObj_p_unit])⟩

variable (x₀) in
/-- The literal Gram of the unit of the pointed regular part. -/
theorem litFrameUnit_gram (m : ℕ) :
    (litFrameUnit x₀ m)ᴴ * litFrameUnit x₀ m =
      ((k - 1).descFactorial m : ℂ) • (1 : Matrix Unit Unit ℂ) := by
  ext u v
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, Subsingleton.elim u v,
    ↓reduceIte, smul_eq_mul, mul_one]
  exact litFrameUnit_norm x₀ m

end SymPlGH.Evaluation.Frames.CodeOpeningCoordinates
