module

public import SymPlGH.Evaluation.Frames.FrameCoords
public import SymPlGH.Evaluation.Frames.CodeWordCarrier
public import SymPlGH.Evaluation.Frames.CodeStrandReader
public import SymPlGH.Evaluation.Odd.Fine.OpenedTensor
public import SymPlGH.Evaluation.Odd.Fine.OpenedUnit
public import SymPlGH.Core.Physical.PhysicalRegularTwoCarrierOpening

/-!
# The passage of the pointed regular frame through the words

See Lemma 13.19.

The realized pointed regular frame sits in the physical frame word through the isometry `ι_K` of its
orthonormal coordinates (`frameIota`), with range the realized pointed regular projection
(`frameIota_range`). The passage of the frame through a word `T` is the crossing of the frame word
with `T`, compressed by `ι_K` (`framePass`):
* it restricts the crossing, which commutes with the realized projection (`framePass_natural`), so it
  is unitary (`framePass_unitary`);
* the crossing of the doubled frame word is the successive passage (reverse hexagon) and is natural
  for the realized product, so the compressed passage satisfies the product law of Lemma 13.19
  (`framePass_mulNatural`, `framePass_passMul`);
* through `T ⊗ T'` it is the successive passage through `T` and `T'` (forward hexagon,
  `framePass_tensor`).
So every word is an opened carrier of the frame (`frameCarrier`), at the whole frame.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Frames.CodeOpeningCoordinates

open Matrix SymPlGH.Decision.Spaces OrderedCoordinateMatrix SymPlGH.CopyPartition
open SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

/-- The product of matrices, with the instance of `Matrix`. -/
local notation:70 A:70 " ⬝ " B:71 =>
  @HMul.hMul _ _ _ (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid _ _ _ _ _ _ _) A B

section PassMul

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- **The product law of a passage in entries**, from its naturality for the product with the
successive passage. -/
theorem passMul_of_mulNatural {c : Matrix (Y × X) (X × Y) ℂ} {m : Matrix X (X × X) ℂ}
    (h : MatrixPassNatural (successiveCablePassage c c) c m) :
    ∀ y' v x y'' y, ∑ t, c (y', v) (t, y) * m t (x, y'') =
      ∑ y₁, ∑ s, ∑ t, c (y₁, s) (y'', y) * c (y', t) (x, y₁) * m v (t, s) := by
  intro y' v x y'' y
  have h' : c ⬝ (m ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ m) ⬝ successiveCablePassage c c := h
  have eL : (c ⬝ (m ⊗ₖ (1 : Matrix Y Y ℂ))) (y', v) ((x, y''), y) = ∑ t, c (y', v) (t, y) * m t (x, y'') := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_eq_single y]
    · simp
    · intro b _ hb
      simp [Matrix.one_apply, hb]
    · simp
  have eR : (((1 : Matrix Y Y ℂ) ⊗ₖ m) ⬝ successiveCablePassage c c) (y', v) ((x, y''), y) =
      ∑ t, ∑ s, m v (t, s) * ∑ y₁, c (y', t) (x, y₁) * c (y₁, s) (y'', y) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single y']
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
      simp [successiveCablePassage, passageBlock, Matrix.mul_apply]
    · intro b _ hb
      simp [Matrix.one_apply, Ne.symm hb]
    · simp
  rw [← eL, h', eR]
  have hf : ∀ t s, m v (t, s) * ∑ y₁, c (y', t) (x, y₁) * c (y₁, s) (y'', y) =
      ∑ y₁, c (y₁, s) (y'', y) * c (y', t) (x, y₁) * m v (t, s) := fun t s => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y₁ _ => by ring
  simp only [hf]
  rw [Finset.sum_congr rfl (fun t _ => Finset.sum_comm), Finset.sum_comm,
    Finset.sum_congr rfl (fun y₁ _ => Finset.sum_comm)]

end PassMul

namespace CopyCoordinates

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : CodeOpeningInput Φ.passage}
  (B : CopyCoordinates Kin) {k : ℕ} {x₀ : Fin k} (D : PhysicalRule Kin k x₀) (m : ℕ)

local notation "Lit" => ordinary k (CodeGen k) (codeGenRead x₀)
local notation "L[" w "]" => Word.Index (fun _ : Bool => B.k) w
local notation "J[" w "]" => Word.Index F₁.dim w
local notation "W[" m "]" => (Word.tensor (Word.letter true) (frameLetters m) : Word Bool)
local notation "Xf" => physWord W[m]

/-- **The coordinates of the realized pointed regular frame in the physical frame word.** -/
def frameIota : Matrix J[Xf] (Fin (B.frameDim D m)) ℂ := B.iotaWord W[m] ⬝ B.frameCoord D m

/-- The frame inclusion is an isometry. -/
theorem frameIota_iso : (B.frameIota D m)ᴴ ⬝ B.frameIota D m = 1 := by
  rw [frameIota, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (B.iotaWord W[m])ᴴ,
    B.iotaWord_isometry, Matrix.one_mul, B.frameCoord_iso]

/-- The realized pointed regular projection in the physical frame word. -/
abbrev frameProjP : Word.Mat F₁.dim Xf Xf :=
  D.phys (X := W[m]) (Y := W[m]) (diagonal (litFrameProj x₀ m)) (litFrameProj_mem x₀ m)

/-- The range projection of the frame inclusion is the frame projection. -/
theorem frameIota_range : B.frameIota D m ⬝ (B.frameIota D m)ᴴ = frameProjP D m := by
  have h := B.phys_eq_physCopy D (diagonal (litFrameProj x₀ m)) (litFrameProj_mem x₀ m)
  rw [frameProjP, h, frameIota, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (B.frameCoord D m),
    B.frameCoord_range, ← Matrix.mul_assoc]

/-- The frame projection lies in the span of the code morphisms. -/
theorem frameProjP_mem : frameProjP D m ∈ F₁.homSpan Xf Xf := D.phys_mem _ _

/-- The frame projection fixes the frame inclusion. -/
theorem frameProjP_iota : frameProjP D m ⬝ B.frameIota D m = B.frameIota D m := by
  rw [← B.frameIota_range, Matrix.mul_assoc, B.frameIota_iso, Matrix.mul_one]

/-- The realized product of the pointed regular frame in the physical frame word. -/
abbrev frameMulP : Word.Mat F₁.dim (.tensor Xf Xf) Xf :=
  D.phys (X := .tensor W[m] W[m]) (Y := W[m]) (litFrameMul x₀ m) (litFrameMul_mem x₀ m)

/-- The frame multiplication lies in the span of the code maps. -/
theorem frameMulP_mem : frameMulP D m ∈ F₁.homSpan (.tensor Xf Xf) Xf :=
  D.phys_mem (X := .tensor W[m] W[m]) (Y := W[m]) _ _

/-- The frame multiplication on the frame inclusions is the frame inclusion after the
    multiplication in frame coordinates. -/
theorem frameMul_iota :
    frameMulP D m ⬝ (B.frameIota D m ⊗ₖ B.frameIota D m) = B.frameIota D m ⬝ B.frameMulCo D m := by
  have h : frameMulP D m = B.iotaWord W[m] ⬝ B.frameMulC D m ⬝ (B.iotaWord W[m] ⊗ₖ B.iotaWord W[m])ᴴ :=
    B.phys_eq_physCopy D (litFrameMul x₀ m) (litFrameMul_mem x₀ m)
  have e1 : (B.iotaWord W[m] ⊗ₖ B.iotaWord W[m])ᴴ ⬝ (B.frameIota D m ⊗ₖ B.frameIota D m) =
      B.frameCoord D m ⊗ₖ B.frameCoord D m := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, frameIota, ← Matrix.mul_assoc, B.iotaWord_isometry,
      Matrix.one_mul]
  have e2 : B.frameCoord D m ⬝ ((B.frameCoord D m)ᴴ ⬝ B.frameMulC D m) = B.frameMulC D m := by
    rw [← Matrix.mul_assoc, B.frameCoord_range, B.frameProjC_mul_mul]
  rw [h, Matrix.mul_assoc, e1, frameIota, frameMulCo]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (B.frameCoord D m) ((B.frameCoord D m)ᴴ), ← Matrix.mul_assoc (B.frameCoord D m ⬝ (B.frameCoord D m)ᴴ),
    B.frameCoord_range, B.frameProjC_mul_mul]

variable (T : Word Unit)

/-- **The passage of the realized frame through a word**: the crossing of the frame word with the
word, compressed by the coordinates of the frame. -/
def framePass : Matrix (J[T] × Fin (B.frameDim D m)) (Fin (B.frameDim D m) × J[T]) ℂ :=
  ((1 : Matrix J[T] J[T] ℂ) ⊗ₖ (B.frameIota D m)ᴴ) ⬝ Φ.passage.c Xf T ⬝
    (B.frameIota D m ⊗ₖ (1 : Matrix J[T] J[T] ℂ))

/-- The crossing of the frame word with the word restricts to the realized frame. -/
theorem framePass_natural : MatrixPassNatural (B.framePass D m T) (Φ.passage.c Xf T) (B.frameIota D m) := by
  unfold MatrixPassNatural framePass
  have nat : Φ.passage.c Xf T ⬝ (frameProjP D m ⊗ₖ (1 : Matrix J[T] J[T] ℂ)) =
      ((1 : Matrix J[T] J[T] ℂ) ⊗ₖ frameProjP D m) ⬝ Φ.passage.c Xf T :=
    Φ.passage.natural_left (frameProjP_mem D m) T
  have split : ((1 : Matrix J[T] J[T] ℂ) ⊗ₖ frameProjP D m) =
      ((1 : Matrix J[T] J[T] ℂ) ⊗ₖ B.frameIota D m) ⬝ ((1 : Matrix J[T] J[T] ℂ) ⊗ₖ (B.frameIota D m)ᴴ) := by
    rw [← B.frameIota_range, ← mul_kronecker_mul, Matrix.one_mul]
  calc Φ.passage.c Xf T ⬝ (B.frameIota D m ⊗ₖ (1 : Matrix J[T] J[T] ℂ))
      = Φ.passage.c Xf T ⬝ ((frameProjP D m ⊗ₖ (1 : Matrix J[T] J[T] ℂ)) ⬝
          (B.frameIota D m ⊗ₖ (1 : Matrix J[T] J[T] ℂ))) := by
        rw [← mul_kronecker_mul, B.frameProjP_iota, Matrix.one_mul]
    _ = ((1 : Matrix J[T] J[T] ℂ) ⊗ₖ frameProjP D m) ⬝ Φ.passage.c Xf T ⬝
          (B.frameIota D m ⊗ₖ (1 : Matrix J[T] J[T] ℂ)) := by
        rw [← Matrix.mul_assoc, nat]
    _ = ((1 : Matrix J[T] J[T] ℂ) ⊗ₖ B.frameIota D m) ⬝ (((1 : Matrix J[T] J[T] ℂ) ⊗ₖ (B.frameIota D m)ᴴ) ⬝
          Φ.passage.c Xf T ⬝ (B.frameIota D m ⊗ₖ (1 : Matrix J[T] J[T] ℂ))) := by
        rw [split]
        simp only [Matrix.mul_assoc]

/-- **The passage of the realized frame through a word is unitary.** -/
theorem framePass_unitary :
    (B.framePass D m T)ᴴ ⬝ B.framePass D m T = 1 ∧ B.framePass D m T ⬝ (B.framePass D m T)ᴴ = 1 := by
  have nat : Φ.passage.c Xf T ⬝ (frameProjP D m ⊗ₖ (1 : Matrix J[T] J[T] ℂ)) =
      ((1 : Matrix J[T] J[T] ℂ) ⊗ₖ frameProjP D m) ⬝ Φ.passage.c Xf T :=
    Φ.passage.natural_left (frameProjP_mem D m) T
  have uL : (Φ.passage.c Xf T)ᴴ ⬝ Φ.passage.c Xf T = 1 := Φ.passage.unitary_left Xf T
  have uR : Φ.passage.c Xf T ⬝ (Φ.passage.c Xf T)ᴴ = 1 := Φ.passage.unitary_right Xf T
  have natA : (Φ.passage.c Xf T)ᴴ ⬝ ((1 : Matrix J[T] J[T] ℂ) ⊗ₖ frameProjP D m) =
      (frameProjP D m ⊗ₖ (1 : Matrix J[T] J[T] ℂ)) ⬝ (Φ.passage.c Xf T)ᴴ := by
    calc (Φ.passage.c Xf T)ᴴ ⬝ ((1 : Matrix J[T] J[T] ℂ) ⊗ₖ frameProjP D m)
        = (Φ.passage.c Xf T)ᴴ ⬝ ((1 : Matrix J[T] J[T] ℂ) ⊗ₖ frameProjP D m) ⬝
            (Φ.passage.c Xf T ⬝ (Φ.passage.c Xf T)ᴴ) := by rw [uR, Matrix.mul_one]
      _ = (Φ.passage.c Xf T)ᴴ ⬝ (((1 : Matrix J[T] J[T] ℂ) ⊗ₖ frameProjP D m) ⬝ Φ.passage.c Xf T) ⬝
            (Φ.passage.c Xf T)ᴴ := by simp only [Matrix.mul_assoc]
      _ = (Φ.passage.c Xf T)ᴴ ⬝ (Φ.passage.c Xf T ⬝ (frameProjP D m ⊗ₖ (1 : Matrix J[T] J[T] ℂ))) ⬝
            (Φ.passage.c Xf T)ᴴ := by rw [nat]
      _ = ((Φ.passage.c Xf T)ᴴ ⬝ Φ.passage.c Xf T) ⬝ (frameProjP D m ⊗ₖ (1 : Matrix J[T] J[T] ℂ)) ⬝
            (Φ.passage.c Xf T)ᴴ := by simp only [Matrix.mul_assoc]
      _ = (frameProjP D m ⊗ₖ (1 : Matrix J[T] J[T] ℂ)) ⬝ (Φ.passage.c Xf T)ᴴ := by rw [uL, Matrix.one_mul]
  have isoK : (B.frameIota D m ⊗ₖ (1 : Matrix J[T] J[T] ℂ))ᴴ ⬝ (B.frameIota D m ⊗ₖ (1 : Matrix J[T] J[T] ℂ)) = 1 := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      B.frameIota_iso, Matrix.one_mul, Matrix.one_kronecker_one]
  have isoK' : ((1 : Matrix J[T] J[T] ℂ) ⊗ₖ (B.frameIota D m)ᴴ) ⬝ ((1 : Matrix J[T] J[T] ℂ) ⊗ₖ (B.frameIota D m)ᴴ)ᴴ = 1 := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose,
      ← Matrix.mul_kronecker_mul, B.frameIota_iso, Matrix.one_mul, Matrix.one_kronecker_one]
  have rangeR : ((1 : Matrix J[T] J[T] ℂ) ⊗ₖ (B.frameIota D m)ᴴ)ᴴ ⬝ ((1 : Matrix J[T] J[T] ℂ) ⊗ₖ (B.frameIota D m)ᴴ) =
      (1 : Matrix J[T] J[T] ℂ) ⊗ₖ frameProjP D m := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, B.frameIota_range]
  have rangeL : (B.frameIota D m ⊗ₖ (1 : Matrix J[T] J[T] ℂ)) ⬝ (B.frameIota D m ⊗ₖ (1 : Matrix J[T] J[T] ℂ))ᴴ =
      frameProjP D m ⊗ₖ (1 : Matrix J[T] J[T] ℂ) := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, B.frameIota_range]
  have fixL : (frameProjP D m ⊗ₖ (1 : Matrix J[T] J[T] ℂ)) ⬝ (B.frameIota D m ⊗ₖ (1 : Matrix J[T] J[T] ℂ)) =
      B.frameIota D m ⊗ₖ (1 : Matrix J[T] J[T] ℂ) := by
    rw [← Matrix.mul_kronecker_mul, B.frameProjP_iota, Matrix.one_mul]
  have fixR : ((1 : Matrix J[T] J[T] ℂ) ⊗ₖ (B.frameIota D m)ᴴ) ⬝ ((1 : Matrix J[T] J[T] ℂ) ⊗ₖ frameProjP D m) =
      (1 : Matrix J[T] J[T] ℂ) ⊗ₖ (B.frameIota D m)ᴴ := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, ← B.frameIota_range, ← Matrix.mul_assoc,
      B.frameIota_iso, Matrix.one_mul]
  unfold framePass
  constructor
  · simp only [Matrix.conjTranspose_mul]
    calc (B.frameIota D m ⊗ₖ (1 : Matrix J[T] J[T] ℂ))ᴴ ⬝ ((Φ.passage.c Xf T)ᴴ ⬝
          ((1 : Matrix J[T] J[T] ℂ) ⊗ₖ (B.frameIota D m)ᴴ)ᴴ) ⬝ (((1 : Matrix J[T] J[T] ℂ) ⊗ₖ (B.frameIota D m)ᴴ) ⬝
          Φ.passage.c Xf T ⬝ (B.frameIota D m ⊗ₖ (1 : Matrix J[T] J[T] ℂ)))
        = (B.frameIota D m ⊗ₖ (1 : Matrix J[T] J[T] ℂ))ᴴ ⬝ ((Φ.passage.c Xf T)ᴴ ⬝
            (((1 : Matrix J[T] J[T] ℂ) ⊗ₖ (B.frameIota D m)ᴴ)ᴴ ⬝ ((1 : Matrix J[T] J[T] ℂ) ⊗ₖ (B.frameIota D m)ᴴ)) ⬝
            Φ.passage.c Xf T) ⬝ (B.frameIota D m ⊗ₖ (1 : Matrix J[T] J[T] ℂ)) := by
          simp only [Matrix.mul_assoc]
      _ = (B.frameIota D m ⊗ₖ (1 : Matrix J[T] J[T] ℂ))ᴴ ⬝ ((frameProjP D m ⊗ₖ (1 : Matrix J[T] J[T] ℂ)) ⬝
            ((Φ.passage.c Xf T)ᴴ ⬝ Φ.passage.c Xf T)) ⬝ (B.frameIota D m ⊗ₖ (1 : Matrix J[T] J[T] ℂ)) := by
          rw [rangeR, natA]; simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [uL, Matrix.mul_one, Matrix.mul_assoc, fixL, isoK]
  · simp only [Matrix.conjTranspose_mul]
    calc ((1 : Matrix J[T] J[T] ℂ) ⊗ₖ (B.frameIota D m)ᴴ) ⬝ Φ.passage.c Xf T ⬝ (B.frameIota D m ⊗ₖ (1 : Matrix J[T] J[T] ℂ)) ⬝
          ((B.frameIota D m ⊗ₖ (1 : Matrix J[T] J[T] ℂ))ᴴ ⬝ ((Φ.passage.c Xf T)ᴴ ⬝
            ((1 : Matrix J[T] J[T] ℂ) ⊗ₖ (B.frameIota D m)ᴴ)ᴴ))
        = ((1 : Matrix J[T] J[T] ℂ) ⊗ₖ (B.frameIota D m)ᴴ) ⬝ (Φ.passage.c Xf T ⬝
            ((B.frameIota D m ⊗ₖ (1 : Matrix J[T] J[T] ℂ)) ⬝ (B.frameIota D m ⊗ₖ (1 : Matrix J[T] J[T] ℂ))ᴴ) ⬝
            (Φ.passage.c Xf T)ᴴ) ⬝ ((1 : Matrix J[T] J[T] ℂ) ⊗ₖ (B.frameIota D m)ᴴ)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = ((1 : Matrix J[T] J[T] ℂ) ⊗ₖ (B.frameIota D m)ᴴ) ⬝ (((1 : Matrix J[T] J[T] ℂ) ⊗ₖ frameProjP D m) ⬝
            (Φ.passage.c Xf T ⬝ (Φ.passage.c Xf T)ᴴ)) ⬝ ((1 : Matrix J[T] J[T] ℂ) ⊗ₖ (B.frameIota D m)ᴴ)ᴴ := by
          rw [rangeL, nat]; simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [uR, Matrix.mul_one, fixR, isoK']

/-- The crossing of the doubled frame word with a word is the successive passage (reverse
hexagon). -/
theorem cross_frame_word :
    Φ.passage.c (.tensor Xf Xf) T = successiveCablePassage (Φ.passage.c Xf T) (Φ.passage.c Xf T) :=
  successive_of_hexEntry_mixed (Φ.passage.c Xf T) (Φ.passage.c (.tensor Xf Xf) T)
    (hexEntry_mixed _ _ (Φ.passage.hexagon_reverse Xf Xf T))

/-- **The passage of the realized frame through a word is natural for the product of the frame**
(Lemma 13.19). -/
theorem framePass_mulNatural :
    MatrixPassNatural (successiveCablePassage (B.framePass D m T) (B.framePass D m T)) (B.framePass D m T)
      (B.frameMulCo D m) := by
  have phys : MatrixPassNatural (successiveCablePassage (Φ.passage.c Xf T) (Φ.passage.c Xf T))
      (Φ.passage.c Xf T) (frameMulP D m) := by
    unfold MatrixPassNatural
    rw [← cross_frame_word m T]
    exact Φ.passage.natural_left (frameMulP_mem D m) T
  have comp := phys.mul ((B.framePass_natural D m T).kronecker (B.framePass_natural D m T))
  have e := B.frameMul_iota D m
  rw [e] at comp
  exact matrixPassNatural_cancel (B.frameIota_iso D m) (B.framePass_natural D m T) comp

/-- The frame passage is natural for the frame multiplication, written entrywise. -/
theorem framePass_passMul :
    ∀ y' v x y'' y, ∑ t, B.framePass D m T (y', v) (t, y) * B.frameMulCo D m t (x, y'') =
      ∑ y₁, ∑ s, ∑ t, B.framePass D m T (y₁, s) (y'', y) * B.framePass D m T (y', t) (x, y₁) *
        B.frameMulCo D m v (t, s) :=
  passMul_of_mulNatural (B.framePass_mulNatural D m T)

/-- **The passage of the realized frame through `T ⊗ T'` is the successive passage** (forward
hexagon). -/
theorem framePass_tensor (T' : Word Unit) :
    B.framePass D m (.tensor T T') = successiveCarrierPassage (B.framePass D m T) (B.framePass D m T') := by
  have phys : Φ.passage.c Xf (.tensor T T') =
      successiveCarrierPassage (Φ.passage.c Xf T) (Φ.passage.c Xf T') :=
    successiveCarrier_of_hexForward _ _ _ (Φ.passage.hexagon_forward Xf T T')
  have nat := MatrixPassNatural.successiveCarrier (B.framePass_natural D m T) (B.framePass_natural D m T')
  unfold MatrixPassNatural at nat
  have hnat : successiveCarrierPassage (Φ.passage.c Xf T) (Φ.passage.c Xf T') ⬝
      (B.frameIota D m ⊗ₖ (1 : Matrix (J[T] × J[T']) (J[T] × J[T']) ℂ)) =
      ((1 : Matrix (J[T] × J[T']) (J[T] × J[T']) ℂ) ⊗ₖ B.frameIota D m) ⬝
        successiveCarrierPassage (B.framePass D m T) (B.framePass D m T') := nat
  have cancel : ((1 : Matrix (J[T] × J[T']) (J[T] × J[T']) ℂ) ⊗ₖ (B.frameIota D m)ᴴ) ⬝
      ((1 : Matrix (J[T] × J[T']) (J[T] × J[T']) ℂ) ⊗ₖ B.frameIota D m) = 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, B.frameIota_iso, one_kronecker_one]
  change ((1 : Matrix (J[T] × J[T']) (J[T] × J[T']) ℂ) ⊗ₖ (B.frameIota D m)ᴴ) ⬝ Φ.passage.c Xf (.tensor T T') ⬝
    (B.frameIota D m ⊗ₖ (1 : Matrix (J[T] × J[T']) (J[T] × J[T']) ℂ)) = _
  rw [phys, Matrix.mul_assoc, hnat, ← Matrix.mul_assoc, cancel, Matrix.one_mul]

/-- The whole realized frame as a component: the identity in the coordinates of the frame. -/
theorem frame_corner : CornerData (regularAlg (B.frameMulCo D m) (B.frameCo_sdf D m))
    (1 : Matrix (Fin (B.frameDim D m)) (Fin (B.frameDim D m)) ℂ) :=
  ⟨by rw [conjTranspose_one, Matrix.mul_one], fun T _ => by
    rw [conjTranspose_one, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]⟩

/-- The identity of the frame coordinates is a corner element. -/
theorem frameCorner_mem : (1 : Matrix (Fin (B.frameDim D m)) (Fin (B.frameDim D m)) ℂ) *
    (1 : Matrix (Fin (B.frameDim D m)) (Fin (B.frameDim D m)) ℂ)ᴴ ∈
      regularAlg (B.frameMulCo D m) (B.frameCo_sdf D m) := by
  rw [conjTranspose_one, Matrix.mul_one]
  exact (regularAlg (B.frameMulCo D m) (B.frameCo_sdf D m)).one_mem

/-- The whole frame passes every word. -/
theorem framePass_passes : PassesCarrier (B.frameMulCo D m) (B.frameUnitCo D m) (B.framePass D m T)
    ((1 : Matrix (Fin (B.frameDim D m)) (Fin (B.frameDim D m)) ℂ) *
      (1 : Matrix (Fin (B.frameDim D m)) (Fin (B.frameDim D m)) ℂ)ᴴ) := by
  unfold PassesCarrier
  rw [conjTranspose_one, Matrix.mul_one, openedRight_one (B.frameCo_sdf D m) (B.framePass_unitary D m T).1,
    one_kronecker_one]

/-- **Every word is an opened carrier of the realized frame**, at the whole frame. -/
def frameCarrier (hD : D.IsLinear) :
    OpenedCarrierData (B.frameCo_sdf D m) (B.frameCo_std D m hD) (B.frame_corner D m) (B.frameCorner_mem D m) where
  Y := J[T]
  c := B.framePass D m T
  cu := (B.framePass_unitary D m T).1
  cu' := (B.framePass_unitary D m T).2
  passMul := B.framePass_passMul D m T
  pass := B.framePass_passes D m T

end CopyCoordinates

end SymPlGH.Evaluation.Frames.CodeOpeningCoordinates
