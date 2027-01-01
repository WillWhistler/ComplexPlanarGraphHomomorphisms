module

public import SymPlGH.Evaluation.Frames.FrameObject
public import SymPlGH.Evaluation.Odd.Fine.OpenedStrandLaws

/-!
# The product of the literal pointed regular frame

Lemma 13.19: the full frame `A` has `n_s` slots of each sort and multiplies slotwise, using the symmetries to
interleave the factors; in coordinates it is the function algebra on all tuples `u`, with orthonormal point
indicators, a special dagger Frobenius algebra, with regular part `K = OA`.

In the literal code category of a pointed code on `k` points with named point `x₀`:
* the slotwise product of a word, the coordinate COPY product of its tuples (`litCopyStar`), is
  generated on the frame words: on `letter ⊗ W` it is the product of the code on the first letter
  tensored with the slotwise product of `W`, after the exchange of the two middle factors
  (`litCopyStar_tensor`, `litCopyStar_frameLetters_mem`);
* cut to the pointed regular part it is the product of the pointed regular frame (`litFrameMul`), and
  with the unit of the pointed regular part (`litFrameUnit`) it is special dagger Frobenius with
  identity the pointed regular projection (`litFrame_sdf`): the restriction of the coordinate COPY
  product of the tuples to a diagonal projection.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Frames.CodeOpeningCoordinates

open Matrix SymPlGH.Decision.Spaces OrderedCoordinateMatrix SymPlGH.CopyPartition
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

/-- The product of matrices, with the instance of `Matrix`. -/
local notation:70 A:70 " ⬝ " B:71 =>
  @HMul.hMul _ _ _ (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid _ _ _ _ _ _ _) A B

section Literal

variable {k : ℕ} (x₀ : Fin k)

local notation "Lit" => ordinary k (CodeGen k) (codeGenRead x₀)
local notation "I[" w "]" => Word.Index (fun _ : Bool => k) w
local notation "M[" X ", " Y "]" => Word.Mat (fun _ : Bool => k) X Y
local notation "ℓ" => (Word.letter true : Word Bool)

/-- The literal code category has letter flips. -/
theorem lit_flips : (Lit).HasLetterFlips := ordinary_flips

/-- The exchange of the two middle factors, `((a, w), (b, w')) ↦ ((a, b), (w, w'))`. -/
abbrev litShuffle (W : Word Bool) : M[.tensor (.tensor ℓ W) (.tensor ℓ W), .tensor (.tensor ℓ ℓ) (.tensor W W)] :=
  ofEquiv (Equiv.prodProdProdComm I[ℓ] I[W] I[ℓ] I[W])

/-- The exchange of the two middle factors of `(letter ⊗ W) ⊗ (letter ⊗ W)` is generated. -/
theorem litShuffle_mem (W : Word Bool) :
    litShuffle W ∈ (Lit).homSpan (.tensor (.tensor ℓ W) (.tensor ℓ W)) (.tensor (.tensor ℓ ℓ) (.tensor W W)) := by
  have e : Equiv.prodProdProdComm I[ℓ] I[W] I[ℓ] I[W] =
      (Equiv.prodAssoc I[ℓ] I[W] I[.tensor ℓ W]).trans
        (((Equiv.refl I[ℓ]).prodCongr (Equiv.prodAssoc I[W] I[ℓ] I[W]).symm).trans
          (((Equiv.refl I[ℓ]).prodCongr ((Equiv.prodComm I[W] I[ℓ]).prodCongr (Equiv.refl I[W]))).trans
            (((Equiv.refl I[ℓ]).prodCongr (Equiv.prodAssoc I[ℓ] I[W] I[W])).trans
              (Equiv.prodAssoc I[ℓ] I[ℓ] I[.tensor W W]).symm))) :=
    Equiv.ext fun _ => rfl
  have h1 := (Lit).assoc_mem ℓ W (.tensor ℓ W)
  have h2 := (Lit).ofEquiv_mem_prod ((Lit).ofEquiv_refl_mem ℓ)
    ((Lit).ofEquiv_mem_symm ((Lit).assoc_mem W ℓ W))
  have h3 := (Lit).ofEquiv_mem_prod ((Lit).ofEquiv_refl_mem ℓ)
    ((Lit).ofEquiv_mem_prod (Alphabet.flip_mem (lit_flips x₀) W ℓ) ((Lit).ofEquiv_refl_mem W))
  have h4 := (Lit).ofEquiv_mem_prod ((Lit).ofEquiv_refl_mem ℓ) ((Lit).assoc_mem ℓ W W)
  have h5 := (Lit).ofEquiv_mem_symm ((Lit).assoc_mem ℓ ℓ (.tensor W W))
  have h := (Lit).ofEquiv_mem_trans h1 ((Lit).ofEquiv_mem_trans h2 ((Lit).ofEquiv_mem_trans h3
    ((Lit).ofEquiv_mem_trans h4 h5)))
  show ofEquiv (Equiv.prodProdProdComm I[ℓ] I[W] I[ℓ] I[W]) ∈ _
  rw [e]
  exact h

/-- The slotwise product of a word: the coordinate COPY product of its tuples. -/
abbrev litCopyStar (W : Word Bool) : M[.tensor W W, W] := (coordinateCopy (C := I[W]))ᴴ

/-- The adjoint copy of a word sends `(z, z)` to `z` and kills every other pair. -/
theorem litCopyStar_apply (W : Word Bool) (z : I[W]) (p : I[W] × I[W]) :
    litCopyStar W z p = if p = (z, z) then 1 else 0 := by
  simp only [litCopyStar, conjTranspose_apply, coordinateCopy]
  split_ifs <;> simp

/-- The slotwise product of `letter ⊗ W` is the product of the code on the first letter tensored with
the slotwise product of `W`, after the exchange of the middle factors. -/
theorem litCopyStar_tensor (W : Word Bool) :
    litCopyStar (.tensor ℓ W) =
      (codeGenRead x₀ CodeGen.mul ⊗ₖ litCopyStar W : M[.tensor (.tensor ℓ ℓ) (.tensor W W), .tensor ℓ W]) ⬝
        litShuffle W := by
  ext ⟨a, w⟩ ⟨⟨b, v⟩, ⟨c, u⟩⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single ((b, c), (v, u))]
  · rw [litCopyStar_apply]
    simp only [kroneckerMap_apply, litCopyStar_apply, codeGenRead, Matrix.of_apply, ofEquiv,
      Equiv.prodProdProdComm_apply, Prod.mk.injEq]
    by_cases h1 : b = a <;> by_cases h2 : c = a <;> by_cases h3 : v = w <;> by_cases h4 : u = w <;>
      simp [h1, h2, h3, h4, coordinateCopy]
  · intro q _ hq
    simp only [ofEquiv, Matrix.of_apply, Equiv.prodProdProdComm_apply]
    simp [hq]
  · simp

/-- **The slotwise product of the frame word is generated.** -/
theorem litCopyStar_frameLetters_mem : ∀ n : ℕ,
    litCopyStar (frameLetters n) ∈ (Lit).homSpan (.tensor (frameLetters n) (frameLetters n)) (frameLetters n)
  | 0 => by
    have e : litCopyStar .empty = (ofEquiv (Equiv.uniqueProd I[.empty] Unit) : M[.tensor .empty .empty, .empty]) := by
      ext u p
      obtain ⟨⟨⟩, ⟨⟩⟩ := p
      cases u
      rw [litCopyStar_apply]
      simp [ofEquiv]
    show litCopyStar .empty ∈ (Lit).homSpan (.tensor .empty .empty) .empty
    rw [e]
    exact (Lit).unitL_mem .empty
  | n + 1 => by
    have h := (Lit).comp_mem (litShuffle_mem x₀ (frameLetters n))
      ((Lit).tensor_mem (given_mem (n := k) (t := codeGenRead x₀) CodeGen.mul)
        (litCopyStar_frameLetters_mem n))
    show litCopyStar (.tensor ℓ (frameLetters n)) ∈
      (Lit).homSpan (.tensor (.tensor ℓ (frameLetters n)) (.tensor ℓ (frameLetters n))) (.tensor ℓ (frameLetters n))
    rw [litCopyStar_tensor x₀]
    exact h

/-- The pointed frame word `letter ⊗ frameLetters m` of `m + 1` slots. -/
local notation "W[" m "]" => (Word.tensor (Word.letter true) (frameLetters m) : Word Bool)

/-- The slotwise product of the frame word of `m + 1` letters is generated. -/
theorem litCopyStar_frameWord_mem (m : ℕ) :
    litCopyStar W[m] ∈ (Lit).homSpan (.tensor W[m] W[m]) W[m] := by
  have h := (Lit).comp_mem (litShuffle_mem x₀ (frameLetters m))
    ((Lit).tensor_mem (given_mem (n := k) (t := codeGenRead x₀) CodeGen.mul)
      (litCopyStar_frameLetters_mem x₀ m))
  rw [litCopyStar_tensor x₀]
  exact h

/-- **The product of the pointed regular frame**: the slotwise product cut to the pointed injective
tuples. -/
def litFrameMul (m : ℕ) : M[.tensor W[m] W[m], W[m]] :=
  (diagonal (litFrameProj x₀ m) : M[W[m], W[m]]) ⬝litCopyStar W[m]

/-- The literal frame product lies in the span of the literal morphisms. -/
theorem litFrameMul_mem (m : ℕ) :
    litFrameMul x₀ m ∈ (Lit).homSpan (.tensor W[m] W[m]) W[m] :=
  (Lit).comp_mem (litCopyStar_frameWord_mem x₀ m) (litFrameProj_mem x₀ m)

/-- The pointed regular projection absorbs the slotwise product from the left input. -/
theorem litCopyStar_proj_left (m : ℕ) :
    litCopyStar W[m] ⬝ (diagonal (litFrameProj x₀ m) ⊗ₖ (1 : M[W[m], W[m]]) : M[.tensor W[m] W[m], .tensor W[m] W[m]]) =
      (diagonal (litFrameProj x₀ m) : M[W[m], W[m]]) ⬝litCopyStar W[m] := by
  ext z ⟨x, y⟩
  rw [diagonal_mul, Matrix.mul_apply, Finset.sum_eq_single (x, y)]
  · simp only [litCopyStar_apply, kroneckerMap_apply, diagonal_apply_eq, Matrix.one_apply_eq, mul_one,
      Prod.mk.injEq]
    by_cases h : x = z ∧ y = z
    · obtain ⟨rfl, rfl⟩ := h
      simp [coordinateCopy]
    · have : ¬ ((x, y) = (z, z)) := fun e => h (by simpa using e)
      simp [this, coordinateCopy]
  · intro q _ hq
    obtain ⟨a, b⟩ := q
    simp only [kroneckerMap_apply]
    by_cases h1 : a = x
    · subst h1
      have h2 : b ≠ y := fun h => hq (by rw [h])
      rw [Matrix.one_apply_ne h2, mul_zero, mul_zero]
    · rw [diagonal_apply_ne _ h1, zero_mul, mul_zero]
  · simp

/-- The pointed regular projection absorbs the slotwise product from the right input. -/
theorem litCopyStar_proj_right (m : ℕ) :
    litCopyStar W[m] ⬝ ((1 : M[W[m], W[m]]) ⊗ₖ diagonal (litFrameProj x₀ m) : M[.tensor W[m] W[m], .tensor W[m] W[m]]) =
      (diagonal (litFrameProj x₀ m) : M[W[m], W[m]]) ⬝litCopyStar W[m] := by
  ext z ⟨x, y⟩
  rw [diagonal_mul, Matrix.mul_apply, Finset.sum_eq_single (x, y)]
  · simp only [litCopyStar_apply, kroneckerMap_apply, diagonal_apply_eq, Matrix.one_apply_eq, one_mul,
      Prod.mk.injEq]
    by_cases h : x = z ∧ y = z
    · obtain ⟨rfl, rfl⟩ := h
      simp [coordinateCopy]
    · have : ¬ ((x, y) = (z, z)) := fun e => h (by simpa using e)
      simp [this, coordinateCopy]
  · intro q _ hq
    obtain ⟨a, b⟩ := q
    simp only [kroneckerMap_apply]
    by_cases h1 : a = x
    · subst h1
      have h2 : b ≠ y := fun h => hq (by rw [h])
      rw [diagonal_apply_ne _ h2, mul_zero, mul_zero]
    · rw [Matrix.one_apply_ne h1, zero_mul, mul_zero]
  · simp

/-- The literal frame unit is the frame projection applied to the all-ones column. -/
theorem litFrameUnit_eq_ones (m : ℕ) :
    litFrameUnit x₀ m = (diagonal (litFrameProj x₀ m) : M[W[m], W[m]]) ⬝onesCol I[W[m]] := by
  rw [litFrameUnit_eq]
  congr 1
  ext p u
  rw [litOnesSucc_apply]
  rfl

/-- **The pointed regular frame is special dagger Frobenius** (Lemma 13.19), with identity its
projection. -/
theorem litFrame_sdf (m : ℕ) :
    SpecialDaggerFrobeniusMatrix (litFrameMul x₀ m) (litFrameUnit x₀ m) (diagonal (litFrameProj x₀ m)) := by
  rw [litFrameUnit_eq_ones, litFrameMul]
  exact specialDaggerFrobeniusMatrix_project _ _ _ coordinateCopy_specialDaggerFrobenius
    (litFrameProj_adjoint x₀ m) (litFrameProj_idem x₀ m) (litCopyStar_proj_left x₀ m)
    (litCopyStar_proj_right x₀ m)

/-- The literal frame projection absorbs the output of the literal frame product. -/
theorem litFrameProj_mul_frameMul (m : ℕ) :
    (diagonal (litFrameProj x₀ m) : M[W[m], W[m]]) ⬝litFrameMul x₀ m = litFrameMul x₀ m := by
  rw [litFrameMul, ← Matrix.mul_assoc, litFrameProj_idem]

/-- The literal frame product absorbs the frame projection on both inputs. -/
theorem litFrameMul_mul_proj (m : ℕ) :
    litFrameMul x₀ m ⬝ (diagonal (litFrameProj x₀ m) ⊗ₖ diagonal (litFrameProj x₀ m) :
        M[.tensor W[m] W[m], .tensor W[m] W[m]]) =
      litFrameMul x₀ m := by
  have e : (diagonal (litFrameProj x₀ m) ⊗ₖ diagonal (litFrameProj x₀ m) : M[.tensor W[m] W[m], .tensor W[m] W[m]]) =
      (diagonal (litFrameProj x₀ m) ⊗ₖ (1 : M[W[m], W[m]]) : M[.tensor W[m] W[m], .tensor W[m] W[m]]) *
        ((1 : M[W[m], W[m]]) ⊗ₖ diagonal (litFrameProj x₀ m) : M[.tensor W[m] W[m], .tensor W[m] W[m]]) := by
    rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [e, litFrameMul, Matrix.mul_assoc, ← Matrix.mul_assoc (litCopyStar W[m]), litCopyStar_proj_left,
    Matrix.mul_assoc, litCopyStar_proj_right, ← Matrix.mul_assoc, ← Matrix.mul_assoc, litFrameProj_idem,
    litFrameProj_idem]

end Literal

end SymPlGH.Evaluation.Frames.CodeOpeningCoordinates
