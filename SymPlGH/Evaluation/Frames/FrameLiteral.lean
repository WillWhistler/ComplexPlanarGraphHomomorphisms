module

public import SymPlGH.Evaluation.Frames.FrameWords
public import SymPlGH.Evaluation.Symmetric.CodeOpening
public import SymPlGH.Decision.Spaces.Ordinary
public import Mathlib.Data.Fintype.CardEmbedding

/-!
# The literal pointed regular frame of a pointed code

Lemma 13.19: the full frame `A` has `n_s` slots of each sort and multiplies slotwise, using the symmetries to
interleave the factors; in coordinates it is the function algebra on all tuples `u`. The regular part `K = OA`
consists of bijective lists `u_s : [n_s] → X_s`, with a specified slot equal to the named letter on pointed
sorts, and the pattern projections are in the span.

In the literal code category of a pointed code on `k` points with named point `x₀` (Lemma 17.6), on
the frame word of `m` code letters with its tuple coordinates `Fin m → Fin k`
(`frameLettersEquiv`):
* the projection onto the tuples whose first entry differs from all the others
  (`litFirstDistinct`) and onto the injective tuples (`litInjective`) are generated, by recursion
  on the length: the equality projection of the first two letters is the product of the code
  followed by its adjoint (`litPairTest`), and conjugating by the flip of the first two letters
  carries a test of the first entry past the second (`litFirstDistinct_mem`, `litInjective_mem`):
  inclusion and exclusion of the slot equalities;
* the selector of the named point at the first slot is generated (`litFirstPoint_mem`), and so is
  the pointed regular projection, onto the injective tuples with first entry `x₀`
  (`litFrameProj_mem`);
* the unit of the pointed regular part, the indicator of the pointed injective tuples
  (`litFrameUnit`), is generated, and its squared norm is the number of pointed injective tuples,
  `(k - 1)!` when there are as many slots as points (`litFrameUnit_norm`, `card_pointedInjective`).

The pointed objects of the frame of `m + 1` letters are stated on the word
`letter ⊗ frameLetters m`, which is `frameLetters (m + 1)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.Decision.Spaces OrderedCoordinateMatrix
open SymPlGH.Evaluation.Symmetric
open scoped Matrix Kronecker

namespace CodeOpeningCoordinates

section Place

variable {k : ℕ}

local notation "I[" w "]" => Word.Index (fun _ : Bool => k) w

/-- A two-letter operator on the first two letters of `letter ⊗ (letter ⊗ W)`, conjugated by the
associator. -/
def placeFirst (M : Matrix (Fin k × Fin k) (Fin k × Fin k) ℂ) (W : Word Bool) :
    Matrix I[.tensor (.letter true) (.tensor (.letter true) W)]
      I[.tensor (.letter true) (.tensor (.letter true) W)] ℂ :=
  ofEquiv (Equiv.prodAssoc I[.letter true] I[.letter true] I[W]) *
    ((M ⊗ₖ (1 : Matrix I[W] I[W] ℂ)) *
      (ofEquiv (Equiv.prodAssoc I[.letter true] I[.letter true] I[W]))ᴴ)

/-- Entrywise formula for a two-colour matrix placed on the first two letters of a word. -/
theorem placeFirst_apply (M : Matrix (Fin k × Fin k) (Fin k × Fin k) ℂ) (W : Word Bool)
    (a b : Fin k) (w : I[W]) (a' b' : Fin k) (w' : I[W]) :
    placeFirst M W (a, (b, w)) (a', (b', w')) = M (a, b) (a', b') * (if w = w' then 1 else 0) := by
  rw [placeFirst, ofEquiv_adj, mul_ofEquiv, ofEquiv_mul]
  simp [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- The exchange of the first two coordinates of `letter ⊗ (letter ⊗ W)`. -/
def swapFirst (W : Word Bool) :
    I[.tensor (.letter true) (.tensor (.letter true) W)] ≃
      I[.tensor (.letter true) (.tensor (.letter true) W)] where
  toFun p := (p.2.1, (p.1, p.2.2))
  invFun p := (p.2.1, (p.1, p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Placing the swap on the first two letters is the swap of the first two letters. -/
theorem placeFirst_flip (W : Word Bool) :
    placeFirst (ofEquiv (Equiv.prodComm (Fin k) (Fin k))) W = ofEquiv (swapFirst W) := by
  ext ⟨a, b, w⟩ ⟨a', b', w'⟩
  rw [placeFirst_apply]
  simp only [ofEquiv_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, Prod.mk.injEq, swapFirst,
    Equiv.coe_fn_mk]
  by_cases h1 : a = b' <;> by_cases h2 : b = a' <;> by_cases h3 : w = w' <;> simp [h1, h2, h3]

/-- Placing a diagonal matrix on the first two letters gives a diagonal matrix. -/
theorem placeFirst_diagonal (d : Fin k × Fin k → ℂ) (W : Word Bool) :
    placeFirst (diagonal d) W = diagonal (fun p => d (p.1, p.2.1)) := by
  ext ⟨a, b, w⟩ ⟨a', b', w'⟩
  rw [placeFirst_apply, diagonal_apply, diagonal_apply]
  by_cases h1 : a = a' <;> by_cases h2 : b = b' <;> by_cases h3 : w = w' <;> simp [h1, h2, h3]

/-- Conjugating a diagonal matrix by a permutation matrix permutes its diagonal. -/
theorem ofEquiv_diagonal_conj {X : Type} [Fintype X] [DecidableEq X] (e : X ≃ X) (d : X → ℂ) :
    ofEquiv e * diagonal d * ofEquiv e.symm = diagonal (fun x => d (e.symm x)) := by
  rw [ofEquiv_mul, mul_ofEquiv, Matrix.submatrix_submatrix]
  exact Matrix.submatrix_diagonal_equiv d e.symm

/-- The identity tensored with a diagonal matrix is diagonal. -/
theorem one_kronecker_diagonal {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (d : Y → ℂ) :
    (1 : Matrix X X ℂ) ⊗ₖ diagonal d = diagonal (fun p : X × Y => d p.2) := by
  rw [← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal]
  congr 1
  funext p
  simp

/-- A diagonal matrix tensored with the identity is diagonal. -/
theorem diagonal_kronecker_one {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (d : X → ℂ) :
    diagonal d ⊗ₖ (1 : Matrix Y Y ℂ) = diagonal (fun p : X × Y => d p.1) := by
  rw [← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal]
  congr 1
  funext p
  simp

/-- The tuple of a coordinate of the frame word. -/
abbrev frameTuple {m : ℕ} (w : I[frameLetters m]) : Fin m → Fin k := frameLettersEquiv k m w

/-- The tuple of a coordinate of the frame word of `m + 1` letters, read on `letter ⊗ frameLetters m`. -/
abbrev frameTupleSucc {m : ℕ} (p : I[.tensor (.letter true) (frameLetters m)]) : Fin (m + 1) → Fin k :=
  Fin.cons p.1 (frameTuple p.2)

end Place

section Literal

variable {k : ℕ} (x₀ : Fin k)

local notation "Lit" => ordinary k (CodeGen k) (codeGenRead x₀)
local notation "I[" w "]" => Word.Index (fun _ : Bool => k) w

/-- A literal two-letter map placed on the first two letters is literal. -/
theorem lit_placeFirst_mem {M : Matrix (Fin k × Fin k) (Fin k × Fin k) ℂ}
    (hM : M ∈ (Lit).homSpan (.tensor (.letter true) (.letter true)) (.tensor (.letter true) (.letter true)))
    (W : Word Bool) :
    placeFirst M W ∈ (Lit).homSpan (.tensor (.letter true) (.tensor (.letter true) W))
      (.tensor (.letter true) (.tensor (.letter true) W)) := by
  have hA := (Lit).assoc_mem (.letter true) (.letter true) W
  have hS : (M ⊗ₖ (1 : Matrix I[W] I[W] ℂ)) ∈
      (Lit).homSpan (.tensor (.tensor (.letter true) (.letter true)) W)
        (.tensor (.tensor (.letter true) (.letter true)) W) :=
    (Lit).tensor_mem hM ((Lit).one_mem W)
  have h1 := (Lit).comp_mem ((Lit).adjoint_mem hA) hS
  have h2 := (Lit).comp_mem h1 hA
  unfold placeFirst
  exact h2

/-- The equality projection of two code letters. -/
def litPairTest : Matrix (Fin k × Fin k) (Fin k × Fin k) ℂ :=
  diagonal fun p => if p.1 = p.2 then 1 else 0

/-- The equality projection is the product of the code followed by its adjoint. -/
theorem litPairTest_eq :
    (litPairTest : Matrix (Fin k × Fin k) (Fin k × Fin k) ℂ) =
      (codeGenRead x₀ CodeGen.mul)ᴴ * codeGenRead x₀ CodeGen.mul := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [litPairTest, diagonal_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, codeGenRead,
    Matrix.of_apply, Prod.mk.injEq]
  rw [Finset.sum_eq_single a]
  · by_cases h1 : b = a <;> by_cases h2 : a' = a <;> by_cases h3 : b' = a <;> simp_all [eq_comm]
  · intro i _ hi
    by_cases h : a = i
    · exact absurd h.symm hi
    · simp [h]
  · simp

/-- The literal pair test lies in the literal span. -/
theorem litPairTest_mem :
    (litPairTest : Matrix (Fin k × Fin k) (Fin k × Fin k) ℂ) ∈
      (Lit).homSpan (.tensor (.letter true) (.letter true)) (.tensor (.letter true) (.letter true)) := by
  rw [litPairTest_eq x₀]
  have h1 := given_mem (n := k) (t := codeGenRead x₀) CodeGen.mul
  have h2 := (Lit).adjoint_mem h1
  have h3 := (Lit).comp_mem h1 h2
  exact h3

/-- The swap of two letters lies in the literal span. -/
theorem litFlip_mem :
    ofEquiv (Equiv.prodComm (Fin k) (Fin k)) ∈
      (Lit).homSpan (.tensor (.letter true) (.letter true)) (.tensor (.letter true) (.letter true)) :=
  ordinary_flips true true

/-- One step of the distinctness test: the first letter differs from the second, and the test `D`
is applied to the first letter and the letters after the second. -/
def litDistinctStep (m : ℕ)
    (D : Matrix I[.tensor (.letter true) (frameLetters m)] I[.tensor (.letter true) (frameLetters m)] ℂ) :
    Matrix I[.tensor (.letter true) (.tensor (.letter true) (frameLetters m))]
      I[.tensor (.letter true) (.tensor (.letter true) (frameLetters m))] ℂ :=
  (1 - placeFirst litPairTest (frameLetters m)) *
    (placeFirst (ofEquiv (Equiv.prodComm (Fin k) (Fin k))) (frameLetters m) *
      ((1 : Matrix I[.letter true] I[.letter true] ℂ) ⊗ₖ D) *
      placeFirst (ofEquiv (Equiv.prodComm (Fin k) (Fin k))) (frameLetters m))

/-- The distinctness step of a literal diagonal is literal. -/
theorem litDistinctStep_mem (m : ℕ)
    {D : Matrix I[.tensor (.letter true) (frameLetters m)] I[.tensor (.letter true) (frameLetters m)] ℂ}
    (hD : D ∈ (Lit).homSpan (.tensor (.letter true) (frameLetters m)) (.tensor (.letter true) (frameLetters m))) :
    litDistinctStep m D ∈ (Lit).homSpan (.tensor (.letter true) (.tensor (.letter true) (frameLetters m)))
      (.tensor (.letter true) (.tensor (.letter true) (frameLetters m))) := by
  have hF := lit_placeFirst_mem x₀ (litFlip_mem x₀) (frameLetters m)
  have hT := lit_placeFirst_mem x₀ (litPairTest_mem x₀) (frameLetters m)
  have hD' := (Lit).tensor_mem ((Lit).one_mem (.letter true)) hD
  have h1 := (Lit).comp_mem hD' hF
  have h2 := (Lit).comp_mem hF h1
  have h3 := Submodule.sub_mem _ ((Lit).one_mem _) hT
  have h4 := (Lit).comp_mem h2 h3
  exact h4

/-- The distinctness step of a diagonal matrix is diagonal. -/
theorem litDistinctStep_diagonal (m : ℕ) (d : I[.tensor (.letter true) (frameLetters m)] → ℂ) :
    litDistinctStep m (diagonal d) =
      diagonal (fun p => (1 - if p.1 = p.2.1 then 1 else 0) * d (p.1, p.2.2)) := by
  rw [litDistinctStep, placeFirst_flip, one_kronecker_diagonal,
    show ofEquiv (swapFirst (k := k) (frameLetters m)) * diagonal _ * ofEquiv (swapFirst (frameLetters m)) =
      ofEquiv (swapFirst (frameLetters m)) * diagonal _ * ofEquiv (swapFirst (frameLetters m)).symm from rfl,
    ofEquiv_diagonal_conj, litPairTest, placeFirst_diagonal, ← Matrix.diagonal_one,
    Matrix.diagonal_sub, Matrix.diagonal_mul_diagonal]
  rfl

/-- The first entry of a tuple differs from all the others. -/
def litFirstDistinct (m : ℕ) : I[.tensor (.letter true) (frameLetters m)] → ℂ :=
  fun p => if ∀ j, frameTuple p.2 j ≠ p.1 then 1 else 0

/-- The first-distinct indicator after one more step, entrywise. -/
theorem litFirstDistinct_step (m : ℕ) (p : I[.tensor (.letter true) (.tensor (.letter true) (frameLetters m))]) :
    (1 - if p.1 = p.2.1 then 1 else 0) * litFirstDistinct m (p.1, p.2.2) =
      if ∀ j, frameTupleSucc p.2 j ≠ p.1 then 1 else 0 := by
  obtain ⟨a, b, w⟩ := p
  change (1 - if a = b then (1 : ℂ) else 0) * (if ∀ j, frameTuple w j ≠ a then 1 else 0) =
    if ∀ j, (Fin.cons b (frameTuple w) : Fin (m + 1) → Fin k) j ≠ a then 1 else 0
  have e : (∀ j, (Fin.cons b (frameTuple w) : Fin (m + 1) → Fin k) j ≠ a) ↔
      b ≠ a ∧ ∀ j, frameTuple w j ≠ a := by
    rw [Fin.forall_fin_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
  by_cases h1 : a = b
  · subst h1
    have : ¬ (∀ j, (Fin.cons a (frameTuple w) : Fin (m + 1) → Fin k) j ≠ a) :=
      fun h => (e.mp h).1 rfl
    simp [this]
  · by_cases h2 : ∀ j, frameTuple w j ≠ a
    · have : ∀ j, (Fin.cons b (frameTuple w) : Fin (m + 1) → Fin k) j ≠ a :=
        e.mpr ⟨Ne.symm h1, h2⟩
      simp [this, h1, h2]
    · have : ¬ (∀ j, (Fin.cons b (frameTuple w) : Fin (m + 1) → Fin k) j ≠ a) :=
        fun h => h2 (e.mp h).2
      simp [this, h1, h2]

/-- **The test that the first entry differs from all the others is generated.** -/
theorem litFirstDistinct_mem : ∀ m : ℕ,
    diagonal (litFirstDistinct (k := k) m) ∈
      (Lit).homSpan (.tensor (.letter true) (frameLetters m)) (.tensor (.letter true) (frameLetters m))
  | 0 => by
    have e : diagonal (litFirstDistinct (k := k) 0) = 1 := by
      ext p q
      by_cases h : p = q
      · subst h
        simp [litFirstDistinct]
      · simp [diagonal_apply, Matrix.one_apply, h]
    exact (congrArg (fun X => X ∈ (Lit).homSpan (.tensor (.letter true) (frameLetters 0))
      (.tensor (.letter true) (frameLetters 0))) e).mpr ((Lit).one_mem _)
  | m + 1 => by
    have h := litDistinctStep_mem x₀ m (litFirstDistinct_mem m)
    have e : litDistinctStep m (diagonal (litFirstDistinct m)) =
        diagonal (fun p : I[.tensor (.letter true) (.tensor (.letter true) (frameLetters m))] =>
          if ∀ j, frameTupleSucc p.2 j ≠ p.1 then 1 else 0) := by
      rw [litDistinctStep_diagonal]
      congr 1
      funext p
      exact litFirstDistinct_step m p
    exact (congrArg (fun X => X ∈ (Lit).homSpan (.tensor (.letter true) (.tensor (.letter true) (frameLetters m)))
      (.tensor (.letter true) (.tensor (.letter true) (frameLetters m)))) e).mp h

/-- The injective tuples. -/
def litInjective (m : ℕ) : I[frameLetters m] → ℂ :=
  fun w => if Function.Injective (frameTuple w) then 1 else 0

/-- The injective tuples of length `m + 1`, read on `letter ⊗ frameLetters m`. -/
def litInjectiveSucc (m : ℕ) : I[.tensor (.letter true) (frameLetters m)] → ℂ :=
  fun p => if Function.Injective (frameTupleSucc p) then 1 else 0

/-- The indicator of injective tuples on `m + 1` letters as a product of distinctness steps. -/
theorem litInjectiveSucc_eq (m : ℕ) :
    diagonal (litInjectiveSucc (k := k) m) =
      diagonal (litFirstDistinct m) *
        ((1 : Matrix I[.letter true] I[.letter true] ℂ) ⊗ₖ diagonal (litInjective m)) := by
  rw [one_kronecker_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext ⟨a, w⟩
  change (if Function.Injective (Fin.cons a (frameTuple w) : Fin (m + 1) → Fin k) then (1 : ℂ) else 0) =
    (if ∀ j, frameTuple w j ≠ a then 1 else 0) * (if Function.Injective (frameTuple w) then 1 else 0)
  have e : Function.Injective (Fin.cons a (frameTuple w) : Fin (m + 1) → Fin k) ↔
      (∀ j, frameTuple w j ≠ a) ∧ Function.Injective (frameTuple w) := by
    rw [Fin.cons_injective_iff]
    simp only [Set.mem_range, not_exists]
  by_cases h1 : ∀ j, frameTuple w j ≠ a <;> by_cases h2 : Function.Injective (frameTuple w)
  · simp [e.mpr ⟨h1, h2⟩, h1, h2]
  · simp [show ¬ Function.Injective (Fin.cons a (frameTuple w) : Fin (m + 1) → Fin k) from
      fun h => h2 (e.mp h).2, h1, h2]
  · simp [show ¬ Function.Injective (Fin.cons a (frameTuple w) : Fin (m + 1) → Fin k) from
      fun h => h1 (e.mp h).1, h1, h2]
  · simp [show ¬ Function.Injective (Fin.cons a (frameTuple w) : Fin (m + 1) → Fin k) from
      fun h => h1 (e.mp h).1, h1, h2]

/-- **The projection onto the injective tuples is generated** (inclusion and exclusion of the slot
equalities). -/
theorem litInjective_mem : ∀ m : ℕ,
    diagonal (litInjective (k := k) m) ∈ (Lit).homSpan (frameLetters m) (frameLetters m)
  | 0 => by
    have e : diagonal (litInjective (k := k) 0) = 1 := by
      ext p q
      by_cases h : p = q
      · subst h
        simp [litInjective, Function.injective_of_subsingleton]
      · simp [diagonal_apply, Matrix.one_apply, h]
    exact (congrArg (fun X => X ∈ (Lit).homSpan (frameLetters 0) (frameLetters 0)) e).mpr
      ((Lit).one_mem _)
  | m + 1 => by
    have hD : ((1 : Matrix I[.letter true] I[.letter true] ℂ) ⊗ₖ diagonal (litInjective m)) ∈
        (Lit).homSpan (.tensor (.letter true) (frameLetters m)) (.tensor (.letter true) (frameLetters m)) :=
      (Lit).tensor_mem ((Lit).one_mem (.letter true)) (litInjective_mem m)
    have h1 := (Lit).comp_mem hD (litFirstDistinct_mem x₀ m)
    exact (congrArg (fun X => X ∈ (Lit).homSpan (.tensor (.letter true) (frameLetters m))
      (.tensor (.letter true) (frameLetters m))) (litInjectiveSucc_eq m)).mpr h1

/-- The indicator of injective tuples lies in the literal span. -/
theorem litInjectiveSucc_mem (m : ℕ) :
    diagonal (litInjectiveSucc (k := k) m) ∈
      (Lit).homSpan (.tensor (.letter true) (frameLetters m)) (.tensor (.letter true) (frameLetters m)) :=
  litInjective_mem x₀ (m + 1)

/-- The named point at the first slot. -/
def litFirstPoint (m : ℕ) : I[.tensor (.letter true) (frameLetters m)] → ℂ :=
  fun p => if p.1 = x₀ then 1 else 0

/-- The indicator that the first colour is the named point, as a literal map. -/
theorem litFirstPoint_eq (m : ℕ) :
    diagonal (litFirstPoint x₀ m) =
      (codeGenRead x₀ CodeGen.point * (codeGenRead x₀ CodeGen.point)ᴴ) ⊗ₖ
        (1 : Matrix I[frameLetters m] I[frameLetters m] ℂ) := by
  have e : codeGenRead x₀ CodeGen.point * (codeGenRead x₀ CodeGen.point)ᴴ =
      diagonal (fun a : Fin k => if a = x₀ then 1 else 0) := by
    ext a a'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, codeGenRead, Matrix.of_apply,
      Fintype.univ_unit, Finset.sum_singleton, diagonal_apply]
    by_cases h1 : a = x₀ <;> by_cases h2 : a' = x₀ <;> by_cases h3 : a = a' <;> simp_all
  rw [e, diagonal_kronecker_one]
  rfl

/-- **The selector of the named point at the first slot is generated.** -/
theorem litFirstPoint_mem (m : ℕ) :
    diagonal (litFirstPoint x₀ m) ∈
      (Lit).homSpan (.tensor (.letter true) (frameLetters m)) (.tensor (.letter true) (frameLetters m)) := by
  rw [litFirstPoint_eq]
  have h1 := given_mem (n := k) (t := codeGenRead x₀) CodeGen.point
  have h2 := (Lit).adjoint_mem h1
  have h3 := (Lit).comp_mem h2 h1
  exact (Lit).tensor_mem h3 ((Lit).one_mem _)

/-- **The pointed regular projection** on the frame of `m + 1` letters: the injective tuples with
first entry the named point. -/
def litFrameProj (m : ℕ) : I[.tensor (.letter true) (frameLetters m)] → ℂ :=
  fun p => if Function.Injective (frameTupleSucc p) ∧ p.1 = x₀ then 1 else 0

/-- The literal frame projection is the indicator of injective tuples with first colour the named
    point. -/
theorem litFrameProj_eq (m : ℕ) :
    diagonal (litFrameProj x₀ m) = diagonal (litInjectiveSucc m) * diagonal (litFirstPoint x₀ m) := by
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext p
  simp only [litFrameProj, litInjectiveSucc, litFirstPoint]
  by_cases h1 : Function.Injective (frameTupleSucc p) <;> by_cases h2 : p.1 = x₀ <;> simp [h1, h2]

/-- **The pointed regular projection is generated.** -/
theorem litFrameProj_mem (m : ℕ) :
    diagonal (litFrameProj x₀ m) ∈
      (Lit).homSpan (.tensor (.letter true) (frameLetters m)) (.tensor (.letter true) (frameLetters m)) := by
  rw [litFrameProj_eq]
  exact (Lit).comp_mem (litFirstPoint_mem x₀ m) (litInjectiveSucc_mem x₀ m)

/-- The literal frame projection is idempotent. -/
theorem litFrameProj_idem (m : ℕ) :
    diagonal (litFrameProj x₀ m) * diagonal (litFrameProj x₀ m) = diagonal (litFrameProj x₀ m) := by
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext w
  simp only [litFrameProj]
  split_ifs <;> simp

/-- The literal frame projection is self-adjoint. -/
theorem litFrameProj_adjoint (m : ℕ) :
    (diagonal (litFrameProj x₀ m))ᴴ = diagonal (litFrameProj x₀ m) := by
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  funext w
  simp only [litFrameProj, Pi.star_apply]
  split_ifs <;> simp

/-- The constant column of ones on the frame word: the tensor power of the unit of the code. -/
def litOnes : (m : ℕ) → Matrix I[frameLetters m] Unit ℂ
  | 0 => (1 : Matrix Unit Unit ℂ)
  | m + 1 => (codeGenRead x₀ CodeGen.unit ⊗ₖ litOnes m) *
      (ofEquiv (Equiv.uniqueProd I[.empty] Unit))ᴴ

/-- **The constant column is generated.** -/
theorem litOnes_mem : ∀ m : ℕ, litOnes x₀ m ∈ (Lit).homSpan .empty (frameLetters m)
  | 0 => by
    show (1 : Matrix Unit Unit ℂ) ∈ (Lit).homSpan .empty .empty
    exact (Lit).one_mem .empty
  | m + 1 => by
    show (codeGenRead x₀ CodeGen.unit ⊗ₖ litOnes x₀ m) * (ofEquiv (Equiv.uniqueProd I[.empty] Unit))ᴴ ∈
      (Lit).homSpan .empty (.tensor (.letter true) (frameLetters m))
    have h1 := given_mem (n := k) (t := codeGenRead x₀) CodeGen.unit
    have h2 := (Lit).tensor_mem h1 (litOnes_mem m)
    have h3 := (Lit).adjoint_mem ((Lit).unitL_mem .empty)
    exact (Lit).comp_mem h3 h2

/-- Every entry of the all-ones vector `litOnes` is `1`. -/
theorem litOnes_apply : ∀ (m : ℕ) (w : I[frameLetters m]), litOnes x₀ m w () = 1
  | 0, w => rfl
  | m + 1, ⟨a, w⟩ => by
    show ((codeGenRead x₀ CodeGen.unit ⊗ₖ litOnes x₀ m) *
      (ofEquiv (Equiv.uniqueProd I[.empty] Unit))ᴴ) ((a, w) : I[.tensor (.letter true) (frameLetters m)]) () = 1
    rw [Matrix.mul_apply, Finset.sum_eq_single ((), ())]
    · simp only [Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, ofEquiv_apply, codeGenRead,
        Matrix.of_apply, litOnes_apply m w]
      simp
    · intro b _ hb
      exact absurd (Subsingleton.elim b ((), ())) hb
    · simp

/-- The constant column on `letter ⊗ frameLetters m`. -/
def litOnesSucc (m : ℕ) : Matrix I[.tensor (.letter true) (frameLetters m)] Unit ℂ := litOnes x₀ (m + 1)

/-- The all-ones vector on `m + 1` letters lies in the literal span. -/
theorem litOnesSucc_mem (m : ℕ) :
    litOnesSucc x₀ m ∈ (Lit).homSpan .empty (.tensor (.letter true) (frameLetters m)) :=
  litOnes_mem x₀ (m + 1)

/-- Every entry of the all-ones vector `litOnesSucc` is `1`. -/
theorem litOnesSucc_apply (m : ℕ) (p : I[.tensor (.letter true) (frameLetters m)]) :
    litOnesSucc x₀ m p () = 1 :=
  litOnes_apply x₀ (m + 1) p

/-- **The unit of the pointed regular part**: the indicator of the pointed injective tuples. -/
def litFrameUnit (m : ℕ) : Matrix I[.tensor (.letter true) (frameLetters m)] Unit ℂ :=
  Matrix.of fun p _ => litFrameProj x₀ m p

/-- The literal frame unit is the frame projection applied to the all-ones vector. -/
theorem litFrameUnit_eq (m : ℕ) :
    litFrameUnit x₀ m = diagonal (litFrameProj x₀ m) * litOnesSucc x₀ m := by
  ext p u
  rw [Matrix.mul_apply, Finset.sum_eq_single p (fun b _ hb => by simp [diagonal_apply, Ne.symm hb])
    (by simp)]
  rw [diagonal_apply_eq, litOnesSucc_apply, mul_one]
  rfl

/-- The literal frame unit lies in the span of the literal morphisms. -/
theorem litFrameUnit_mem (m : ℕ) :
    litFrameUnit x₀ m ∈ (Lit).homSpan .empty (.tensor (.letter true) (frameLetters m)) :=
  (congrArg (fun X => X ∈ (Lit).homSpan .empty (.tensor (.letter true) (frameLetters m)))
    (litFrameUnit_eq x₀ m)).mpr ((Lit).comp_mem (litOnesSucc_mem x₀ m) (litFrameProj_mem x₀ m))

/-- The literal frame projection fixes the literal frame unit. -/
theorem litFrameProj_mul_unit (m : ℕ) :
    diagonal (litFrameProj x₀ m) * litFrameUnit x₀ m = litFrameUnit x₀ m := by
  ext p u
  rw [Matrix.mul_apply, Finset.sum_eq_single p (fun b _ hb => by simp [diagonal_apply, Ne.symm hb])
    (by simp)]
  rw [diagonal_apply_eq]
  change litFrameProj x₀ m p * litFrameProj x₀ m p = litFrameProj x₀ m p
  simp only [litFrameProj]
  split_ifs <;> simp

/-- The pointed injective tuples. -/
abbrev PointedInjective (m : ℕ) : Type :=
  {u : Fin (m + 1) → Fin k // Function.Injective u ∧ u 0 = x₀}

/-- A pointed injective tuple is the named point followed by an embedding into the other points. -/
def pointedInjectiveEquiv (m : ℕ) : PointedInjective x₀ m ≃ (Fin m ↪ {y : Fin k // y ≠ x₀}) where
  toFun u := ⟨fun j => ⟨u.1 j.succ, fun h => Fin.succ_ne_zero j (u.2.1 (h.trans u.2.2.symm))⟩,
    fun i j h => Fin.succ_injective _ (u.2.1 (congrArg Subtype.val h))⟩
  invFun f := ⟨Fin.cons x₀ (fun j => (f j).1), by
      rw [Fin.cons_injective_iff]
      refine ⟨?_, fun i j h => f.injective (Subtype.ext h)⟩
      rintro ⟨j, hj⟩
      exact (f j).2 hj, rfl⟩
  left_inv u := by
    apply Subtype.ext
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · exact u.2.2.symm
    · rfl
  right_inv f := by
    ext j
    rfl

/-- There are `(k - 1)(k - 2)…(k - m)` pointed injective tuples of length `m`. -/
theorem card_pointedInjective (m : ℕ) :
    Fintype.card (PointedInjective x₀ m) = (k - 1).descFactorial m := by
  rw [Fintype.card_congr (pointedInjectiveEquiv x₀ m), Fintype.card_embedding_eq, Fintype.card_fin]
  congr 1
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]

/-- The pointed tuple of a coordinate of `letter ⊗ frameLetters m`. -/
def frameTupleEquiv (m : ℕ) : I[.tensor (.letter true) (frameLetters m)] ≃ (Fin (m + 1) → Fin k) :=
  frameLettersEquiv k (m + 1)

/-- The trace of the literal frame projection is the falling factorial `(k - 1)(k - 2)…(k - m)`. -/
theorem sum_litFrameProj (m : ℕ) :
    ∑ p, litFrameProj x₀ m p = ((k - 1).descFactorial m : ℂ) := by
  calc ∑ p, litFrameProj x₀ m p
      = ∑ u : Fin (m + 1) → Fin k, (if Function.Injective u ∧ u 0 = x₀ then (1 : ℂ) else 0) :=
        Fintype.sum_equiv (frameTupleEquiv m) _ _ (fun p => rfl)
    _ = (Fintype.card (PointedInjective x₀ m) : ℂ) := by
        rw [Finset.sum_boole, Fintype.card_subtype]
    _ = ((k - 1).descFactorial m : ℂ) := by rw [card_pointedInjective]

/-- **The squared norm of the unit of the pointed regular part** is the number of pointed injective
tuples. -/
theorem litFrameUnit_norm (m : ℕ) :
    ∑ p, star (litFrameUnit x₀ m p ()) * litFrameUnit x₀ m p () = ((k - 1).descFactorial m : ℂ) := by
  rw [← sum_litFrameProj x₀ m]
  refine Finset.sum_congr rfl fun p _ => ?_
  change star (litFrameProj x₀ m p) * litFrameProj x₀ m p = litFrameProj x₀ m p
  simp only [litFrameProj]
  split_ifs <;> simp

end Literal

end CodeOpeningCoordinates

end SymPlGH.Evaluation.Frames
