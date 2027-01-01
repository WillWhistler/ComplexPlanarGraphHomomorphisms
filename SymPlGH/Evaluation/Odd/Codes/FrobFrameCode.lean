module

public import SymPlGH.Evaluation.Odd.Codes.FrobOpenedFrame

/-!
# The frame algebra of the codes (Section 13)

Lemma 13.19 (the full frame `A` has `n_s` slots of each sort and multiplies slotwise, using the symmetries to
interleave the factors; in coordinates it is the function algebra on all tuples `u`, with orthonormal point
indicators, a special dagger Frobenius algebra).

In the code diagrams of a family of Frobenius codes with coordinates `C`, on any word:

* the crossing of the letter after a word to the front of the word (`crossBack`), read as the move of its entry
  (`read_crossBack`);
* the units of the letters of a word (`wordUnit`) and the slotwise product of two copies of a word, the crossings
  interleaving the factors (`wordMul`), read as the constant column and as COPY on the points (`read_wordUnit`,
  `read_wordMul`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_apply)
open SymPlGH.Record.Direct (copyProduct unitColumn)
open scoped Matrix Kronecker

/-! ### The move of an entry to the front -/

section Moves

variable {σ : Type} (X : σ → Type)

/-- The move of the entry after a word to the front of the word. -/
def moveBack (c : σ) : ∀ w rest : List σ, wordOf X (w ++ c :: rest) ≃ wordOf X (c :: (w ++ rest))
  | [], _ => Equiv.refl _
  | b :: w, rest => ((Equiv.refl (X b)).prodCongr (moveBack c w rest)).trans (swapFirst X b c (w ++ rest))

/-- The parts of a point with an entry after a word, through the move of the entry to the front. -/
theorem wordAppend_moveBack (c : σ) : ∀ (w rest : List σ) (x : wordOf X (w ++ c :: rest)),
    (wordAppend X w (c :: rest) x).1 = (wordAppend X w rest (moveBack X c w rest x).2).1 ∧
      (wordAppend X w (c :: rest) x).2 =
        ((moveBack X c w rest x).1, (wordAppend X w rest (moveBack X c w rest x).2).2)
  | [], _, _ => ⟨rfl, rfl⟩
  | _ :: w, rest, x => by
      obtain ⟨h1, h2⟩ := wordAppend_moveBack c w rest x.2
      exact ⟨congrArg (Prod.mk x.1) h1, h2⟩

end Moves

/-- COPY on a product is the product of the COPYs of the factors. -/
theorem copyProduct_prod_apply {A B : Type} [DecidableEq A] [DecidableEq B] (z : A × B) (a b : A) (p q : B) :
    copyProduct (A × B) z ((a, p), (b, q)) = copyProduct A z.1 (a, b) * copyProduct B z.2 (p, q) := by
  obtain ⟨z₁, z₂⟩ := z
  simp only [copyProduct, Prod.mk.injEq]
  by_cases ha : a = z₁ <;> by_cases hb : b = z₁ <;> by_cases hp : p = z₂ <;> by_cases hq : q = z₂ <;>
    simp [ha, hb, hp, hq]

/-! ### Word algebras on the pairs of points -/

section WordAlgebra

variable {σ : Type} {X : σ → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)] {w : List σ}

/-- The product of an algebra on a word, on the pairs of points. -/
abbrev wordPairMul (m : Matrix (wordOf X w) (wordOf X (w ++ w)) ℂ) : Matrix (wordOf X w) (wordOf X w × wordOf X w) ℂ :=
  m.submatrix id (wordAppend X w w).symm

/-- The pair multiplication form is injective. -/
theorem wordPairMul_injective : Function.Injective (wordPairMul (X := X) (w := w)) := fun a b h => by
  ext z x
  have e := congrFun (congrFun h z) (wordAppend X w w x)
  simpa using e

variable (X) in
/-- The cast along reversed `u ++ [] = u` is the inverse nil unitor. -/
theorem equivCast_nil_symm (u : List σ) :
    Equiv.cast (congrArg (wordOf X) (List.append_nil u).symm) = (wordNil X u).symm := by
  rw [← equivCast_nil]
  exact Equiv.ext fun _ => rfl

variable (X) in
/-- The cast along reversed associativity of concatenation is the inverse word associator. -/
theorem equivCast_assoc_symm (u v x : List σ) :
    Equiv.cast (congrArg (wordOf X) (List.append_assoc u v x).symm) = (wordAssoc X u v x).symm := by
  rw [← equivCast_assoc]
  exact Equiv.ext fun _ => rfl

variable (X w) in
/-- The points of three copies of a word, the first two copies appended. -/
def tripleL : wordOf X w × (wordOf X w × wordOf X w) ≃ wordOf X (w ++ w ++ w) :=
  (Equiv.prodAssoc _ _ _).symm.trans
    (((wordAppend X w w).symm.prodCongr (Equiv.refl _)).trans (wordAppend X (w ++ w) w).symm)

variable (X w) in
/-- The points of three copies of a word, the last two copies appended. -/
def tripleR : wordOf X w × (wordOf X w × wordOf X w) ≃ wordOf X (w ++ (w ++ w)) :=
  ((Equiv.refl _).prodCongr (wordAppend X w w).symm).trans (wordAppend X w (w ++ w)).symm

/-- The left triple equivalence followed by the word associator is the right triple equivalence. -/
theorem tripleL_trans_wordAssoc : (tripleL X w).trans (wordAssoc X w w w) = tripleR X w := by
  refine Equiv.ext fun t => (wordAppend X w (w ++ w)).injective ?_
  obtain ⟨h1, h2, h3⟩ := wordAppend_assoc X w w w (tripleL X w t)
  have e : wordAppend X (w ++ w) w (tripleL X w t) = ((wordAppend X w w).symm (t.1, t.2.1), t.2.2) := by
    simp [tripleL]
  have e' : wordAppend X w (w ++ w) (tripleR X w t) = (t.1, (wordAppend X w w).symm t.2) := by
    simp only [tripleR, Equiv.trans_apply, Equiv.apply_symm_apply]
    rfl
  simp only [e, Equiv.apply_symm_apply] at h1 h2 h3
  rw [Equiv.trans_apply, e']
  refine Prod.ext h1.symm ((wordAppend X w w).injective ?_)
  rw [Equiv.apply_symm_apply]
  exact Prod.ext h2.symm h3.symm

/-- The pair multiplication after inserting a left unit is `m` after the word Kronecker product
    with the unit. -/
theorem wordPairMul_mul_insertLeftUnit (m : Matrix (wordOf X w) (wordOf X (w ++ w)) ℂ)
    (η : Matrix (wordOf X w) (wordOf X []) ℂ) :
    wordPairMul m * insertLeftUnit η = m * wordKron η (1 : Matrix (wordOf X w) (wordOf X w) ℂ) := by
  have h : insertLeftUnit η =
      (wordKron η (1 : Matrix (wordOf X w) (wordOf X w) ℂ)).submatrix (wordAppend X w w).symm id := by
    ext ⟨a, b⟩ i
    simp only [insertLeftUnit, wordKron, submatrix_apply, Equiv.apply_symm_apply, id]
    rfl
  rw [h, wordPairMul, submatrix_mul_equiv, submatrix_id_id]

/-- The pair multiplication after inserting a right unit is `m` after the word Kronecker product
    with the unit, reindexed by the nil equivalence. -/
theorem wordPairMul_mul_insertRightUnit (m : Matrix (wordOf X w) (wordOf X (w ++ w)) ℂ)
    (η : Matrix (wordOf X w) (wordOf X []) ℂ) :
    wordPairMul m * insertRightUnit η =
      (m * wordKron (1 : Matrix (wordOf X w) (wordOf X w) ℂ) η).submatrix id (wordNil X w).symm := by
  have h : insertRightUnit η = (wordKron (1 : Matrix (wordOf X w) (wordOf X w) ℂ) η).submatrix
      (wordAppend X w w).symm (wordNil X w).symm := by
    ext ⟨a, b⟩ i
    have e : wordAppend X w [] ((wordNil X w).symm i) = (i, ()) :=
      Prod.ext ((wordAppend_nil X w _).trans ((wordNil X w).apply_symm_apply i)) rfl
    simp only [insertRightUnit, wordKron, submatrix_apply, Equiv.apply_symm_apply, id, e]
    rfl
  rw [h, wordPairMul, submatrix_mul_equiv]

/-- Multiplying the first pair of the pair multiplication, as a reindexed word Kronecker product. -/
theorem multiplyFirstPair_wordPairMul (m : Matrix (wordOf X w) (wordOf X (w ++ w)) ℂ) :
    multiplyFirstPair (wordPairMul m) =
      (wordKron m (1 : Matrix (wordOf X w) (wordOf X w) ℂ)).submatrix (wordAppend X w w).symm (tripleL X w) := by
  ext ⟨y₁, y₂⟩ ⟨a, b, c⟩
  simp [multiplyFirstPair, wordKron, tripleL]

/-- `1 ⊗ₖ` the pair multiplication, as a reindexed word Kronecker product. -/
theorem one_kronecker_wordPairMul (m : Matrix (wordOf X w) (wordOf X (w ++ w)) ℂ) :
    (1 : Matrix (wordOf X w) (wordOf X w) ℂ) ⊗ₖ wordPairMul m =
      (wordKron (1 : Matrix (wordOf X w) (wordOf X w) ℂ) m).submatrix (wordAppend X w w).symm (tripleR X w) := by
  ext ⟨y₁, y₂⟩ ⟨a, b, c⟩
  simp [wordKron, tripleR]

/-- The pair multiplication times multiplying the first pair is `m * wordKron m 1`, reindexed by
    the left triple equivalence. -/
theorem wordPairMul_mul_multiplyFirstPair (m : Matrix (wordOf X w) (wordOf X (w ++ w)) ℂ) :
    wordPairMul m * multiplyFirstPair (wordPairMul m) =
      (m * wordKron m (1 : Matrix (wordOf X w) (wordOf X w) ℂ)).submatrix id (tripleL X w) := by
  rw [multiplyFirstPair_wordPairMul, wordPairMul, submatrix_mul_equiv]

/-- The pair multiplication times `1 ⊗ₖ` the pair multiplication is `m * wordKron 1 m`, reindexed
    by the right triple equivalence. -/
theorem wordPairMul_mul_one_kronecker (m : Matrix (wordOf X w) (wordOf X (w ++ w)) ℂ) :
    wordPairMul m * ((1 : Matrix (wordOf X w) (wordOf X w) ℂ) ⊗ₖ wordPairMul m) =
      (m * wordKron (1 : Matrix (wordOf X w) (wordOf X w) ℂ) m).submatrix id (tripleR X w) := by
  rw [one_kronecker_wordPairMul, wordPairMul, submatrix_mul_equiv]

/-- The Gram of the pair multiplication form is `m mᴴ`. -/
theorem wordPairMul_mul_conjTranspose (m : Matrix (wordOf X w) (wordOf X (w ++ w)) ℂ) :
    wordPairMul m * (wordPairMul m)ᴴ = m * mᴴ := by
  rw [wordPairMul, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_id_id]

/-- The Gram matrix of a pair multiplication, reindexed by the word append equivalence. -/
theorem conjTranspose_wordPairMul_mul (m : Matrix (wordOf X w) (wordOf X (w ++ w)) ℂ) :
    (wordPairMul m)ᴴ * wordPairMul m = (mᴴ * m).submatrix (wordAppend X w w).symm (wordAppend X w w).symm := by
  rw [wordPairMul, conjTranspose_submatrix]
  exact (submatrix_mul _ _ _ id _ Function.bijective_id).symm

/-- Multiplying the first pair of the pair multiplication times the adjoint of `1 ⊗ₖ` the pair
    multiplication is the reindexed product of `wordKron m 1` and the reassociated `wordKron 1 mᴴ`. -/
theorem multiplyFirstPair_mul_conjTranspose (m : Matrix (wordOf X w) (wordOf X (w ++ w)) ℂ) :
    multiplyFirstPair (wordPairMul m) * ((1 : Matrix (wordOf X w) (wordOf X w) ℂ) ⊗ₖ wordPairMul m)ᴴ =
      (wordKron m (1 : Matrix (wordOf X w) (wordOf X w) ℂ) *
        (wordKron (1 : Matrix (wordOf X w) (wordOf X w) ℂ) mᴴ).submatrix (wordAssoc X w w w) id).submatrix
          (wordAppend X w w).symm (wordAppend X w w).symm := by
  have h : (wordKron (1 : Matrix (wordOf X w) (wordOf X w) ℂ) mᴴ).submatrix (tripleR X w) (wordAppend X w w).symm =
      ((wordKron (1 : Matrix (wordOf X w) (wordOf X w) ℂ) mᴴ).submatrix (wordAssoc X w w w) id).submatrix
        (tripleL X w) (wordAppend X w w).symm := by
    rw [← tripleL_trans_wordAssoc]
    rfl
  rw [multiplyFirstPair_wordPairMul, one_kronecker_wordPairMul, conjTranspose_submatrix, wordKron_conjTranspose,
    conjTranspose_one, h, submatrix_mul_equiv]

/-- The word Kronecker product of identities is the identity. -/
theorem wordKron_one_one {v v' : List σ} :
    wordKron (1 : Matrix (wordOf X v) (wordOf X v) ℂ) (1 : Matrix (wordOf X v') (wordOf X v') ℂ) = 1 := by
  rw [wordKron, one_kronecker_one, submatrix_one_equiv]

/-- **The identities of the legs of the Frobenius law are absorbed** by a product absorbing a self-adjoint idempotent
`ι` on both inputs. -/
theorem wordKron_frob_absorb (m : Matrix (wordOf X w) (wordOf X (w ++ w)) ℂ) (ι : Matrix (wordOf X w) (wordOf X w) ℂ)
    (hι : ι * ι = ι) (hιh : ιᴴ = ι) (hm : m * wordKron ι ι = m) :
    wordKron m ι * (wordKron ι mᴴ).submatrix (wordAssoc X w w w) id =
      wordKron m (1 : Matrix (wordOf X w) (wordOf X w) ℂ) *
        (wordKron (1 : Matrix (wordOf X w) (wordOf X w) ℂ) mᴴ).submatrix (wordAssoc X w w w) id := by
  have hmι1 : m * wordKron ι (1 : Matrix (wordOf X w) (wordOf X w) ℂ) = m := by
    rw [← hm, Matrix.mul_assoc, wordKron_mul, hι, Matrix.mul_one]
  have hm1ι : m * wordKron (1 : Matrix (wordOf X w) (wordOf X w) ℂ) ι = m := by
    rw [← hm, Matrix.mul_assoc, wordKron_mul, hι, Matrix.mul_one]
  have hm1h : wordKron (1 : Matrix (wordOf X w) (wordOf X w) ℂ) ι * mᴴ = mᴴ := by
    have h' := congrArg conjTranspose hm1ι
    rwa [conjTranspose_mul, wordKron_conjTranspose, conjTranspose_one, hιh] at h'
  have e1 : wordKron ι mᴴ = wordKron ι (wordKron (1 : Matrix (wordOf X w) (wordOf X w) ℂ)
      (1 : Matrix (wordOf X w) (wordOf X w) ℂ)) * wordKron (1 : Matrix (wordOf X w) (wordOf X w) ℂ) mᴴ := by
    rw [wordKron_one_one, wordKron_mul, Matrix.mul_one, Matrix.one_mul]
  have e2 : (wordKron ι (wordKron (1 : Matrix (wordOf X w) (wordOf X w) ℂ)
      (1 : Matrix (wordOf X w) (wordOf X w) ℂ))).submatrix (wordAssoc X w w w) (wordAssoc X w w w) =
      wordKron (wordKron ι (1 : Matrix (wordOf X w) (wordOf X w) ℂ)) (1 : Matrix (wordOf X w) (wordOf X w) ℂ) :=
    (wordKron_assoc _ _ _).symm
  have e3 : wordKron m ι * wordKron (wordKron ι (1 : Matrix (wordOf X w) (wordOf X w) ℂ))
      (1 : Matrix (wordOf X w) (wordOf X w) ℂ) = wordKron m ι := by
    rw [wordKron_mul, hmι1, Matrix.mul_one]
  have e4 : wordKron m ι = wordKron m (1 : Matrix (wordOf X w) (wordOf X w) ℂ) *
      wordKron (1 : Matrix (wordOf X (w ++ w)) (wordOf X (w ++ w)) ℂ) ι := by
    rw [wordKron_mul, Matrix.mul_one, Matrix.one_mul]
  have e5 : (wordKron (wordKron (1 : Matrix (wordOf X w) (wordOf X w) ℂ) (1 : Matrix (wordOf X w) (wordOf X w) ℂ))
      ι) = (wordKron (1 : Matrix (wordOf X w) (wordOf X w) ℂ)
        (wordKron (1 : Matrix (wordOf X w) (wordOf X w) ℂ) ι)).submatrix
        (wordAssoc X w w w) (wordAssoc X w w w) := wordKron_assoc _ _ _
  have e6 : wordKron (1 : Matrix (wordOf X (w ++ w)) (wordOf X (w ++ w)) ℂ) ι *
      (wordKron (1 : Matrix (wordOf X w) (wordOf X w) ℂ) mᴴ).submatrix (wordAssoc X w w w) id =
      (wordKron (1 : Matrix (wordOf X w) (wordOf X w) ℂ) mᴴ).submatrix (wordAssoc X w w w) id := by
    rw [← wordKron_one_one, e5, submatrix_mul_equiv, wordKron_mul, Matrix.mul_one, hm1h]
  rw [e1, ← submatrix_mul_equiv _ _ (wordAssoc X w w w) (wordAssoc X w w w) id, e2, ← Matrix.mul_assoc, e3, e4,
    Matrix.mul_assoc, e6]

/-- The Kronecker product on a word equals the word Kronecker product, reindexed. -/
theorem kronecker_eq_wordKron (A B : Matrix (wordOf X w) (wordOf X w) ℂ) :
    A ⊗ₖ B = (wordKron A B).submatrix (wordAppend X w w).symm (wordAppend X w w).symm := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [wordKron]

/-- A pair multiplication times a Kronecker product is the pair multiplication of the word
    Kronecker product. -/
theorem wordPairMul_mul_kronecker (m : Matrix (wordOf X w) (wordOf X (w ++ w)) ℂ)
    (A B : Matrix (wordOf X w) (wordOf X w) ℂ) : wordPairMul m * (A ⊗ₖ B) = wordPairMul (m * wordKron A B) := by
  rw [kronecker_eq_wordKron, wordPairMul, submatrix_mul_equiv]

/-- **The laws of a special dagger Frobenius algebra on a word**, with its support `p`, its product `m` on the appended
word, its unit `η` on the empty word, and the identity `ι` of the word, absorbed by the product. -/
structure WordFrob (w : List σ) (ι p : Matrix (wordOf X w) (wordOf X w) ℂ)
    (m : Matrix (wordOf X w) (wordOf X (w ++ w)) ℂ) (η : Matrix (wordOf X w) (wordOf X []) ℂ) : Prop where
  ι_idem : ι * ι = ι
  ι_adj : ιᴴ = ι
  absorb : m * wordKron ι ι = m
  idem : p * p = p
  adj : pᴴ = p
  output : p * m = m
  left_input : m * wordKron p ι = m
  right_input : m * wordKron ι p = m
  unitSupport : p * η = η
  leftUnit : m * wordKron η ι = p
  rightUnit : (m * wordKron ι η).submatrix id (wordNil X w).symm = p
  assoc : m * wordKron m ι = (m * wordKron ι m).submatrix id (wordAssoc X w w w)
  special : m * mᴴ = p
  frobenius : mᴴ * m = wordKron m ι * (wordKron ι mᴴ).submatrix (wordAssoc X w w w) id

namespace WordFrob

variable {ι p : Matrix (wordOf X w) (wordOf X w) ℂ} {m : Matrix (wordOf X w) (wordOf X (w ++ w)) ℂ}
  {η : Matrix (wordOf X w) (wordOf X []) ℂ} (h : WordFrob w ι p m η)
include h

/-- A multiplication fixing `ι` absorbs it in the second factor of a word Kronecker product. -/
theorem mul_wordKron_right {x : List σ} (A : Matrix (wordOf X w) (wordOf X x) ℂ) :
    m * wordKron A ι = m * wordKron A (1 : Matrix (wordOf X w) (wordOf X w) ℂ) := by
  rw [← h.absorb, Matrix.mul_assoc, Matrix.mul_assoc, wordKron_mul, wordKron_mul, h.ι_idem, Matrix.mul_one]

/-- A multiplication fixing `ι` absorbs it in the first factor of a word Kronecker product. -/
theorem mul_wordKron_left {x : List σ} (A : Matrix (wordOf X w) (wordOf X x) ℂ) :
    m * wordKron ι A = m * wordKron (1 : Matrix (wordOf X w) (wordOf X w) ℂ) A := by
  rw [← h.absorb, Matrix.mul_assoc, Matrix.mul_assoc, wordKron_mul, wordKron_mul, h.ι_idem, Matrix.mul_one]

/-- The projection fixes the frame multiplication on its output. -/
theorem output_k : p * wordPairMul m = wordPairMul m := by
  rw [show p * wordPairMul m = wordPairMul (p * m) from rfl, h.output]

/-- The frame multiplication absorbs the projection on its first input. -/
theorem leftInput_k : wordPairMul m * (p ⊗ₖ (1 : Matrix (wordOf X w) (wordOf X w) ℂ)) = wordPairMul m := by
  rw [wordPairMul_mul_kronecker, ← h.mul_wordKron_right, h.left_input]

/-- The frame multiplication absorbs the projection on its second input. -/
theorem rightInput_k : wordPairMul m * ((1 : Matrix (wordOf X w) (wordOf X w) ℂ) ⊗ₖ p) = wordPairMul m := by
  rw [wordPairMul_mul_kronecker, ← h.mul_wordKron_left, h.right_input]

/-- The frame unit is a left unit. -/
theorem leftUnit_k : wordPairMul m * insertLeftUnit η = p := by
  rw [wordPairMul_mul_insertLeftUnit, ← h.mul_wordKron_right, h.leftUnit]

/-- The frame unit is a right unit. -/
theorem rightUnit_k : wordPairMul m * insertRightUnit η = p := by
  rw [wordPairMul_mul_insertRightUnit, ← h.mul_wordKron_left, h.rightUnit]

/-- The frame multiplication is associative. -/
theorem assoc_k : wordPairMul m * multiplyFirstPair (wordPairMul m) =
    wordPairMul m * ((1 : Matrix (wordOf X w) (wordOf X w) ℂ) ⊗ₖ wordPairMul m) := by
  rw [wordPairMul_mul_multiplyFirstPair, wordPairMul_mul_one_kronecker, ← h.mul_wordKron_right, ← h.mul_wordKron_left,
    h.assoc, ← tripleL_trans_wordAssoc]
  rfl

/-- The frame algebra is special. -/
theorem special_k : wordPairMul m * (wordPairMul m)ᴴ = p := by
  rw [wordPairMul_mul_conjTranspose, h.special]

/-- The frame algebra satisfies the Frobenius law. -/
theorem frobenius_k : (wordPairMul m)ᴴ * wordPairMul m =
    multiplyFirstPair (wordPairMul m) * ((1 : Matrix (wordOf X w) (wordOf X w) ℂ) ⊗ₖ wordPairMul m)ᴴ := by
  rw [conjTranspose_wordPairMul_mul, multiplyFirstPair_mul_conjTranspose, h.frobenius,
    wordKron_frob_absorb m ι h.ι_idem h.ι_adj h.absorb]

/-- **The code of a special dagger Frobenius algebra on a word**: its support, its product on the pairs of points and
its unit satisfy the matrix laws of a code of Section 13. -/
def toFrobCode : FrobCode where
  H := wordOf X w
  P := p
  m := wordPairMul m
  η := η
  idem := h.idem
  adj := h.adj
  supp := ⟨h.output_k, h.leftInput_k, h.rightInput_k, h.unitSupport, h.leftUnit_k, h.rightUnit_k, h.assoc_k⟩
  frob := ⟨h.leftUnit_k, h.rightUnit_k, h.assoc_k, h.special_k, h.frobenius_k⟩

end WordFrob

/-- **The laws of an algebra on a word from its matrix laws on the pairs of points**, at the identity matrix. -/
theorem WordFrob.of_kron {p : Matrix (wordOf X w) (wordOf X w) ℂ} {m : Matrix (wordOf X w) (wordOf X (w ++ w)) ℂ}
    {η : Matrix (wordOf X w) (wordOf X []) ℂ} (hi : p * p = p) (ha : pᴴ = p)
    (hs : SupportedUnitalProduct p (wordPairMul m) η)
    (hf : SpecialDaggerFrobeniusMatrix (wordPairMul m) η p) : WordFrob w 1 p m η where
  ι_idem := Matrix.mul_one 1
  ι_adj := conjTranspose_one
  absorb := by rw [wordKron_one_one, Matrix.mul_one]
  idem := hi
  adj := ha
  output := wordPairMul_injective (show wordPairMul (p * m) = wordPairMul m from hs.output)
  left_input := wordPairMul_injective ((wordPairMul_mul_kronecker m p 1).symm.trans hs.left_input)
  right_input := wordPairMul_injective ((wordPairMul_mul_kronecker m 1 p).symm.trans hs.right_input)
  unitSupport := hs.unitSupport
  leftUnit := (wordPairMul_mul_insertLeftUnit m η).symm.trans hs.leftUnit
  rightUnit := (wordPairMul_mul_insertRightUnit m η).symm.trans hs.rightUnit
  assoc := by
    have e := hs.assoc
    rw [wordPairMul_mul_multiplyFirstPair, wordPairMul_mul_one_kronecker, ← tripleL_trans_wordAssoc] at e
    ext z x
    have e' := congrFun (congrFun e z) ((tripleL X w).symm x)
    simpa using e'
  special := (wordPairMul_mul_conjTranspose m).symm.trans hf.special
  frobenius := by
    have e := hf.frobenius
    rw [conjTranspose_wordPairMul_mul, multiplyFirstPair_mul_conjTranspose] at e
    ext a b
    have e' := congrFun (congrFun e ((wordAppend X w w) a)) ((wordAppend X w w) b)
    simpa using e'

end WordAlgebra

namespace FrobCodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} (C : F.Coords)

/-! ### The units, the crossing back and the slotwise product -/

section Frame

variable (F)

/-- **The crossing of the letter after a word to the front of the word**: the crossings of the letter with the
letters of the word, from the last to the first. -/
def crossBack (c : σ) : ∀ w rest : List σ, (⟨w ++ c :: rest⟩ : F.Diag) ⟶ ⟨c :: (w ++ rest)⟩
  | [], _ => 𝟙 _
  | b :: w, rest => F.onRest b (crossBack c w rest) ≫ F.onFirstTwo (w ++ rest) (F.sym b c)

/-- The unit of a code before a map of words. -/
def unitFront (c : σ) {v v' : List σ} (g : (⟨v⟩ : F.Diag) ⟶ ⟨v'⟩) : (⟨v⟩ : F.Diag) ⟶ ⟨c :: v'⟩ :=
  F.unit c ⊗ₘ g

/-- The product of a code on the first two letters beside a map of the later letters. -/
def mulFront (c : σ) {v v' : List σ} (g : (⟨v⟩ : F.Diag) ⟶ ⟨v'⟩) : (⟨c :: c :: v⟩ : F.Diag) ⟶ ⟨c :: v'⟩ :=
  F.mul c ⊗ₘ g

/-- **The units of the letters of a word.** -/
def wordUnit : ∀ w : List σ, (⟨[]⟩ : F.Diag) ⟶ ⟨w⟩
  | [] => 𝟙 _
  | c :: w => F.unitFront c (wordUnit w)

/-- **The slotwise product of two copies of a word** (Section 13; the factors are interleaved by the
symmetries): the first letter of the second copy crosses to the front of the later letters of the
first copy, the two letters multiply, and the later letters multiply slotwise. -/
def wordMul : ∀ w : List σ, (⟨w ++ w⟩ : F.Diag) ⟶ ⟨w⟩
  | [] => 𝟙 _
  | c :: w => F.onRest c (F.crossBack c w w) ≫ F.mulFront c (wordMul w)

end Frame

namespace Coords

/-- **The crossing back reads as the move of the entry to the front.** -/
theorem read_crossBack (c : σ) : ∀ w rest : List σ,
    C.read (w ++ c :: rest) (c :: (w ++ rest)) (F.crossBack c w rest) = ofEquiv (moveBack C.X c w rest)
  | [], rest => (C.read_id (c :: rest)).trans SymPlGH.OrderedCoordinateMatrix.ofEquiv_refl.symm
  | b :: w, rest => by
      show C.read (b :: (w ++ c :: rest)) (c :: b :: (w ++ rest))
        (F.onRest b (F.crossBack c w rest) ≫ F.onFirstTwo (w ++ rest) (F.sym b c)) = _
      rw [C.read_comp, read_sym_first, read_onRest, read_crossBack c w rest, wordKron_one_ofEquiv,
        SymPlGH.OrderedCoordinateMatrix.ofEquiv_trans]
      exact congrArg ofEquiv (Equiv.ext fun _ => rfl)

/-- The reading of a diagram with a unit in front is the word Kronecker product of the unit reading
    and the diagram reading. -/
theorem read_unitFront (c : σ) {v v' : List σ} (g : (⟨v⟩ : F.Diag) ⟶ ⟨v'⟩) :
    C.read v (c :: v') (F.unitFront c g) = wordKron (C.read [] [c] (F.unit c)) (C.read v v' g) := by
  show C.read ([] ++ v) ([c] ++ v') ((F.unit c : (⟨[]⟩ : F.Diag) ⟶ ⟨[c]⟩) ⊗ₘ g) = _
  rw [C.read_kron]
  rfl

/-- The reading of a diagram with a multiplication in front is the word Kronecker product of the
    reading of the multiplication and the reading of `g`. -/
theorem read_mulFront (c : σ) {v v' : List σ} (g : (⟨v⟩ : F.Diag) ⟶ ⟨v'⟩) :
    C.read (c :: c :: v) (c :: v') (F.mulFront c g) = wordKron (C.read [c, c] [c] (F.mul c)) (C.read v v' g) := by
  show C.read ([c, c] ++ v) ([c] ++ v') ((F.mul c : (⟨[c, c]⟩ : F.Diag) ⟶ ⟨[c]⟩) ⊗ₘ g) = _
  rw [C.read_kron]
  rfl

/-- **The units of the letters read as the constant column.** -/
theorem read_wordUnit : ∀ w : List σ, C.read [] w (F.wordUnit w) = unitColumn (wordOf C.X w)
  | [] => by
      rw [wordUnit, C.read_id]
      ext u v
      exact one_wordOf_nil u v
  | c :: w => by
      show C.read [] (c :: w) (F.unitFront c (F.wordUnit w)) = _
      rw [read_unitFront, C.read_unit, read_wordUnit w]
      ext u v
      exact one_mul (1 : ℂ)

/-- **The slotwise product reads as COPY on the points.** -/
theorem read_wordMul : ∀ w : List σ,
    C.read (w ++ w) w (F.wordMul w) = (copyProduct (wordOf C.X w)).submatrix id (wordAppend C.X w w)
  | [] => by
      show C.read [] [] (𝟙 _) = _
      rw [C.read_id]
      ext u v
      rw [one_wordOf_nil]
      simp only [submatrix_apply, id, copyProduct]
      exact (ite_eq_left_iff.2 fun h => absurd ⟨rfl, rfl⟩ h).symm
  | c :: w => by
      show C.read (c :: (w ++ c :: w)) (c :: w) (F.onRest c (F.crossBack c w w) ≫ F.mulFront c (F.wordMul w)) = _
      rw [C.read_comp, read_mulFront, read_onRest, read_crossBack, read_wordMul w, C.read_mul, wordKron_one_ofEquiv,
        SymPlGH.OrderedCoordinateMatrix.mul_ofEquiv]
      ext z v
      obtain ⟨a, x⟩ := v
      obtain ⟨h1, h2⟩ := wordAppend_moveBack C.X c w w x
      show copyProduct (C.X c) z.1 (a, (moveBack C.X c w w x).1) *
          copyProduct (wordOf C.X w) z.2 (wordAppend C.X w w (moveBack C.X c w w x).2) =
        copyProduct (wordOf C.X (c :: w)) z ((a, (wordAppend C.X w (c :: w) x).1), (wordAppend C.X w (c :: w) x).2)
      rw [h1, h2]
      exact (copyProduct_prod_apply z _ _ _ _).symm

end Coords

/-! ### Special dagger Frobenius algebras in the code diagrams -/

section DiagFrob

variable (F)

/-- A map of the first part of an appended word beside the identity of the second part. -/
def idRight {u u' : List σ} (f : (⟨u⟩ : F.Diag) ⟶ ⟨u'⟩) (v : List σ) : (⟨u ++ v⟩ : F.Diag) ⟶ ⟨u' ++ v⟩ :=
  f ⊗ₘ 𝟙 (⟨v⟩ : F.Diag)

/-- A map of the second part of an appended word beside the identity of the first part. -/
def idLeft (v : List σ) {u u' : List σ} (f : (⟨u⟩ : F.Diag) ⟶ ⟨u'⟩) : (⟨v ++ u⟩ : F.Diag) ⟶ ⟨v ++ u'⟩ :=
  𝟙 (⟨v⟩ : F.Diag) ⊗ₘ f

/-- The reassociation of three appended words. -/
def assocHom (u v x : List σ) : (⟨u ++ v ++ x⟩ : F.Diag) ⟶ ⟨u ++ (v ++ x)⟩ :=
  eqToHom (congrArg Diag.mk (List.append_assoc u v x))

/-- The reassociation of three appended words, backwards. -/
def assocInv (u v x : List σ) : (⟨u ++ (v ++ x)⟩ : F.Diag) ⟶ ⟨u ++ v ++ x⟩ :=
  eqToHom (congrArg Diag.mk (List.append_assoc u v x).symm)

/-- A word followed by the empty word. -/
def nilInv (u : List σ) : (⟨u⟩ : F.Diag) ⟶ ⟨u ++ []⟩ :=
  eqToHom (congrArg Diag.mk (List.append_nil u).symm)

/-- **A special dagger Frobenius algebra on a word in the code diagrams**: its support `p` (a self-adjoint
idempotent), its product `m` on the appended word and its unit `η` on the empty word, read on the support, with the
unit laws, associativity, specialness and the Frobenius law. -/
structure DiagFrob (w : List σ) (p : (⟨w⟩ : F.Diag) ⟶ ⟨w⟩) (m : (⟨w ++ w⟩ : F.Diag) ⟶ ⟨w⟩)
    (η : (⟨[]⟩ : F.Diag) ⟶ ⟨w⟩) : Prop where
  idem : p ≫ p = p
  adj : (Diag.monoidalDagger F).adjoint p = p
  output : m ≫ p = m
  left_input : F.idRight p w ≫ m = m
  right_input : F.idLeft w p ≫ m = m
  unitSupport : η ≫ p = η
  leftUnit : F.idRight η w ≫ m = p
  rightUnit : F.nilInv w ≫ F.idLeft w η ≫ m = p
  assoc : F.idRight m w ≫ m = F.assocHom w w w ≫ F.idLeft w m ≫ m
  special : (Diag.monoidalDagger F).adjoint m ≫ m = p
  frobenius : m ≫ (Diag.monoidalDagger F).adjoint m =
    F.idLeft w ((Diag.monoidalDagger F).adjoint m) ≫ F.assocInv w w w ≫ F.idRight m w

end DiagFrob

/-! ### The matrices of the code diagrams -/

section Values

/-- The matrix of a code diagram between two words. -/
def mat {u u' : List σ} (f : (⟨u⟩ : F.Diag) ⟶ ⟨u'⟩) : Matrix (F.word u') (F.word u) ℂ := f.1

/-- The matrix of every code diagram is a diagram. -/
theorem mat_isDiagram {u u' : List σ} (f : (⟨u⟩ : F.Diag) ⟶ ⟨u'⟩) : F.IsDiagram (mat f) := f.2

/-- The matrix of a composite diagram is the product of the matrices. -/
theorem mat_comp {u u' u'' : List σ} (f : (⟨u⟩ : F.Diag) ⟶ ⟨u'⟩) (g : (⟨u'⟩ : F.Diag) ⟶ ⟨u''⟩) :
    mat (f ≫ g) = mat g * mat f := rfl

/-- A transport followed by `g` has the matrix of `g` with reindexed columns. -/
theorem mat_eqToHom_comp {u u' u'' : List σ} (hu : u = u') (g : (⟨u'⟩ : F.Diag) ⟶ ⟨u''⟩) :
    mat (eqToHom (congrArg Diag.mk hu) ≫ g) =
      (mat g).submatrix id (Equiv.cast (congrArg (wordOf fun s => (F.code s).H) hu)) := by
  subst hu
  rw [eqToHom_refl, Category.id_comp, Equiv.cast_refl, Equiv.coe_refl, submatrix_id_id]

/-- A diagram followed by a transport has the matrix with reindexed rows. -/
theorem mat_comp_eqToHom {u u' u'' : List σ} (f : (⟨u⟩ : F.Diag) ⟶ ⟨u'⟩) (hu : u' = u'') :
    mat (f ≫ eqToHom (congrArg Diag.mk hu)) =
      (mat f).submatrix (Equiv.cast (congrArg (wordOf fun s => (F.code s).H) hu)).symm id := by
  subst hu
  rw [eqToHom_refl, Category.comp_id, Equiv.cast_refl, Equiv.refl_symm, Equiv.coe_refl, submatrix_id_id]

/-- The inverse nil unitor followed by `g` has the matrix of `g` with reindexed columns. -/
theorem mat_nilInv_comp {u u' : List σ} (g : (⟨u ++ []⟩ : F.Diag) ⟶ ⟨u'⟩) :
    mat (F.nilInv u ≫ g) = (mat g).submatrix id (wordNil (fun s => (F.code s).H) u).symm := by
  rw [nilInv, mat_eqToHom_comp (List.append_nil u).symm, equivCast_nil_symm]

/-- The word associator followed by `g` has the matrix of `g` with reindexed columns. -/
theorem mat_assocHom_comp {u v x u' : List σ} (g : (⟨u ++ (v ++ x)⟩ : F.Diag) ⟶ ⟨u'⟩) :
    mat (F.assocHom u v x ≫ g) = (mat g).submatrix id (wordAssoc (fun s => (F.code s).H) u v x) := by
  rw [assocHom, mat_eqToHom_comp (List.append_assoc u v x), equivCast_assoc]

/-- A diagram followed by the inverse word associator has the matrix with reindexed rows. -/
theorem mat_comp_assocInv {u' u v x : List σ} (f : (⟨u'⟩ : F.Diag) ⟶ ⟨u ++ (v ++ x)⟩) :
    mat (f ≫ F.assocInv u v x) = (mat f).submatrix (wordAssoc (fun s => (F.code s).H) u v x) id := by
  rw [assocInv, mat_comp_eqToHom _ (List.append_assoc u v x).symm, equivCast_assoc_symm, Equiv.symm_symm]

end Values

/-- **The matrix laws of a special dagger Frobenius algebra in the code diagrams**, at the identity of its word. -/
theorem DiagFrob.word_frob {w : List σ} {p : (⟨w⟩ : F.Diag) ⟶ ⟨w⟩} {m : (⟨w ++ w⟩ : F.Diag) ⟶ ⟨w⟩}
    {η : (⟨[]⟩ : F.Diag) ⟶ ⟨w⟩} (h : F.DiagFrob w p m η) :
    WordFrob w (F.wordProj w) (mat p) (mat m) (mat η) where
  ι_idem := F.wordProj_mul (F.isDiagram_wordProj w)
  ι_adj := F.wordProj_conjTranspose w
  absorb := by
    rw [← F.wordProj_append]
    exact F.mul_wordProj (mat_isDiagram m)
  idem := congrArg mat h.idem
  adj := congrArg mat h.adj
  output := congrArg mat h.output
  left_input := congrArg mat h.left_input
  right_input := congrArg mat h.right_input
  unitSupport := congrArg mat h.unitSupport
  leftUnit := congrArg mat h.leftUnit
  rightUnit := (mat_nilInv_comp _).symm.trans (congrArg mat h.rightUnit)
  assoc := (congrArg mat h.assoc).trans (mat_assocHom_comp _)
  special := congrArg mat h.special
  frobenius := by
    have e := congrArg mat h.frobenius
    rw [← Category.assoc, mat_comp (F.idLeft w ((Diag.monoidalDagger F).adjoint m) ≫ F.assocInv w w w),
      mat_comp_assocInv] at e
    exact e

/-- **The code of a special dagger Frobenius algebra in the code diagrams.** -/
def DiagFrob.toFrobCode {w : List σ} {p : (⟨w⟩ : F.Diag) ⟶ ⟨w⟩} {m : (⟨w ++ w⟩ : F.Diag) ⟶ ⟨w⟩}
    {η : (⟨[]⟩ : F.Diag) ⟶ ⟨w⟩} (h : F.DiagFrob w p m η) : FrobCode :=
  h.word_frob.toFrobCode

/-! ### Reading the algebras in coordinates -/

namespace Coords

/-- The reading of `f` extended by the identity on the right is the word Kronecker product with the
    identity. -/
theorem read_idRight {u u' : List σ} (f : (⟨u⟩ : F.Diag) ⟶ ⟨u'⟩) (v : List σ) :
    C.read (u ++ v) (u' ++ v) (F.idRight f v) = wordKron (C.read u u' f) 1 := by
  show C.read (u ++ v) (u' ++ v) (f ⊗ₘ 𝟙 (⟨v⟩ : F.Diag)) = _
  rw [C.read_kron, C.read_id]
  rfl

/-- The reading of `f` extended by the identity on the left is the word Kronecker product with the
    identity. -/
theorem read_idLeft (v : List σ) {u u' : List σ} (f : (⟨u⟩ : F.Diag) ⟶ ⟨u'⟩) :
    C.read (v ++ u) (v ++ u') (F.idLeft v f) = wordKron 1 (C.read u u' f) := by
  show C.read (v ++ u) (v ++ u') (𝟙 (⟨v⟩ : F.Diag) ⊗ₘ f) = _
  rw [C.read_kron, C.read_id]
  rfl

/-- The reading of a transport is the permutation matrix of the cast. -/
theorem read_eqToHom {u u' : List σ} (hu : u = u') :
    C.read u u' (eqToHom (congrArg Diag.mk hu)) = ofEquiv (Equiv.cast (congrArg (wordOf C.X) hu)) := by
  subst hu
  rw [eqToHom_refl, C.read_id, Equiv.cast_refl, SymPlGH.OrderedCoordinateMatrix.ofEquiv_refl]

/-- The reading of the inverse nil unitor is a permutation matrix. -/
theorem read_nilInv (u : List σ) : C.read u (u ++ []) (F.nilInv u) = ofEquiv (wordNil C.X u).symm := by
  rw [nilInv, read_eqToHom C (List.append_nil u).symm, equivCast_nil_symm]

/-- The reading of the word associator is a permutation matrix. -/
theorem read_assocHom (u v x : List σ) :
    C.read (u ++ v ++ x) (u ++ (v ++ x)) (F.assocHom u v x) = ofEquiv (wordAssoc C.X u v x) := by
  rw [assocHom, read_eqToHom C (List.append_assoc u v x), equivCast_assoc]

/-- The reading of the inverse word associator is a permutation matrix. -/
theorem read_assocInv (u v x : List σ) :
    C.read (u ++ (v ++ x)) (u ++ v ++ x) (F.assocInv u v x) = ofEquiv (wordAssoc C.X u v x).symm := by
  rw [assocInv, read_eqToHom C (List.append_assoc u v x).symm, equivCast_assoc_symm]

end Coords

/-- **A special dagger Frobenius algebra in the code diagrams from its reading**: the laws hold in the code diagrams
when the readings of the support, the product and the unit satisfy them, the reading being faithful. -/
theorem DiagFrob.of_read {w : List σ} {p : (⟨w⟩ : F.Diag) ⟶ ⟨w⟩} {m : (⟨w ++ w⟩ : F.Diag) ⟶ ⟨w⟩}
    {η : (⟨[]⟩ : F.Diag) ⟶ ⟨w⟩} (h : WordFrob w 1 (C.read w w p) (C.read (w ++ w) w m) (C.read [] w η)) :
    F.DiagFrob w p m η where
  idem := C.read_injective _ _ (by rw [C.read_comp]; exact h.idem)
  adj := C.read_injective _ _ (by rw [C.read_adjoint]; exact h.adj)
  output := C.read_injective _ _ (by rw [C.read_comp]; exact h.output)
  left_input := C.read_injective _ _ (by rw [C.read_comp, C.read_idRight]; exact h.left_input)
  right_input := C.read_injective _ _ (by rw [C.read_comp, C.read_idLeft]; exact h.right_input)
  unitSupport := C.read_injective _ _ (by rw [C.read_comp]; exact h.unitSupport)
  leftUnit := C.read_injective _ _ (by rw [C.read_comp, C.read_idRight]; exact h.leftUnit)
  rightUnit := C.read_injective _ _ (by
    rw [C.read_comp, C.read_comp, C.read_idLeft, C.read_nilInv, SymPlGH.OrderedCoordinateMatrix.mul_ofEquiv]
    exact h.rightUnit)
  assoc := C.read_injective _ _ (by
    rw [C.read_comp, C.read_idRight, C.read_comp, C.read_comp, C.read_idLeft, C.read_assocHom,
      SymPlGH.OrderedCoordinateMatrix.mul_ofEquiv]
    exact h.assoc)
  special := C.read_injective _ _ (by rw [C.read_comp, C.read_adjoint]; exact h.special)
  frobenius := C.read_injective _ _ (by
    rw [C.read_comp, C.read_adjoint, C.read_comp, C.read_comp, C.read_idLeft, C.read_assocInv, C.read_idRight,
      C.read_adjoint, Matrix.mul_assoc, SymPlGH.OrderedCoordinateMatrix.ofEquiv_mul, Equiv.symm_symm]
    exact h.frobenius)

end FrobCodeFamily

end SymPlGH.Evaluation.Odd.Codes
