module

public import SymPlGH.Evaluation.Odd.Record.TermRight
public import SymPlGH.Evaluation.Odd.Record.ReaderPiecesCounts

@[expose] public section

attribute [local simp] Function.swap

/-!
# Reader pieces from matrices on the coordinates of the letters (Lemmas 15.17 and 13.19)

See Lemmas 15.17 and 13.19.

A matrix `N` on `R ⊗ a` commuting with the right action of the letter, `N (m ⊗ I)(I ⊗ c⁻¹) = (m ⊗ I)(I ⊗ c⁻¹)(N ⊗ 1)`,
read on the word of the letter (`letterWord`), is right linear through the reference passage of the letter
(`letterMatrix_rightLin`), as the readers are (`reader_rightLin`, the case `N = reader a i`). Self-adjoint,
orthogonal families of such matrices commuting with the left multiplications, with the pieces over a slot summing to
its reader, are reader pieces (`ReaderPieces.ofLetterMatrices`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L)

/-- **A matrix on the coordinates of a letter read on the word of the letter.** -/
def letterWord (a : Fin R.letters) (N : Matrix (R.Reg × Fin (R.letterDim a)) (R.Reg × Fin (R.letterDim a)) L.K) :
    Matrix (R.Reg × WordIdx R.letterDim [a]) (R.Reg × WordIdx R.letterDim [a]) L.K :=
  N.submatrix (Equiv.prodCongr (Equiv.refl _) (Equiv.prodPUnit _)) (Equiv.prodCongr (Equiv.refl _) (Equiv.prodPUnit _))

/-- **A matrix commuting with the right action of a letter is right linear through its reference passage.** -/
theorem letterMatrix_rightLin (laws : R.Laws) (a : Fin R.letters)
    (N : Matrix (R.Reg × Fin (R.letterDim a)) (R.Reg × Fin (R.letterDim a)) L.K)
    (hN : N * R.rightAct a = R.rightAct a * (N ⊗ₖ (1 : Matrix R.Reg R.Reg L.K))) :
    RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) [a])
      (wordPassage (R.refPassage laws) [a]) (R.letterWord a N) := by
  intro z
  have htext := rightAct_text (R.regAlgebra laws) (R.regAlgebra_assoc laws)
    (wordPassage (R.refPassage laws) [a]) (R.passLeft_wordPassage laws [a])
    (R.passUnit_wordPassage laws [a]) laws.mul_unit z
  have hcinv : ∀ s q (w : Unit) y (w' : Unit) t,
      (wordPassage (R.refPassage laws) [a]).cinv (s, (q, w)) ((y, w'), t) =
      R.adj (R.passage a) (s, q) (y, t) := by
    intro s q w y w' t
    cases w; cases w'
    change ((R.refPassage laws a).cable (RefPassage.trivial R.Reg L.K)).cinv (s, (q, ())) ((y, ()), t) = _
    rw [RefPassage.cable_cinv_apply]
    simp [RefPassage.trivial, refPassage]
  ext ⟨i', y', u'⟩ ⟨b, y, u⟩
  cases u'; cases u
  have hr := congrFun (congrFun hN (i', y'))
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, letterWord,
    Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id,
    Equiv.prodPUnit_apply, Fintype.sum_unique]
  simp only [htext, hcinv]
  simp only [regAlgebra]
  have key : ∀ t, ∑ x, ∑ x₁, N (i', y') (x, x₁) *
      ∑ s, R.mul x (b, s) * R.adj (R.passage a) (s, x₁) (y, t) =
      ∑ x, ∑ x₁, (∑ s, R.mul i' (x, s) * R.adj (R.passage a) (s, y') (x₁, t)) *
        N (x, x₁) (b, y) := by
    intro t
    have h := hr ((b, y), t)
    have e := Matrix.mul_apply (M := R.rightAct a)
      (N := (N ⊗ₖ (1 : Matrix R.Reg R.Reg L.K))) (i := (i', y')) (k := ((b, y), t))
    rw [Matrix.mul_apply] at h
    have h2 := h.trans e
    simp only [Fintype.sum_prod_type, RecordDatum.rightAct, Matrix.of_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h2
    exact h2
  -- multiply by `z t` and sum
  calc ∑ x, ∑ x₁, N (i', y') (x, x₁) *
          ∑ s, R.mul x (b, s) * ∑ t, R.adj (R.passage a) (s, x₁) (y, t) * z t
        = ∑ t, (∑ x, ∑ x₁, N (i', y') (x, x₁) *
            ∑ s, R.mul x (b, s) * R.adj (R.passage a) (s, x₁) (y, t)) * z t := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          conv_rhs => rw [Finset.sum_comm]
          conv_rhs => enter [2, x]; rw [Finset.sum_comm]
          conv_rhs => enter [2, x, 2, x₁]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ t, (∑ x, ∑ x₁, (∑ s, R.mul i' (x, s) * R.adj (R.passage a) (s, y') (x₁, t)) *
            N (x, x₁) (b, y)) * z t := by simp only [key]
    _ = ∑ x, ∑ x₁, (∑ s, R.mul i' (x, s) * ∑ t, R.adj (R.passage a) (s, y') (x₁, t) * z t) *
          N (x, x₁) (b, y) := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          conv_lhs => rw [Finset.sum_comm]
          conv_lhs => enter [2, x]; rw [Finset.sum_comm]
          conv_lhs => enter [2, x, 2, x₁]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring


/-- The letter word of the record adjoint is the record adjoint of the letter word. -/
theorem adj_letterWord (a : Fin R.letters)
    (N : Matrix (R.Reg × Fin (R.letterDim a)) (R.Reg × Fin (R.letterDim a)) L.K) :
    R.adj (R.letterWord a N) = R.letterWord a (R.adj N) := by
  ext u v
  simp [RecordDatum.adj, letterWord]

/-- Letter words are multiplicative. -/
theorem letterWord_mul (a : Fin R.letters)
    (N N' : Matrix (R.Reg × Fin (R.letterDim a)) (R.Reg × Fin (R.letterDim a)) L.K) :
    R.letterWord a N * R.letterWord a N' = R.letterWord a (N * N') :=
  Matrix.submatrix_mul_equiv _ _ _ _ _

/-- Letter words commute with finite sums. -/
theorem letterWord_sum {ι : Type} (s : Finset ι) (a : Fin R.letters)
    (N : ι → Matrix (R.Reg × Fin (R.letterDim a)) (R.Reg × Fin (R.letterDim a)) L.K) :
    ∑ p ∈ s, R.letterWord a (N p) = R.letterWord a (∑ p ∈ s, N p) := by
  ext u v
  simp [letterWord, Matrix.sum_apply]

variable {R}

/-- **Reader pieces from matrices on the coordinates of the letters**: right linear for the right action of the
letter, commuting with the left multiplications, self-adjoint, orthogonal, the pieces over a slot summing to its
reader. -/
def ReaderPieces.ofLetterMatrices (laws : R.Laws) (Pc : Fin R.letters → Type) [∀ a, Fintype (Pc a)]
    [∀ a, DecidableEq (Pc a)] (slot : ∀ a, Pc a → Fin (R.readerCount a))
    (N : ∀ a, Pc a → Matrix (R.Reg × Fin (R.letterDim a)) (R.Reg × Fin (R.letterDim a)) L.K)
    (hright : ∀ a p, N a p * R.rightAct a = R.rightAct a * (N a p ⊗ₖ (1 : Matrix R.Reg R.Reg L.K)))
    (hleft : ∀ a p x, (leftMulR (R.regAlgebra laws) x ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim [a]) (WordIdx R.letterDim [a]) L.K)) * R.letterWord a (N a p) =
      R.letterWord a (N a p) *
        (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx R.letterDim [a]) (WordIdx R.letterDim [a]) L.K)))
    (hherm : ∀ a p, R.adj (N a p) = N a p)
    (horth : ∀ a p p', N a p * N a p' = if p = p' then N a p else 0)
    (hfibre : ∀ a i, ∑ p ∈ Finset.univ.filter (fun p => slot a p = i), N a p = R.reader a i) :
    R.ReaderPieces laws where
  Pc := Pc
  slot := slot
  M a p := R.letterWord a (N a p)
  left := hleft
  right a p := R.letterMatrix_rightLin laws a (N a p) (hright a p)
  herm a p := by rw [adj_letterWord, hherm]
  orth a p p' := by
    rw [letterWord_mul, horth]
    split_ifs
    · rfl
    · ext u v
      simp [letterWord]
  fibre a i := by rw [letterWord_sum, hfibre]; rfl

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
