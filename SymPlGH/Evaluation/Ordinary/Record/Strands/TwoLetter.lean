module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.ReaderAtoms

/-!
# Two-letter words on the fibre of their letters

See Lemma 17.27.

The Kronecker embedding of a one-letter word is the letter column read through `oneIso`
(`kronAt_one_apply`). The frame of a two-letter word `[x, y]` along a path, on the fibre of the word,
is the pair of letter frames on the relative tensor product of the letter fibres (the first letter on
its columns, the second on its columns read through `oneIso`), read through `J`
(`wordFrame_two`). The kernel of the copy program is the product of its row letter, column letter and
cup (`kern_copy_apply`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Strand

variable {K : Type} [CommRing K] {d : ℕ} [NeZero d] (par : Fin d → ZMod 2)

/-- **The kernel of the copy program**: the row letter from the row strand of the input to the row
strand of the first output, the column letter from the column strand of the input to the column strand
of the second output, and the cup on the inner strands. -/
theorem kern_copy_apply (A B C : Matrix (Fin d) (Fin d) K) (y₀ y₁ y₂ y₃ x₀ x₁ : Fin d) :
    kern par [.mat 0 A, .mat 1 B, .cup 1 C] [y₀, y₁, y₂, y₃] [x₀, x₁] = A y₀ x₀ * B y₃ x₁ * C y₂ y₁ := by
  simp only [kern, run, List.foldl_cons, List.foldl_nil, step, delta]
  simp [at', eraseTwo]
  rw [Finset.sum_eq_single x₁, Finset.sum_eq_single x₀]
  · simp; ring
  · intro b _ hb; simp [hb]
  · simp
  · intro b _ hb; simp [hb]
  · simp

end Strand

namespace LabelProp

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record
open Matrix

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {n : ℕ} (σ : Fin n → L)

/-- **The Kronecker embedding of a one-letter word** is the letter column read through `oneIso`. -/
theorem kronAt_one_apply (y : Fin n) (b c : J₀) (s : WordIdx (pdim Φ σ) [y]) (j : Φ.Idx (ofList σ [y]) b c) :
    kronAt Φ σ [y] b c s j = (letterCol Φ σ y b c * (oneIso Φ σ y b c)ᴴ) s.1 j := by
  rw [kronAt_cons, kronRel_one, oneIso, Matrix.conjTranspose_mul, ← Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Matrix.of_apply]

variable {dS : Fin n → ℕ} (W : ∀ x (_ _ : J₀), Matrix (Fin (dS x)) (Fin (pdim Φ σ x)) ℂ)

/-- **The frame of a two-letter word along a path, on the fibre of the word**: the pair of letter frames
on the relative tensor product of the letter fibres, read through `J`. -/
theorem wordFrame_two (x y : Fin n) (q : Path J₀ [x, y]) (a c : J₀) :
    wordFrame W [x, y] q * kronAt Φ σ [x, y] a c =
      (Matrix.of fun (j : Fin (dS x) × (Fin (dS y) × Unit))
          (r : RelIdx Φ (.letter (σ x)) (ofList σ [y]) a c) =>
        (W x (q 0) (q 1) * letterCol Φ σ x a r.1) j.1 r.2.1 *
          (W y (q 1) (q (Fin.last 2)) * (letterCol Φ σ y r.1 c *
            (oneIso Φ σ y r.1 c)ᴴ)) j.2.1 r.2.2) *
        (Φ.J (.letter (σ x)) (ofList σ [y]) a c)ᴴ := by
  rw [kronAt_cons, ← Matrix.mul_assoc]
  refine congrArg (fun t => t * _) ?_
  ext j ⟨b, i, k⟩
  simp only [Matrix.mul_apply, Matrix.of_apply, kronRel, Fintype.sum_prod_type, Fintype.sum_unique]
  have hk : ∀ (t2 : Fin (pdim Φ σ y)) (u : Unit), kron Φ σ [y] (t2, u) ⟨(b, c), k⟩ =
      (letterCol Φ σ y b c * (oneIso Φ σ y b c)ᴴ) t2 k :=
    fun t2 u => kronAt_one_apply Φ σ y b _ (t2, u) k
  have hw : ∀ (t1 : Fin (pdim Φ σ x)) (t2 : Fin (pdim Φ σ y)) (u : Unit),
      wordFrame W [x, y] q j (t1, (t2, u)) = W x (q 0) (q 1) j.1 t1 * W y (q 1) (q (Fin.last 2)) j.2.1 t2 := by
    intro t1 t2 u
    show W x (q 0) (q (Fin.succ 0)) j.1 t1 * (W y (q (Fin.succ 0)) (q (Fin.succ (Fin.succ 0))) j.2.1 t2 *
      (1 : Matrix Unit Unit ℂ) j.2.2 u) = _
    simp
  simp only [hk, hw, Matrix.mul_apply]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun t1 _ => Finset.sum_congr rfl fun t2 _ => ?_
  ring

/-- The pair of letter frames of a two-letter word along a path, on the relative tensor product of the
letter fibres at the outer labels `(a, c)`. -/
def pairFrame (x y : Fin n) (q : Path J₀ [x, y]) (a c : J₀) :
    Matrix (Fin (dS x) × (Fin (dS y) × Unit)) (RelIdx Φ (.letter (σ x)) (ofList σ [y]) a c) ℂ :=
  Matrix.of fun j r => (W x (q 0) (q 1) * letterCol Φ σ x a r.1) j.1 r.2.1 *
    (W y (q 1) (q (Fin.last 2)) * (letterCol Φ σ y r.1 c * (oneIso Φ σ y r.1 c)ᴴ)) j.2.1 r.2.2

/-- **The frame relation of an atom with one input letter and two output letters from the fibres of
its letters** (the hypothesis of `frame_kernel_of_fibre`): the letter kernel applied to the frame of
the input letter is the sum, over the output paths related by the law, of the pair frames applied to
the block read on the relative tensor product (`J* Ψ oneIso`). -/
theorem frame_two_of_letters (x y₁ y₂ : Fin n)
    (K : Matrix (WordIdx dS [y₁, y₂]) (WordIdx dS [x]) ℂ)
    (K₂ : Matrix (Fin (dS y₁) × (Fin (dS y₂) × Unit)) (Fin (dS x)) ℂ)
    (hK : ∀ j i, K j i = K₂ j i.1)
    (Ψk : ∀ a c, Matrix (Φ.Idx (ofList σ [y₁, y₂]) a c) (Φ.Idx (ofList σ [x]) a c) ℂ)
    (lawk : Path J₀ [x] → Option (Path J₀ [y₁, y₂]))
    (hL : ∀ (p : Path J₀ [x]), K₂ * (W x (p 0) (p (Fin.last 1)) * letterCol Φ σ x (p 0) (p (Fin.last 1))) =
      ∑ q, if lawk p = some q then pairFrame Φ σ W y₁ y₂ q (p 0) (p (Fin.last 1)) *
        ((Φ.J (.letter (σ y₁)) (ofList σ [y₂]) (p 0) (p (Fin.last 1)))ᴴ * Ψk (p 0) (p (Fin.last 1)) *
          oneIso Φ σ x (p 0) (p (Fin.last 1))) else 0)
    (p : Path J₀ [x]) :
    K * (wordFrame W [x] p * kronAt Φ σ [x] (p 0) (p (Fin.last 1))) =
      ∑ q, if lawk p = some q then
        wordFrame W [y₁, y₂] q * kronAt Φ σ [y₁, y₂] (p 0) (p (Fin.last 1)) * Ψk (p 0) (p (Fin.last 1)) *
          ((kronAt Φ σ [x] (p 0) (p (Fin.last 1)))ᴴ * fitDiag Φ σ [x] p *
            kronAt Φ σ [x] (p 0) (p (Fin.last 1)))
      else 0 := by
  classical
  rw [pathComponent_one, wordFrame_one]
  set a := p 0
  set c := p (Fin.last 1)
  have hLHS : K * (Matrix.of fun (j : Fin (dS x) × Unit) y =>
      (W x a c * letterCol Φ σ x a c * (oneIso Φ σ x a c)ᴴ) j.1 y) =
      K₂ * (W x a c * letterCol Φ σ x a c) * (oneIso Φ σ x a c)ᴴ := by
    ext j y
    simp only [Matrix.mul_apply, Matrix.of_apply, hK, Fintype.sum_prod_type, Fintype.sum_unique]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun u _ => ?_
    ring
  rw [hLHS, hL p]
  rw [Matrix.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hq : lawk p = some q
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hq), ite_eq_left_of_eq_true _ _ (eq_true hq), Matrix.mul_one,
      wordFrame_two]
    have hu := oneIso_mul_conjTranspose Φ σ x a c
    calc pairFrame Φ σ W y₁ y₂ q a c * ((Φ.J (.letter (σ y₁)) (ofList σ [y₂]) a c)ᴴ * Ψk a c * oneIso Φ σ x a c) *
          (oneIso Φ σ x a c)ᴴ
        = pairFrame Φ σ W y₁ y₂ q a c * (Φ.J (.letter (σ y₁)) (ofList σ [y₂]) a c)ᴴ * Ψk a c *
            (oneIso Φ σ x a c * (oneIso Φ σ x a c)ᴴ) := by simp only [Matrix.mul_assoc]
      _ = pairFrame Φ σ W y₁ y₂ q a c * (Φ.J (.letter (σ y₁)) (ofList σ [y₂]) a c)ᴴ * Ψk a c *
            (1 : Matrix (Φ.Idx (ofList σ [x]) a c) (Φ.Idx (ofList σ [x]) a c) ℂ) := by rw [hu]
      _ = _ := by rw [Matrix.mul_one]; rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hq), ite_eq_right_of_eq_false _ _ (eq_false hq), Matrix.zero_mul]

end LabelProp

end SymPlGH.Evaluation.Ordinary.TypedRecord
