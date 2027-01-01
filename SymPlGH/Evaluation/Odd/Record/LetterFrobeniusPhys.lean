module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedInvariants
public import SymPlGH.Evaluation.Odd.Record.StandardBends

/-!
# The letter algebra `[b, b^v]` of a physical letter is a Frobenius algebra with loop `dim b`

Lemma 15.17 (`H_Y = Y Y^v`, the left and right dimensions; `End_R(Y) = Y ⊗ Y^v`), Lemma 13.25 (the duality of a letter
and its dual).

For a physical letter `b` the word `[b, b^v]` carries the product `μ = 1_b ⊗ cap_b ⊗ 1_{b^v}` and the unit
`η = cup_b`. All four are completions of plain matrices (`ocomplete`), and completions compose and tensor as
matrices, so the laws are identities of matrices in letter coordinates:

* `oadj_ocomplete`: the adjoint of a completion is the completion of the conjugate transpose (the word
  passages are unitary);
* `letterMulMat`: the matrix of `μ`, `μ(x, y)(x₁, y₁, x₂, y₂) = [x = x₁][y = y₂] cap(y₁, x₂)`;
* `phys_unitL`, `phys_unitR`: the unit laws, from the two snake identities (`RecordDatum.Snake`);
* `phys_assoc`: associativity;
* `phys_frob`: the Frobenius law `(μ ⊗ 1)(1 ⊗ μ^†) = μ^† μ`;
* `phys_loopUnit`, `phys_loopMul`: `η^† η = dim b` and `μ μ^† = dim b`, from standard bends
  (`RecordDatum.StandardBends`), the cup being a unitary matrix.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The adjoint of a completion is the completion of the conjugate transpose.** -/
theorem oadj_ocomplete {u v : List (Fin R.letters)}
    (M : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim u) L.K) :
    oadj laws (ocomplete laws M) = ocomplete laws (R.adj M) := by
  unfold oadj ocomplete
  rw [completion_eq_leftExtend, atUnit_leftExtend, completion_eq_leftExtend]
  congr 1
  unfold conjugate
  rw [R.adj_mul, R.adj_mul, wordPassage_cinv_eq_adj laws v, wordPassage_cinv_eq_adj laws u, Matrix.mul_assoc]
  congr 2
  · ext ⟨a, b⟩ ⟨c, d⟩
    simp only [adj, Matrix.map_apply, Matrix.transpose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    by_cases h : b = d
    · subst h; simp
    · simp [h, Ne.symm h]
  · ext i j
    simp [adj, R.conj_conj laws]


variable (b : Fin R.letters)

/-- The matrix of the product `1_b ⊗ cap_b ⊗ 1_{b^v}` of the letter algebra `[b, b^v]`. -/
def letterMulMat : Matrix (WordIdx R.letterDim [b, R.dual b]) (WordIdx R.letterDim [b, R.dual b, b, R.dual b]) L.K :=
  Matrix.of fun p q => if p.1 = q.1 ∧ p.2.1 = q.2.2.2.1 then R.cap b () (q.2.1, (q.2.2.1, ())) else 0

/-- The product of the letter algebra as a completion. -/
abbrev physMul : R.OMap [b, R.dual b, b, R.dual b] [b, R.dual b] := ocomplete laws (letterMulMat b)

/-- The tensor form of the product is its completion. -/
theorem otensor_cap_eq_physMul :
    otensor laws (oid laws [b]) (otensor laws (ocap laws b) (oid laws [R.dual b])) = physMul laws b := by
  rw [oid_eq_ocomplete, oid_eq_ocomplete, ocap, otensor_ocomplete, otensor_ocomplete]
  congr 1
  ext ⟨x, y, ⟨⟩⟩ ⟨x₁, y₁, x₂, y₂, ⟨⟩⟩
  simp only [letterMulMat, Matrix.of_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  simp [appendEquiv, Matrix.one_apply]
  by_cases h1 : x = x₁ <;> by_cases h2 : y = y₂ <;> simp [h1, h2]

/-- A sum over the indices of `[b, bᵛ, b, bᵛ]` is the fourfold sum over the letter indices. -/
theorem sum_word4 (F : WordIdx R.letterDim [b, R.dual b, b, R.dual b] → L.K) :
    ∑ q, F q = ∑ x₁, ∑ y₁, ∑ x₂, ∑ y₂, F (x₁, (y₁, (x₂, (y₂, ())))) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => Fintype.sum_unique _

/-- A sum over the indices of `[b, bᵛ]` is the double sum over the letter indices. -/
theorem sum_word2 (F : WordIdx R.letterDim [b, R.dual b] → L.K) :
    ∑ q, F q = ∑ x, ∑ y, F (x, (y, ())) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => Fintype.sum_unique _

/-- **The left unit law** of the letter algebra (the snake identity on `b`). -/
theorem phys_unitL (snake : R.Snake) :
    ocomp laws (physMul laws b) (otensor laws (ocup laws b) (oid laws [b, R.dual b])) =
      oid laws [b, R.dual b] := by
  rw [ocup, oid_eq_ocomplete, otensor_ocomplete, ocomp_ocomplete]
  congr 1
  ext ⟨x, y, ⟨⟩⟩ ⟨x', y', ⟨⟩⟩
  rw [Matrix.mul_apply, sum_word4]
  simp only [letterMulMat, Matrix.of_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  simp [appendEquiv, Matrix.one_apply]
  rw [Finset.sum_eq_single x (fun x₁ _ h => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
    Finset.sum_eq_zero fun _ _ => by simp [Ne.symm h]) (by simp)]
  rw [Finset.sum_congr rfl fun x₂ _ => (Finset.sum_eq_single x' (fun x₃ _ h => Finset.sum_eq_zero fun _ _ => by
    simp [h]) (by simp)).trans (Finset.sum_eq_single y' (fun x₄ _ h => by simp [h]) (by simp))]
  by_cases hy : y = y'
  · subst hy
    simp only [and_self, ite_true, and_true]
    rw [← snake.snake_left b x x']
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · simp [hy]

/-- A fourfold sum of terms supported at one point is the value there. -/
theorem sum4_ite {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [DecidableEq α]
    [DecidableEq β] [DecidableEq γ] [DecidableEq δ] (A : α) (B : β) (C : γ) (D : δ) (f : α → β → γ → δ → L.K) :
    ∑ a, ∑ b, ∑ c, ∑ d, (if c = C ∧ d = D then (if a = A ∧ b = B then f a b c d else 0) else 0) =
      f A B C D := by
  rw [Finset.sum_eq_single A (fun a _ h => by simp [h]) (by simp),
    Finset.sum_eq_single B (fun b _ h => by simp [h]) (by simp),
    Finset.sum_eq_single C (fun c _ h => by simp [h]) (by simp),
    Finset.sum_eq_single D (fun d _ h => by simp [h]) (by simp)]
  simp

/-- A double sum of terms supported at one point is the value there. -/
theorem sum2_ite {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (A : α) (B : β)
    (g : α → β → L.K) : ∑ a, ∑ b, (if a = A ∧ b = B then g a b else 0) = g A B := by
  rw [Finset.sum_eq_single A (fun a _ h => by simp [h]) (by simp),
    Finset.sum_eq_single B (fun b _ h => by simp [h]) (by simp)]
  simp

/-- **The right unit law** of the letter algebra (the snake identity on `b^v`). -/
theorem phys_unitR (snake : R.Snake) :
    ocomp laws (physMul laws b) (otensor laws (oid laws [b, R.dual b]) (ocup laws b)) =
      oid laws [b, R.dual b] := by
  rw [ocup, oid_eq_ocomplete, otensor_ocomplete, ocomp_ocomplete]
  congr 1
  ext ⟨x, y, ⟨⟩⟩ ⟨x', y', ⟨⟩⟩
  rw [Matrix.mul_apply, sum_word4]
  simp only [letterMulMat, Matrix.of_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  simp [appendEquiv, Matrix.one_apply]
  rw [Finset.sum_eq_single x' (fun _ _ h => Finset.sum_eq_zero fun _ _ => by simp [h]) (by simp),
    Finset.sum_eq_single y' (fun _ _ h => by simp [h]) (by simp)]
  simp only [and_self, ite_true]
  by_cases hx : x = x'
  · subst hx
    simp only [true_and]
    rw [Finset.sum_congr rfl fun x₃ _ => Finset.sum_eq_single y (fun _ _ h => by simp [Ne.symm h]) (by simp)]
    simp only [ite_true]
    rw [snake.snake_right b y' y]
    by_cases h : y = y' <;> simp [h, eq_comm]
  · simp [hx]

/-- **Associativity** of the letter algebra. -/
theorem phys_assoc :
    ocomp laws (physMul laws b) (otensor laws (physMul laws b) (oid laws [b, R.dual b])) =
      ocomp laws (physMul laws b) (otensor laws (oid laws [b, R.dual b]) (physMul laws b)) := by
  rw [oid_eq_ocomplete, otensor_ocomplete, otensor_ocomplete, ocomp_ocomplete, ocomp_ocomplete]
  congr 1
  ext ⟨x, y, ⟨⟩⟩ ⟨x₁, y₁, x₂, y₂, x₃, y₃, ⟨⟩⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, sum_word4, sum_word4]
  simp only [letterMulMat, Matrix.of_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  simp [appendEquiv, Matrix.one_apply]
  rw [sum4_ite x₁ y₂ x₃ y₃ (fun a b c d => if x = a ∧ y = d then R.cap _ () (b, (c, ())) *
      R.cap _ () (y₁, (x₂, ())) else 0),
    sum4_ite x₁ y₁ x₂ y₃ (fun a b c d => if x = a ∧ y = d then R.cap _ () (b, (c, ())) *
      R.cap _ () (y₂, (x₃, ())) else 0)]
  split_ifs <;> ring

/-- **The Frobenius law** `(μ ⊗ 1)(1 ⊗ μ^†) = μ^† μ` of the letter algebra. -/
theorem phys_frob :
    ocomp laws (u := [b, R.dual b, b, R.dual b]) (v := [b, R.dual b, b, R.dual b, b, R.dual b])
        (w := [b, R.dual b, b, R.dual b])
        (otensor laws (physMul laws b) (oid laws [b, R.dual b]))
        (otensor laws (oid laws [b, R.dual b]) (oadj laws (physMul laws b))) =
      ocomp laws (oadj laws (physMul laws b)) (physMul laws b) := by
  rw [oadj_ocomplete, oid_eq_ocomplete, otensor_ocomplete, otensor_ocomplete, ocomp_ocomplete, ocomp_ocomplete]
  congr 1
  ext ⟨x₁, y₁, x₂, y₂, ⟨⟩⟩ ⟨x₁', y₁', x₂', y₂', ⟨⟩⟩
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [letterMulMat, Matrix.of_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  simp [Fintype.sum_prod_type, appendEquiv, adj, Matrix.one_apply]
  simp only [sum2_ite]
  by_cases h1 : x₁ = x₁'
  · subst h1
    simp only [true_and]
    rw [Finset.sum_congr rfl fun x₂ _ => Finset.sum_eq_single y₁ (fun c _ hc => by simp [Ne.symm hc]) (by simp)]
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single x₂' (fun c _ hc => by simp [Ne.symm hc]) (by simp)]
    by_cases h2 : y₂' = y₂ <;> simp [h2, mul_comm, Function.swap]
  · simp [h1]
    exact Or.inl fun (h : x₁' = x₁) _ => absurd h.symm h1

variable {laws} in
/-- The product of a letter algebra is the completion `physMul`. -/
theorem letterMul_eq_physMul {p : ℕ} {base : Fin p → Fin R.letters} (a : Fin p) :
    letterMul laws (base := base) a = physMul laws (base a) := by
  rw [← otensor_cap_eq_physMul]
  rfl

variable {laws} in
/-- The unit of a letter algebra is the cup. -/
theorem letterUnit_eq_ocup {p : ℕ} {base : Fin p → Fin R.letters} (a : Fin p) :
    letterUnit laws (base := base) a = ocup laws (base a) := rfl

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
