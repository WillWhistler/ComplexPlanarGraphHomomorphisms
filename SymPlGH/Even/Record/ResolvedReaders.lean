module

public import SymPlGH.Even.Record.ResolvedDatum

/-!
# The opened readers on a resolved frame

Section 13 (the opening of a natural action `θ` at the copy `i` of the code is
`Θ_i`, the sum over the points `x` of the code of the reader projection `E_x` of the letter tensored with the
multiplication by the image `h_(i,x) = γ_i(e_x)`), Lemma 13.19 (a reader which is a natural
dagger action of a code splits a strand into orthogonal bimodule projections `Θ_i` summing to the identity).

* `actionReader m h ρ = ∑ₓ R(h x) ⊗ ρ x` on `K ⊗ Y`, and its laws for any product (`actionReader_left`,
  `actionReader_herm`, `actionReader_mul`, `actionReader_sum`, `actionReader_transport`);
* `ResolvedRecordInputs.withResolvedReaders`: the inputs whose reader of the letter `a` at the slot `i` is
  `∑ₓ R(h_(i,x)) ⊗ ρₓ`, for the points `pts a` of the code of its sort and the projections `rd a` of its reader;
* `resolvedReader_laws`: these readers have the reader laws of the datum, given their right linearity
  (`ResolvedReadersRight`): left linearity by associativity, self-adjoint, orthogonal and summing to the identity by
  the laws of the points and of the projections, and carried by the slot permutations by rule 2.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Even.Record

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

section Generic

variable {G Y X : Type} [Fintype G] [DecidableEq G] [Fintype Y] [DecidableEq Y] [Fintype X]

/-- **The reader of an action** `∑ₓ R(h x) ⊗ ρ x` on `K ⊗ Y` (Lemma 13.23). -/
def actionReader (m : Matrix G (G × G) ℂ) (h : X → G → ℂ) (ρ : X → Matrix Y Y ℂ) :
    Matrix (G × Y) (G × Y) ℂ :=
  ∑ x, rightMulM m (h x) ⊗ₖ ρ x

/-- The entries of the action reader, in closed form. -/
theorem actionReader_apply (m : Matrix G (G × G) ℂ) (h : X → G → ℂ) (ρ : X → Matrix Y Y ℂ)
    (p q : G × Y) :
    actionReader m h ρ p q = ∑ x, (∑ s, m p.1 (q.1, s) * h x s) * ρ x p.2 q.2 := by
  simp [actionReader, Matrix.sum_apply, rightMulM]

/-- The action reader is a map of left modules. -/
theorem actionReader_left (m : Matrix G (G × G) ℂ)
    (hm : ∀ i a b d, ∑ t, m i (t, d) * m t (a, b) = ∑ t, m i (a, t) * m t (b, d))
    (h : X → G → ℂ) (ρ : X → Matrix Y Y ℂ) (p : G × Y) (a₀ b₀ : G) (y : Y) :
    ∑ t, actionReader m h ρ p (t, y) * m t (a₀, b₀) =
      ∑ s, ∑ y₁, m p.1 (a₀, s) * (if y₁ = p.2 then 1 else 0) * actionReader m h ρ (s, y₁) (b₀, y) := by
  simp only [actionReader_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  calc ∑ t, (∑ x, (∑ s, m p.1 (t, s) * h x s) * ρ x p.2 y) * m t (a₀, b₀)
      = ∑ x, ∑ s, (∑ t, m p.1 (t, s) * m t (a₀, b₀)) * h x s * ρ x p.2 y := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring
    _ = ∑ x, ∑ s, (∑ t, m p.1 (a₀, t) * m t (b₀, s)) * h x s * ρ x p.2 y := by
        simp only [hm]
    _ = _ := by
        symm
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring

/-- The action reader is Hermitian when the right multiplications and the projections are. -/
theorem actionReader_herm (m : Matrix G (G × G) ℂ) (h : X → G → ℂ) (ρ : X → Matrix Y Y ℂ)
    (hR : ∀ x, (rightMulM m (h x))ᴴ = rightMulM m (h x)) (hρ : ∀ x, (ρ x)ᴴ = ρ x) :
    (actionReader m h ρ)ᴴ = actionReader m h ρ := by
  simp only [actionReader, conjTranspose_sum, conjTranspose_kronecker, hR, hρ]

variable [DecidableEq X]

/-- Two readers of the same action at two slots multiply as the coordinate idempotents. -/
theorem actionReader_mul (m : Matrix G (G × G) ℂ) {N : Type} [DecidableEq N] (h : N → X → G → ℂ)
    (ρ : X → Matrix Y Y ℂ)
    (hmul : ∀ i j x, rightMulM m (h i x) * rightMulM m (h j x) =
      if i = j then rightMulM m (h i x) else 0)
    (hρ : ∀ x x', ρ x * ρ x' = if x = x' then ρ x else 0) (i j : N) :
    actionReader m (h i) ρ * actionReader m (h j) ρ =
      if i = j then actionReader m (h i) ρ else 0 := by
  simp only [actionReader, Finset.sum_mul_sum, ← mul_kronecker_mul, hρ]
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_eq_single x (fun x' _ hx => by simp [Ne.symm hx])
    (by simp)]
  simp only [ite_true, hmul]
  split_ifs <;> simp

/-- The readers of an action at all slots sum to the identity. -/
theorem actionReader_sum (m : Matrix G (G × G) ℂ) {N : Type} [Fintype N] (h : N → X → G → ℂ)
    (ρ : X → Matrix Y Y ℂ) (hsum : ∀ x, ∑ i, rightMulM m (h i x) = 1) (hρ : ∑ x, ρ x = 1) :
    ∑ i, actionReader m (h i) ρ = 1 := by
  simp only [actionReader]
  rw [Finset.sum_comm]
  have split : ∀ x, ∑ i, rightMulM m (h i x) ⊗ₖ ρ x = (∑ i, rightMulM m (h i x)) ⊗ₖ ρ x := fun x => by
    ext p q
    simp [Matrix.sum_apply, Finset.sum_mul]
  simp only [split, hsum]
  have one : ∑ x, (1 : Matrix G G ℂ) ⊗ₖ ρ x = (1 : Matrix G G ℂ) ⊗ₖ ∑ x, ρ x := by
    ext p q
    simp [Matrix.sum_apply, Finset.mul_sum]
  rw [one, hρ, one_kronecker_one]

/-- An automorphism carrying the coordinate idempotents of a slot to those of another slot carries
the reader at the first slot to the reader at the second. -/
theorem actionReader_transport (m : Matrix G (G × G) ℂ) (A : Matrix G G ℂ) (h h' : X → G → ℂ)
    (ρ : X → Matrix Y Y ℂ) (hA : ∀ x, A * rightMulM m (h x) = rightMulM m (h' x) * A) :
    (A ⊗ₖ (1 : Matrix Y Y ℂ)) * actionReader m h ρ = actionReader m h' ρ * (A ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  simp only [actionReader, Finset.mul_sum, Finset.sum_mul, ← mul_kronecker_mul, hA, Matrix.one_mul,
    Matrix.mul_one]

end Generic

variable {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k letters : ℕ} {dim : Fin letters → ℕ}
  {dual : Fin letters → Fin letters} {Fr : ResolvedFrame (SlotPerm slots) k}

/-- **The inputs with the opened readers of the letters** (Lemmas 13.23 and 13.19): the reader of the letter `a` at the
slot `i` of its sort is `∑ₓ R(h_(i,x)) ⊗ ρₓ`, for the points `pts a` of the code of its sort and the projections
`rd a` of its reader. -/
def ResolvedRecordInputs.withResolvedReaders (I : ResolvedRecordInputs slots k letters dim dual)
    (pts : ∀ a, SortPoints Fr (I.letterSort a)) (rd : ∀ a, ResolvedReader (pts a) (Fin (dim a))) :
    ResolvedRecordInputs slots k letters dim dual :=
  { I with reader := fun a i => actionReader Fr.mul ((pts a).h i) (rd a).proj }

/-- **The right linearity of the opened readers** (Lemma 13.19): each reader commutes with the right action of the
reference through the passage of its letter. -/
def ResolvedReadersRight (Lt : ResolvedLetters Fr letters dim) (I : ResolvedRecordInputs slots k letters dim dual)
    (pts : ∀ a, SortPoints Fr (I.letterSort a)) (rd : ∀ a, ResolvedReader (pts a) (Fin (dim a))) : Prop :=
  ∀ a i, (resolvedData Fr Lt (I.withResolvedReaders pts rd)).reader a i *
      (resolvedData Fr Lt (I.withResolvedReaders pts rd)).rightAct a =
    (resolvedData Fr Lt (I.withResolvedReaders pts rd)).rightAct a *
      ((resolvedData Fr Lt (I.withResolvedReaders pts rd)).reader a i ⊗ₖ 1)

/-- **The reader laws of the opened readers** (Lemmas 13.23 and 13.19), given their right linearity. -/
theorem resolvedReader_laws (Lt : ResolvedLetters Fr letters dim) (I : ResolvedRecordInputs slots k letters dim dual)
    (pts : ∀ a, SortPoints Fr (I.letterSort a)) (rd : ∀ a, ResolvedReader (pts a) (Fin (dim a)))
    (right : ResolvedReadersRight Lt I pts rd) : ReaderLaws (resolvedData Fr Lt (I.withResolvedReaders pts rd)) where
  reader_left a i p a₀ b₀ y := actionReader_left Fr.mul Fr.mul_assoc ((pts a).h i) (rd a).proj p a₀ b₀ y
  reader_right := right
  reader_herm a i := actionReader_herm Fr.mul ((pts a).h i) (rd a).proj (fun x => (pts a).herm i x)
    (fun x => (rd a).herm x)
  reader_orth a i j := actionReader_mul Fr.mul (pts a).h (rd a).proj (fun i j x => (pts a).mul i j x) (rd a).orth i j
  reader_sum a := actionReader_sum Fr.mul (pts a).h (rd a).proj (fun x => (pts a).sum x) (rd a).sum
  reader_slotAction a i g := actionReader_transport Fr.mul (Fr.α g) ((pts a).h i)
    ((pts a).h (g (I.letterSort a) i)) (rd a).proj (fun x => (pts a).moves g i x)

end SymPlGH.Even.Record
