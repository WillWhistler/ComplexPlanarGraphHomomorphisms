module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreBlocks
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CompiledRefExpr

/-!
# Absorption of label conditions in the labelled evaluation

The readers are placed at the half-edges, including both sides of a gate, and summed independently over all
reader ports, with contraction at fixed tags (Lemmas 17.19 and 17.27).

On the coordinates of a word (a label path and coordinates of the letters), a predicate on label
paths gives a diagonal projector (`Dq`). A matrix is **path-diagonal with support `Q`**
(`PathDiag`) when its nonzero entries keep the label path and the path satisfies `Q`: a reader in
the labelled evaluation is such a matrix, with `Q` the condition on the transition it reads. Such a
matrix absorbs the projector of `Q` on both sides and commutes with every path projector
(`PathDiag.Dq_mul`, `PathDiag.mul_Dq`, `PathDiag.comm`). Labels at positions of a path are read
uniformly in the word (`lab`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Evaluation.Odd.Record Matrix
open scoped BigOperators Kronecker

variable {n : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] {dim : Fin n → ℕ}

/-- The label at a position of a path, uniformly in the word. -/
def lab {w : List (Fin n)} (p : Path Λ w) (i : ℕ) : Λ :=
  if h : i < w.length + 1 then p ⟨i, h⟩ else p 0

open Classical in
/-- **The projector of a predicate on label paths.** -/
def Dq (dim : Fin n → ℕ) {w : List (Fin n)} (Q : Path Λ w → Prop) :
    Matrix (Path Λ w × WordIdx dim w) (Path Λ w × WordIdx dim w) ℂ :=
  Matrix.diagonal fun x => if Q x.1 then 1 else 0

/-- **A path-diagonal matrix with support `Q`**: its nonzero entries keep the label path, which
satisfies `Q`. -/
def PathDiag {w : List (Fin n)} (M : Matrix (Path Λ w × WordIdx dim w) (Path Λ w × WordIdx dim w) ℂ)
    (Q : Path Λ w → Prop) : Prop :=
  ∀ q j p i, M (q, j) (p, i) ≠ 0 → q = p ∧ Q p

variable {w : List (Fin n)}

open Classical in
/-- The path projection on the left, entrywise. -/
theorem Dq_mul_apply {X : Type} (Q : Path Λ w → Prop) (M : Matrix (Path Λ w × WordIdx dim w) X ℂ)
    (x : Path Λ w × WordIdx dim w) (y : X) : (Dq dim Q * M) x y = (if Q x.1 then 1 else 0) * M x y := by
  rw [Dq, Matrix.diagonal_mul]

open Classical in
/-- The path projection on the right, entrywise. -/
theorem mul_Dq_apply {X : Type} (Q : Path Λ w → Prop) (M : Matrix X (Path Λ w × WordIdx dim w) ℂ)
    (x : X) (y : Path Λ w × WordIdx dim w) : (M * Dq dim Q) x y = M x y * (if Q y.1 then 1 else 0) := by
  rw [Dq, Matrix.mul_diagonal]

/-- A path-diagonal matrix commutes with every path-diagonal projection. -/
theorem PathDiag.comm {M : Matrix (Path Λ w × WordIdx dim w) (Path Λ w × WordIdx dim w) ℂ} {Q : Path Λ w → Prop}
    (h : PathDiag M Q) (Q' : Path Λ w → Prop) : Dq dim Q' * M = M * Dq dim Q' := by
  classical
  ext ⟨q, j⟩ ⟨p, i⟩
  rw [Dq_mul_apply, mul_Dq_apply]
  by_cases hM : M (q, j) (p, i) = 0
  · rw [hM, mul_zero, zero_mul]
  · obtain ⟨rfl, -⟩ := h q j p i hM
    rw [mul_comm]

/-! ## Positional predicates across two words -/

/-- The projector of a predicate on the labels by position. -/
abbrev DqL (dim : Fin n → ℕ) (w : List (Fin n)) (Qf : (ℕ → Λ) → Prop) :
    Matrix (Path Λ w × WordIdx dim w) (Path Λ w × WordIdx dim w) ℂ :=
  Dq dim (fun p : Path Λ w => Qf (lab p))

/-- **A matrix keeping the labels by position, with support `Qf`.** -/
def LabDiag {w w' : List (Fin n)} (M : Matrix (Path Λ w' × WordIdx dim w') (Path Λ w × WordIdx dim w) ℂ)
    (Qf : (ℕ → Λ) → Prop) : Prop :=
  ∀ q j p i, M (q, j) (p, i) ≠ 0 → lab q = lab p ∧ Qf (lab p)

variable {w' : List (Fin n)}

/-- A label-diagonal matrix commutes with every label projection. -/
theorem LabDiag.comm {M : Matrix (Path Λ w' × WordIdx dim w') (Path Λ w × WordIdx dim w) ℂ}
    {Qf : (ℕ → Λ) → Prop} (h : LabDiag M Qf) (Qf' : (ℕ → Λ) → Prop) :
    DqL dim w' Qf' * M = M * DqL dim w Qf' := by
  classical
  ext ⟨q, j⟩ ⟨p, i⟩
  rw [Dq_mul_apply, mul_Dq_apply]
  by_cases hM : M (q, j) (p, i) = 0
  · rw [hM, mul_zero, zero_mul]
  · obtain ⟨hl, -⟩ := h q j p i hM
    simp only [hl]
    rw [mul_comm]

/-- Label-diagonal matrices compose, with the conjunction of conditions. -/
theorem LabDiag.mul {w'' : List (Fin n)} {M₁ : Matrix (Path Λ w' × WordIdx dim w') (Path Λ w × WordIdx dim w) ℂ}
    {M₂ : Matrix (Path Λ w'' × WordIdx dim w'') (Path Λ w' × WordIdx dim w') ℂ} {Q₁ Q₂ : (ℕ → Λ) → Prop}
    (h₁ : LabDiag M₁ Q₁) (h₂ : LabDiag M₂ Q₂) : LabDiag (M₂ * M₁) (fun f => Q₁ f ∧ Q₂ f) := by
  intro q j p i h
  rw [Matrix.mul_apply] at h
  obtain ⟨⟨r, k⟩, -, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨e₂, hQ₂⟩ := h₂ q j r k (left_ne_zero_of_mul hr)
  obtain ⟨e₁, hQ₁⟩ := h₁ r k p i (right_ne_zero_of_mul hr)
  exact ⟨e₂.trans e₁, hQ₁, e₁ ▸ hQ₂⟩

/-- Label-diagonality passes to any weaker condition. -/
theorem LabDiag.congr {M : Matrix (Path Λ w' × WordIdx dim w') (Path Λ w × WordIdx dim w) ℂ}
    {Q Q' : (ℕ → Λ) → Prop} (h : LabDiag M Q) (e : ∀ f, Q f → Q' f) : LabDiag M Q' :=
  fun q j p i hM => ⟨(h q j p i hM).1, e _ (h q j p i hM).2⟩

/-! ## Labels of parts of a concatenation -/

/-- Labels read from a position on. -/
def shiftL (m : ℕ) (f : ℕ → Λ) : ℕ → Λ := fun k => f (m + k)

variable {A : Type} {inp out : A → List (Fin n)}
  (blk : ∀ a, Path Λ (inp a) → Path Λ (out a) → Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) ℂ)

/-- The block value of a layer depends only on the block of its atom. -/
theorem lvalB_layer_congr (blk' : ∀ a, Path Λ (inp a) → Path Λ (out a) → Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) ℂ)
    (l r : List (Fin n)) {u v : List (Fin n)} (e : PExpr A inp out u v) (he : lvalB blk' e = lvalB blk e) :
    lvalB blk' (.tensor (.tensor (.id l) e) (.id r)) = lvalB blk (.tensor (.tensor (.id l) e) (.id r)) := by
  ext x y
  show lvalB blk' (.tensor (.id l) e) _ _ * (1 : Matrix (Path Λ r × WordIdx dim r) (Path Λ r × WordIdx dim r) ℂ) _ _ =
    lvalB blk (.tensor (.id l) e) _ _ * (1 : Matrix (Path Λ r × WordIdx dim r) (Path Λ r × WordIdx dim r) ℂ) _ _
  show ((1 : Matrix (Path Λ l × WordIdx dim l) (Path Λ l × WordIdx dim l) ℂ) _ _ * lvalB blk' e _ _) * _ =
    ((1 : Matrix (Path Λ l × WordIdx dim l) (Path Λ l × WordIdx dim l) ℂ) _ _ * lvalB blk e _ _) * _
  rw [he]

/-- Statements on labelled evaluations by positions pass along transports of the words. -/
theorem castP_rec {u u' v v' : List (Fin n)} (hu : u = u') (hv : v = v') (e : PExpr A inp out u v)
    (P : ∀ {u v : List (Fin n)}, PExpr A inp out u v → Prop) (h : P e) : P (castP hu hv e) := by
  subst hu; subst hv; exact h

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
