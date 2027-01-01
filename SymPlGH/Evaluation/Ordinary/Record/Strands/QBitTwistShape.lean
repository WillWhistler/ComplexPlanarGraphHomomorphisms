module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBitTwistProj
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBitConfig
public import SymPlGH.Evaluation.Ordinary.Record.Strands.EdgeKeyedPar

/-!
# The twist of a generator at one port read on the fibre

See Lemma 17.27.

A label-keeping letter operator at one position acts on the Kronecker block of a word through its shape
(`posOp_single_kron`). So the relation of an untwisted and a twisted generator at a port on the range of a projector at
that position holds on the Kronecker block when the shapes of the products are multiples (`twist_of_shape`). An
operator at the head of a word is a multiple of another when its blocks are at every intermediate label the rest of the
word reaches (`shapeAt_cons_zero_smul`); further on, when the operators on the rest are at every label the head letter
reaches (`shapeAt_cons_succ_smul`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Matrix LabelProp Strand SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word
open scoped BigOperators Kronecker

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

section Shape

variable {Lt : Type} {F : Alphabet Lt} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Lt → Prop} {reader : ∀ W : Word Lt, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {n : ℕ} (σ : Fin n → Lt)

/-- A product of label-keeping letter operators keeps the labels. -/
theorem labels_mul (A B : ∀ x, Matrix (Fin (pdim Φ σ x)) (Fin (pdim Φ σ x)) ℂ)
    (hA : ∀ x s s', A x s s' ≠ 0 → coordLabels Φ σ x s = coordLabels Φ σ x s')
    (hB : ∀ x s s', B x s s' ≠ 0 → coordLabels Φ σ x s = coordLabels Φ σ x s') :
    ∀ x s s', (A x * B x) s s' ≠ 0 → coordLabels Φ σ x s = coordLabels Φ σ x s' := by
  intro x s s' h
  rw [Matrix.mul_apply] at h
  obtain ⟨s'', -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact (hA x s s'' (left_ne_zero_of_mul hs)).trans (hB x s'' s' (right_ne_zero_of_mul hs))

/-- **A label-keeping letter operator at one position acts on the Kronecker block of a word through its shape.** -/
theorem posOp_single_kron (M : ∀ x, Matrix (Fin (pdim Φ σ x)) (Fin (pdim Φ σ x)) ℂ)
    (hM : ∀ x s s', M x s s' ≠ 0 → coordLabels Φ σ x s = coordLabels Φ σ x s') (w : List (Fin n)) (m : ℕ)
    (a c : J₀) :
    posOp w (PosFam.single m M) * kronAt Φ σ w a c =
      kronAt Φ σ w a c * shapeAt Φ σ (colBlocks Φ σ M) w m a c := by
  rw [← kronAt_posOp Φ σ w _ (labelDiag_single Φ σ m M hM) a c, Matrix.mul_assoc (kronAt Φ σ w a c),
    Matrix.mul_assoc (kronAt Φ σ w a c)]
  rw [kronAt_conj_posOp_single Φ σ M hM w m a c]

/-- **The relation of an untwisted and a twisted generator at a port on the range of a projector at that position
holds on the Kronecker block** when the shapes of the products are multiples. -/
theorem twist_of_shape (w : List (Fin n)) (m : ℕ) (A B Pm : ∀ x, Matrix (Fin (pdim Φ σ x)) (Fin (pdim Φ σ x)) ℂ)
    (hA : ∀ x s s', A x s s' ≠ 0 → coordLabels Φ σ x s = coordLabels Φ σ x s')
    (hB : ∀ x s s', B x s s' ≠ 0 → coordLabels Φ σ x s = coordLabels Φ σ x s')
    (hP : ∀ x s s', Pm x s s' ≠ 0 → coordLabels Φ σ x s = coordLabels Φ σ x s') (a c : J₀) (κ : ℂ)
    (h : shapeAt Φ σ (colBlocks Φ σ (fun x => A x * Pm x)) w m a c =
      κ • shapeAt Φ σ (colBlocks Φ σ (fun x => Pm x * B x)) w m a c) :
    posOp w (PosFam.single m A) * posOp w (PosFam.single m Pm) * kronAt Φ σ w a c =
      κ • (posOp w (PosFam.single m Pm) * posOp w (PosFam.single m B) * kronAt Φ σ w a c) := by
  rw [← posOp_single_mul, ← posOp_single_mul,
    posOp_single_kron Φ σ _ (labels_mul Φ σ A Pm hA hP) w m a c,
    posOp_single_kron Φ σ _ (labels_mul Φ σ Pm B hP hB) w m a c, h, Matrix.mul_smul]

/-- **An operator at the head of a word is a multiple of another** when its blocks are at every intermediate label
the rest of the word reaches. -/
theorem shapeAt_cons_zero_smul
    (H H' : ∀ x : Fin n, ∀ a b : J₀, Matrix (Φ.Idx (.letter (σ x)) a b) (Φ.Idx (.letter (σ x)) a b) ℂ)
    (x : Fin n) (u : List (Fin n)) (a c : J₀) (κ : ℂ)
    (h : ∀ j, Nonempty (Φ.Idx (ofList σ u) j c) → H x a j = κ • H' x a j) :
    shapeAt Φ σ H (x :: u) 0 a c = κ • shapeAt Φ σ H' (x :: u) 0 a c := by
  have hk : relKron Φ (H x) (fun a b => (1 : Matrix (Φ.Idx (ofList σ u) a b) (Φ.Idx (ofList σ u) a b) ℂ)) a c =
      κ • relKron Φ (H' x) (fun a b => (1 : Matrix (Φ.Idx (ofList σ u) a b) (Φ.Idx (ofList σ u) a b) ℂ)) a c := by
    unfold relKron
    rw [← Matrix.blockDiagonal'_smul]
    congr 1
    funext j
    by_cases hj : Nonempty (Φ.Idx (ofList σ u) j c)
    · rw [h j hj, Matrix.smul_kronecker]
      rfl
    · ext ⟨_, q⟩ _
      exact (hj ⟨q⟩).elim
  simp only [shapeAt]
  rw [hk, Matrix.mul_smul, Matrix.smul_mul]

/-- **An operator further on in a word is a multiple of another** when its operators on the rest are at every label
the head letter reaches. -/
theorem shapeAt_cons_succ_smul
    (H H' : ∀ x : Fin n, ∀ a b : J₀, Matrix (Φ.Idx (.letter (σ x)) a b) (Φ.Idx (.letter (σ x)) a b) ℂ)
    (y : Fin n) (u : List (Fin n)) (m : ℕ) (a c : J₀) (κ : ℂ)
    (h : ∀ j, Nonempty (Φ.Idx (.letter (σ y)) a j) → shapeAt Φ σ H u m j c = κ • shapeAt Φ σ H' u m j c) :
    shapeAt Φ σ H (y :: u) (m + 1) a c = κ • shapeAt Φ σ H' (y :: u) (m + 1) a c := by
  have hk : relKron Φ (fun a b => (1 : Matrix (Φ.Idx (.letter (σ y)) a b) (Φ.Idx (.letter (σ y)) a b) ℂ))
      (shapeAt Φ σ H u m) a c =
      κ • relKron Φ (fun a b => (1 : Matrix (Φ.Idx (.letter (σ y)) a b) (Φ.Idx (.letter (σ y)) a b) ℂ))
        (shapeAt Φ σ H' u m) a c := by
    unfold relKron
    rw [← Matrix.blockDiagonal'_smul]
    congr 1
    funext j
    by_cases hj : Nonempty (Φ.Idx (.letter (σ y)) a j)
    · rw [h j hj, Matrix.kronecker_smul]
      rfl
    · ext ⟨q, _⟩ _
      exact (hj ⟨q⟩).elim
  simp only [shapeAt]
  rw [hk, Matrix.mul_smul, Matrix.smul_mul]

end Shape

end SymPlGH.Evaluation.Ordinary.TypedRecord
