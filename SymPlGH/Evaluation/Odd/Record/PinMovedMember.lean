module

public import SymPlGH.Evaluation.Odd.Record.PinMovedRead
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleOpened
public import SymPlGH.Problem.CurrentCodeMapBankAssociator

/-!
# The reading with the pin moved past a letter is a member (Lemmas 15.17 and 13.19)

Lemma 15.17
(the opened words and the passages of the one-slot algebra), Lemma 13.19.

Over the local palette, for words `P` (the pins), `W₁`, `Wₖ`, `W₂` with isometric charts:

* `bank_assocInputLeft`, `bank_wireAssoc`: the reassociation of the input of a member, and the identity reassociation
  of three words as a member;
* `pinMovedRead_mem`: **the reading with the pin moved past `W₁` is a member** from `(W₁ (P Wₖ)) W₂` to `W₁ W₂`, when
  the pinned map is a member from `P ((W₁ Wₖ) W₂)` to `P (W₁ W₂)`, the passage of the pins through `W₁` is a member
  from `P W₁` to `W₁ P` and the counit of the pins is a member from `P` to the empty word.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
open scoped Kronecker

section Reassoc

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P) {n a b c : ℕ} {I J K E : Type} [Fintype I]
  [Fintype J] [Fintype K] [Fintype E] {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool}
  {word : Fin n → Bool} {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent} {s : Fin c → R.PortCurrent}
  {t : Fin n → R.PortCurrent} {A : Matrix (Fin a → Fin l ⊕ Fin r) I ℂ} {B : Matrix (Fin b → Fin l ⊕ Fin r) J ℂ}
  {C : Matrix (Fin c → Fin l ⊕ Fin r) K ℂ} {F : Matrix (Fin n → Fin l ⊕ Fin r) E ℂ}

/-- **The input of a member reassociated to the left.** -/
alias bank_assocInputLeft := SymPlGH.TwoSorted.ResiduePalette.currentCodeMapBank_assocInputLeft

variable [DecidableEq I] [DecidableEq J] [DecidableEq K]

/-- **The reassociation of three words is a member** from `(U V) W` to `U (V W)`, when the identities of the three
words are. -/
theorem bank_wireAssoc (hA : (1 : Matrix I I ℂ) ∈ R.currentCodeMapBank u u p p A A)
    (hB : (1 : Matrix J J ℂ) ∈ R.currentCodeMapBank v v q q B B)
    (hC : (1 : Matrix K K ℂ) ∈ R.currentCodeMapBank w w s s C C) :
    (1 : Matrix (I × (J × K)) (I × (J × K)) ℂ).submatrix id (Equiv.prodAssoc I J K) ∈
      R.currentCodeMapBank (Fin.append (Fin.append u v) w) (Fin.append u (Fin.append v w))
        (Fin.append (Fin.append p q) s) (Fin.append p (Fin.append q s))
        (orderedProductChart (orderedProductChart A B) C) (orderedProductChart A (orderedProductChart B C)) := by
  have h := R.currentCodeMapBank_parallel hA (R.currentCodeMapBank_parallel hB hC)
  rw [one_kronecker_one, one_kronecker_one] at h
  exact bank_assocInputLeft R h

end Reassoc

section Moved

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)
  {A Y₁ V Y₂ : Type} [Fintype A] [DecidableEq A] [Fintype Y₁] [DecidableEq Y₁] [Fintype V] [DecidableEq V]
  [Fintype Y₂] [DecidableEq Y₂]
  {nP n₁ nk n₂ : ℕ} {sP : Fin nP → Bool} {s₁ : Fin n₁ → Bool} {sk : Fin nk → Bool} {s₂ : Fin n₂ → Bool}
  {s₀ : Fin 0 → Bool} {cP : Fin nP → R.PortCurrent} {c₁ : Fin n₁ → R.PortCurrent} {ck : Fin nk → R.PortCurrent}
  {c₂ : Fin n₂ → R.PortCurrent} {c₀ : Fin 0 → R.PortCurrent}
  {χP : Matrix (Fin nP → Fin l ⊕ Fin r) A ℂ} {χ₁ : Matrix (Fin n₁ → Fin l ⊕ Fin r) Y₁ ℂ}
  {χk : Matrix (Fin nk → Fin l ⊕ Fin r) V ℂ} {χ₂ : Matrix (Fin n₂ → Fin l ⊕ Fin r) Y₂ ℂ}

include R in
/-- The reading with the pin moved past the first letter as a product of the passage of the pins, the
reassociations, the pinned map and the counit of the pins. -/
theorem pinMovedRead_eq_prod (M : Matrix (A × (Y₁ × Y₂)) (A × ((Y₁ × V) × Y₂)) ℂ) (B : Matrix (Y₁ × A) (A × Y₁) ℂ) :
    pinMovedRead M B = (((CodeFamily.Carrier.onesRow A ⊗ₖ ((1 : Matrix Y₁ Y₁ ℂ) ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))) *
      ((M.submatrix id (Equiv.prodAssoc A (Y₁ × V) Y₂) *
        ((1 : Matrix (A × (Y₁ × V)) (A × (Y₁ × V)) ℂ).submatrix id (Equiv.prodAssoc A Y₁ V) ⊗ₖ
          (1 : Matrix Y₂ Y₂ ℂ))) * ((Bᴴ ⊗ₖ (1 : Matrix V V ℂ)) ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)))) *
      ((1 : Matrix ((Y₁ × A) × V) ((Y₁ × A) × V) ℂ).submatrix id (Equiv.prodAssoc Y₁ A V).symm ⊗ₖ
        (1 : Matrix Y₂ Y₂ ℂ))).submatrix (Equiv.punitProd (Y₁ × Y₂)).symm id := by
  ext ⟨y₁', y₂'⟩ ⟨⟨y₁, ⟨t, v⟩⟩, y₂⟩
  simp only [pinMovedRead, Matrix.submatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply, CodeFamily.Carrier.onesRow,
    Matrix.of_apply, Equiv.punitProd_symm_apply, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, id, one_mul,
    mul_one, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **The reading with the pin moved past the first letter is a member** (Lemmas 15.17 and 13.19): from
`(W₁ (P Wₖ)) W₂` to `W₁ W₂`, when the pinned map is a member from `P ((W₁ Wₖ) W₂)` to `P (W₁ W₂)`, the adjoint of the
passage of the pins through `W₁` is a member from `W₁ P` to `P W₁`, the counit of the pins is a member from `P` to
the empty word and the identities of the words are members. -/
theorem pinMovedRead_mem (iP : χPᴴ * χP = 1) (i₁ : χ₁ᴴ * χ₁ = 1) (ik : χkᴴ * χk = 1) (i₂ : χ₂ᴴ * χ₂ = 1)
    (wP : (1 : Matrix A A ℂ) ∈ R.currentCodeMapBank sP sP cP cP χP χP)
    (w₁ : (1 : Matrix Y₁ Y₁ ℂ) ∈ R.currentCodeMapBank s₁ s₁ c₁ c₁ χ₁ χ₁)
    (wk : (1 : Matrix V V ℂ) ∈ R.currentCodeMapBank sk sk ck ck χk χk)
    (w₂ : (1 : Matrix Y₂ Y₂ ℂ) ∈ R.currentCodeMapBank s₂ s₂ c₂ c₂ χ₂ χ₂)
    (hκ : CodeFamily.Carrier.onesRow A ∈ R.currentCodeMapBank sP s₀ cP c₀ χP (fun _ _ => (1 : ℂ)))
    {M : Matrix (A × (Y₁ × Y₂)) (A × ((Y₁ × V) × Y₂)) ℂ}
    (hM : M ∈ R.currentCodeMapBank (Fin.append sP (Fin.append (Fin.append s₁ sk) s₂)) (Fin.append sP (Fin.append s₁ s₂))
      (Fin.append cP (Fin.append (Fin.append c₁ ck) c₂)) (Fin.append cP (Fin.append c₁ c₂))
      (orderedProductChart χP (orderedProductChart (orderedProductChart χ₁ χk) χ₂))
      (orderedProductChart χP (orderedProductChart χ₁ χ₂)))
    {B : Matrix (Y₁ × A) (A × Y₁) ℂ}
    (hB : Bᴴ ∈ R.currentCodeMapBank (Fin.append s₁ sP) (Fin.append sP s₁) (Fin.append c₁ cP) (Fin.append cP c₁)
      (orderedProductChart χ₁ χP) (orderedProductChart χP χ₁)) :
    pinMovedRead M B ∈ R.currentCodeMapBank (Fin.append (Fin.append s₁ (Fin.append sP sk)) s₂) (Fin.append s₁ s₂)
      (Fin.append (Fin.append c₁ (Fin.append cP ck)) c₂) (Fin.append c₁ c₂)
      (orderedProductChart (orderedProductChart χ₁ (orderedProductChart χP χk)) χ₂)
      (orderedProductChart χ₁ χ₂) := by
  have hS := R.currentCodeMapBank_parallel (bank_wireAssoc R wP w₁ wk) w₂
  have hM₁ := bank_assocInputLeft R hM
  have hN₁ := R.currentCodeMapBank_series (chart_iso_classical (orderedProductChart_isometry _ _
    (orderedProductChart_isometry _ _ iP (orderedProductChart_isometry _ _ i₁ ik)) i₂)) hS hM₁
  have hB₂ := R.currentCodeMapBank_parallel (R.currentCodeMapBank_parallel hB wk) w₂
  have hN₂ := R.currentCodeMapBank_series (chart_iso_classical (orderedProductChart_isometry _ _
    (orderedProductChart_isometry _ _ (orderedProductChart_isometry _ _ iP i₁) ik) i₂)) hB₂ hN₁
  have hK := R.currentCodeMapBank_parallel hκ (R.currentCodeMapBank_parallel w₁ w₂)
  have hN₃ := R.currentCodeMapBank_series (chart_iso_classical (orderedProductChart_isometry _ _ iP
    (orderedProductChart_isometry _ _ i₁ i₂))) hN₂ hK
  have hw := R.currentCodeMapBank_parallel (R.currentCodeMapBank_parallel w₁ wP) wk
  rw [one_kronecker_one, one_kronecker_one] at hw
  have hT := R.currentCodeMapBank_parallel (R.currentCodeMapBank_assocInputRight hw) w₂
  have hN₄ := R.currentCodeMapBank_series (chart_iso_classical (orderedProductChart_isometry _ _
    (orderedProductChart_isometry _ _ (orderedProductChart_isometry _ _ i₁ iP) ik) i₂)) hT hN₃
  have h := R.currentCodeMapBank_recastCuts hN₄ rfl (Nat.zero_add _).symm rfl
    (by rw [Fin.append_left_nil s₀ _ rfl]) rfl (by rw [Fin.append_left_nil c₀ _ rfl])
    (Equiv.refl _) (Equiv.punitProd (Y₁ × Y₂)).symm rfl (by
      ext z ⟨y₁, y₂⟩
      change (1 : ℂ) * orderedProductChart χ₁ χ₂ _ (y₁, y₂) = orderedProductChart χ₁ χ₂ z (y₁, y₂)
      rw [one_mul]
      exact congrArg (fun z' => orderedProductChart χ₁ χ₂ z' (y₁, y₂))
        (funext fun i => congrArg z (Fin.ext (Nat.zero_add _))))
  rw [pinMovedRead_eq_prod R M B]
  exact h

end Moved

end SymPlGH.Evaluation.Odd.Record
