module

public import SymPlGH.Evaluation.Odd.Fine.SlotOrderSector
/-!
# The exchange of two adjacent slots before the last two

Lemma 15.16 for two lifts at slots of one sort (`b` is moved to the end of the prefix
before `C` by exchanges inside that prefix, and the order change acts only on the identity prefix of every cell
matrix): the exchange of two adjacent slots `i`, `i + 1` of the sort list (`CodeFamily.adjSort`, `CodeFamily.adjMat`)
is the identity on the slots before `i` beside the exchange of the first two of the others (`orderMat_cons_succ`), so a
matrix opened by the slots before the last two stays opened by them when both slots lie before the last two
(`PairOpened.adjSwap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.CopyPartition Equiv Finset
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace CodeFamily

variable (F : CodeFamily σ)

/-- **The entries of the exchange between two orders for a permutation fixing the first slot**: the identity on the
first slot beside the exchange of the others. -/
theorem orderMat_cons_succ {m : ℕ} (w : Fin ((m + 1) + 2) → σ) (v : Fin (m + 2) → σ) (i j : Fin (m + 2))
    (x : F.X (w 0)) (ρ' : F.Tup v) (z : F.X (w 0)) (ρ : F.Tup (fun k : Fin (m + 2) => w k.succ)) :
    F.orderMat w (Fin.cons (w 0) v) (swap i.succ j.succ) (Fin.cons x ρ' : F.Tup (Fin.cons (w 0) v : Fin _ → σ))
        (Fin.cons z ρ : F.Tup w) =
      if x = z then F.orderMat (fun k : Fin (m + 2) => w k.succ) v (swap i j) ρ' ρ else 0 := by
  unfold orderMat
  rw [F.fρ_swap_succ]
  simp only [Matrix.mul_apply, conjTranspose_apply, sectorMat, of_apply, apply_ite star, star_one, star_zero,
    ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
  rw [localizeMatrix_apply, equalOffPorts_succEmb]
  have h0 : F.sectorEmb (Fin.cons (w 0) v : Fin _ → σ) (Fin.cons x ρ' : F.Tup (Fin.cons (w 0) v : Fin _ → σ)) 0 =
      F.sectorEmb w (Fin.cons z ρ : F.Tup w) 0 ↔ x = z := by
    simp only [sectorEmb, Sigma.mk.inj_iff]
    exact ⟨fun h => eq_of_heq h.2, fun h => ⟨rfl, h ▸ HEq.rfl⟩⟩
  rw [h0]
  by_cases hxz : x = z
  · simp only [hxz, ↓reduceIte]
    rfl
  · simp only [hxz, ↓reduceIte]

/-- The sorts with the slots `i`, `i + 1` exchanged, by recursion on `i`. -/
def adjSortAux : ℕ → (m : ℕ) → (Fin (m + 2) → σ) → Fin (m + 2) → σ
  | 0, _, w => frontSwap w
  | _ + 1, 0, w => w
  | i + 1, m + 1, w => Fin.cons (w 0) (adjSortAux i m (fun k : Fin (m + 2) => w k.succ))

/-- **The sorts with the slots `i`, `i + 1` exchanged.** -/
abbrev adjSort (m : ℕ) (w : Fin (m + 2) → σ) (i : ℕ) : Fin (m + 2) → σ := adjSortAux i m w
/-- The exchange of the slots `i`, `i + 1` as a permutation. -/
def adjPerm {m : ℕ} (i : ℕ) (hi : i + 1 < m + 2) : Perm (Fin (m + 2)) :=
  swap ⟨i, by omega⟩ ⟨i + 1, hi⟩


/-- **The exchange of two adjacent slots** between the frames on the two orders. -/
def adjMat {m : ℕ} (w : Fin (m + 2) → σ) (i : ℕ) (hi : i + 1 < m + 2) :
    Matrix (F.Tup (adjSort m w i)) (F.Tup w) ℂ :=
  F.orderMat w (adjSort m w i) (adjPerm i hi)

end CodeFamily

end SymPlGH.Evaluation.Frames

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.Evaluation.Frames Equiv
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}
  {Ya Yb : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb]

/-- **A matrix opened by the slots before the last two stays opened by them after the exchange of two adjacent slots
before the last two**, with the same matrix of the last two. -/
theorem PairOpened.adjSwap : ∀ {m : ℕ} {w : Fin (m + 2) → σ} (i : ℕ) (hi : i + 1 < m)
    {M : Matrix (F.Tup w × Yb) (F.Tup w × Ya) ℂ} {f : Matrix (F.Tup (lastTwo w) × Yb) (F.Tup (lastTwo w) × Ya) ℂ},
    PairOpened w M f →
      ∃ f', PairOpened (CodeFamily.adjSort m w i) ((F.adjMat w i (by omega) ⊗ₖ (1 : Matrix Yb Yb ℂ)) * M *
        ((F.adjMat w i (by omega))ᴴ ⊗ₖ (1 : Matrix Ya Ya ℂ))) f'
  | 0, _, i, hi, _, _, _ => absurd hi (by omega)
  | 1, _, i, hi, _, _, _ => absurd hi (by omega)
  | m + 2, w, 0, _, _, _, hM => ⟨_, PairOpened.frontSwap hM⟩
  | m + 2, w, i + 1, hi, _, _, hM => by
    obtain ⟨g, hg, hgf⟩ := hM
    have hU := F.orderMat_cons_succ (m := m + 1) w (CodeFamily.adjSort (m + 1) (fun k : Fin (m + 1 + 2) => w k.succ) i)
      (⟨i, by omega⟩ : Fin (m + 1 + 2)) ⟨i + 1, by omega⟩
    obtain ⟨f', hf'⟩ := PairOpened.adjSwap (w := slotTail w) i (by omega) hgf
    exact ⟨f', _, FirstOpened.conj_headLift hU hg, hf'⟩

end SymPlGH.Evaluation.Odd.Fine
