module

public import SymPlGH.Paper.Section17SlotPrograms

/-!
# Section 17: slot form with bits

The step "Clifford summands" of the proof of Lemma 17.27: in a Clifford summand a wire with the bit `d` carries
`ε^d` times an even matrix, so the coordinate space of a row of wires is a sum, over the bits of its wires, of rows of
even matrix slots. An array whose coordinates split into a part on the matrix slots and a part on the bits, summed
over the twist `τ`,
`A (y, d) (x, c) = Σ_τ M₀ τ y x * Bt τ d c`,
has slot form on these sums as soon as, at all bits `c`, `d`, the bit part is a fixed number times a weight of the
twist, `Bt τ d c = c₀ * w k τ`, and every weighted matrix part `Σ_τ w k τ • M₀ τ` has slot form on the matrix
slots: the block between two summands is the fixed number `c₀`, a move `num`, followed by the moves of the matrix part
of weight `k` (`slotForm_bits`).

* `bitsRow γ S`: the sum, over the bits `γ`, of the rows of slots of `S`; `bitsRowEquiv`, its coordinates.
* `bitsCoords`: the coordinates of an array on matrix slots and bits as coordinates of `bitsRow`.
* `numData`: the fixed data of the move `num` with a number.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17Slots

open Matrix

/-- **The sum, over the bits `γ`, of the rows of slots of a sum of rows of slots.** -/
def bitsRow (γ : Type) [Fintype γ] [DecidableEq γ] (S : SumRow) : SumRow where
  ι := γ × S.ι
  row p := S.row p.2

/-- The coordinates of the sum over the bits: a bit and a coordinate of `S`. -/
def bitsRowEquiv (γ : Type) [Fintype γ] [DecidableEq γ] (S : SumRow) :
    SumRowIdx (bitsRow γ S) ≃ γ × SumRowIdx S where
  toFun p := (p.1.1, ⟨p.1.2, p.2⟩)
  invFun q := ⟨(q.1, q.2.1), q.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Coordinates on matrix slots and bits**: a coordinate `x` read as its matrix part, a coordinate of `S` through
`e`, and its bit, as a coordinate of the sum over the bits. -/
def bitsCoords {X α γ : Type} [Fintype γ] [DecidableEq γ] (S : SumRow) (sp : X ≃ α × γ) (e : α ≃ SumRowIdx S) :
    X ≃ SumRowIdx (bitsRow γ S) :=
  (sp.trans ((Equiv.prodCongr e (Equiv.refl γ)).trans (Equiv.prodComm _ _))).trans (bitsRowEquiv γ S).symm

theorem bitsCoords_symm_apply {X α γ : Type} [Fintype γ] [DecidableEq γ] (S : SumRow) (sp : X ≃ α × γ)
    (e : α ≃ SumRowIdx S) (g : γ) (k : S.ι) (i : RowIdx (S.row k)) :
    (bitsCoords S sp e).symm ⟨(g, k), i⟩ = sp.symm (e.symm ⟨k, i⟩, g) := rfl

variable {K : Type} [CommRing K]

/-- **The fixed data of the move `num` with the number `c`.** -/
def numData (c : K) : Σ μ μ' : List Slot, Matrix (RowIdx μ') (RowIdx μ) K := ⟨[], [], fun _ _ => c⟩

theorem move_data_num (ρ : List Slot) (c : K) : (Move.num (K := K) ρ c).data = some (numData c) := rfl

theorem move_eval_num (ρ : List Slot) (c : K) : (Move.num (K := K) ρ c).eval = c • 1 := rfl

/-- **Slot form with bits** (Lemma 17.27, Clifford summands): an array whose coordinates split into a matrix part
and a bit part, summed over the twist, has slot form on the sums over the bits, with one move more and the numbers of
the bit parts added to the table, when at all bits the bit part is a number of `C` times a weight `w k` of the twist
and every weighted matrix part `Σ_τ w k τ • M₀ τ` has slot form on the matrix slots. -/
theorem slotForm_bits {X Y α β γ δ : Type} [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ] {κ : Type}
    (B : ℕ) (T : Set (Σ μ μ' : List Slot, Matrix (RowIdx μ') (RowIdx μ) K)) (C : Set K)
    (S S' : SumRow) (e : α ≃ SumRowIdx S) (e' : β ≃ SumRowIdx S') (sp : X ≃ α × γ) (sp' : Y ≃ β × δ)
    (w : κ → Fin 2 → K) (M₀ : Fin 2 → Matrix β α K) (Bt : Fin 2 → Matrix δ γ K)
    (hB : ∀ d c, ∃ c₀ ∈ C, ∃ k, ∀ τ, Bt τ d c = c₀ * w k τ)
    (hM : ∀ k, SlotForm B T S S' e e' (∑ τ, w k τ • M₀ τ))
    (A : Matrix Y X K) (hA : ∀ y x, A y x = ∑ τ, M₀ τ (sp' y).1 (sp x).1 * Bt τ (sp' y).2 (sp x).2) :
    SlotForm (B + 1) (T ∪ numData '' C) (bitsRow γ S) (bitsRow δ S') (bitsCoords S sp e) (bitsCoords S' sp' e') A := by
  rintro ⟨g, k⟩ ⟨g', k'⟩
  obtain ⟨c₀, hc₀, j, hj⟩ := hB g' g
  obtain ⟨p, hlen, hdata, heval⟩ := hM j k k'
  refine ⟨.cons (Move.num (S.row k) c₀) p, Nat.succ_le_succ hlen, ?_, fun i i' => ?_⟩
  · intro d hd
    have hd' : d ∈ (Move.num (K := K) (S.row k) c₀).data.toList ++ p.data := hd
    rw [move_data_num, List.mem_append] at hd'
    rcases hd' with hd | hd
    · rw [Option.mem_toList, Option.some_inj] at hd
      subst hd
      exact Or.inr ⟨c₀, hc₀, rfl⟩
    · exact Or.inl (hdata d hd)
  · show (p.eval * (Move.num (K := K) (S.row k) c₀).eval) i' i = _
    rw [move_eval_num, Matrix.mul_smul, Matrix.mul_one]
    change c₀ * p.eval i' i = _
    refine (congrArg (c₀ * ·) (heval i i')).trans ?_
    show c₀ * _ = A (sp'.symm (e'.symm ⟨k', i'⟩, g')) (sp.symm (e.symm ⟨k, i⟩, g))
    rw [hA]
    simp only [Equiv.apply_symm_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, hj]
    refine Finset.sum_congr rfl fun τ _ => ?_
    ring

end SymPlGH.Paper.Section17Slots
