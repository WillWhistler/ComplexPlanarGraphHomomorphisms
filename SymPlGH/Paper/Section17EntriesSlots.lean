module

public import SymPlGH.Paper.Section17SlotFormStrands
public import SymPlGH.Evaluation.Ordinary.Record.FlattenStrands

/-!
# Lemma 17.27: the strand coordinates of a word and the slot form

The strand coordinates of a word, the strands of its letters side by side, are the index tuples on its strands
(`strandsEquiv`, with `ofFn_strandsEquiv`). Slot form passes along bijections of the coordinates
(`slotForm_reindex`) and to larger bounds and tables (`slotForm_mono`); the tables of blocks grow with their sets of
matrices (`blkTable_mono`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17Slots

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary.TypedRecord.Strand

section Strands

variable {d : ℕ} [NeZero d] {n : ℕ} (s : Fin n → ℕ)

theorem card_wordIdx_strandDim : ∀ w : List (Fin n),
    Fintype.card (WordIdx (strandDim (d := d) s) w) = d ^ strandLen s w
  | [] => by simp [strandLen]
  | a :: w => by
    rw [strandLen_cons, pow_add]
    show Fintype.card (Fin (d ^ s a) × WordIdx (strandDim (d := d) s) w) = _
    rw [Fintype.card_prod, Fintype.card_fin, card_wordIdx_strandDim w]

/-- The index tuple on the strands of a word of a strand coordinate. -/
def strandsFun (w : List (Fin n)) (y : WordIdx (strandDim (d := d) s) w) : Fin (strandLen s w) → Fin d :=
  fun i => (toListS s w y).get (Fin.cast (length_toListS s w y).symm i)

theorem ofFn_strandsFun (w : List (Fin n)) (y : WordIdx (strandDim (d := d) s) w) :
    List.ofFn (strandsFun s w y) = toListS s w y := by
  apply List.ext_get
  · simp [length_toListS]
  · intro i h1 h2
    simp [strandsFun]

theorem strandsFun_injective (w : List (Fin n)) : Function.Injective (strandsFun (d := d) s w) := by
  intro y y' h
  apply toListS_injective s w
  rw [← ofFn_strandsFun, ← ofFn_strandsFun, h]

/-- **The strand coordinates of a word are the index tuples on its strands.** -/
def strandsEquiv (w : List (Fin n)) : WordIdx (strandDim (d := d) s) w ≃ (Fin (strandLen s w) → Fin d) :=
  Equiv.ofBijective (strandsFun s w) ((Fintype.bijective_iff_injective_and_card _).2
    ⟨strandsFun_injective s w, by rw [card_wordIdx_strandDim, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]⟩)

theorem ofFn_strandsEquiv (w : List (Fin n)) (y : WordIdx (strandDim (d := d) s) w) :
    List.ofFn (strandsEquiv (d := d) s w y) = toListS s w y :=
  ofFn_strandsFun s w y

theorem ofFn_finCongr_arrow {k k' : ℕ} (h : k = k') (y : Fin k → Fin d) :
    List.ofFn ((finCongr h).arrowCongr (Equiv.refl (Fin d)) y) = List.ofFn y := by
  subst h
  rfl

end Strands

section Forms

variable {K : Type} [CommRing K]

/-- **Slot form passes along bijections of the coordinates.** -/
theorem slotForm_reindex {α β α' β' : Type} {B : ℕ} {T : Set (Σ μ μ' : List Slot, Matrix (RowIdx μ') (RowIdx μ) K)}
    {S S' : SumRow} {e : α ≃ SumRowIdx S} {e' : β ≃ SumRowIdx S'} {A : Matrix β α K}
    (h : SlotForm B T S S' e e' A) (f : α' ≃ α) (f' : β' ≃ β) :
    SlotForm B T S S' (f.trans e) (f'.trans e') (A.submatrix f' f) := by
  intro k k'
  obtain ⟨p, hl, hd, hv⟩ := h k k'
  refine ⟨p, hl, hd, fun i i' => ?_⟩
  rw [hv i i']
  simp [Matrix.submatrix_apply]

/-- **Slot form passes to larger bounds and tables.** -/
theorem slotForm_mono {α β : Type} {B B' : ℕ} {T T' : Set (Σ μ μ' : List Slot, Matrix (RowIdx μ') (RowIdx μ) K)}
    {S S' : SumRow} {e : α ≃ SumRowIdx S} {e' : β ≃ SumRowIdx S'} {A : Matrix β α K}
    (h : SlotForm B T S S' e e' A) (hB : B ≤ B') (hT : T ⊆ T') : SlotForm B' T' S S' e e' A := by
  intro k k'
  obtain ⟨p, hl, hd, hv⟩ := h k k'
  exact ⟨p, hl.trans hB, fun x hx => hT (hd x hx), hv⟩

variable {d : ℕ} [NeZero d] (par : Fin d → ZMod 2)

/-- **The tables of blocks grow with their sets of matrices.** -/
theorem blkTable_mono {Ms Ms' : Set (Matrix (Fin d) (Fin d) K)} (h : Ms ⊆ Ms') :
    blkTable (K := K) par Ms ⊆ blkTable par Ms' := by
  rintro x ⟨M, hM, b, b', rfl⟩
  exact ⟨M, h hM, b, b', rfl⟩

end Forms

end SymPlGH.Paper.Section17Slots
