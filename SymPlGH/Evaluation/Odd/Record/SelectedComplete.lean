module

public import SymPlGH.Evaluation.Odd.Record.SelectedTransport

/-!
# The transported readers of a word sum to the identity

Lemma 14.34 (inserting at every other piece the sum
over its positions of the selections, which is `I`), Lemma 15.17 (the readers of a
letter sum to the identity).

The slot assignments of a word (`SlotChoice`) are the choices of a slot of its sort at every letter.
The transported readers at all of them sum to the identity (`sum_selAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L)

/-- **The slot assignments of a word**: a slot of the sort of every letter. -/
abbrev SlotChoice (u : List (Fin R.letters)) := (k : Fin u.length) → Fin (R.readerCount (u.get k))

variable {R}

/-- The positions of a slot assignment. -/
def SlotChoice.pos {u : List (Fin R.letters)} (c : R.SlotChoice u) (k : ℕ) : ℕ :=
  if h : k < u.length then (c ⟨k, h⟩).val else 0

section Sums

variable {Y W : Type} [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W]

omit [Fintype Y] [DecidableEq Y] [Fintype W] in
/-- The first-factor extension commutes with finite sums. -/
theorem firstOn_sum {ι : Type} (s : Finset ι) (T : ι → Matrix (R.Reg × Y) (R.Reg × Y) L.K) :
    firstOn (∑ i ∈ s, T i) W = ∑ i ∈ s, firstOn (T i) W := by
  ext p q
  simp only [firstOn, Matrix.of_apply, Matrix.sum_apply, Finset.sum_mul]

omit [Fintype Y] [Fintype W] [DecidableEq W] in
/-- The second-factor action commutes with finite sums. -/
theorem onSecond_sum {ι : Type} (s : Finset ι) (S : ι → Matrix (R.Reg × W) (R.Reg × W) L.K) :
    onSecond Y (∑ i ∈ s, S i) = ∑ i ∈ s, onSecond Y (S i) := by
  ext p q
  simp only [onSecond, Matrix.of_apply, Matrix.sum_apply]
  split_ifs <;> simp

/-- The passage of a map commutes with finite sums. -/
theorem passOn_sum (P : RefPassage R.Reg Y L.K) {ι : Type} (s : Finset ι)
    (S : ι → Matrix (R.Reg × W) (R.Reg × W) L.K) :
    passOn P (∑ i ∈ s, S i) = ∑ i ∈ s, passOn P (S i) := by
  unfold passOn
  rw [onSecond_sum, Matrix.mul_sum]
  simp only [Matrix.sum_mul]

end Sums

/-- **The transported readers at all slot assignments sum to the identity** (Lemma 15.17 letter by
letter). -/
theorem sum_selAt (laws : R.Laws) : ∀ u : List (Fin R.letters),
    ∑ c : R.SlotChoice u, R.selAt laws u c.pos = 1
  | [] => by
      have : Unique (R.SlotChoice []) := ⟨⟨fun k => k.elim0⟩, fun c => funext fun k => k.elim0⟩
      rw [Fintype.sum_unique]
      rfl
  | a :: u => by
      have hsum := Fintype.sum_equiv
        (Fin.consEquiv (fun k : Fin (u.length + 1) => Fin (R.readerCount ((a :: u).get k))))
        (fun x => R.selAt laws (a :: u) (SlotChoice.pos (u := a :: u)
          ((Fin.consEquiv (fun k : Fin (u.length + 1) => Fin (R.readerCount ((a :: u).get k)))) x)))
        (fun c : R.SlotChoice (a :: u) => R.selAt laws (a :: u) c.pos) (fun _ => rfl)
      refine Eq.trans (by convert hsum.symm) ?_
      rw [Fintype.sum_prod_type]
      have hterm : ∀ (i : Fin (R.readerCount a)) (c : R.SlotChoice u),
          R.selAt laws (a :: u) (SlotChoice.pos (u := a :: u) ((Fin.consEquiv
            (fun k : Fin (u.length + 1) => Fin (R.readerCount ((a :: u).get k)))) (i, c))) =
          firstOn (R.reader a i) (WordIdx R.letterDim u) * passOn (R.refPassage laws a) (R.selAt laws u c.pos) := by
        intro i c
        have h0 : SlotChoice.pos (u := a :: u) ((Fin.consEquiv
            (fun k : Fin (u.length + 1) => Fin (R.readerCount ((a :: u).get k)))) (i, c)) 0 = i.val := by
          simp only [SlotChoice.pos, List.length_cons, Nat.zero_lt_succ, ↓reduceDIte]
          rfl
        have hs : (fun k => SlotChoice.pos (u := a :: u) ((Fin.consEquiv
            (fun k : Fin (u.length + 1) => Fin (R.readerCount ((a :: u).get k)))) (i, c)) (k + 1)) = c.pos := by
          funext k
          by_cases hk : k < u.length
          · simp [SlotChoice.pos, Fin.consEquiv, hk]
            rfl
          · simp [SlotChoice.pos, hk]
        have hr : R.readerAt a i.val = R.reader a i := by simp [readerAt]
        change firstOn (R.readerAt a _) _ * passOn _ (R.selAt laws u fun k => _) = _
        rw [h0, hs, hr]
      refine (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => hterm i c).trans ?_
      simp only [← Matrix.mul_sum, ← passOn_sum, sum_selAt laws u, passOn_one, Matrix.mul_one]
      have h1 : ∑ i : Fin (R.readerCount a), firstOn (R.reader a i) (WordIdx R.letterDim u) = 1 := by
        rw [← firstOn_sum, laws.reader_sum, firstOn_one]
      exact h1

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
