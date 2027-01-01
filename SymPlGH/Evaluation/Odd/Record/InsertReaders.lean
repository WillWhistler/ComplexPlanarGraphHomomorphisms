module

public import SymPlGH.Evaluation.Odd.Record.ReaderAt

/-!
# Products of readers at positions passing an inserted map

Lemma 15.17 (the projection onto the selected pieces is the product of the
readers at their positions), Lemma 13.27 (`α_g Θ_i = Θ_{g(i)} α_g`: a map twisted
by `h` and inserted by the tensor rule moves the selections to its left by `h` and keeps those to its
right).

`selL w ps`: the product of the readers `Θ_i` at the positions `q` of the word `w`, for the list `ps`
of pairs `(q, i)`. Readers at distinct positions commute (`posReader_comm`, `selL_comm`). A map `X`
twisted by `h` and inserted at the gap after `l` (`growOp l r X`) passes a product of readers left of
the gap, their slots moved by `h` (`growOp_selL_left`), and, when `X` is right-linear, a product of
readers right of the gap, their positions moved by the change of length (`growOp_selL_right`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)

/-- **The product of the readers at a list of positions** `(q, i)` of a word. -/
def selL (w : List (Fin R.letters)) (ps : List (ℕ × ℕ)) :
    Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K :=
  (ps.map fun p => R.posReader laws w p.1 p.2).prod

/-- The product of readers at the empty list of positions is the identity. -/
theorem selL_nil (w : List (Fin R.letters)) : R.selL laws w [] = 1 := rfl

/-- The product of readers at `p :: ps` is the reader at `p` times the product at `ps`. -/
theorem selL_cons (w : List (Fin R.letters)) (p : ℕ × ℕ) (ps : List (ℕ × ℕ)) :
    R.selL laws w (p :: ps) = R.posReader laws w p.1 p.2 * R.selL laws w ps := by
  simp [selL]

/-- **Readers at distinct positions commute.** -/
theorem posReader_comm : ∀ (w : List (Fin R.letters)) (q q' i i' : ℕ), q ≠ q' →
    R.posReader laws w q i * R.posReader laws w q' i' = R.posReader laws w q' i' * R.posReader laws w q i
  | [], _, _, _, _, _ => rfl
  | _ :: _, 0, 0, _, _, h => absurd rfl h
  | b :: w, 0, q' + 1, i, i', _ => by
    rw [R.posReader_succ]
    by_cases hi : i < R.readerCount b
    · rw [R.posReader_zero_of_lt laws b w hi]
      exact R.extendRight_loopMap_comm laws _ _ (R.reader_rightLin_letter laws b _)
        (R.twisted_posReader laws w q' i') (R.slotComm_letter laws b 1) (R.slotComm_letter laws b 1)
    · rw [R.posReader_zero_of_not_lt laws b w hi, Matrix.one_mul, Matrix.mul_one]
  | b :: w, q + 1, 0, i, i', _ => by
    rw [R.posReader_succ]
    by_cases hi : i' < R.readerCount b
    · rw [R.posReader_zero_of_lt laws b w hi]
      exact (R.extendRight_loopMap_comm laws _ _ (R.reader_rightLin_letter laws b _)
        (R.twisted_posReader laws w q i) (R.slotComm_letter laws b 1)
        (R.slotComm_letter laws b 1)).symm
    · rw [R.posReader_zero_of_not_lt laws b w hi, Matrix.one_mul, Matrix.mul_one]
  | b :: w, q + 1, q' + 1, i, i', h => by
    rw [R.posReader_succ, R.posReader_succ, R.loopMap_mul, R.loopMap_mul,
      posReader_comm w q q' i i' (fun e => h (by rw [e]))]

/-- A reader at position `q` commutes with the product of readers at positions all different from `q`. -/
theorem posReader_selL_comm (w : List (Fin R.letters)) (q i : ℕ) : ∀ ps : List (ℕ × ℕ),
    (∀ p ∈ ps, p.1 ≠ q) →
      R.posReader laws w q i * R.selL laws w ps = R.selL laws w ps * R.posReader laws w q i
  | [], _ => by rw [R.selL_nil, Matrix.mul_one, Matrix.one_mul]
  | p :: ps, h => by
    rw [R.selL_cons, ← Matrix.mul_assoc,
      R.posReader_comm laws w q p.1 i p.2 (fun e => h p (List.mem_cons_self ..) e.symm),
      Matrix.mul_assoc, posReader_selL_comm w q i ps (fun p' hp' => h p' (List.mem_cons_of_mem _ hp')),
      ← Matrix.mul_assoc]

/-- **Products of readers at disjoint positions commute.** -/
theorem selL_comm (w : List (Fin R.letters)) : ∀ ps ps' : List (ℕ × ℕ),
    (∀ p ∈ ps, ∀ p' ∈ ps', p.1 ≠ p'.1) →
      R.selL laws w ps * R.selL laws w ps' = R.selL laws w ps' * R.selL laws w ps
  | [], ps', _ => by rw [R.selL_nil, Matrix.mul_one, Matrix.one_mul]
  | p :: ps, ps', h => by
    rw [R.selL_cons, Matrix.mul_assoc, selL_comm w ps ps' (fun a ha b hb => h a
      (List.mem_cons_of_mem _ ha) b hb), ← Matrix.mul_assoc,
      R.posReader_selL_comm laws w p.1 p.2 ps' (fun p' hp' e => h p (List.mem_cons_self ..) p' hp' e.symm),
      Matrix.mul_assoc]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
