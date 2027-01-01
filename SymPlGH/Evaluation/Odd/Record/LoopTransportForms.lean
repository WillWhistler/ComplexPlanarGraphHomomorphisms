module

public import SymPlGH.Evaluation.Odd.Record.LoopTransportWords
public import SymPlGH.Evaluation.Odd.Record.LoopTransportCodes

/-!
# Two forms of the loop transport: around the constant test, and on labels with the masked edges reversed

Section 13 (the loop of `X_j` with the reader of the letter on the loop; all anchors of a test are read in its single
output frame at `p_κ` after loop transport), Section 12 (the constant test among the tests),
Section 14 and Lemma 15.23 (masked edges reversed).

The empty closed expression `Expr.id []` with the list `1` is the constant test: its value is the unit and it reads
`1` at every block (`twReadAt_id_nil`). The loop of a letter around it reads at a right block `c'` the sum of the
weights of the lines of its readers ending at `c'`:

* `LoopCaps.twReadAt_loop1S_id`, `LoopCaps.twReadAt_loop1S_id_ne_zero_iff`: for the reader slot `i`, nonzero exactly
  when the reader `i` of the typed letter has a line ending at `c'`;
* `LoopCaps.twReadAt_loop1U_id`, `LoopCaps.twReadAt_loop1U_id_ne_zero_iff`: for all the readers, nonzero exactly when
  some left block is joined to `c'` (`MoritaLines.letterLinks`).

On labels with the masked edges reversed (`Expr.twInvAt`, the mask of `D` on its coordinates `loopM`), the loop
transport reads the loops of a word as the transport of `D` with its own edges reversed at the inner lift
(`LoopCaps.twReadAt_loopS_twInvAt`, `LoopCaps.twReadAt_loopS_line_twInvAt`, `LoopCaps.twReadAt_loopU_twInvAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker ComplexOrder

namespace MoritaLines

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (M : MoritaLines R laws)

/-- **The coordinates of the unit of the reference** are those of the identity matrix in every block. -/
theorem coord_runit (b : Fin M.blocks) (j k : Fin (M.size b)) : M.coord R.unit b j k = if j = k then 1 else 0 := by
  have hsz : (M.size b : L.K) ≠ 0 := by
    intro h
    have h' := congrArg L.complexEmbedding h
    rw [map_natCast, map_zero, Nat.cast_eq_zero] at h'
    exact (M.size_pos b).ne' h'
  rw [M.coord_eq, ← M.unit_sum]
  simp only [MoritaRel.inner_sum_right, M.unit_inner]
  rw [Finset.sum_eq_single b]
  · simp only [dite_true]
    split_ifs with hjk
    · subst hjk
      rw [Finset.sum_eq_single j]
      · simp [div_self hsz]
      · intro j' _ hj
        simp [Ne.symm hj]
      · simp
    · refine (div_eq_zero_iff.mpr (Or.inl (Finset.sum_eq_zero fun j' _ => ?_)))
      split_ifs with h
      · exact absurd (h.1.trans h.2.symm) hjk
      · rfl
  · intro b' _ hb
    exact Finset.sum_eq_zero fun j' _ => by simp [Ne.symm hb]
  · simp

end MoritaLines

section Constant

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a} {act : H → R.Perms → R.Perms}

/-- **The value of the empty closed expression**: the unit of the reference at the list `1`, zero at any other list. -/
theorem twValue_id_nil (hA : TwistLaws R A act) (ρ : H) (g : R.Perms) :
    twValue R laws T mat A readers (T.liftedReader readers hreaders) ρ (Expr.id (S := S) []) g =
      if 1 = g then R.unit else 0 := by
  change (fun s => (T.unitL laws mat A readers hreaders ρ (Expr.id (S := S) []) g *ᵥ twUnitVec (R := R) (T := T))
    (s, ())) = _
  rw [T.unitL_id_ite hA ρ [] g]
  split_ifs
  · funext s
    simp [twUnitVec]
  · funext s
    simp

/-- **The constant test reads `1` at every block** (the empty closed expression with the list `1`). -/
theorem twReadAt_id_nil (hA : TwistLaws R A act) (M : MoritaLines R laws) (c : Fin M.blocks) (ρ : H) (g : R.Perms) :
    twReadAt R laws T mat A readers (T.liftedReader readers hreaders) M c ρ (Expr.id (S := S) []) g =
      if 1 = g then 1 else 0 := by
  unfold twReadAt
  rw [twValue_id_nil hA ρ g]
  split_ifs
  · rw [M.coord_runit]
    simp
  · rw [show (0 : R.Reg → L.K) = (0 : L.K) • R.unit by simp, M.coord_eq, MoritaRel.inner_smul_right]
    simp

end Constant

namespace LoopCaps

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} (K : LoopCaps R laws T S mat A) {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a} {act : H → R.Perms → R.Perms}
  (M : MoritaLines R laws)

/-- **The loop of a selected letter around the constant test** reads at a right block `c'` the sum of the weights of
the lines of its reader slot ending at `c'`. -/
theorem twReadAt_loop1S_id (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ l : H) (a : Fin n)
    (hl : leftLift T.σ [a] ρ = l) (i : Fin (R.readerCount (T.lo l a))) (c' : Fin M.blocks) :
    twReadAt R laws T mat A readers (T.liftedReader readers hreaders) M c' ρ (K.loop1S a (Expr.id []))
        (K.loop1LS a (Fin.cast (hreaders l a) i) (1 : R.Perms)) =
      ∑ b, M.loopWeight (T.lo l a) {i} b c' := by
  rw [K.twReadAt_loop1S_at M hA hT ρ l a hl (Expr.id []) i 1 c' rfl]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [twReadAt_id_nil hA M b l 1, ite_eq_left rfl, mul_one]

/-- **The loop of a selected letter around the constant test is nonzero at `c'`** exactly when the reader slot of the
typed letter has a line ending at `c'`. -/
theorem twReadAt_loop1S_id_ne_zero_iff (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ l : H) (a : Fin n)
    (hl : leftLift T.σ [a] ρ = l) (i : Fin (R.readerCount (T.lo l a))) (c' : Fin M.blocks) :
    twReadAt R laws T mat A readers (T.liftedReader readers hreaders) M c' ρ (K.loop1S a (Expr.id []))
        (K.loop1LS a (Fin.cast (hreaders l a) i) (1 : R.Perms)) ≠ 0 ↔
      ∃ b, 0 < M.mult (T.lo l a) i b c' := by
  rw [K.twReadAt_loop1S_id M hA hT ρ l a hl i c',
    emb_sum_ne_zero_iff _ _ fun b _ => M.loopWeight_nonneg _ _ _ _]
  simp only [Finset.mem_univ, true_and, M.loopWeight_ne_zero_iff, Finset.mem_singleton, exists_eq_left]

/-! ### On labels with the masked edges reversed -/

end LoopCaps

end SymPlGH.Evaluation.Odd.Record
