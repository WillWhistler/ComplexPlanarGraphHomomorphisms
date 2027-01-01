module

public import SymPlGH.Evaluation.Odd.Record.LoopTransportWords

/-!
# Loops (Section 14.10, Lemma 14.49)

Section 14.10 of the paper encloses a closed labelled diagram, standing at the left end of a string of auxiliary
wires, in the loop of that string. The diagram defines a central element, a number at every simple summand;
the enclosed diagram has at a summand `γ` the weighted sum of these numbers over the summands `γ'`, with weights
that are nonnegative and nonzero exactly when the string has a nonzero part between `γ'` and `γ`; when the
letters of the string carry numbers the sum has the one term at the summand reached by the matching of the
numbered string, with a positive weight.

In the library a closed expression `D` is read at a pair of a lift and a block (`twReadAt`); the blocks are the
simple summands. The nested loops of a word `W` around `D` are `LoopCaps.loopU` (all the readers of every letter:
the string without numbers) and `LoopCaps.loopS` (one reader slot of every letter: the numbered string).

* `loops_unnumbered`: **the loop of a string without numbers**: the reading of the loops at a block `c'` is
  `∑_c w(c, c') ·` the reading of `D` at `c` at the inner lift, every weight a nonnegative real, nonzero exactly
  when the word joins `c` to `c'`, and the reading is zero unless the list at the root of `D` is the identity;
* `loops_numbered`: **the loop of a numbered string** (of line letters): the reading is the single term at the
  block `c` that the matching of the numbered word assigns to `c'`, with a positive weight, and zero when there
  is none.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Loops

open SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped ComplexOrder

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} (K : LoopCaps R laws T S mat A) {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a} {act : H → R.Perms → R.Perms}
  (M : MoritaLines R laws)

/-- **Loops, a string without numbers** (Section 14.10): enclosing a closed expression `D` in the nested loops of
a word `W` ending at the lift `ρ`, the reading at the block `c'` is the sum over the blocks `c` of weights `w(c, c')`
times the reading of `D` at `c` at the inner lift `leftLift W ρ`, when the list at the root of `D` is the identity,
and zero otherwise for a nonempty word; every weight is a nonnegative real, nonzero exactly when the word joins `c`
to `c'`. -/
theorem loops_unnumbered (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (W : List (Fin n)) (ρ : H)
    (D : Expr S [] []) (ℓ : Expr.Labels R.Perms readers D) (c' : Fin M.blocks) :
    (Expr.top D ℓ = 1 →
      twReadAt R laws T mat A readers (T.liftedReader readers hreaders) M c' ρ (K.loopU W D) (K.loopLU W ℓ) =
        ∑ c, T.unselWeight M W ρ c c' *
          twReadAt R laws T mat A readers (T.liftedReader readers hreaders) M c (leftLift T.σ W ρ) D ℓ) ∧
    (W ≠ [] → Expr.top D ℓ ≠ 1 →
      twReadAt R laws T mat A readers (T.liftedReader readers hreaders) M c' ρ (K.loopU W D) (K.loopLU W ℓ) = 0) ∧
    (∀ c, 0 ≤ L.complexEmbedding (T.unselWeight M W ρ c c')) ∧
    (∀ c, T.unselWeight M W ρ c c' ≠ 0 ↔ T.wordLinks M W ρ c c') :=
  ⟨fun htop => K.twReadAt_loopU M hA hT W ρ D ℓ htop c',
    fun hW htop => K.twReadAt_loopU_eq_zero M hA hT W hW ρ D ℓ htop c',
    fun c => T.unselWeight_nonneg M W ρ c c', fun c => T.unselWeight_ne_zero_iff M W ρ c c'⟩

/-- **Loops, a numbered string** (Section 14.10): enclosing `D` in the nested loops of a word of line letters with
reader slots `pos`, when the list at the root of `D` is the identity, the reading at the block `c'` is the single
term at the block `c` that the matching of the numbered word assigns to `c'`, its weight a positive real, and zero
when the matching assigns none. -/
theorem loops_numbered (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (W : List (Fin n)) (ρ : H)
    (pos : (i : Fin (T.word W (leftLift T.σ W ρ)).length) →
      Fin (R.readerCount ((T.word W (leftLift T.σ W ρ)).get i)))
    (hline : ∀ x ∈ T.word W (leftLift T.σ W ρ), M.isLine x) (D : Expr S [] []) (ℓ : Expr.Labels R.Perms readers D)
    (htop : Expr.top D ℓ = 1) (c' : Fin M.blocks) :
    (∀ c, M.leftOf (selectedAt (T.word W (leftLift T.σ W ρ)) pos) c' = some c →
      twReadAt R laws T mat A readers (T.liftedReader readers hreaders) M c' ρ (K.loopS W D)
          (K.loopLS hreaders W (leftLift T.σ W ρ) pos ℓ) =
        T.selWeight M W (leftLift T.σ W ρ) pos c c' *
          twReadAt R laws T mat A readers (T.liftedReader readers hreaders) M c (leftLift T.σ W ρ) D ℓ ∧
      0 < L.complexEmbedding (T.selWeight M W (leftLift T.σ W ρ) pos c c')) ∧
    (M.leftOf (selectedAt (T.word W (leftLift T.σ W ρ)) pos) c' = none →
      twReadAt R laws T mat A readers (T.liftedReader readers hreaders) M c' ρ (K.loopS W D)
          (K.loopLS hreaders W (leftLift T.σ W ρ) pos ℓ) = 0) := by
  have key := K.twReadAt_loopS_line (hreaders := hreaders) M hA hT W ρ pos hline D ℓ htop c'
  refine ⟨fun c hc => ⟨?_, LoopCaps.selWeight_pos_line M W _ pos hline hc⟩, fun hn => ?_⟩
  · rw [key, Finset.sum_eq_single c]
    · simp only [hc, ite_true]
    · intro b _ hb
      have hne : ¬M.leftOf (selectedAt (T.word W (leftLift T.σ W ρ)) pos) c' = some b :=
        fun h => hb (Option.some.inj (hc.symm.trans h)).symm
      simp only [hne, ite_false, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ c) h
  · rw [key]
    refine Finset.sum_eq_zero fun b _ => ?_
    have hne : ¬M.leftOf (selectedAt (T.word W (leftLift T.σ W ρ)) pos) c' = some b := by
      rw [hn]
      exact fun h => by cases h
    simp only [hne, ite_false, zero_mul]

end SymPlGH.Paper.Loops
