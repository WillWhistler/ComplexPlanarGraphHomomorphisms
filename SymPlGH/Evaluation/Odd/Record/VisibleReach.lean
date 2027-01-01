module

public import SymPlGH.Evaluation.Odd.Record.VisibleClasses
public import SymPlGH.Evaluation.Odd.Record.Row.RowReach

/-!
# The visible classes of the reached blocks

Lemma 14.36 and Section 14.

Every pair of a lift and a block has a visible class (`LoopCaps.visibleClasses_classOf_isSome`), and the
representative of the class of a reached block is reached (`LoopCaps.visibleClasses_rep_reached`): the pairs of one
class are line-connected, a chain of steps of line letters is undone by a chain of steps (`TotalLines.reach_of_eqvGen`),
and a chain of steps from a reached block ends at a reached block (`LiftedLetters.Reached.of_reflTransGen`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace LiftedLetters

variable {n : ℕ} {H : Type} [Group H] {T : LiftedLetters R n H} {M : MoritaLines R laws}

/-- **The end of a chain of steps of line letters from a reached block is reached** (Lemma 14.36 and Section 14). -/
theorem Reached.of_reflTransGen {p q : H × Fin M.blocks} (h : Relation.ReflTransGen (T.lineStep M) p q)
    (hp : T.Reached M p.1 p.2) : T.Reached M q.1 q.2 := by
  induction h with
  | refl => exact hp
  | tail _ hs ih =>
      obtain ⟨a, i, hx, hρ, hcd⟩ := hs
      exact Reached.step a i hx (hρ ▸ ih) hcd

end LiftedLetters

namespace LoopCaps

variable {n : ℕ} {H : Type} [Group H] {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} (K : LoopCaps R laws T S mat A) {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a} {act : H → R.Perms → R.Perms}
  (M : MoritaLines R laws) [Finite H]

/-- **Every pair of a lift and a block has a visible class** (Section 12). -/
theorem visibleClasses_classOf_isSome (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) {dual : Fin n → Fin n}
    (hL : T.TotalLines M dual) (l : H) (c : Fin M.blocks) :
    ((K.visibleClasses readers hreaders M hA hT hL).classOf l c).isSome := rfl

end LoopCaps

end SymPlGH.Evaluation.Odd.Record
