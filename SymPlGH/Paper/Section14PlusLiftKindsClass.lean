module

public import SymPlGH.Evaluation.Odd.Record.ExteriorClasses
public import SymPlGH.Evaluation.Odd.Record.TwistMembership
public import SymPlGH.Evaluation.Odd.Record.LegCopies

/-!
# The kind at the lifts of a coordinate, from its kind and the class of its node (Lemma 14.36)

The kind at the lifts of a coordinate of an expression is read off the kind of the coordinate (`Expr.kindIdx`) and the
lift of the class of its node (`nodeClass`): a slot permutation at a permutation coordinate, the reader of the typed
letter of the lift past the letter at a reader coordinate.

* `liftShapeOf`: the kind at the lifts from a kind index and a lift;
* `liftKinds_getElem?_nodeClass`: the kinds at the lifts at the lift of a class are the kinds read at the classes of
  the nodes;
* `kindAt_eq_of_nodeClassAt`: coordinates of two closed expressions with the same kind index and the same lift of the
  class of their nodes have the same kind at the lifts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  (T : LiftedLetters R n H) (M : MoritaLines R laws) {S : CouponSignature n}

/-- **The kind at the lifts from a kind index and a lift**: a slot permutation at `0`, at `a.succ` the reader of the
typed letter of the lift past `a`. -/
def liftShapeOf (t : Fin (n + 1)) (ρ : H) : LabShape R.letters :=
  Fin.cases .perm (fun a => .reader (T.lo (leftLift T.σ [a] ρ) a)) t

/-- **The kinds at the lifts at the lift of a class are read off the kind indices and the classes of the nodes.** -/
theorem liftKinds_getElem?_nodeClass : ∀ {u v : List (Fin n)} (e : Expr S u v) (β : T.ExtClass M) (p : ℕ),
    (T.liftKinds β.lift e)[p]? =
      ((Expr.kindIdx e)[p]?).map fun t => liftShapeOf T t (T.nodeClass M e β p).lift
  | _, _, .coupon _, β, p => by
      rcases p with _ | p <;> rfl
  | _, _, .id _, β, p => by
      rcases p with _ | p <;> rfl
  | _, _, .read a, β, p => by
      rcases p with _ | _ | p <;> rfl
  | _, _, .comp f g, β, p => by
      rcases p with _ | p
      · rfl
      · simp only [LiftedLetters.liftKinds, Expr.kindIdx, List.getElem?_cons_succ]
        change _ = Option.map _ _
        by_cases hp : p < Expr.arity f
        · have h1 : p < (T.liftKinds β.lift f).length := by rw [T.length_liftKinds]; exact hp
          have h2 : p < (Expr.kindIdx f).length := by rw [Expr.length_kindIdx]; exact hp
          rw [List.getElem?_append_left h1, List.getElem?_append_left h2,
            liftKinds_getElem?_nodeClass f β p]
          simp only [LiftedLetters.nodeClass, if_pos hp]
        · have h1 : (T.liftKinds β.lift f).length ≤ p := by rw [T.length_liftKinds]; omega
          have h2 : (Expr.kindIdx f).length ≤ p := by rw [Expr.length_kindIdx]; omega
          rw [List.getElem?_append_right h1, List.getElem?_append_right h2, T.length_liftKinds,
            Expr.length_kindIdx, liftKinds_getElem?_nodeClass g β (p - Expr.arity f)]
          simp only [LiftedLetters.nodeClass, if_neg hp]
  | _, _, .tensor (v' := v') f g, β, p => by
      rcases p with _ | p
      · rfl
      · simp only [LiftedLetters.liftKinds, Expr.kindIdx, List.getElem?_cons_succ]
        change _ = Option.map _ _
        by_cases hp : p < Expr.arity f
        · have h1 : p < (T.liftKinds (leftLift T.σ v' β.lift) f).length := by
            rw [T.length_liftKinds]; exact hp
          have h2 : p < (Expr.kindIdx f).length := by rw [Expr.length_kindIdx]; exact hp
          rw [List.getElem?_append_left h1, List.getElem?_append_left h2,
            ← LiftedLetters.ExtClass.lift_word v' β,
            liftKinds_getElem?_nodeClass f (LiftedLetters.ExtClass.word v' β) p]
          simp only [LiftedLetters.nodeClass, if_pos hp]
        · have h1 : (T.liftKinds (leftLift T.σ v' β.lift) f).length ≤ p := by
            rw [T.length_liftKinds]; omega
          have h2 : (Expr.kindIdx f).length ≤ p := by rw [Expr.length_kindIdx]; omega
          rw [List.getElem?_append_right h1, List.getElem?_append_right h2, T.length_liftKinds,
            Expr.length_kindIdx, liftKinds_getElem?_nodeClass g β (p - Expr.arity f)]
          simp only [LiftedLetters.nodeClass, if_neg hp]

/-- **Coordinates with the same kind index and the same lift of the class of their nodes have the same kind at the
lifts**, at the root lift `1` of two closed expressions. -/
theorem kindAt_eq_of_nodeClassAt {E₁ E₂ : Expr S [] []} {j₁ j₂ : ℕ}
    (hk : (Expr.kindIdx E₁)[j₁]? = (Expr.kindIdx E₂)[j₂]?)
    (hc : (T.nodeClassAt M E₁ j₁).lift = (T.nodeClassAt M E₂ j₂).lift) : T.kindAt 1 E₁ j₁ = T.kindAt 1 E₂ j₂ := by
  unfold LiftedLetters.kindAt
  have e₁ := liftKinds_getElem?_nodeClass T M E₁ (LiftedLetters.ExtClass.root T M) j₁
  have e₂ := liftKinds_getElem?_nodeClass T M E₂ (LiftedLetters.ExtClass.root T M) j₂
  simp only [LiftedLetters.ExtClass.root_lift] at e₁ e₂
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, e₁, e₂, hk]
  unfold LiftedLetters.nodeClassAt at hc
  rw [hc]
