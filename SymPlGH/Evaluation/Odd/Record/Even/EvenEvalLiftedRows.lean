module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalLifted
public import SymPlGH.Evaluation.Odd.Record.RowsEvalEq

/-!
# The rows at lifts satisfy the laws of the evaluator at the lifts

Lemmas 13.25, 13.27, 14.24, 14.34 and 14.37. Over lifted letters `T` with twist laws, the
consistency at the lifts (`LiftConsistentNode`), the move of the selected words (`LiftedLetters.moveSel`), the output
selections at lifts (`LiftedLetters.outSelL`) and the full rows at lifts (`WordLines.fullRowOfL`) satisfy the laws of
the evaluator at the lifts (`liftedSelLaws_lift`, `liftedRowLaws_lift`), on the nodes keeping the selected parts at
lifts (`LiftedLetters.KeepsSelL`) and the arms whose letters are lines at every lift.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H]

namespace LiftedLetters

variable (T : LiftedLetters R n H) (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)

/-- The move by `1` keeps a selected word. -/
theorem moveSel_one : ∀ (l : H) (tw : TSel readers), T.moveSel readers hreaders 1 l tw = tw
  | _, [] => rfl
  | l, ⟨a, i⟩ :: rest => by
      change _ :: T.moveSel readers hreaders 1 (T.σ a * l) rest = _
      rw [moveSel_one (T.σ a * l) rest, RecordDatum.readerAct_one]
      rfl

/-- The selected word at a lift of a selected word whose letters are lines at every lift is of line letters. -/
theorem lines_selWord {laws : R.Laws} {M : MoritaLines R laws} {u : List (Fin n)}
    (hu : ∀ a ∈ u, ∀ l, M.isLine (T.lo l a)) :
    ∀ (tw : TSel readers) (l : H), tw.map Sigma.fst = u → ∀ x ∈ T.selWord readers hreaders tw l, M.isLine x.1 := by
  intro tw l e
  subst e
  induction tw generalizing l with
  | nil => intro x hx; exact absurd hx List.not_mem_nil
  | cons s rest ih =>
      obtain ⟨a, i⟩ := s
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hu a (List.mem_cons_self ..) l
      · exact ih (T.σ a * l) (fun b hb l' => hu b (List.mem_cons_of_mem _ hb) l') x hx

end LiftedLetters

section Laws

variable {laws : R.Laws} {M : MoritaLines R laws} (W : WordLines M) (hsize : ∀ b, 0 < M.size b)
  (T : LiftedLetters R n H) (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
  {S : CouponSignature n} (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms}
  (couponOutL : H → Fin S.coupons → R.Perms → TSel readers → TSel readers)

/-- **The consistency, the moves and the output selections at lifts satisfy the laws**
(Lemmas 13.25, 13.27 and 14.24). -/
theorem liftedSelLaws_lift (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = S.input k →
      (couponOutL ρ k g tu).letters = S.output k) :
    LiftedSelLaws T.σ act (T.moveSel readers hreaders)
      (fun ρ {_u _v} e ℓ => R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e ℓ)
      (T.outSelL readers hreaders couponOutL) where
  cons_comp := fun _ {_u _v _w} _ _ _ hc => hc
  cons_tensor := fun _ {_u _v _u' _v'} _ _ _ hc => hc
  letters_mv := fun h l tw => T.letters_moveSel readers hreaders h l tw
  mv_one := fun l tw => T.moveSel_one readers hreaders l tw
  letters_outSel := fun ρ {_u _v} e ℓ tw h => T.letters_outSelL couponLetters ρ e ℓ tw h
  outSel_comp := fun _ {_u _v _w} _ _ _ _ => rfl
  outSel_tensor := fun _ {_u _v _u' _v'} _ _ _ _ => rfl

/-- **The full rows at lifts satisfy the laws of the rows at the lifts** (Lemmas 13.25, 14.24 and 14.37): at the
consistent labellings at the lifts and the nodes keeping the selected parts at lifts, on arms whose letters are lines
at every lift, with the output selections at lifts and the full rows at lifts (`WordLines.fullRowOfL_comp`,
`WordLines.fullRowOfL_tensor`). -/
theorem liftedRowLaws_lift (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = S.input k →
      (couponOutL ρ k g tu).letters = S.output k) (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders) (hS : T.ActsOnSorts readers hreaders act) :
    LiftedRowLaws hsize T.σ act (T.moveSel readers hreaders)
      (fun ρ {_u _v} e ℓ => R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e ℓ)
      (fun _ {u v} _ => (∀ a ∈ u, ∀ l, M.isLine (T.lo l a)) ∧ ∀ a ∈ v, ∀ l, M.isLine (T.lo l a))
      (fun _ {_u _v} e => T.KeepsSelL readers hreaders couponOutL laws mat A act e)
      (T.outSelL readers hreaders couponOutL)
      (fun ρ {_u _v} e ℓ h s tu tv eu ev c => W.fullRowOfL T readers hreaders mat A hsize ρ e ℓ h s tu tv eu ev c) where
  toLiftedSelLaws := liftedSelLaws_lift T readers hreaders mat couponOutL couponLetters
  row_comp := fun ρ {_u _v _w} f g ℓ hc hsf hsg lf lg h s tu eu em ew c =>
    W.fullRowOfL_comp T readers hreaders hsize hA hT hR ρ f g ℓ hc hsf hsg h s tu eu em ew
      (T.lines_selWord readers hreaders lf.2 _ _ em) (T.lines_selWord readers hreaders lg.2 _ _ ew) c
  row_tensor := fun ρ {_u _v _u' _v'} f g ℓ hc hsf hsg lf lg h s tu eu e₁ e₂ f₁ f₂ ev c =>
    W.fullRowOfL_tensor T readers hreaders hsize hA hT hR hS ρ f g ℓ hc hsf hsg h s tu eu e₁ e₂ f₁ f₂ ev
      (T.lines_selWord readers hreaders lf.1 _ _ e₁) (T.lines_selWord readers hreaders lf.2 _ _ f₁)
      (T.lines_selWord readers hreaders lg.2 _ _ f₂) c

end Laws

end SymPlGH.Evaluation.Odd.Record
