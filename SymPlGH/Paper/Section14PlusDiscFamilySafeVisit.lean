module

public import SymPlGH.Paper.Section14PlusKeyInnerHoles
public import SymPlGH.Evaluation.Odd.Record.Row.RowReach

/-! A nonzero value at a reached parent visits only reached stations.
The lift of each station here is exactly the one in plusC1InnerKey. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsDiscs
open PlanarCounting.Statement (ExactFieldPresentation)


variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize) {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) {readers : Fin n → ℕ} (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
  (act : H → R.Perms → R.Perms)


theorem safeC1TensorReach (ρ : H) (c : Fin M.blocks)
    {u v u' v' : List (Fin n)} (F₁ : C1Front S u v) (F₂ : C1Front S u' v')
    (lab : (C1Front.tensor F₁ F₂).Local readers R.Perms)
    (hc : T.Reached M ρ c) (hf : ∀ a ∈ v', ∀ l, M.isLine (T.lo l a))
    (ha : C1Front.SummandsAgree T readers hreaders ρ c (.tensor F₁ F₂) lab) :
    T.Reached M (leftLift T.σ v' ρ)
      ((M.leftOf (T.selWord readers hreaders (F₂.tsel lab.2.2) (leftLift T.σ v' ρ)) c).getD c) ∧
    C1Front.SummandsAgree T readers hreaders ρ c F₂ lab.2.2 := by
  rw [C1Front.SummandsAgree] at ha
  cases he : M.leftOf (T.selWord readers hreaders (F₂.tsel lab.2.2) (leftLift T.σ v' ρ)) c with
  | none => simp only [he] at ha
  | some b =>
    simp only [he] at ha
    refine ⟨?_, ha.2⟩
    have heq := T.letters_selWord readers hreaders (F₂.tsel lab.2.2) (leftLift T.σ v' ρ) (F₂.tsel_letters lab.2.2)
    obtain ⟨pos,hpos⟩ := exists_selectedAt _ _ heq
    apply hc.append v' pos _ (by rw [hpos]; exact he)
    intro x hx
    rw [← heq] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact selWord_isLine (T := T) (hreaders := hreaders) (F₂.tsel lab.2.2) _
      (by rw [F₂.tsel_letters]; exact hf) y hy

/-- Apply the selection to the suffix at each hole of the arrangement. -/
theorem safeC1HoleReach (ρ : H) (c : Fin M.blocks) (hc : T.Reached M ρ c) :
    ∀ (l : List (ArrItem n)) (t : List (List (Fin n))) (lab : (decodeArr S l t).2.2.Local readers R.Perms),
    (∀ a ∈ (decodeArr S l t).2.1, ∀ g, M.isLine (T.lo g a)) →
    C1Front.SummandsAgree T readers hreaders ρ c (decodeArr S l t).2.2 lab →
    ∀ j, T.Reached M (c1FrontLifts T.σ ρ (decodeArr S l t).2.2 j) (c1HoleSts T hreaders ρ c l t lab j)
  | [], _, _, _, _, j => Fin.elim0 j
  | .hole u v e f :: l, t, lab, hf, ha, j => by
    have hf' : ∀ a ∈ (decodeArr S l t).2.1, ∀ g, M.isLine (T.lo g a) :=
      fun a h => hf a (List.mem_append_right v h)
    obtain ⟨hr, ha'⟩ := safeC1TensorReach T hreaders ρ c (.disc u v) (decodeArr S l t).2.2 lab hc hf' ha
    rcases fin_add_cases j with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · change T.Reached M
        (Fin.append (c1FrontLifts T.σ _ (.disc (S := S) u v)) _ (Fin.castAdd _ i))
        (Fin.append _ (c1HoleSts T hreaders ρ c l t lab.2.2) (Fin.castAdd _ i))
      rw [Fin.append_left, Fin.append_left]
      exact hr
    · change T.Reached M
        (Fin.append _ (c1FrontLifts T.σ ρ (decodeArr S l t).2.2) (Fin.natAdd _ i))
        (Fin.append _ (c1HoleSts T hreaders ρ c l t lab.2.2) (Fin.natAdd _ i))
      rw [Fin.append_right, Fin.append_right]
      exact safeC1HoleReach ρ c hc l t lab.2.2 hf' ha' i
  | .leg ws e :: l, t, lab, hf, ha, j => by
    have hf' : ∀ a ∈ (decodeArr S l t).2.1, ∀ g, M.isLine (T.lo g a) :=
      fun a h => hf a (List.mem_append_right (idW ws) h)
    obtain ⟨-, ha'⟩ := safeC1TensorReach T hreaders ρ c (.leg (idE S ws)) (decodeArr S l t).2.2 lab hc hf' ha
    rcases fin_add_cases j with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact Fin.elim0 i
    · change T.Reached M
        (Fin.append _ (c1FrontLifts T.σ ρ (decodeArr S l t).2.2) (Fin.natAdd _ i))
        (Fin.append _ (c1HoleSts T hreaders ρ c l t lab.2.2) (Fin.natAdd _ i))
      rw [Fin.append_right, Fin.append_right]
      exact safeC1HoleReach ρ c hc l t lab.2.2 hf' ha' i

/-- The visit premise of SafeC1Facts follows from its value equation, the
reached parent and the standard front hypothesis of Lemma 14.50. -/
theorem safeC1Visit (ρ : H) (c : Fin M.blocks) (hc : T.Reached M ρ c)
    (l : List (ArrItem n)) (t : List (List (Fin n)))
    (hf : ∀ a ∈ (decodeArr S l t).2.1, ∀ g, M.isLine (T.lo g a))
    {u : List (Fin n)} (Λ' : Expr S u (decodeArr S l t).1)
    (μΛ : Expr.Labels R.Perms readers Λ') (kk : R.Perms) (lab : (decodeArr S l t).2.2.Local readers R.Perms)
    (v : Fin (decodeArr S l t).2.2.holes → M.PRow)
    (hne : rule1Lam ML T mat A readers hreaders act ρ c Λ' μΛ kk (decodeArr S l t).2.2 lab v ≠ 0) :
    ∀ j, T.Reached M (c1FrontLifts T.σ ρ (decodeArr S l t).2.2 j) (c1HoleSts T hreaders ρ c l t lab j) := by
  apply safeC1HoleReach T hreaders ρ c hc l t lab hf
  by_contra h
  apply hne
  unfold rule1Lam
  split
  · unfold rule1Map
    rw [LinearMap.compMultilinearMap_apply, c1Map_eq_zero_of_not_summandsAgree ρ 1 1 c _ lab h]
    exact map_zero _
  · rfl


end SymPlGH.Paper.Section14Record
