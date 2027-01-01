module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreHandles
public import SymPlGH.Even.Direct.WalkRefsIn

/-!
# The nodes read by the outputs of the leaves at the lifts of the nodes

Lemma 14.37, at the typed datum of Lemma 14.24.

The output handle of the walk at the lifts of the nodes (`tdHoutLR`) reads a leaf on its input retyped where it is
stale: an occurrence, a reader and a layer of readers output explicit words; an identity outputs its input, a read cup
its oracle value, a read cap the empty word, a transport the selected letter of its bounded read followed by a prefix
of its input, another table entry an explicit word or its input, and a strip kept on its oracle value the two runs of
the oracle value around an explicit word. So the output reads only nodes read by the input or by the oracle value,
and nodes read by those nodes (`refsIn_tdHoutLR`), in any set of addresses closed under the nodes read and under the
retyping. The relifting terms reading the empty node or typed copies of the nodes of a set closed under the nodes
read form a closed property (`selClosed_reliftTD_zero`), and the typed oracle reads typed copies of the nodes read by
the untyped oracle (`refsIn_tdOracleL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (NoDupRef)

section Handles

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {laws : RT.Laws} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
  (un : Fin RT.letters → Fin R₀.letters) (hun : ∀ x, RT.readerCount x = readers (un x))
  (act : H → RT.Perms → RT.Perms) (PT : DecoProgram) (DT : DecoReading RT) (hunlo : ∀ l a, un (T.lo l a) = a)
  (hS : T.ActsOnSorts readers hreaders act)
  (hcons : ∀ (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den PT DT (.ref a m b)) =
    T.word ((SelWord.letters (DecoSel.den PT DT (.ref a m b))).map un) (refLift T un PT DT a b))
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (lo₀ : Letter → Fin R₀.letters)
  (table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀)))
  (ws : WordProgram) (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT)
  (cl : ℕ → Fin RT.letters) (tr : Letter → ℕ → ℕ) (trLabel : ℕ) {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d)
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel readers → TSel readers) (code : RT.Perms ↪ Fin d)
  (lo : Letter → Fin R₀.letters) (P : DecoProgram)
  (Sx : ℕ → Prop) (hSc : ∀ a c, Sx a → c < a → NodeReads PT a c → Sx c)
  (hSr : ∀ (l : H) (σ : DecoSel RT RT.Perms), RefsIn Sx σ →
    RefsIn Sx (retypeRef T readers hreaders un hun act PT DT lo P l σ))

/-- A property of both branches of a dependent conditional holds at the conditional. -/
theorem dite_prop {α : Type} {c : Prop} {inst : Decidable c} {Pr : α → Prop} {a : c → α} {b : ¬c → α}
    (ha : ∀ h, Pr (a h)) (hb : ∀ h, Pr (b h)) : Pr (@dite α c inst a b) := by
  cases inst with
  | isTrue h => exact ha h
  | isFalse h => exact hb h

/-- A property of both branches of a conditional holds at the conditional. -/
theorem ite_prop {α : Type} {c : Prop} {inst : Decidable c} {Pr : α → Prop} {a b : α} (ha : c → Pr a)
    (hb : ¬c → Pr b) : Pr (@ite α c inst a b) := by
  cases inst with
  | isTrue h => exact ha h
  | isFalse h => exact hb h

/-- **A typed term as a selected word at the lifts reads the nodes of the term.** -/
theorem refsIn_toAL (τ : DecoSel RT RT.Perms) (h : RefsIn Sx τ) :
    RefsIn Sx (toAL T readers hreaders un hun act PT DT hunlo hS hcons τ).1 := by
  unfold toAL
  by_cases hd : NoDupRef τ
  · simp only [hd, ↓reduceDIte]
    exact h
  · simp only [hd, ↓reduceDIte]
    trivial

/-- **A strip kept on its oracle value reads the nodes of the oracle value.** -/
theorem refsIn_stripOutT (σo : DecoSel RT RT.Perms) (sv : SelWord RT) (h : RefsIn Sx σo) :
    RefsIn Sx (stripOutT PT σo sv) := by
  cases σo with
  | cat x y => exact ⟨h.1, trivial, h.2⟩
  | _ => trivial

/-- **A retyped term reads the empty node or typed addresses of the nodes of a set** where the term does. -/
theorem refsIn_retypeRef_zero (N : ℕ → Prop) :
    ∀ (l : H) (σ : DecoSel RT RT.Perms), RefsIn (fun c => c = 0 ∨ TypedNodeIn H N c) σ →
      RefsIn (fun c => c = 0 ∨ TypedNodeIn H N c) (retypeRef T readers hreaders un hun act PT DT lo P l σ)
  | _, .lit _, _ => trivial
  | l, .ref a k b, h => by
      unfold retypeRef
      split_ifs with h0
      · exact h
      · rcases h with rfl | h
        · simp at h0
        · refine Or.inr ⟨Nat.pos_iff_ne_zero.mp (typedAddr_pos _ _), ?_⟩
          show N ((typedAddr ((a - 1) / Fintype.card H) _ - 1) / Fintype.card H)
          rw [typedAddr_div]
          exact h.2
  | l, .cat x y, h => ⟨refsIn_retypeRef_zero N l x h.1, refsIn_retypeRef_zero N _ y h.2⟩
  | _, .dupRef _ _ _ _, _ => trivial

include hSc hSr in
/-- **The output of a leaf at the lifts of the nodes reads only nodes of a set closed under the nodes read and the
retyping** when the input and the oracle values do. -/
theorem refsIn_tdHoutLR (hact1 : ∀ g, act 1 g = g) (stripL : ℕ → Bool) (Or Ir : ℕ → DecoSel RT RT.Perms)
    (hOr : ∀ off, RefsIn Sx (Or off)) (c : CExpr R₀.signature) (y : List (Fin d)) (off : ℕ) (ρ : H)
    (σ : (liftSelTyped T readers hreaders un hun act PT DT hunlo hS hcons).Sel) (hσ : RefsIn Sx σ.1) :
    RefsIn Sx (tdHoutLR laws T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr trLabel
      hr couponOutL code lo P stripL Or Ir c y off ρ σ).1 := by
  unfold tdHoutLR
  have hσ' : RefsIn Sx (rtR T readers hreaders un hun act PT DT hunlo hS hcons lo P ρ σ).1 := by
    rw [rtR_val T readers hreaders un hun act PT DT hunlo hS hcons lo P hact1]
    exact hSr _ _ hσ
  have hnd := (rtR T readers hreaders un hun act PT DT hunlo hS hcons lo P ρ σ).2
  generalize rtR T readers hreaders un hun act PT DT hunlo hS hcons lo P ρ σ = τ at hσ' hnd ⊢
  unfold tdHoutLS
  split_ifs with hst
  · refine refsIn_toAL T readers hreaders un hun act PT DT hunlo hS hcons Sx _ ?_
    unfold memoHoutST
    simp only [hst, ↓reduceIte]
    cases c with
    | table l a b =>
        dsimp only
        unfold kfOutST
        cases table₀ l (portWordAt ws a) (portWordAt ws b) with
        | none => exact hσ'
        | some e =>
            dsimp only
            refine dite_prop (Pr := fun σ => RefsIn Sx σ) (fun hU => ?_) (fun _ => hσ')
            cases slotLabels (laws := laws) (LiftedLetters.typedImage I ρ e hU)
                (selTurns hr (DecoSel.den PT DT (Or off))) with
            | none => exact hσ'
            | some ℓ => exact refsIn_stripOutT PT Sx _ _ (hOr off)
    | _ => exact hσ'
  · cases c with
    | occ k => trivial
    | read a =>
        simp only [tdHoutL]
        repeat' split
        all_goals trivial
    | select ls =>
        simp only [tdHoutL]
        repeat' split
        all_goals trivial
    | identity w =>
        simp only [tdHoutL]
        exact refsIn_toAL T readers hreaders un hun act PT DT hunlo hS hcons Sx _ hσ'
    | cup w =>
        simp only [tdHoutL]
        exact refsIn_toAL T readers hreaders un hun act PT DT hunlo hS hcons Sx _ (hOr off)
    | cap w =>
        simp only [tdHoutL]
        exact refsIn_toAL T readers hreaders un hun act PT DT hunlo hS hcons Sx _ trivial
    | comp f g =>
        simp only [tdHoutL]
        exact refsIn_toAL T readers hreaders un hun act PT DT hunlo hS hcons Sx _ hσ'
    | tensor f g =>
        simp only [tdHoutL]
        exact refsIn_toAL T readers hreaders un hun act PT DT hunlo hS hcons Sx _ hσ'
    | table l a b =>
        simp only [tdHoutL]
        refine refsIn_toAL T readers hreaders un hun act PT DT hunlo hS hcons Sx _ ?_
        unfold memoHoutS
        refine ite_prop (Pr := fun σ => RefsIn Sx σ) (fun _ => ?_) (fun _ => ?_)
        · cases Ir off with
          | ref i g fb => exact ⟨trivial, refsIn_take PT DT Sx hSc _ τ.1 hnd hσ'⟩
          | _ => exact hσ'
        · unfold kfOutT
          cases table₀ l (portWordAt ws a) (portWordAt ws b) with
          | none => exact hσ'
          | some e =>
              dsimp only
              refine dite_prop (Pr := fun σ => RefsIn Sx σ) (fun hU => ?_) (fun _ => hσ')
              cases slotLabels (laws := laws) (LiftedLetters.typedImage I ρ e hU)
                  (selTurns hr (DecoSel.den PT DT (Or off))) with
              | none => exact hσ'
              | some ℓ => trivial

end Handles

/-! ## The relifting algebra with the empty node -/

section Relift

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {readers : Fin R₀.letters → ℕ} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act readers hreaders τ)
  (P : DecoProgram) (D₀ : DecoReading R₀) (untyped : Fin RT.letters → Fin R₀.letters)
  (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a) (vals : ℕ → RT.Perms) (κ : ℕ → H)
  (hun : ∀ x, RT.readerCount x = readers (untyped x)) (hunlo : ∀ l a, untyped (T.lo l a) = a)
  (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
  (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹) (hS : T.ActsOnSorts readers hreaders act)
  (N : ℕ → Prop) (hN : ∀ a c, N a → c < a → NodeReads P a c → N c)

include hN in
/-- **The terms of the relifting algebra reading the empty node or typed copies of the nodes of a set closed under
the nodes read form a closed property** (Lemmas 14.24, 14.34 and 14.37). -/
theorem selClosed_reliftTD_zero [RT.PrincipalReaders] :
    SelClosed (liftSelReliftTD lo tl loT hτ P D₀ untyped hcount vals κ hun hunlo hlo hdual hmate hS)
      (fun σ => RefsIn (fun c => c = 0 ∨ TypedNodeIn H N c) σ.1) where
  take k σ h := refsIn_of_imp (fun _ h => Or.inr h) (refsIn_pruneSel_typed T lo tl N P _
    (refsIn_take _ _ _ (typedNodeIn_closed T lo tl N P hN) k σ.1 σ.2 h))
  drop k σ h := refsIn_of_imp (fun _ h => Or.inr h) (refsIn_pruneSel_typed T lo tl N P _
    (refsIn_drop _ _ _ (typedNodeIn_closed T lo tl N P hN) k σ.1 σ.2 h))
  cat _ _ h₁ h₂ := ⟨h₁, h₂⟩
  move g l σ h := refsIn_retypeRef_zero T readers hreaders untyped hun act _ _ lo P N l _
    (refsIn_moveTyped T readers hreaders untyped hun act _ _ _ g l σ.1 h)

end Relift

/-! ## The typed oracle -/

section Oracle

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (P : DecoProgram) (N : ℕ → Prop)

/-- **A typed term at the lifts of its letters reads typed copies of the nodes the term reads.** -/
theorem refsIn_typedSelL : ∀ (σ : DecoSel R₀ RT.Perms) (ls : List H), RefsIn N σ →
    RefsIn (TypedNodeIn H N) (typedSelL T lo hreaders P σ ls)
  | .lit _, _, _ => trivial
  | .ref j _ _, _, h => by
      refine ⟨Nat.pos_iff_ne_zero.mp (typedAddr_pos _ _), ?_⟩
      show N ((typedAddr j _ - 1) / Fintype.card H)
      rw [typedAddr_div]
      exact h
  | .cat x y, ls, h => ⟨refsIn_typedSelL x ls h.1, refsIn_typedSelL y _ h.2⟩
  | .dupRef _ _ _ _, _, _ => trivial

/-- **The typed oracle reads typed copies of the nodes read by the untyped oracle.** -/
theorem refsIn_tdOracleL (Ob : ℕ → DecoSel R₀ RT.Perms) (lifts : List (List H)) (h : ∀ off, RefsIn N (Ob off))
    (off : ℕ) : RefsIn (fun c => c = 0 ∨ TypedNodeIn H N c) (tdOracleL T lo hreaders P Ob lifts off) :=
  refsIn_of_imp (fun _ h => Or.inr h) (refsIn_typedSelL T lo hreaders P N (Ob off) _ (h off))

end Oracle

end SymPlGH.Record.Direct
