module

public import SymPlGH.Even.Direct.TD.TDWordPrograms
public import SymPlGH.Evaluation.Odd.Record.LiftedTrace
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkTok

/-!
# The sizes and the small terms along the walk at the lifts at the typed datum

Lemma 14.37, at the lifts of the letters (Section 14). The typed terms of the
walk at the lifts at the typed datum are measured by their numbers of tokens and kept small: every explicit word of at
most `LW` letters, every reference to a node at most `JB` (`SmallToks`). A move at the lifts and the pruning of the
references to empty nodes keep the tokens, their lengths and their nodes (`ntok_moveTyped`, `smallToks_moveTyped`,
`ntok_pruneSel`, `smallToks_pruneSel`), so the operations of the selected words at the lifts keep the number of tokens
up to `6 P.length + 2` along a cut (`ntok_liftSelTyped_cut`) and keep the small tokens. The output of a word node at the
typed datum has at most `Ω + 6 P.length + 3` tokens more than its input for oracle values of at most `Ω` tokens
(`ntok_memoHoutS_le`), and so has every output of the walk at the lifts at the typed datum (`ntok_tdHoutL_le`); at an
identity, a read cup, a read cap and a transport it has small tokens when its input and the oracle values have
(`smallToks_memoHoutS`, `smallToks_tdHoutL_word`), at an occurrence and a layer of readers where their outputs are
short (`smallToks_tdHoutL_occ`, `smallToks_tdHoutL_select`), and at a reader always (`smallToks_tdHoutL_read`). With
the small outputs of the leaves and blocks under the flow conditions these give the sizes along the walk
(`tdTraceOpsL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (NoDupRef ntok ntok_lit ntok_ref ntok_cat SmallToks smallToks_lit
  smallToks_ref smallToks_cat)

/-! ## The moves and the pruning keep the tokens -/

section Terms

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {n : ℕ} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT n H) (readers : Fin n → ℕ) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
  (un : Fin RT.letters → Fin n) (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)
  (PT : DecoProgram) (DT : DecoReading RT)

omit [Fintype H] in
/-- A move of an explicit word at the lifts keeps its length. -/
theorem length_moveLit (g : RT.Perms) : ∀ (l : H) (s : SelWord RT),
    (moveLit T readers hreaders un hun g l s).length = s.length
  | _, [] => rfl
  | l, x :: rest => by
      simp only [moveLit, List.length_cons, length_moveLit g _ rest]

/-- **A move of a typed term at the lifts keeps its number of tokens.** -/
theorem ntok_moveTyped (g : RT.Perms) : ∀ (l : H) (σ : DecoSel RT RT.Perms),
    ntok (moveTyped T readers hreaders un hun act PT DT g l σ) = ntok σ
  | _, .lit _ => rfl
  | _, .ref _ _ _ => rfl
  | l, .cat x y => by
      simp only [moveTyped, ntok_cat, ntok_moveTyped g _ x, ntok_moveTyped g _ y]
  | _, .dupRef _ _ _ _ => rfl

/-- **A move of a typed term at the lifts keeps its small tokens.** -/
theorem smallToks_moveTyped {LW JB : ℕ} (g : RT.Perms) : ∀ (l : H) (σ : DecoSel RT RT.Perms), SmallToks LW JB σ →
    SmallToks LW JB (moveTyped T readers hreaders un hun act PT DT g l σ)
  | l, .lit s, h => by
      simp only [moveTyped, smallToks_lit, length_moveLit] at h ⊢
      exact h
  | _, .ref a m b, h => by
      simp only [moveTyped, smallToks_ref] at h ⊢
      exact h
  | l, .cat x y, h => by
      rw [smallToks_cat] at h
      simp only [moveTyped, smallToks_cat]
      exact ⟨smallToks_moveTyped g _ x h.1, smallToks_moveTyped g _ y h.2⟩
  | _, .dupRef _ _ _ _, h => h

omit [Group H] [Fintype H] in
/-- **The pruning of the references to empty nodes keeps the number of tokens.** -/
theorem ntok_pruneSel : ∀ σ : DecoSel RT RT.Perms, ntok (pruneSel PT σ) = ntok σ
  | .lit _ => rfl
  | .ref a m b => by
      unfold pruneSel
      split_ifs <;> rfl
  | .cat x y => by
      simp only [pruneSel, ntok_cat, ntok_pruneSel x, ntok_pruneSel y]
  | .dupRef _ _ _ _ => rfl

omit [Group H] [Fintype H] in
/-- **The pruning of the references to empty nodes keeps the small tokens.** -/
theorem smallToks_pruneSel {LW JB : ℕ} : ∀ σ : DecoSel RT RT.Perms, SmallToks LW JB σ →
    SmallToks LW JB (pruneSel PT σ)
  | .lit _, h => h
  | .ref a m b, h => by
      unfold pruneSel
      split_ifs
      · simp
      · exact h
  | .cat x y, h => by
      rw [smallToks_cat] at h
      simp only [pruneSel, smallToks_cat]
      exact ⟨smallToks_pruneSel x h.1, smallToks_pruneSel y h.2⟩
  | .dupRef _ _ _ _, h => h

end Terms

/-! ## The operations of the selected words at the lifts and the outputs at the typed datum -/

section Ops

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {laws : RT.Laws} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
  (un : Fin RT.letters → Fin R₀.letters) (hun : ∀ x, RT.readerCount x = readers (un x))
  (act : H → RT.Perms → RT.Perms) (PT : DecoProgram) (DT : DecoReading RT) (hunlo : ∀ l a, un (T.lo l a) = a)
  (hS : T.ActsOnSorts readers hreaders act)
  (hcons : ∀ (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den PT DT (.ref a m b)) =
    T.word ((SelWord.letters (DecoSel.den PT DT (.ref a m b))).map un) (refLift T un PT DT a b))

local notation "AL" => liftSelTyped T readers hreaders un hun act PT DT hunlo hS hcons

/-- A concatenation at the lifts has the tokens of its parts and one more. -/
theorem ntok_liftSelTyped_cat (a b : (AL).Sel) : ntok ((AL).cat a b).1 = ntok a.1 + ntok b.1 + 1 :=
  ntok_cat a.1 b.1

/-- **The prefix and the suffix of a typed term at the lifts together have at most `6 P.length + 2` tokens more.** -/
theorem ntok_liftSelTyped_cut (k : ℕ) (a : (AL).Sel) :
    ntok ((AL).take k a).1 + ntok ((AL).drop k a).1 ≤ ntok a.1 + (6 * PT.length + 2) := by
  show ntok (pruneSel PT (DecoSel.take PT DT k a.1)) + ntok (pruneSel PT (DecoSel.drop PT DT k a.1)) ≤ _
  rw [ntok_pruneSel, ntok_pruneSel]
  have := EvenProg.ntok_take_drop PT DT k a.1 a.2
  omega

/-- A prefix at the lifts of a term with small tokens has small tokens. -/
theorem smallToks_liftSelTyped_take {LW JB : ℕ} (k : ℕ) (a : (AL).Sel) (h : SmallToks LW JB a.1) :
    SmallToks LW JB ((AL).take k a).1 :=
  smallToks_pruneSel PT _ (EvenProg.smallToks_take PT DT k a.1 a.2 h)

/-- A suffix at the lifts of a term with small tokens has small tokens. -/
theorem smallToks_liftSelTyped_drop {LW JB : ℕ} (k : ℕ) (a : (AL).Sel) (h : SmallToks LW JB a.1) :
    SmallToks LW JB ((AL).drop k a).1 :=
  smallToks_pruneSel PT _ (EvenProg.smallToks_drop PT DT k a.1 a.2 h)

/-- A concatenation at the lifts of terms with small tokens has small tokens. -/
theorem smallToks_liftSelTyped_cat {LW JB : ℕ} (a b : (AL).Sel) (ha : SmallToks LW JB a.1)
    (hb : SmallToks LW JB b.1) : SmallToks LW JB ((AL).cat a b).1 :=
  (smallToks_cat a.1 b.1).mpr ⟨ha, hb⟩

/-- A typed term as a selected word at the lifts has at most the tokens of the term. -/
theorem ntok_toAL_le (τ : DecoSel RT RT.Perms) :
    ntok (toAL T readers hreaders un hun act PT DT hunlo hS hcons τ).1 ≤ ntok τ := by
  unfold toAL
  split_ifs with h
  · exact le_rfl
  · show ntok (DecoSel.lit _ : DecoSel RT RT.Perms) ≤ ntok τ
    rw [ntok_lit]
    exact List.length_pos_of_ne_nil (EvenProg.tokens_ne_nil τ)

variable {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (lo₀ : Letter → Fin R₀.letters)
  (table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀))) (ws : WordProgram)
  (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT) (cl : ℕ → Fin RT.letters)
  (tr : Letter → ℕ → ℕ) (trLabel : ℕ) {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d)

omit [Fintype H] in
/-- The output of a table entry through its typed image has at most one token more than its input. -/
theorem ntok_kfOutT_le (l : ℕ) (u v : Word) (ρ : H) (τ : List (Fin d)) (σ : (decoAlg PT DT).Sel) :
    ntok (kfOutT laws T I lo₀ table₀ PT DT couponOut l u v ρ τ σ) ≤ ntok σ + 1 := by
  unfold kfOutT
  split
  · rename_i _ e _
    split_ifs with hU
    · rcases hs : slotLabels (laws := laws) (LiftedLetters.typedImage I ρ e hU) τ with _ | ℓ
      · dsimp only
        omega
      · dsimp only
        show ntok (DecoSel.lit _ : DecoSel RT RT.Perms) ≤ _
        rw [ntok_lit]
        omega
    · omega
  · omega

omit [Fintype H] in
/-- **The output of a word node at the typed datum has at most `Ω + 6 P.length + 3` tokens more than its input** for
oracle values of at most `Ω` tokens. -/
theorem ntok_memoHoutS_le (Or Ir : ℕ → DecoSel RT RT.Perms) (Ω : ℕ) (hΩ : ∀ off, ntok (Or off) ≤ Ω)
    (c : CExpr R₀.signature) (ρ : H) (off : ℕ) (a : DecoSel RT RT.Perms) (ha : NoDupRef a) :
    ntok (memoHoutS (R₀ := R₀) laws T I lo₀ table₀ ws PT DT couponOut cl tr trLabel hr Or Ir c ρ off a) ≤
      ntok a + (Ω + 6 * PT.length + 3) := by
  cases c with
  | identity w =>
      show ntok a ≤ _
      omega
  | cup w =>
      have := hΩ off
      show ntok (Or off) ≤ _
      omega
  | cap w =>
      show ntok (DecoSel.lit ([] : SelWord RT) : DecoSel RT RT.Perms) ≤ _
      rw [ntok_lit]
      omega
  | table l s t =>
      change ntok (if l = trLabel then _ else _ : (decoAlg PT DT).Sel) ≤ _
      by_cases hl : l = trLabel
      · rw [ite_eq_left hl]
        cases h : Ir off with
        | ref i g fb =>
            show ntok (DecoSel.cat (DecoSel.lit _) (DecoSel.take PT DT _ a)) ≤ _
            have := EvenProg.ntok_take PT DT ((pw (eraseDecorated PT) i (!fb)).dropLast.length) a ha
            simp only [ntok_cat, ntok_lit]
            omega
        | lit _ =>
            show ntok a ≤ _
            omega
        | cat _ _ =>
            show ntok a ≤ _
            omega
        | dupRef _ _ _ _ =>
            show ntok a ≤ _
            omega
      · rw [ite_eq_right hl]
        have := ntok_kfOutT_le T PT DT I lo₀ table₀ couponOut (laws := laws) l (portWordAt ws s) (portWordAt ws t) ρ
          (selTurns hr (DecoSel.den PT DT (Or off))) a
        omega
  | occ k =>
      show ntok a ≤ _
      omega
  | read b =>
      show ntok a ≤ _
      omega
  | select ls =>
      show ntok a ≤ _
      omega
  | comp f g =>
      show ntok a ≤ _
      omega
  | tensor f g =>
      show ntok a ≤ _
      omega

omit [Fintype H] in
/-- **At an identity, a read cup, a read cap and a transport the output of the word handle at the typed datum has small
tokens** when its input and the oracle values have. -/
theorem smallToks_memoHoutS {LW JB : ℕ} (hLW : 1 ≤ LW) (Or Ir : ℕ → DecoSel RT RT.Perms)
    (hOr : ∀ off, SmallToks LW JB (Or off)) {c : CExpr R₀.signature} (hc : IsTDWordNode trLabel c) (ρ : H)
    (off : ℕ) (a : DecoSel RT RT.Perms) (ha : NoDupRef a) (hq : SmallToks LW JB a) :
    SmallToks LW JB (memoHoutS (R₀ := R₀) laws T I lo₀ table₀ ws PT DT couponOut cl tr trLabel hr Or Ir c ρ off a) := by
  cases c with
  | identity w => exact hq
  | cup w => exact hOr off
  | cap w => exact (smallToks_lit []).mpr (Nat.zero_le _)
  | table l s t =>
      obtain rfl : l = trLabel := hc
      change SmallToks LW JB (if l = l then _ else _ : (decoAlg PT DT).Sel)
      rw [ite_eq_left rfl]
      cases h : Ir off with
      | ref i g fb =>
          show SmallToks LW JB (DecoSel.cat (DecoSel.lit _) (DecoSel.take PT DT _ a))
          rw [smallToks_cat, smallToks_lit]
          exact ⟨le_trans (length_slotSel_le _ _) hLW, EvenProg.smallToks_take PT DT _ a ha hq⟩
      | lit _ => exact hq
      | cat _ _ => exact hq
      | dupRef _ _ _ _ => exact hq
  | occ k => exact hc.elim
  | read b => exact hc.elim
  | select ls => exact hc.elim
  | comp f g => exact hc.elim
  | tensor f g => exact hc.elim

variable (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel readers → TSel readers)
  (code : RT.Perms ↪ Fin d)

/-- **Every output of the walk at the lifts at the typed datum has at most `Ω + 6 P.length + 3` tokens more than its
input** for oracle values of at most `Ω` tokens. -/
theorem ntok_tdHoutL_le (Or Ir : ℕ → DecoSel RT RT.Perms) (Ω : ℕ) (hΩ : ∀ off, ntok (Or off) ≤ Ω)
    (c : CExpr R₀.signature) (y : List (Fin d)) (off : ℕ) (ρ : H) (σ : (AL).Sel) :
    ntok (tdHoutL (laws := laws) T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr
      trLabel hr couponOutL code Or Ir c y off ρ σ).1 ≤ ntok σ.1 + (Ω + 6 * PT.length + 3) := by
  have hlit : ∀ s, ntok ((AL).lit s).1 = 1 := fun _ => rfl
  have hlitAt : ∀ l s, ntok (litAt T readers hreaders un hun act PT DT hunlo hS hcons l s).1 = 1 :=
    fun _ _ => rfl
  cases c with
  | occ k =>
      simp only [tdHoutL, hlitAt]
      omega
  | read b =>
      simp only [tdHoutL]
      split
      · split_ifs
        · rw [hlitAt]
          omega
        · rw [hlit]
          omega
      · rw [hlit]
        omega
  | select ls =>
      simp only [tdHoutL]
      split
      · rw [hlitAt]
        omega
      · rw [hlit]
        omega
  | _ =>
      simp only [tdHoutL]
      exact le_trans (ntok_toAL_le T readers hreaders un hun act PT DT hunlo hS hcons _)
        (ntok_memoHoutS_le T PT DT I lo₀ table₀ ws couponOut cl tr trLabel hr (laws := laws) Or Ir Ω hΩ _ ρ off σ.1
          σ.2)

/-- **At an identity, a read cup, a read cap and a transport the output at the typed datum has small tokens** when its
input and the oracle values have. -/
theorem smallToks_tdHoutL_word {LW JB : ℕ} (hLW : 1 ≤ LW) (Or Ir : ℕ → DecoSel RT RT.Perms)
    (hO : ∀ off, NoDupRef (Or off)) (hOr : ∀ off, SmallToks LW JB (Or off)) {c : CExpr R₀.signature}
    (hc : IsTDWordNode trLabel c) (y : List (Fin d)) (off : ℕ) (ρ : H) (σ : (AL).Sel) (hq : SmallToks LW JB σ.1) :
    SmallToks LW JB (tdHoutL (laws := laws) T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut
      cl tr trLabel hr couponOutL code Or Ir c y off ρ σ).1 := by
  have hw : IsWordNode c := by
    cases c with
    | table _ _ _ => trivial
    | identity _ => trivial
    | cup _ => trivial
    | cap _ => trivial
    | occ _ => exact hc.elim
    | read _ => exact hc.elim
    | select _ => exact hc.elim
    | comp _ _ => exact hc.elim
    | tensor _ _ => exact hc.elim
  rw [tdHoutL_word T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr trLabel hr
    couponOutL code Or Ir hO hw y off ρ σ]
  exact smallToks_memoHoutS T PT DT I lo₀ table₀ ws couponOut cl tr trLabel hr (laws := laws) hLW Or Ir hOr hc ρ off
    σ.1 σ.2 hq

/-- At an occurrence the output at the typed datum has small tokens where the output of its coupon is short. -/
theorem smallToks_tdHoutL_occ {LW JB : ℕ} (Or Ir : ℕ → DecoSel RT RT.Perms) (k : Fin R₀.signature.coupons)
    (y : List (Fin d)) (off : ℕ) (ρ : H) (σ : (AL).Sel)
    (hlen : (couponOutL ρ k (((y.head?).bind (SymPlGH.Evaluation.Odd.Record.Expr.decodePerm code)).getD 1)
      ((AL).den σ)).length ≤ LW) :
    SmallToks LW JB (tdHoutL (laws := laws) T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut
      cl tr trLabel hr couponOutL code Or Ir (.occ k) y off ρ σ).1 := by
  show SmallToks LW JB (DecoSel.lit (T.selWord readers hreaders _ _))
  rw [smallToks_lit, length_selWord]
  exact hlen

/-- At a reader the output at the typed datum has small tokens. -/
theorem smallToks_tdHoutL_read {LW JB : ℕ} (hLW : 1 ≤ LW) (Or Ir : ℕ → DecoSel RT RT.Perms) (a : Fin R₀.letters)
    (y : List (Fin d)) (off : ℕ) (ρ : H) (σ : (AL).Sel) :
    SmallToks LW JB (tdHoutL (laws := laws) T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut
      cl tr trLabel hr couponOutL code Or Ir (.read a) y off ρ σ).1 := by
  have hlit : ∀ s : TSel readers, s.length ≤ LW → SmallToks LW JB ((AL).lit s).1 := fun s hs => by
    show SmallToks LW JB (DecoSel.lit (retypeSel T readers hreaders s))
    rw [smallToks_lit, retypeSel, List.length_map]
    exact hs
  have hlitAt : ∀ (l : H) (s : TSel readers), s.length ≤ LW →
      SmallToks LW JB (litAt T readers hreaders un hun act PT DT hunlo hS hcons l s).1 := fun l s hs => by
    show SmallToks LW JB (DecoSel.lit (T.selWord readers hreaders s l))
    rw [smallToks_lit, length_selWord]
    exact hs
  simp only [tdHoutL]
  split
  · split_ifs
    · exact hlitAt _ _ (by simpa using hLW)
    · exact hlit _ (by simp)
  · exact hlit _ (by simp)

/-- At a layer of readers the output at the typed datum has small tokens where its output selection is short. -/
theorem smallToks_tdHoutL_select {LW JB : ℕ} (Or Ir : ℕ → DecoSel RT RT.Perms) (ls : List (Fin R₀.letters))
    (y : List (Fin d)) (off : ℕ) (ρ : H) (σ : (AL).Sel)
    (hlen : ∀ ℓ, readsLabelsL R₀.signature RT.Perms readers ls y = some ℓ →
      (T.outSelL readers hreaders couponOutL ρ (readsOn ls) ℓ ((AL).den σ)).length ≤ LW) :
    SmallToks LW JB (tdHoutL (laws := laws) T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut
      cl tr trLabel hr couponOutL code Or Ir (.select ls) y off ρ σ).1 := by
  have hlit : ∀ s : TSel readers, s.length ≤ LW → SmallToks LW JB ((AL).lit s).1 := fun s hs => by
    show SmallToks LW JB (DecoSel.lit (retypeSel T readers hreaders s))
    rw [smallToks_lit, retypeSel, List.length_map]
    exact hs
  have hlitAt : ∀ (l : H) (s : TSel readers), s.length ≤ LW →
      SmallToks LW JB (litAt T readers hreaders un hun act PT DT hunlo hS hcons l s).1 := fun l s hs => by
    show SmallToks LW JB (DecoSel.lit (T.selWord readers hreaders s l))
    rw [smallToks_lit, length_selWord]
    exact hs
  simp only [tdHoutL]
  split
  · rename_i ℓ hℓ
    exact hlitAt _ _ (hlen ℓ hℓ)
  · exact hlit _ (by simp)

end Ops

end SymPlGH.Record.Direct
