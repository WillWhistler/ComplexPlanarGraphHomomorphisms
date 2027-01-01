module

public import SymPlGH.Evaluation.Odd.Record.Row.RowWordCaps

@[expose] public section

attribute [local simp] Function.swap

/-!
# The readers of the read caps and the unread caps of the walk

Lemma 14.36 (the word tables), Lemma 14.37 (the cap reverses the row by the snake identity),
the diagonal rule after Lemma 14.36, Lemmas 14.37 and 14.24 (the rails are never selected at a block and create no
reader variables), Lemma 14.34 (the turns of a word node are read from its oracle value).

The slots of a layer of readers agreeing with a tuple are the values of the tuple (`readsPosL_of_agrees`), so a layer
whose tuple has the slot values of a selected word reads that word (`outSelL_readsOn_of_agrees`); the reader layer of a
read cap agrees with the turns of the cap (`agrees_reads_of_readCap`). Hence at a read cap of the walk whose turns,
read from the oracle, have the slot values of its input, every labelling reading the turns reads the slots of the input
(`RowVisit.reads_cap`): the hypothesis `hrd` of `RowVisit.suppAt_cap_iff`.

A cap of a rail word is its genuine cap, unread (Lemma 14.37): its row at a column is nonzero exactly when the genuine
cap does not kill the line of its input at a left block (`WordLines.wordCapRowL_ne_zero_iff`), hence, over a datum
whose read caps have the rows of the cap turns, exactly when the input slots are diagonal and the second half of the
input word has a left block at the column (`WordLines.unreadCapRows_of_capVecRows`). So at diagonal input slots the row
of an unread cap at a column is nonzero exactly when its selected input word has a left block there
(`rowNZ_unreadCap_iff`), and its support at a reached column is the union over the classes of the tuples at which its
selected input word carries the column into the class (`RowVisit.suppAt_unreadCap_iff`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.NativeOwner
open SymPlGH.Record.Direct (CExpr CompressedExpansion portWordAt OExpr Letter Word dualLetter readCap readsOn
  readsSlots wordCap ForcedBy MapRep capRep)
open scoped Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-! ## The slots read by a layer of readers -/

section Reads

variable {n : ℕ} {S : CouponSignature n} {readers : Fin n → ℕ} {d : ℕ} (code : R.Perms ↪ Fin d)
  (hrL : ∀ a, readers a ≤ d)

/-- **The slots of a layer of readers agreeing with a tuple are the values of the tuple.** -/
theorem readsPosL_of_agrees : ∀ (ls : List (Fin n)) (ℓ : Expr.Labels R.Perms readers (readsOn (S := S) ls))
    (τ : List (Fin d)), Agrees code hrL (readsOn ls) ℓ (readsSlots ls) τ →
      ∀ k < ls.length, (τ[k]?).map Fin.val = some (LiftedLetters.readsPosL readers ls ℓ k)
  | [], _, _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | a :: w, ℓ, τ, hy, k, hk => by
      unfold Agrees at hy
      change List.Forall₂ (fun p t => (code ℓ.1 :: (code ℓ.2.1.1 ::
          Expr.readerLetter hrL ℓ.2.1.2 :: Expr.encode code hrL (readsOn (S := S) w) ℓ.2.2))[p]? = some t)
        (2 :: (readsSlots w).map (· + 3)) τ at hy
      rcases hy with _ | ⟨hp, hrest⟩
      rename_i t τ'
      have e2 : t = Expr.readerLetter hrL ℓ.2.1.2 := by
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hp
        exact hp.symm
      have hrest' : Agrees code hrL (readsOn (S := S) w) ℓ.2.2 (readsSlots w) τ' := by
        rw [List.forall₂_map_left_iff] at hrest
        refine hrest.imp fun p s hps => ?_
        simpa only [List.getElem?_cons_succ] using hps
      cases k with
      | zero =>
          rw [List.getElem?_cons_zero, Option.map_some, e2]
          rfl
      | succ k =>
          rw [List.getElem?_cons_succ]
          exact readsPosL_of_agrees w ℓ.2.2 τ' hrest' k (by simpa using hk)

/-- **The reader layer of a read cap agrees with a tuple** when the read cap agrees with it at the slots of the
layer. -/
theorem agrees_reads_of_readCap (lo : Letter → Fin n) (letterCap : ∀ a : Letter, OExpr S [lo (dualLetter a), lo a] [])
    (u : Word) (ℓ : Expr.Labels R.Perms readers (readCap lo letterCap u)) (τ : List (Fin d))
    (h : Agrees code hrL (readCap lo letterCap u) ℓ ((readsSlots ((WordNode.dualWord u ++ u).map lo)).map (· + 1)) τ) :
    Agrees code hrL (readsOn (S := S) ((WordNode.dualWord u ++ u).map lo)) ℓ.2.1
      (readsSlots ((WordNode.dualWord u ++ u).map lo)) τ := by
  have hy : List.Forall₂ (fun p t => (code ℓ.1 :: (Expr.encode code hrL (readsOn (S := S) _) ℓ.2.1 ++
      Expr.encode code hrL (wordCap lo letterCap u) ℓ.2.2))[p]? = some t)
      ((readsSlots ((WordNode.dualWord u ++ u).map lo)).map (· + 1) ++ ([] : List ℕ).map
        (· + (1 + Expr.arity (readsOn (S := S) ((WordNode.dualWord u ++ u).map lo))))) τ := by
    unfold Agrees at h
    rw [List.map_nil, List.append_nil]
    exact h
  have hlen : (readsSlots ((WordNode.dualWord u ++ u).map lo)).length = τ.length := by
    have := List.Forall₂.length_eq h
    simpa using this
  have := (agrees_arms code hrL (SymPlGH.Record.Direct.readsSlots_spec _).2 hy).1
  rwa [hlen, List.take_length] at this

variable {H : Type} [Group H] (T : LiftedLetters R n H) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
  (couponOutL : H → Fin S.coupons → R.Perms → TSel readers → TSel readers)

/-- **A layer of readers agreeing with a tuple of the slot values of a selected word reads the word.** -/
theorem outSelL_readsOn_of_agrees (ρ : H) (ls : List (Fin n)) (ℓ : Expr.Labels R.Perms readers (readsOn (S := S) ls))
    (τ : List (Fin d)) (hag : Agrees code hrL (readsOn ls) ℓ (readsSlots ls) τ) (tu : TSel readers)
    (hlet : tu.letters = ls) (hτ : τ.map Fin.val = tu.map fun x => x.2.val) :
    T.outSelL readers hreaders couponOutL ρ (readsOn ls) ℓ tu = tu := by
  rw [T.outSelL_readsOn_eq_iff readers hreaders couponOutL ρ ls ℓ tu hlet]
  intro k hk
  have h1 := readsPosL_of_agrees code hrL ls ℓ τ hag k hk
  have hlen : k < tu.length := by
    rw [← hlet] at hk
    simpa [TSel.letters] using hk
  have h2 : (τ[k]?).map Fin.val = some (tu.pos k) := by
    rw [← List.getElem?_map, hτ, List.getElem?_map]
    unfold TSel.pos
    rw [List.getElem?_eq_getElem hlen]
    rfl
  rw [h1] at h2
  exact Option.some.inj h2

end Reads

/-! ## The readers of the read caps of the walk -/

section CapReads

variable {M : MoritaLines R laws} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H) (readers : Fin n → ℕ)
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) {S : CouponSignature n}
  (couponOutL : H → Fin S.coupons → R.Perms → TSel readers → TSel readers)
  {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (hrL : ∀ a, readers a ≤ d)
  (X : CompressedExpansion S) (ws : SymPlGH.Record.Direct.WordProgram) (wp : CExpr S → List ℕ)
  (Asel : SelAlg R) {Z : Type} (O : Z → ℕ → Asel.Sel)
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  (AL : Z → LiftSelAlg n readers R.Perms H mv) (D : Z → Prop)

namespace RowVisit

variable (v : RowVisit S H Z (fun z => (AL z).Sel) d)

/-- **At a read cap of the walk whose turns have the slot values of its input, every labelling reading the turns reads
the slots of the input** (Lemma 14.34: the turns of a word node are read from its oracle value): the hypothesis `hrd`
of `RowVisit.suppAt_cap_iff`, when the turn coordinates of the cap are the slots of its reader layer. -/
theorem reads_cap (letterCap : ∀ a : Letter, OExpr S [X.letterOf (dualLetter a), X.letterOf a] []) {w : ℕ × Bool}
    (hn : v.node = .cap w)
    (hwp : wordCoords ws X wp (.cap w) =
      (readsSlots ((WordNode.dualWord (portWordAt ws w) ++ portWordAt ws w).map X.letterOf)).map (· + 1))
    (hlet : ∀ z, D z → TSel.letters ((AL z).den (v.σ z)) =
      (WordNode.dualWord (portWordAt ws w) ++ portWordAt ws w).map X.letterOf)
    (hsl : ∀ z, D z → (Asel.den (O z v.off)).map (fun x => x.2.val) = ((AL z).den (v.σ z)).map fun x => x.2.val)
    (z : Z) (hz : D z) (ℓ : Expr.Labels R.Perms readers (readCap X.letterOf letterCap (portWordAt ws w)))
    (hag : Agrees code hrL (readCap X.letterOf letterCap (portWordAt ws w)) ℓ (wordCoords ws X wp (.cap w))
      (oracleTurns hr Asel (O z) v.node v.off)) :
    T.outSelL readers hreaders couponOutL v.ρ
      (readsOn ((WordNode.dualWord (portWordAt ws w) ++ portWordAt ws w).map X.letterOf)) ℓ.2.1
        ((AL z).den (v.σ z)) = (AL z).den (v.σ z) := by
  rw [hwp] at hag
  have hreads := agrees_reads_of_readCap code hrL X.letterOf letterCap (portWordAt ws w) ℓ _ hag
  refine outSelL_readsOn_of_agrees code hrL T hreaders couponOutL v.ρ _ ℓ.2.1 _ hreads _ (hlet z hz) ?_
  rw [hn, ← hsl z hz]
  show (List.map (fun x => (⟨x.2.val, lt_of_lt_of_le x.2.isLt (hr x.1)⟩ : Fin d)) (Asel.den (O z v.off))).map
    Fin.val = _
  rw [List.map_map]
  rfl

end RowVisit

end CapReads

/-! ## The unread caps of the rail words -/

section Unread

variable {M : MoritaLines R laws} (W : WordLines M) {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms}
  {couponOutL : H → Fin S.coupons → R.Perms → TSel readers → TSel readers}

namespace WordLines

/-- **The row of an unread cap at lifts is the genuine cap on the input line** (Lemma 14.37: the rails
are never selected): at a column it is nonzero exactly when, at a left block of the input word, the genuine cap of the
typed input word does not kill the line of its selected word. -/
theorem wordCapRowL_ne_zero_iff (hsize : ∀ b, 0 < M.size b) (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders)
    (lo : Letter → Fin n) (letterCap : ∀ a : Letter, OExpr S [lo (dualLetter a), lo a] [])
    (hnat : ∀ a, ForcedBy (fun k => ∀ ρ, R.LiftNatural laws T.dim T.σ (T.passage laws) mat A ρ k) (letterCap a))
    (hut : ∀ a, Expr.Untwisted T.σ (letterCap a)) (hcaps : ∀ a, MapRep T.dim mat (letterCap a) (capRep 1))
    (u : Word) (ρ : H) (ℓ : Expr.Labels R.Perms readers (wordCap lo letterCap u))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (wordCap lo letterCap u) ℓ)
    (tu : TSel readers) (eu : tu.letters = (WordNode.dualWord u ++ u).map lo)
    (ev : (T.outSelL readers hreaders couponOutL ρ (wordCap lo letterCap u) ℓ
      (T.moveSel readers hreaders 1 (leftLift T.σ ((WordNode.dualWord u ++ u).map lo) ρ) tu)).letters = [])
    (c : Fin M.blocks) :
    W.fullRowOfL T readers hreaders mat A hsize ρ (wordCap lo letterCap u) ℓ 1 1 tu _ eu ev c ≠ 0 ↔
      ∃ b, M.leftOf (T.selWord readers hreaders tu (leftLift T.σ ((WordNode.dualWord u ++ u).map lo) ρ)) c = some b ∧
        W.capVec u.length _ (T.selWord readers hreaders tu (leftLift T.σ ((WordNode.dualWord u ++ u).map lo) ρ))
          (T.letters_selWord readers hreaders tu _ eu) b c ≠ 0 := by
  have hks : T.KeepsSelL readers hreaders couponOutL laws mat A act (wordCap lo letterCap u) :=
    fun ρ' ℓ' tw htw hc' => by
      unfold LiftedLetters.SelMapL
      rw [T.selAtL_nil, Matrix.one_mul]
  have hout : T.outSelL readers hreaders couponOutL ρ (wordCap lo letterCap u) ℓ
      (T.moveSel readers hreaders 1 (leftLift T.σ ((WordNode.dualWord u ++ u).map lo) ρ) tu) = [] :=
    List.map_eq_nil_iff.mp ev
  have hl : ∀ x ∈ T.selWord readers hreaders (T.outSelL readers hreaders couponOutL ρ (wordCap lo letterCap u) ℓ
      (T.moveSel readers hreaders 1 (leftLift T.σ ((WordNode.dualWord u ++ u).map lo) ρ) tu)) (leftLift T.σ [] ρ),
        M.isLine x.1 := by
    rw [hout]
    intro x hx
    exact absurd hx List.not_mem_nil
  have hvec : ∀ b, ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ Expr.value T.dim mat (wordCap lo letterCap u)) *ᵥ
      W.castLineL T readers hreaders tu (leftLift T.σ ((WordNode.dualWord u ++ u).map lo) ρ) eu b c
        ⟨0, M.size_pos b⟩ ⟨0, hsize c⟩ ≠ 0 ↔
      W.capVec u.length _ (T.selWord readers hreaders tu (leftLift T.σ ((WordNode.dualWord u ++ u).map lo) ρ))
        (T.letters_selWord readers hreaders tu _ eu) b c ≠ 0 := by
    intro b
    rw [ne_zero_iff_unit]
    have e : (fun r => (((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ Expr.value T.dim mat (wordCap lo letterCap u)) *ᵥ
        W.castLineL T readers hreaders tu (leftLift T.σ ((WordNode.dualWord u ++ u).map lo) ρ) eu b c
          ⟨0, M.size_pos b⟩ ⟨0, hsize c⟩) (r, ())) =
        W.capVec u.length _ (T.selWord readers hreaders tu (leftLift T.σ ((WordNode.dualWord u ++ u).map lo) ρ))
          (T.letters_selWord readers hreaders tu _ eu) b c :=
      funext fun r => W.capImage_apply T readers hreaders lo letterCap hcaps u tu _ eu b c r
    rw [e]
  rw [W.fullRowOfL_ne_zero_iff T readers hreaders hsize hA hT hR ρ _ ℓ hc hks 1 1 tu eu ev hl c]
  simp only [laws.slotAction_one, hA.one, mul_one, Matrix.one_kronecker_one, Matrix.one_mulVec]
  refine exists_congr fun b => and_congr_right fun _ => ?_
  rw [T.unitL_wordCap readers hreaders hA hT lo letterCap hnat hut ρ u ℓ hc]
  exact hvec b

/-- **The row of an unread cap at lifts** (Lemmas 14.36 and 14.37): over a datum whose read caps have the rows of the
cap turn, the full row at a column of the genuine cap of a word on its input is nonzero exactly when the slots of the
input selected word are diagonal and its second half has a left block at the column. -/
theorem unreadCapRows_of_capVecRows (hsize : ∀ b, 0 < M.size b) (hA : TwistLaws R A act)
    (hT : TwistsLetters A T laws) (hR : TwistsReaders A T readers hreaders)
    (lo : Letter → Fin n) (letterCap : ∀ a : Letter, OExpr S [lo (dualLetter a), lo a] [])
    (hnat : ∀ a, ForcedBy (fun k => ∀ ρ, R.LiftNatural laws T.dim T.σ (T.passage laws) mat A ρ k) (letterCap a))
    (hut : ∀ a, Expr.Untwisted T.σ (letterCap a)) (hcaps : ∀ a, MapRep T.dim mat (letterCap a) (capRep 1))
    (hσ : ∀ x, T.σ (lo (dualLetter x)) * T.σ (lo x) = 1)
    (hdualL : ∀ (l : H) (x : Letter), T.lo (T.σ (lo x) * l) (lo (dualLetter x)) = R.dual (T.lo l (lo x)))
    (hCV : ∀ Wd, W.CapVecRows Wd) (u : Word) (ρ : H) (ℓ : Expr.Labels R.Perms readers (wordCap lo letterCap u))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (wordCap lo letterCap u) ℓ)
    (tu : TSel readers) (eu : tu.letters = (WordNode.dualWord u ++ u).map lo)
    (ev : (T.outSelL readers hreaders couponOutL ρ (wordCap lo letterCap u) ℓ
      (T.moveSel readers hreaders 1 (leftLift T.σ ((WordNode.dualWord u ++ u).map lo) ρ) tu)).letters = [])
    (hl : ∀ x ∈ T.selWord readers hreaders tu (leftLift T.σ ((WordNode.dualWord u ++ u).map lo) ρ), M.isLine x.1)
    (c : Fin M.blocks) :
    W.fullRowOfL T readers hreaders mat A hsize ρ (wordCap lo letterCap u) ℓ 1 1 tu _ eu ev c ≠ 0 ↔
      TurnDiag u.length tu.pos ∧
      (M.leftOf (T.selWord readers hreaders (tu.drop u.length) (leftLift T.σ (u.map lo) ρ)) c).isSome := by
  rw [W.wordCapRowL_ne_zero_iff T readers hreaders hsize hA hT hR lo letterCap hnat hut hcaps u ρ ℓ hc tu eu ev c]
  have hlen : (T.word (u.map lo) (leftLift T.σ (u.map lo) ρ)).length = u.length := by
    rw [T.length_word, List.length_map]
  have hlift : wordPerm T.σ (TSel.letters (tu.take u.length)) *
      leftLift T.σ ((WordNode.dualWord u ++ u).map lo) ρ = leftLift T.σ (u.map lo) ρ := by
    rw [TSel.letters_take, eu, List.map_append,
      List.take_left' (by simp [SymPlGH.Record.Direct.length_dualWord]), wordPerm_mul_leftLift_append]
  have key := hCV (T.word (u.map lo) (leftLift T.σ (u.map lo) ρ)) _ (T.word_capTurn lo hσ hdualL u ρ)
    (T.selWord readers hreaders tu (leftLift T.σ ((WordNode.dualWord u ++ u).map lo) ρ))
    (T.letters_selWord readers hreaders tu _ eu) hl c
  rw [hlen, T.posOf_selWord readers hreaders, T.selWord_drop readers hreaders, hlift] at key
  exact key

end WordLines

end Unread

/-! ## The unread caps of the walk -/

section UnreadWalk

variable {M : MoritaLines R laws} (W : WordLines M) {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) {S : CouponSignature n}
  (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) (act : H → R.Perms → R.Perms)
  (couponOutL : H → Fin S.coupons → R.Perms → TSel readers → TSel readers) (hsize : ∀ b, 0 < M.size b)
  {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (hrL : ∀ a, readers a ≤ d)
  (X : CompressedExpansion S) (ws : SymPlGH.Record.Direct.WordProgram) (wp : CExpr S → List ℕ)

/-- **At diagonal input slots the row of an unread cap at a column is nonzero exactly when its selected input word
has a left block there** (Lemma 14.36; Lemma 14.37): at the codes of no variable and turns read by a consistent
labelling, when the read caps of the datum have the rows of the cap turns, the duals have the transposed lines and the
input has line letters. -/
theorem rowNZ_unreadCap_iff (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders)
    (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = S.input k →
      (couponOutL ρ k g tu).letters = S.output k)
    (letterCap : ∀ a : Letter, OExpr S [X.letterOf (dualLetter a), X.letterOf a] [])
    (hnat : ∀ a, ForcedBy (fun k => ∀ ρ, R.LiftNatural laws T.dim T.σ (T.passage laws) mat A ρ k) (letterCap a))
    (hut : ∀ a, Expr.Untwisted T.σ (letterCap a)) (hcaps : ∀ a, MapRep T.dim mat (letterCap a) (capRep 1))
    (hσ : ∀ x, T.σ (X.letterOf (dualLetter x)) * T.σ (X.letterOf x) = 1)
    (hdualL : ∀ (l : H) (x : Letter), T.lo (T.σ (X.letterOf x) * l) (X.letterOf (dualLetter x)) =
      R.dual (T.lo l (X.letterOf x)))
    (hCV : ∀ Wd, W.CapVecRows Wd) (hDL : M.DualLines) (hdd : ∀ a, R.dual (R.dual a) = a) (ρ : H)
    (w : ℕ × Bool) (hX : X.cap (portWordAt ws w) = some (wordCap X.letterOf letterCap (portWordAt ws w)))
    (y τ : List (Fin d)) (tu : TSel readers) (col : Fin M.blocks) (hy : y = [])
    (hlet : tu.letters = (WordNode.dualWord (portWordAt ws w) ++ portWordAt ws w).map X.letterOf)
    (hlab : ∃ ℓ : Expr.Labels R.Perms readers (wordCap X.letterOf letterCap (portWordAt ws w)),
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
        (wordCap X.letterOf letterCap (portWordAt ws w)) ℓ ∧
      Agrees code hrL (wordCap X.letterOf letterCap (portWordAt ws w)) ℓ (wordCoords ws X wp (.cap w)) τ)
    (hdiag : TurnDiag (portWordAt ws w).length tu.pos)
    (hl : ∀ x ∈ T.selWord readers hreaders tu
      (leftLift T.σ ((WordNode.dualWord (portWordAt ws w) ++ portWordAt ws w).map X.letterOf) ρ), M.isLine x.1) :
    rowNZ W T readers hreaders mat A act couponOutL hsize code hrL X ws wp ρ (.cap w) y τ tu col ↔
      (M.leftOf (T.selWord readers hreaders tu
        (leftLift T.σ ((WordNode.dualWord (portWordAt ws w) ++ portWordAt ws w).map X.letterOf) ρ)) col).isSome := by
  obtain ⟨hs, hlen, hdrop⟩ :=
    T.selWord_capTurn readers hreaders X.letterOf hσ hdualL (portWordAt ws w) ρ tu hlet
  have hpos := T.posOf_selWord readers hreaders tu
    (leftLift T.σ ((WordNode.dualWord (portWordAt ws w) ++ portWordAt ws w).map X.letterOf) ρ)
  have hrow : ∀ (ℓ : Expr.Labels R.Perms readers (wordCap X.letterOf letterCap (portWordAt ws w)))
      (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
        (wordCap X.letterOf letterCap (portWordAt ws w)) ℓ)
      (ev : (T.outSelL readers hreaders couponOutL ρ (wordCap X.letterOf letterCap (portWordAt ws w)) ℓ
        (T.moveSel readers hreaders 1
          (leftLift T.σ ((WordNode.dualWord (portWordAt ws w) ++ portWordAt ws w).map X.letterOf) ρ) tu)).letters =
            []),
      (W.fullRowOfL T readers hreaders mat A hsize ρ (wordCap X.letterOf letterCap (portWordAt ws w)) ℓ 1 1 tu _ hlet
          ev col ≠ 0 ↔
        (M.leftOf (T.selWord readers hreaders tu
          (leftLift T.σ ((WordNode.dualWord (portWordAt ws w) ++ portWordAt ws w).map X.letterOf) ρ)) col).isSome) :=
      by
    intro ℓ hc ev
    rw [W.unreadCapRows_of_capVecRows T readers hreaders hsize hA hT hR X.letterOf letterCap hnat hut hcaps hσ hdualL
      hCV (portWordAt ws w) ρ ℓ hc tu hlet ev hl col]
    constructor
    · rintro ⟨hd, hsec⟩
      rw [MoritaLines.leftOf_capTurn_of_dualLines hDL hdd _ _ hs (by rw [hpos, hlen]; exact hd) hl col
        (by rw [hlen, hdrop]; exact hsec)]
      rfl
    · intro hwhole
      refine ⟨hdiag, ?_⟩
      have := MoritaLines.isSome_leftOf_drop hwhole (portWordAt ws w).length
      rwa [hdrop] at this
  constructor
  · rintro ⟨E, ps, hE, ℓ, eu, ev, hc, -, hτ, hne⟩
    simp only [CExpr.expandVars, hX, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hE
    obtain ⟨rfl, rfl⟩ := hE
    exact (hrow ℓ hc ev).mp hne
  · intro hwhole
    obtain ⟨ℓ, hc, hτ⟩ := hlab
    have ev : (T.outSelL readers hreaders couponOutL ρ (wordCap X.letterOf letterCap (portWordAt ws w)) ℓ
        (T.moveSel readers hreaders 1
          (leftLift T.σ ((WordNode.dualWord (portWordAt ws w) ++ portWordAt ws w).map X.letterOf) ρ) tu)).letters =
            [] :=
      T.letters_outSelL couponLetters ρ _ ℓ _ (by rw [T.letters_moveSel]; exact hlet)
    refine ⟨⟨_, [], wordCap X.letterOf letterCap (portWordAt ws w)⟩, [],
      by simp only [CExpr.expandVars, hX, Option.map_some], ℓ, hlet, ev, hc,
      by rw [hy]; exact List.Forall₂.nil, hτ, ?_⟩
    exact (hrow ℓ hc ev).mpr hwhole

variable (Asel : SelAlg R) {Z : Type} (O : Z → ℕ → Asel.Sel)
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  (AL : Z → LiftSelAlg n readers R.Perms H mv) (D : Z → Prop) (VC : WordClasses T M)

namespace RowVisit

variable (v : RowVisit S H Z (fun z => (AL z).Sel) d)

/-- **The support of an unread cap of the walk at a column is the union over the classes of the tuples at which its
selected input word carries the reached column into the class** (Lemmas 14.36 and 14.37): on the domain, when it
has no variable, its input has the letters of its cap turn with line letters, it has a consistent labelling reading the
turns of the oracle, its input slots are diagonal, and every block reached from a reached column by its input word has a
class; the read caps of the datum have the rows of the cap turns and the duals have the transposed lines. -/
theorem suppAt_unreadCap_iff (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders)
    (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = S.input k →
      (couponOutL ρ k g tu).letters = S.output k)
    (letterCap : ∀ a : Letter, OExpr S [X.letterOf (dualLetter a), X.letterOf a] [])
    (hnat : ∀ a, ForcedBy (fun k => ∀ ρ, R.LiftNatural laws T.dim T.σ (T.passage laws) mat A ρ k) (letterCap a))
    (hut : ∀ a, Expr.Untwisted T.σ (letterCap a)) (hcaps : ∀ a, MapRep T.dim mat (letterCap a) (capRep 1))
    (hσ : ∀ x, T.σ (X.letterOf (dualLetter x)) * T.σ (X.letterOf x) = 1)
    (hdualL : ∀ (l : H) (x : Letter), T.lo (T.σ (X.letterOf x) * l) (X.letterOf (dualLetter x)) =
      R.dual (T.lo l (X.letterOf x)))
    (hCV : ∀ Wd, W.CapVecRows Wd) (hDL : M.DualLines) (hdd : ∀ a, R.dual (R.dual a) = a) {w : ℕ × Bool}
    (hn : v.node = .cap w) (hX : X.cap (portWordAt ws w) = some (wordCap X.letterOf letterCap (portWordAt ws w)))
    (hy : ∀ z, D z → v.y z = [])
    (hlet : ∀ z, D z → TSel.letters ((AL z).den (v.σ z)) =
      (WordNode.dualWord (portWordAt ws w) ++ portWordAt ws w).map X.letterOf)
    (hlab : ∀ z, D z → ∃ ℓ : Expr.Labels R.Perms readers (wordCap X.letterOf letterCap (portWordAt ws w)),
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers v.ρ
        (wordCap X.letterOf letterCap (portWordAt ws w)) ℓ ∧
      Agrees code hrL (wordCap X.letterOf letterCap (portWordAt ws w)) ℓ (wordCoords ws X wp (.cap w))
        (oracleTurns hr Asel (O z) v.node v.off))
    (hdiag : ∀ z, D z → TurnDiag (portWordAt ws w).length (TSel.pos ((AL z).den (v.σ z))))
    (hl : ∀ z, D z → ∀ x ∈ T.selWord readers hreaders ((AL z).den (v.σ z))
      (leftLift T.σ ((WordNode.dualWord (portWordAt ws w) ++ portWordAt ws w).map X.letterOf) v.ρ), M.isLine x.1)
    (hcls : ∀ z, D z → ∀ c, T.Reached M v.ρ c → ∀ b,
      M.leftOf (T.selWord readers hreaders ((AL z).den (v.σ z))
        (leftLift T.σ ((WordNode.dualWord (portWordAt ws w) ++ portWordAt ws w).map X.letterOf) v.ρ)) c = some b →
        (VC.classOf (leftLift T.σ ((WordNode.dualWord (portWordAt ws w) ++ portWordAt ws w).map X.letterOf) v.ρ)
          b).isSome)
    (col : Fin M.blocks) (z : Z) :
    v.suppAt W T readers hreaders mat A act couponOutL hsize code hr hrL X ws wp Asel O AL D col z ↔
      D z ∧ ∃ K : Fin VC.classes, T.Reached M v.ρ col ∧ D z ∧
        (M.leftOf (T.selWord readers hreaders ((AL z).den (v.σ z))
          (leftLift T.σ ((WordNode.dualWord (portWordAt ws w) ++ portWordAt ws w).map X.letterOf) v.ρ)) col).bind
            (VC.classOf (leftLift T.σ ((WordNode.dualWord (portWordAt ws w) ++ portWordAt ws w).map X.letterOf)
              v.ρ)) = some K := by
  have key : ∀ z, D z → (rowNZ W T readers hreaders mat A act couponOutL hsize code hrL X ws wp v.ρ v.node (v.y z)
      (oracleTurns hr Asel (O z) v.node v.off) ((AL z).den (v.σ z)) col ↔
        (M.leftOf (T.selWord readers hreaders ((AL z).den (v.σ z))
          (leftLift T.σ ((WordNode.dualWord (portWordAt ws w) ++ portWordAt ws w).map X.letterOf) v.ρ))
            col).isSome) := by
    intro z hz
    have hlab' := hlab z hz
    generalize oracleTurns hr Asel (O z) v.node v.off = τ at hlab' ⊢
    rw [hn]
    exact rowNZ_unreadCap_iff W T readers hreaders mat A act couponOutL hsize code hrL X ws wp hA hT hR couponLetters
      letterCap hnat hut hcaps hσ hdualL hCV hDL hdd v.ρ w hX _ _ _ col (hy z hz) (hlet z hz) hlab' (hdiag z hz)
      (hl z hz)
  unfold suppAt supp
  constructor
  · rintro ⟨hRc, hz, hrow⟩
    rw [key z hz] at hrow
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hrow
    obtain ⟨K, hK⟩ := Option.isSome_iff_exists.mp (hcls z hz col hRc b hb)
    exact ⟨hz, K, hRc, hz, by rw [hb, Option.bind_some, hK]⟩
  · rintro ⟨hz, K, hRc, -, hK⟩
    refine ⟨hRc, hz, ?_⟩
    rw [key z hz]
    cases hb : M.leftOf (T.selWord readers hreaders ((AL z).den (v.σ z))
      (leftLift T.σ ((WordNode.dualWord (portWordAt ws w) ++ portWordAt ws w).map X.letterOf) v.ρ)) col with
    | none => rw [hb] at hK; exact absurd hK (by simp)
    | some b => rfl

end RowVisit

end UnreadWalk

end SymPlGH.Evaluation.Odd.Record
