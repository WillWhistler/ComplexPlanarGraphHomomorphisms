module

public import SymPlGH.Evaluation.Odd.Record.Row.RowFields
public import SymPlGH.Evaluation.Odd.Record.ReadCupRows

@[expose] public section

attribute [local simp] Function.swap

/-!
# The supports and the output classes of the read cups of the walk

Lemma 14.36 (the word tables read the word at its positions; at an
arrow column the completed reading of an old map between total lines is zero or an isomorphism), Lemma 14.37
(the only component of the cup of `U` at the right block `u(c)` is the one on the pair `(u(c), c)`,
a nonzero multiple of an isomorphism, by Lemma 13.23), the diagonal rule after Lemma 14.36 (at a consistent label the
value of the cup is `1 ⊗ cup` by their passage squares. Moving a selection through the bend gives
the dual selection at the
same slot. Distinct slots then kill the result by orthogonality), Lemma 14.32 (every selected piece of a letter is a
total line), Lemma 13.23.

The row of a read cup at the lifts at a column is nonzero exactly when its output slots are diagonal and the second
half of its selected output word has a left block at the column (`WordLines.cupRows_of_cupVecRows`). When the duals
have the transposed lines, a diagonal turn returns every column at which its second half is defined
(`MoritaLines.leftOf_turn_of_dualLines`). So at diagonal output slots the row of a read cup at a column is nonzero
exactly when its selected output word has a left block there (`rowNZ_cup_iff`), and at a reached column the support of
a read cup of the walk is the union over the classes of the tuples at which its selected output word carries the
column into the class (`RowVisit.suppAt_cup_iff`). The output class of every node of the walk is the class into which
its selected output word carries the column (`RowVisit.outCls_word_iff`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.NativeOwner
open SymPlGH.Record.Direct (CExpr CompressedExpansion portWordAt OExpr Letter Word dualLetter readCup ForcedBy MapRep
  cupRep)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-! ## The return of a diagonal turn -/

namespace MoritaLines

variable {M : MoritaLines R laws}

/-- **The tail of a selected word with a left block at a column has a left block there.** -/
theorem isSome_leftOf_drop {s : SelWord R} {c : Fin M.blocks} (h : (M.leftOf s c).isSome) (k : ℕ) :
    (M.leftOf (s.drop k) c).isSome := by
  rw [← List.take_append_drop k s, MoritaLines.leftOf_append] at h
  cases h' : M.leftOf (s.drop k) c with
  | none => rw [h'] at h; exact absurd h (by simp)
  | some _ => rfl

/-- **A diagonal turn of a datum word returns every column at which its second half is defined** when the duals have
the transposed lines (Lemma 13.23), the word read as the forward names of its positions. -/
theorem leftOf_turn_of_dualLines (hDL : M.DualLines) (hdd : ∀ a, R.dual (R.dual a) = a)
    (Wd : List (Fin R.letters)) (s : SelWord R) (hs : s.letters = Wd ++ R.revDual Wd)
    (hd : TurnDiag Wd.length (R.posOf s)) (hl : ∀ y ∈ s, M.isLine y.1) (c : Fin M.blocks)
    (hc : (M.leftOf (s.drop Wd.length) c).isSome) : M.leftOf s c = some c := by
  cases Wd with
  | nil =>
      have h0 : s.letters = [] := by simpa [RecordDatum.revDual] using hs
      rw [List.map_eq_nil_iff.mp h0]
      rfl
  | cons d₀ Wt =>
      have hs' : s.letters = (wordNames (d₀ :: Wt).length ++ WordNode.dualWord (wordNames (d₀ :: Wt).length)).map
          (wordLo (d₀ :: Wt) d₀) := by
        rw [List.map_append, map_wordNames, map_dualWord_wordNames, hs]
      exact (hDL.dual_lines_at _ (wordLo_dual hdd (d₀ :: Wt) d₀)).leftOf_turn (wordNames (d₀ :: Wt).length) s hs'
        (by rw [length_wordNames]; exact hd) hl c (by rw [length_wordNames]; exact hc)

/-- **A diagonal cap turn of a datum word returns every column at which its second half is defined** when the duals
have the transposed lines. -/
theorem leftOf_capTurn_of_dualLines (hDL : M.DualLines) (hdd : ∀ a, R.dual (R.dual a) = a)
    (Wd : List (Fin R.letters)) (s : SelWord R) (hs : s.letters = R.revDual Wd ++ Wd)
    (hd : TurnDiag Wd.length (R.posOf s)) (hl : ∀ y ∈ s, M.isLine y.1) (c : Fin M.blocks)
    (hc : (M.leftOf (s.drop Wd.length) c).isSome) : M.leftOf s c = some c := by
  cases Wd with
  | nil =>
      have h0 : s.letters = [] := by simpa [RecordDatum.revDual] using hs
      rw [List.map_eq_nil_iff.mp h0]
      rfl
  | cons d₀ Wt =>
      have hs' : s.letters = (WordNode.dualWord (wordNames (d₀ :: Wt).length) ++ wordNames (d₀ :: Wt).length).map
          (wordLo (d₀ :: Wt) d₀) := by
        rw [List.map_append, map_wordNames, map_dualWord_wordNames, hs]
      exact (hDL.dual_lines_at _ (wordLo_dual hdd (d₀ :: Wt) d₀)).leftOf_capTurn (wordNames (d₀ :: Wt).length) s hs'
        (by rw [length_wordNames]; exact hd) hl c (by rw [length_wordNames]; exact hc)

end MoritaLines

/-! ## The selected output word of a read cup as a turn -/

namespace LiftedLetters

variable {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H) (readers : Fin n → ℕ)
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)

/-- **The selected word of a turn at its left lift is the typed word followed by its reversed dual**, its second half
read at the left lift of the dual word. -/
theorem selWord_turn (lo : Letter → Fin n) (hσ : ∀ x, T.σ (lo (dualLetter x)) * T.σ (lo x) = 1)
    (hdualL : ∀ (l : H) (x : Letter), T.lo (T.σ (lo x) * l) (lo (dualLetter x)) = R.dual (T.lo l (lo x)))
    (u : Word) (ρ : H) (tv : TSel readers) (htv : tv.letters = (u ++ WordNode.dualWord u).map lo) :
    (T.selWord readers hreaders tv (leftLift T.σ ((u ++ WordNode.dualWord u).map lo) ρ)).letters =
        T.word (u.map lo) (leftLift T.σ ((u ++ WordNode.dualWord u).map lo) ρ) ++
          R.revDual (T.word (u.map lo) (leftLift T.σ ((u ++ WordNode.dualWord u).map lo) ρ)) ∧
      (T.word (u.map lo) (leftLift T.σ ((u ++ WordNode.dualWord u).map lo) ρ)).length = u.length ∧
      (T.selWord readers hreaders tv (leftLift T.σ ((u ++ WordNode.dualWord u).map lo) ρ)).drop u.length =
        T.selWord readers hreaders (tv.drop u.length) (leftLift T.σ ((WordNode.dualWord u).map lo) ρ) := by
  refine ⟨by rw [T.letters_selWord readers hreaders tv _ htv, T.word_turn lo hσ hdualL], by
    rw [T.length_word, List.length_map], ?_⟩
  rw [T.selWord_drop readers hreaders, TSel.letters_take, htv, List.map_append,
    List.take_left' (List.length_map _), wordPerm_mul_leftLift_append]

/-- **The selected word of a cap turn at its left lift is the reversed dual of the typed word followed by it**, its
second half read at the left lift of the word. -/
theorem selWord_capTurn (lo : Letter → Fin n) (hσ : ∀ x, T.σ (lo (dualLetter x)) * T.σ (lo x) = 1)
    (hdualL : ∀ (l : H) (x : Letter), T.lo (T.σ (lo x) * l) (lo (dualLetter x)) = R.dual (T.lo l (lo x)))
    (u : Word) (ρ : H) (tu : TSel readers) (htu : tu.letters = (WordNode.dualWord u ++ u).map lo) :
    (T.selWord readers hreaders tu (leftLift T.σ ((WordNode.dualWord u ++ u).map lo) ρ)).letters =
        R.revDual (T.word (u.map lo) (leftLift T.σ (u.map lo) ρ)) ++ T.word (u.map lo) (leftLift T.σ (u.map lo) ρ) ∧
      (T.word (u.map lo) (leftLift T.σ (u.map lo) ρ)).length = u.length ∧
      (T.selWord readers hreaders tu (leftLift T.σ ((WordNode.dualWord u ++ u).map lo) ρ)).drop u.length =
        T.selWord readers hreaders (tu.drop u.length) (leftLift T.σ (u.map lo) ρ) := by
  have hdl : ((WordNode.dualWord u).map lo).length = u.length := by
    rw [List.length_map, SymPlGH.Record.Direct.length_dualWord]
  refine ⟨by rw [T.letters_selWord readers hreaders tu _ htu, T.word_capTurn lo hσ hdualL], by
    rw [T.length_word, List.length_map], ?_⟩
  rw [T.selWord_drop readers hreaders, TSel.letters_take, htu, List.map_append, ← hdl,
    List.take_left' rfl, wordPerm_mul_leftLift_append]

end LiftedLetters

/-! ## The read cups of the walk -/

section Cup

variable {M : MoritaLines R laws} (W : WordLines M) {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) {S : CouponSignature n}
  (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) (act : H → R.Perms → R.Perms)
  (couponOutL : H → Fin S.coupons → R.Perms → TSel readers → TSel readers) (hsize : ∀ b, 0 < M.size b)
  {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (hrL : ∀ a, readers a ≤ d)
  (X : CompressedExpansion S) (ws : SymPlGH.Record.Direct.WordProgram) (wp : CExpr S → List ℕ)

/-- **At diagonal output slots the row of a read cup at a column is nonzero exactly when its selected output word has
a left block there** (Lemma 14.36; Lemma 14.37; the diagonal rule after Lemma 14.36): at the codes of no variable,
turns read by a consistent labelling whose output selected word is `tv`, on the empty input, when the read cups of the
datum have the rows of the turns, the duals have the transposed lines and `tv` has line letters. -/
theorem rowNZ_cup_iff (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders)
    (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = S.input k →
      (couponOutL ρ k g tu).letters = S.output k)
    (letterCup : ∀ a : Letter, OExpr S [] [X.letterOf a, X.letterOf (dualLetter a)])
    (hnat : ∀ a, ForcedBy (fun k => ∀ ρ, R.LiftNatural laws T.dim T.σ (T.passage laws) mat A ρ k) (letterCup a))
    (hut : ∀ a, Expr.Untwisted T.σ (letterCup a)) (hcups : ∀ a, MapRep T.dim mat (letterCup a) (cupRep 1))
    (hσ : ∀ x, T.σ (X.letterOf (dualLetter x)) * T.σ (X.letterOf x) = 1)
    (hdualL : ∀ (l : H) (x : Letter), T.lo (T.σ (X.letterOf x) * l) (X.letterOf (dualLetter x)) =
      R.dual (T.lo l (X.letterOf x)))
    (hCV : ∀ Wd, M.CupVecRows Wd) (hDL : M.DualLines) (hdd : ∀ a, R.dual (R.dual a) = a) (ρ : H)
    (w : ℕ × Bool) (hX : X.cup (portWordAt ws w) = some (readCup X.letterOf letterCup (portWordAt ws w)))
    (y τ : List (Fin d)) (tu tv : TSel readers) (col : Fin M.blocks) (hy : y = []) (hlet : tu.letters = [])
    (hlab : ∃ ℓ : Expr.Labels R.Perms readers (readCup X.letterOf letterCup (portWordAt ws w)),
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
        (readCup X.letterOf letterCup (portWordAt ws w)) ℓ ∧
      Agrees code hrL (readCup X.letterOf letterCup (portWordAt ws w)) ℓ (wordCoords ws X wp (.cup w)) τ)
    (hout : ∀ ℓ : Expr.Labels R.Perms readers (readCup X.letterOf letterCup (portWordAt ws w)),
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
        (readCup X.letterOf letterCup (portWordAt ws w)) ℓ →
      Agrees code hrL (readCup X.letterOf letterCup (portWordAt ws w)) ℓ (wordCoords ws X wp (.cup w)) τ →
      T.outSelL readers hreaders couponOutL ρ (readCup X.letterOf letterCup (portWordAt ws w)) ℓ [] = tv)
    (hdiag : TurnDiag (portWordAt ws w).length tv.pos)
    (hl : ∀ x ∈ T.selWord readers hreaders tv
      (leftLift T.σ ((portWordAt ws w ++ WordNode.dualWord (portWordAt ws w)).map X.letterOf) ρ), M.isLine x.1) :
    rowNZ W T readers hreaders mat A act couponOutL hsize code hrL X ws wp ρ (.cup w) y τ tu col ↔
      (M.leftOf (T.selWord readers hreaders tv
        (leftLift T.σ ((portWordAt ws w ++ WordNode.dualWord (portWordAt ws w)).map X.letterOf) ρ)) col).isSome := by
  have htu : tu = [] := List.map_eq_nil_iff.mp hlet
  subst htu
  -- the selected output word as a turn
  have hturn : ∀ ℓ : Expr.Labels R.Perms readers (readCup X.letterOf letterCup (portWordAt ws w)),
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
        (readCup X.letterOf letterCup (portWordAt ws w)) ℓ →
      Agrees code hrL (readCup X.letterOf letterCup (portWordAt ws w)) ℓ (wordCoords ws X wp (.cup w)) τ →
      tv.letters = (portWordAt ws w ++ WordNode.dualWord (portWordAt ws w)).map X.letterOf := fun ℓ hc hτ => by
    rw [← hout ℓ hc hτ]
    exact T.letters_outSelL couponLetters ρ _ ℓ [] rfl
  -- the row of the read cup through the rows of the turns
  have hrow : ∀ (ℓ : Expr.Labels R.Perms readers (readCup X.letterOf letterCup (portWordAt ws w)))
      (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
        (readCup X.letterOf letterCup (portWordAt ws w)) ℓ),
      Agrees code hrL (readCup X.letterOf letterCup (portWordAt ws w)) ℓ (wordCoords ws X wp (.cup w)) τ →
      ∀ ev : (T.outSelL readers hreaders couponOutL ρ (readCup X.letterOf letterCup (portWordAt ws w)) ℓ
        (T.moveSel readers hreaders 1 (leftLift T.σ [] ρ) [])).letters =
          (portWordAt ws w ++ WordNode.dualWord (portWordAt ws w)).map X.letterOf,
      (W.fullRowOfL T readers hreaders mat A hsize ρ (readCup X.letterOf letterCup (portWordAt ws w)) ℓ 1 1 [] _ rfl
          ev col ≠ 0 ↔
        (M.leftOf (T.selWord readers hreaders tv
          (leftLift T.σ ((portWordAt ws w ++ WordNode.dualWord (portWordAt ws w)).map X.letterOf) ρ)) col).isSome) := by
    intro ℓ hc hτ ev
    have hv : T.outSelL readers hreaders couponOutL ρ (readCup X.letterOf letterCup (portWordAt ws w)) ℓ
        (T.moveSel readers hreaders 1 (leftLift T.σ [] ρ) []) = tv := hout ℓ hc hτ
    have hl' : ∀ x ∈ T.selWord readers hreaders (T.outSelL readers hreaders couponOutL ρ
        (readCup X.letterOf letterCup (portWordAt ws w)) ℓ (T.moveSel readers hreaders 1 (leftLift T.σ [] ρ) []))
        (leftLift T.σ ((portWordAt ws w ++ WordNode.dualWord (portWordAt ws w)).map X.letterOf) ρ), M.isLine x.1 := by
      rw [hv]
      exact hl
    have key := W.cupRows_of_cupVecRows T readers hreaders hsize hA hT hR couponLetters X.letterOf letterCup hnat
      hut hcups hσ hdualL hCV (portWordAt ws w) ρ ℓ hc ev hl' col
    rw [key, hv]
    obtain ⟨hs, hlen, hdrop⟩ :=
      T.selWord_turn readers hreaders X.letterOf hσ hdualL (portWordAt ws w) ρ tv (hturn ℓ hc hτ)
    have hpos := T.posOf_selWord readers hreaders tv
      (leftLift T.σ ((portWordAt ws w ++ WordNode.dualWord (portWordAt ws w)).map X.letterOf) ρ)
    constructor
    · rintro ⟨hd, hsec⟩
      rw [MoritaLines.leftOf_turn_of_dualLines hDL hdd _ _ hs (by rw [hpos, hlen]; exact hd) hl col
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
    exact (hrow ℓ hc hτ ev).mp hne
  · intro hwhole
    obtain ⟨ℓ, hc, hτ⟩ := hlab
    have ev : (T.outSelL readers hreaders couponOutL ρ (readCup X.letterOf letterCup (portWordAt ws w)) ℓ
        (T.moveSel readers hreaders 1 (leftLift T.σ [] ρ) [])).letters =
          (portWordAt ws w ++ WordNode.dualWord (portWordAt ws w)).map X.letterOf :=
      T.letters_outSelL couponLetters ρ _ ℓ [] rfl
    refine ⟨⟨[], _, readCup X.letterOf letterCup (portWordAt ws w)⟩, [],
      by simp only [CExpr.expandVars, hX, Option.map_some], ℓ, rfl, ev, hc,
      by rw [hy]; exact List.Forall₂.nil, hτ, ?_⟩
    exact (hrow ℓ hc hτ ev).mpr hwhole

variable (Asel : SelAlg R) {Z : Type} (O : Z → ℕ → Asel.Sel)
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  (AL : Z → LiftSelAlg n readers R.Perms H mv) (D : Z → Prop) (inProgram outP : CExpr S → H)
  (HoutL : (z : Z) → CExpr S → List (Fin d) → ℕ → H → (AL z).Sel → (AL z).Sel) (VC : WordClasses T M)

namespace RowVisit

variable (v : RowVisit S H Z (fun z => (AL z).Sel) d)

/-- **The support of a read cup of the walk at a column is the union over the classes of the tuples at which its
selected output word carries the reached column into the class** (Lemma 14.36; the diagonal rule after Lemma 14.36): on
the domain, when it has no variable and an empty input, it has a consistent labelling reading the turns of the oracle,
every such labelling has its output selected word, its output slots are diagonal with line letters, and every block
reached from a reached column by its output word has a class; the read cups of the datum have the rows of the turns
and the duals have the transposed lines. -/
theorem suppAt_cup_iff (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders)
    (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = S.input k →
      (couponOutL ρ k g tu).letters = S.output k)
    (letterCup : ∀ a : Letter, OExpr S [] [X.letterOf a, X.letterOf (dualLetter a)])
    (hnat : ∀ a, ForcedBy (fun k => ∀ ρ, R.LiftNatural laws T.dim T.σ (T.passage laws) mat A ρ k) (letterCup a))
    (hut : ∀ a, Expr.Untwisted T.σ (letterCup a)) (hcups : ∀ a, MapRep T.dim mat (letterCup a) (cupRep 1))
    (hσ : ∀ x, T.σ (X.letterOf (dualLetter x)) * T.σ (X.letterOf x) = 1)
    (hdualL : ∀ (l : H) (x : Letter), T.lo (T.σ (X.letterOf x) * l) (X.letterOf (dualLetter x)) =
      R.dual (T.lo l (X.letterOf x)))
    (hCV : ∀ Wd, M.CupVecRows Wd) (hDL : M.DualLines) (hdd : ∀ a, R.dual (R.dual a) = a) {w : ℕ × Bool}
    (hn : v.node = .cup w) (hX : X.cup (portWordAt ws w) = some (readCup X.letterOf letterCup (portWordAt ws w)))
    (hy : ∀ z, D z → v.y z = []) (hlet : ∀ z, D z → TSel.letters ((AL z).den (v.σ z)) = [])
    (hlab : ∀ z, D z → ∃ ℓ : Expr.Labels R.Perms readers (readCup X.letterOf letterCup (portWordAt ws w)),
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers v.ρ
        (readCup X.letterOf letterCup (portWordAt ws w)) ℓ ∧
      Agrees code hrL (readCup X.letterOf letterCup (portWordAt ws w)) ℓ (wordCoords ws X wp (.cup w))
        (oracleTurns hr Asel (O z) v.node v.off))
    (hout : ∀ z, D z → ∀ ℓ : Expr.Labels R.Perms readers (readCup X.letterOf letterCup (portWordAt ws w)),
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers v.ρ
        (readCup X.letterOf letterCup (portWordAt ws w)) ℓ →
      Agrees code hrL (readCup X.letterOf letterCup (portWordAt ws w)) ℓ (wordCoords ws X wp (.cup w))
        (oracleTurns hr Asel (O z) v.node v.off) →
      T.outSelL readers hreaders couponOutL v.ρ (readCup X.letterOf letterCup (portWordAt ws w)) ℓ [] =
        v.outSel readers code act inProgram outP ws AL HoutL z)
    (hdiag : ∀ z, D z → TurnDiag (portWordAt ws w).length (v.outSel readers code act inProgram outP ws AL HoutL z).pos)
    (hl : ∀ z, D z → ∀ x ∈ T.selWord readers hreaders (v.outSel readers code act inProgram outP ws AL HoutL z)
      (leftLift T.σ ((portWordAt ws w ++ WordNode.dualWord (portWordAt ws w)).map X.letterOf) v.ρ), M.isLine x.1)
    (hcls : ∀ z, D z → ∀ c, T.Reached M v.ρ c → ∀ b,
      M.leftOf (T.selWord readers hreaders (v.outSel readers code act inProgram outP ws AL HoutL z)
        (leftLift T.σ ((portWordAt ws w ++ WordNode.dualWord (portWordAt ws w)).map X.letterOf) v.ρ)) c = some b →
        (VC.classOf (leftLift T.σ ((portWordAt ws w ++ WordNode.dualWord (portWordAt ws w)).map X.letterOf) v.ρ)
          b).isSome)
    (col : Fin M.blocks) (z : Z) :
    v.suppAt W T readers hreaders mat A act couponOutL hsize code hr hrL X ws wp Asel O AL D col z ↔
      D z ∧ ∃ K : Fin VC.classes, T.Reached M v.ρ col ∧ D z ∧
        (M.leftOf (T.selWord readers hreaders (v.outSel readers code act inProgram outP ws AL HoutL z)
          (leftLift T.σ ((portWordAt ws w ++ WordNode.dualWord (portWordAt ws w)).map X.letterOf) v.ρ)) col).bind
            (VC.classOf (leftLift T.σ ((portWordAt ws w ++ WordNode.dualWord (portWordAt ws w)).map X.letterOf)
              v.ρ)) = some K := by
  have key : ∀ z, D z → (rowNZ W T readers hreaders mat A act couponOutL hsize code hrL X ws wp v.ρ v.node (v.y z)
      (oracleTurns hr Asel (O z) v.node v.off) ((AL z).den (v.σ z)) col ↔
        (M.leftOf (T.selWord readers hreaders (v.outSel readers code act inProgram outP ws AL HoutL z)
          (leftLift T.σ ((portWordAt ws w ++ WordNode.dualWord (portWordAt ws w)).map X.letterOf) v.ρ))
            col).isSome) := by
    intro z hz
    have hlab' := hlab z hz
    have hout' := hout z hz
    generalize oracleTurns hr Asel (O z) v.node v.off = τ at hlab' hout' ⊢
    rw [hn]
    exact rowNZ_cup_iff W T readers hreaders mat A act couponOutL hsize code hrL X ws wp hA hT hR couponLetters
      letterCup hnat hut hcups hσ hdualL hCV hDL hdd v.ρ w hX _ _ _ _ col (hy z hz) (hlet z hz) hlab' hout'
      (hdiag z hz) (hl z hz)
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
    cases hb : M.leftOf (T.selWord readers hreaders (v.outSel readers code act inProgram outP ws AL HoutL z)
      (leftLift T.σ ((portWordAt ws w ++ WordNode.dualWord (portWordAt ws w)).map X.letterOf) v.ρ)) col with
    | none => rw [hb] at hK; exact absurd hK (by simp)
    | some b => rfl

end RowVisit

end Cup

end SymPlGH.Evaluation.Odd.Record
