module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalOracle
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalTurns

/-!
# The handles of the word nodes reading the oracle

See Section 14.

With a turn oracle (`evalO`), a word node receives the selected word of its turn slots (the oracle value at its
offset). A read cup or read cap hands it directly to its node-by-node handle (`turnHO`: `readCupR`, `readCapR`),
without building the slots: a selected word with the letters of the reader layer and the slots `selTurns` is
the selected word of the reader layer at these slots (`turnSel_selTurns`). The other word nodes are read by
`wordNodeH` at the slots of the oracle value, the transports by a given handle (`wordNodeHO`).

* `TurnLetters`: the oracle value of a read cup, or of a cap whose expansion reads slots, has the letters of its reader
  layer (`letters_of_turnLetters_cap` at a read cap);
* `turnHO`, `turnOutO`, `wordNodeHO`, `wordNodeOutO`: the handles;
* `wordNodeHO_represents`, `wordNodeOutO_spec`: the hypotheses `hH` and `hout` of `evalO_spec` with
  `Q := TurnLetters`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.NativeOwner
open SymPlGH.Record.Direct (CExpr CompressedExpansion WordProgram Forced ForcedR OExpr Letter Word readsOn readsSlots
  wordCup wordCap readCup readCap dualLetter portWordAt cupRep capRep trW transportFold)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

section Sel

variable {d : ℕ} (hr : ∀ a, R.readerCount a ≤ d) (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)

/-- A selected word is the output of the reader layer on its letters at its slots. -/
theorem readsLabels_selTurns : ∀ s : SelWord R, ∃ ℓ, readsLabels (SelWord.letters s) (selTurns hr s) = some ℓ ∧
    outSel couponOut (readsOn (S := R.signature) (SelWord.letters s)) ℓ [] = s
  | [] => by refine ⟨(1 : R.Perms), rfl, ?_⟩; rfl
  | ⟨a, x⟩ :: s => by
      obtain ⟨ℓw, h1, h2⟩ := readsLabels_selTurns s
      refine ⟨((1 : R.Perms), ((1 : R.Perms), ⟨x.val, x.isLt⟩), ℓw), ?_, ?_⟩
      · show readsLabels (a :: (SelWord.letters s)) (⟨x.val, lt_of_lt_of_le x.isLt (hr a)⟩ :: selTurns hr s) = _
        simp only [readsLabels, x.isLt, ↓reduceDIte, h1]
        rfl
      · change [⟨a, ⟨x.val, x.isLt⟩⟩] ++ outSel couponOut (readsOn (SelWord.letters s)) ℓw
          (([] : SelWord R).drop [a].length) =
          ⟨a, x⟩ :: s
        simp [h2]

/-- **The selected word of a reader layer at the slots of a selected word with its letters** is that word,
followed by what remains of the input. -/
theorem turnSel_selTurns (s su : SelWord R) :
    turnSel couponOut (SelWord.letters s) (selTurns hr s) su = s ++ su.drop s.length := by
  obtain ⟨ℓ, h1, h2⟩ := readsLabels_selTurns hr couponOut s
  simp only [turnSel, h1]
  rw [outSel_readsOn_append couponOut _ ℓ su, h2]
  simp [SelWord.letters]

end Sel

section Defs

variable {d : ℕ} (hr : ∀ a, R.readerCount a ≤ d)
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (X : CompressedExpansion R.signature) (cl : ℕ → Fin R.letters) (tr : Letter → ℕ → ℕ)
  (tp : Letter → ℕ → Fin R.signature.coupons)
  (tin : ∀ x M, R.signature.input (tp x M) = [X.letterOf x, cl M])
  (tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), X.letterOf x])
  (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (letterCap : ∀ a : Letter, OExpr R.signature [X.letterOf (dualLetter a), X.letterOf a] [])
  (hF : ∀ a, Forced R laws (letterCap a)) (A : SelAlg R) (T : EvenTables M hsize Λ val)
  (carries : Fin R.signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry)
  (letterH : Letter → R.Perms → A.Sel → Fin M.blocks → T.Entry) (trLabel : ℕ)

/-- **The handle of the read cups and read caps at their oracle values** (Section 14): the
node-by-node handle at the selected word of the turn slots. -/
def turnHO : CExpr R.signature → A.Sel → R.Perms → A.Sel → Fin M.blocks → T.Entry
  | .cup q, σt, h, _, col => readCupR X.letterOf letterCup ws A T couponOut carries leaf letterH q.1 q.2 h σt col
  | .cap q, σt, h, σ, col => readCapR X.letterOf letterCap hF ws A T couponOut carries leaf q.1 q.2 h σ σt col
  | _, _, _, _, _ => none

variable (laws) in
/-- **The handle of the word nodes reading the oracle**: the read cups and read caps at their oracle values,
the other word nodes by `wordNodeH` at the slots of the oracle value, the transports by `Htr`. -/
def wordNodeHO (Htr : ℕ × Bool → List (Fin d) → R.Perms → A.Sel → Fin M.blocks → T.Entry) (c : CExpr R.signature)
    (σt : A.Sel) (h : R.Perms) (σ : A.Sel) (col : Fin M.blocks) : T.Entry :=
  match c with
  | .cup q => turnHO couponOut X ws letterCup letterCap hF A T carries leaf letterH (.cup q) σt h σ col
  | .cap q => turnHO couponOut X ws letterCup letterCap hF A T carries leaf letterH (.cap q) σt h σ col
  | c => wordNodeH laws X ws A T couponOut carries leaf trLabel
      (turnH couponOut X ws letterCup letterCap hF A T carries leaf letterH) Htr c (selTurns hr (A.den σt)) h σ col

variable (laws) in
/-- **The output selected words of the word nodes reading the oracle**: the oracle value at a read cup, the
empty word at a read cap, `wordNodeOut` at the slots of the oracle value elsewhere. -/
def wordNodeOutO (c : CExpr R.signature) (σt σ : A.Sel) : A.Sel :=
  match c with
  | .cup _ => σt
  | .cap _ => A.lit []
  | c => wordNodeOut laws X cl tr ws A couponOut trLabel (turnOut couponOut X ws A) c (selTurns hr (A.den σt)) σ

end Defs

section Specs

variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
  {X : CompressedExpansion R.signature} {cl : ℕ → Fin R.letters} {tr : Letter → ℕ → ℕ}
  {tp : Letter → ℕ → Fin R.signature.coupons}
  {tin : ∀ x M, R.signature.input (tp x M) = [X.letterOf x, cl M]}
  {tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), X.letterOf x]}
  {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCap : ∀ a : Letter, OExpr R.signature [X.letterOf (dualLetter a), X.letterOf a] []}
  {hF : ∀ a, Forced R laws (letterCap a)} {A : SelAlg R} {T : EvenTables M hsize Λ val}
  {carries : Fin R.signature.coupons → Bool}
  {leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry}
  {letterH : Letter → R.Perms → A.Sel → Fin M.blocks → T.Entry} {trLabel : ℕ}

/-- The turn coordinates of a table node are the reader slots of its entry. -/
theorem turnCoords_table (l : ℕ) (s t : ℕ × Bool) (e : OExpr R.signature _ _)
    (he : X.table l (portWordAt ws s) (portWordAt ws t) = some e) :
    turnCoords X letterCup ws (.table l s t) = readSlots e := by
  simp [turnCoords, he]

/-- At a read cup, an oracle value with the letters of the reader layer whose slots agree with a consistent
labelling is the output selected word of the read cup. -/
theorem den_eq_readCup (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k)
    (w : Word) (ℓ : Expr.Labels R.Perms R.readerCount (readCup X.letterOf letterCup w))
    (hc : R.ConsistentNode laws (readCup X.letterOf letterCup w) ℓ) (σt : A.Sel)
    (hlet : SelWord.letters (A.den σt) = (w ++ WordNode.dualWord w).map X.letterOf)
    (hτ : Agrees code hr (readCup X.letterOf letterCup w) ℓ
        ((readsSlots ((w ++ WordNode.dualWord w).map X.letterOf)).map
      (· + (1 + Expr.arity (wordCup X.letterOf letterCup w)))) (selTurns hr (A.den σt))) :
    A.den σt = outSel couponOut (readCup X.letterOf letterCup w) ℓ [] := by
  have k := turnSel_readCup code hr couponLetters w ℓ hc _ hτ
  have k2 := turnSel_selTurns hr couponOut (A.den σt) []
  rw [hlet] at k2
  rw [k2] at k
  simpa using k

/-- At a read cap, an oracle value with the letters of the reader layer whose slots agree with a consistent
labelling is the output of the reader layer of the read cap on every input with its letters. -/
theorem den_eq_readCap (w : Word) (ℓ : Expr.Labels R.Perms R.readerCount (readCap X.letterOf letterCap w))
    (hc : R.ConsistentNode laws (readCap X.letterOf letterCap w) ℓ) (σt : A.Sel)
    (hlet : SelWord.letters (A.den σt) = (WordNode.dualWord w ++ w).map X.letterOf)
    (hτ : Agrees code hr (readCap X.letterOf letterCap w) ℓ
      ((readsSlots ((WordNode.dualWord w ++ w).map X.letterOf)).map (· + 1)) (selTurns hr (A.den σt)))
    (su : SelWord R) (eu : su.letters = (WordNode.dualWord w ++ w).map X.letterOf) :
    A.den σt = outSel couponOut (readsOn (S := R.signature) ((WordNode.dualWord w ++ w).map X.letterOf)) ℓ.2.1 su := by
  have k := turnSel_readCap code hr (couponOut := couponOut) w ℓ hc _ hτ su
  have k2 := turnSel_selTurns hr couponOut (A.den σt) su
  rw [hlet] at k2
  rw [k2] at k
  have hl : (A.den σt).length = su.length := by
    have := congrArg List.length (hlet.trans eu.symm)
    simpa [SelWord.letters] using this
  rw [← k, hl, List.drop_length, List.append_nil]

end Specs

end SymPlGH.Evaluation.Odd.Record
