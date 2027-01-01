module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenReadTurnDiag
public import SymPlGH.Evaluation.Odd.Record.Even.EvenTableCompat
public import SymPlGH.Even.Direct.RailCap

/-!
# The turn coordinates of a compressed expansion

Lemmas 14.34 and 14.23. In the expansion of a
compressed expression whose genuine cups are read cups and whose caps are read caps off the rails and genuine caps,
unread, at the rail words (`wordCapAt`, Lemma 14.37), the turn slots are the slots of the reader layers of the read cups
and read caps (`turnCoords`: the reader slots of the expansion of a cap, none at a rail word,
`turnCoords_cap_wordCapAt`), `nTurns` of them at a node. The selected labels of the reader layer of
a read cup or read cap are read at its slots
(`agrees_readCup`, `agrees_readCap`), and the output of a reader layer is its slots followed by what remains of its
input (`outSel_readsOn_append`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.NativeOwner
open SymPlGH.Record.Direct (CExpr CompressedExpansion WordProgram Forced ForcedR OExpr castTarget castSource Letter
  Word readsOn readsSlots readsPos wordCup wordCap readCup readCap wordCapAt railWord dualLetter portWordAt)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)

/-- **The output of a reader layer** is its slots followed by what remains of its input. -/
theorem outSel_readsOn_append (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R) :
    ∀ (ls : List (Fin R.letters)) (ℓ : Expr.Labels R.Perms R.readerCount (readsOn (S := R.signature) ls))
      (su : SelWord R), outSel couponOut (readsOn ls) ℓ su = outSel couponOut (readsOn ls) ℓ [] ++ su.drop ls.length
  | [], _, su => by simp [readsOn, outSel]
  | a :: ls, ℓ, su => by
      change [⟨a, ℓ.2.1.2⟩] ++ outSel couponOut (readsOn ls) ℓ.2.2 (su.drop [a].length) =
        ([⟨a, ℓ.2.1.2⟩] ++ outSel couponOut (readsOn ls) ℓ.2.2 (([] : SelWord R).drop [a].length)) ++
          su.drop (a :: ls).length
      rw [outSel_readsOn_append couponOut ls ℓ.2.2 (su.drop [a].length),
        outSel_readsOn_append couponOut ls ℓ.2.2 (([] : SelWord R).drop [a].length)]
      simp

section Coords

variable (X : CompressedExpansion R.signature)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]) (ws : WordProgram)

/-- **The coordinates of the turn slots**: the slots of the reader layer of the read cup (after the labels of
its cup) of a word node, the reader slots of the expansion of the cap of a word node (`readSlots`: the reader
layer of a read cap, none at an unread cap of a rail word) and of the entry of a table node; no coordinate
elsewhere. -/
def turnCoords : CExpr R.signature → List ℕ
  | .cup q => (readsSlots ((portWordAt ws q ++ WordNode.dualWord (portWordAt ws q)).map X.letterOf)).map
      (· + (1 + Expr.arity (wordCup X.letterOf letterCup (portWordAt ws q))))
  | .cap q =>
      match X.cap (portWordAt ws q) with
      | some e => readSlots e
      | none => []
  | .table l s t =>
      match X.table l (portWordAt ws s) (portWordAt ws t) with
      | some e => readSlots e
      | none => []
  | _ => []

end Coords

section Turns

variable (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])

/-- The number of turn slots of a node. -/
abbrev nTurns (c : CExpr R.signature) : ℕ :=
  (wordCoords ws X (turnCoords X letterCup ws) c).length

end Turns

/-- The selected labels of the reader layer of a read cup. -/
theorem agrees_readCup {lo : Letter → Fin R.letters}
    {letterCup : ∀ a : Letter, OExpr R.signature [] [lo a, lo (dualLetter a)]} (w : Word)
    (ℓ : Expr.Labels R.Perms R.readerCount (readCup lo letterCup w)) (y : List (Fin d))
    (h : Agrees code hr (readCup lo letterCup w) ℓ ((readsSlots ((w ++ WordNode.dualWord w).map lo)).map
      (· + (1 + Expr.arity (wordCup lo letterCup w)))) y) :
    Agrees code hr (readsOn (S := R.signature) ((w ++ WordNode.dualWord w).map lo)) ℓ.2.2
      (readsSlots ((w ++ WordNode.dualWord w).map lo)) y := by
  have hy : List.Forall₂ (fun p t => (code ℓ.1 :: (Expr.encode code hr (wordCup lo letterCup w) ℓ.2.1 ++
      Expr.encode code hr (readsOn (S := R.signature) _) ℓ.2.2))[p]? = some t)
      (([] : List ℕ).map (· + 1) ++ (readsSlots ((w ++ WordNode.dualWord w).map lo)).map
        (· + (1 + Expr.arity (wordCup lo letterCup w)))) y := by
    unfold Agrees at h
    rw [List.map_nil, List.nil_append]
    exact h
  have := (agrees_arms code hr (fun p hp => absurd hp List.not_mem_nil) hy).2
  simpa using this

/-- The selected labels of the reader layer of a read cap. -/
theorem agrees_readCap {lo : Letter → Fin R.letters}
    {letterCap : ∀ a : Letter, OExpr R.signature [lo (dualLetter a), lo a] []} (w : Word)
    (ℓ : Expr.Labels R.Perms R.readerCount (readCap lo letterCap w)) (y : List (Fin d))
    (h : Agrees code hr (readCap lo letterCap w) ℓ ((readsSlots ((WordNode.dualWord w ++ w).map lo)).map (· + 1)) y) :
    Agrees code hr (readsOn (S := R.signature) ((WordNode.dualWord w ++ w).map lo)) ℓ.2.1
      (readsSlots ((WordNode.dualWord w ++ w).map lo)) y := by
  have hy : List.Forall₂ (fun p t => (code ℓ.1 :: (Expr.encode code hr (readsOn (S := R.signature) _) ℓ.2.1 ++
      Expr.encode code hr (wordCap lo letterCap w) ℓ.2.2))[p]? = some t)
      ((readsSlots ((WordNode.dualWord w ++ w).map lo)).map (· + 1) ++ ([] : List ℕ).map
        (· + (1 + Expr.arity (readsOn (S := R.signature) ((WordNode.dualWord w ++ w).map lo))))) y := by
    unfold Agrees at h
    rw [List.map_nil, List.append_nil]
    exact h
  have hlen : (readsSlots ((WordNode.dualWord w ++ w).map lo)).length = y.length := by
    have := List.Forall₂.length_eq h
    simpa using this
  have := (agrees_arms code hr (SymPlGH.Record.Direct.readsSlots_spec _).2 hy).1
  rwa [hlen, List.take_length] at this

section Unique

variable {X : CompressedExpansion R.signature}
  {letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCap : ∀ a : Letter, OExpr R.signature [X.letterOf (dualLetter a), X.letterOf a] []} {ws : WordProgram}

/-- The turn coordinates are labels of the expansions of the word nodes. -/
theorem turnCoords_lt (hcupX : ∀ w, X.cup w = some (readCup X.letterOf letterCup w)) :
    ∀ c : CExpr R.signature, IsWordNode c → ∀ {E : Σ u v, OExpr R.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ p ∈ turnCoords X letterCup ws c, p < Expr.arity E.2.2
  | .table l s t, _, E, ps, hE => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hE
      obtain ⟨e, he, rfl, rfl⟩ := hE
      intro p hp
      simp only [turnCoords, he] at hp
      exact readSlots_lt e p hp
  | .identity _, _, _, _, _ => fun _ h => absurd h List.not_mem_nil
  | .cup q, _, E, ps, hE => by
      simp only [CExpr.expandVars, hcupX, Option.map_some] at hE
      obtain ⟨rfl, rfl⟩ := hE
      intro p hp
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
      have := (SymPlGH.Record.Direct.readsSlots_spec (S := R.signature) _).2 x hx
      change _ < 1 + Expr.arity (wordCup X.letterOf letterCup (portWordAt ws q)) + Expr.arity (readsOn _)
      omega
  | .cap q, _, E, ps, hE => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hE
      obtain ⟨e, he, rfl, rfl⟩ := hE
      intro p hp
      simp only [turnCoords, he] at hp
      exact readSlots_lt e p hp

/-- The reader slots of the cap of a word whose letter caps read no slot are none. -/
theorem readSlots_wordCap_of {lo : Letter → Fin R.letters}
    {letterCap' : ∀ a : Letter, OExpr R.signature [lo (dualLetter a), lo a] []}
    (h : ∀ a, readSlots (letterCap' a) = []) : ∀ w : Word, readSlots (wordCap lo letterCap' w) = []
  | [] => rfl
  | a :: w => by
      simp only [wordCap, readSlots_castSource, readSlots, h a, readSlots_wordCap_of h w, List.map_nil,
        List.append_nil]

/-- **The reader slots of a read cap** whose letter caps read no slot are the slots of its reader layer. -/
theorem readSlots_readCap_of {lo : Letter → Fin R.letters}
    {letterCap' : ∀ a : Letter, OExpr R.signature [lo (dualLetter a), lo a] []}
    (h : ∀ a, readSlots (letterCap' a) = []) (w : Word) :
    readSlots (readCap lo letterCap' w) = (readsSlots ((WordNode.dualWord w ++ w).map lo)).map (· + 1) := by
  change (readSlots (readsOn (S := R.signature) ((WordNode.dualWord w ++ w).map lo))).map (· + 1) ++
    (readSlots (wordCap lo letterCap' w)).map _ = _
  rw [readSlots_wordCap_of h w, readSlots_readsOn]
  simp

/-- **The turn coordinates of a cap are the reader slots of its expansion.** -/
theorem turnCoords_cap_of {q : ℕ × Bool}
    {e : OExpr R.signature ((WordNode.dualWord (portWordAt ws q) ++ portWordAt ws q).map X.letterOf) []}
    (h : X.cap (portWordAt ws q) = some e) : turnCoords X letterCup ws (.cap q) = readSlots e := by
  simp only [turnCoords, h]

/-- **The turn coordinates of a read cap** are the slots of its reader layer. -/
theorem turnCoords_cap_read_of {q : ℕ × Bool}
    (h : X.cap (portWordAt ws q) = some (readCap X.letterOf letterCap (portWordAt ws q)))
    (hFcap : ∀ a, Forced R laws (letterCap a)) :
    turnCoords X letterCup ws (.cap q) =
      (readsSlots ((WordNode.dualWord (portWordAt ws q) ++ portWordAt ws q).map X.letterOf)).map (· + 1) := by
  rw [turnCoords_cap_of h]
  exact readSlots_readCap X.letterOf letterCap hFcap _

/-- **Off the rails the cap of a word in the expansion is its read cap.** -/
theorem cap_eq_readCap_of {rail : Letter → Bool} (hcapX : ∀ w, X.cap w = some (wordCapAt X.letterOf letterCap rail w))
    {w : Word} (hr : railWord rail w = false) : X.cap w = some (readCap X.letterOf letterCap w) := by
  rw [hcapX, SymPlGH.Record.Direct.wordCapAt_of_not_railWord hr]

/-- **The turn coordinates of the cap of a word in the expansion**: none at a rail word, the reader slots of the read
cap elsewhere (Lemmas 14.23 and 14.37). -/
theorem turnCoords_cap_wordCapAt {rail : Letter → Bool}
    (hcapX : ∀ w, X.cap w = some (wordCapAt X.letterOf letterCap rail w))
    (hFcap : ∀ a, Forced R laws (letterCap a)) (q : ℕ × Bool) :
    turnCoords X letterCup ws (.cap q) =
      if railWord rail (portWordAt ws q) then []
      else (readsSlots ((WordNode.dualWord (portWordAt ws q) ++ portWordAt ws q).map X.letterOf)).map (· + 1) := by
  rw [turnCoords_cap_of (hcapX _)]
  exact SymPlGH.Record.Direct.readSlots_wordCapAt rail hFcap _

end Unique

end SymPlGH.Evaluation.Odd.Record
