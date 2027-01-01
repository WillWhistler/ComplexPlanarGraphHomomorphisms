module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenRestTables
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkOps

/-!
# The keys of the word nodes read off the oracle tokens, and the tables at every node

See Section 14. A read cup and a read cap are read at the keys of the segments
of their oracle value, one key per segment: the first and the second half of its references; a transport at the
reference of its decorated input word. On the postfix tokens of a term the references are the tokens of tag `1`
(`refsT_tokens`, `cupKeysT_tokens`, `capKeysT_tokens`, `refKey_tokens`). The value of a read cup, read cap or
transport key is read in the tables of the line keys at a node of the program, and through the expansion of the empty
word at a node off the program (`cupLook`, `capLook`, `trLook`); these are the values of the keys (`cupLook_eq`,
`capLook_eq`, `trLook_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion WordProgram Forced OExpr Letter Word dualLetter DecoProgram
  DecoNode eraseDecorated portWordAt)
open SymPlGH.Record.Direct.CompileProg (NB BB)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## The keys on tokens -/

section Keys

/-- Every decorated selection has at least one token. -/
theorem tokens_ne_nil (σ : DecoSel R R.Perms) : σ.tokens ≠ [] := by
  cases σ <;> simp [DecoSel.tokens]

/-- **The references of a term on its postfix tokens**, in order: node, member and orientation. -/
def refsT (ts : List (Tok R)) : List (ℕ × R.Perms × Bool) :=
  (ts.filter fun t => t.1 = 1).map fun t => (t.2.2.1, t.2.2.2.1, t.2.2.2.2)

/-- The references read off the tokens of a decorated selection are its references. -/
theorem refsT_tokens : ∀ σ : DecoSel R R.Perms, refsT σ.tokens = σ.refs
  | .lit _ => rfl
  | .ref _ _ _ => rfl
  | .dupRef _ _ _ _ => rfl
  | .cat x y => by
      have hx := refsT_tokens x
      have hy := refsT_tokens y
      unfold refsT at hx hy ⊢
      simp only [DecoSel.tokens, List.filter_append, List.map_append, hx, hy, DecoSel.refs]
      simp

/-- **The keys of the segments of a read cup on the tokens of its oracle value** (Lemma 14.37): the first half of the
references, each with the other orientation. -/
def cupKeysT (ts : List (Tok R)) : List (ℕ × Bool × R.Perms) :=
  ((refsT ts).take ((refsT ts).length / 2)).map fun r => (r.1, !r.2.2, r.2.1)

/-- **The keys of the segments of a read cap on the tokens of its oracle value**: the second half of the references,
each with the other orientation. -/
def capKeysT (ts : List (Tok R)) : List (ℕ × Bool × R.Perms) :=
  ((refsT ts).drop ((refsT ts).length / 2)).map fun r => (r.1, !r.2.2, r.2.1)

/-- The cup keys read off the tokens of a decorated selection are its cup segment keys. -/
theorem cupKeysT_tokens (σ : DecoSel R R.Perms) : cupKeysT σ.tokens = cupSegKeys σ := by
  simp only [cupKeysT, cupSegKeys, refsT_tokens]

/-- The cap keys read off the tokens of a decorated selection are its cap segment keys. -/
theorem capKeysT_tokens (σ : DecoSel R R.Perms) : capKeysT σ.tokens = capSegKeys σ := by
  simp only [capKeysT, capSegKeys, refsT_tokens]

/-- **The key of a transport on the tokens of its decorated input word**: a single reference. -/
def refKey (ts : List (Tok R)) : Option (ℕ × R.Perms × Bool) :=
  if ts.length = 1 ∧ (ts.headD default).1 = 1 then
    some ((ts.headD default).2.2.1, (ts.headD default).2.2.2.1, (ts.headD default).2.2.2.2)
  else none

/-- The key of a reference. -/
def refOf : DecoSel R R.Perms → Option (ℕ × R.Perms × Bool)
  | .ref i g b => some (i, g, b)
  | _ => none

/-- The reference key read off the tokens of a decorated selection is its reference. -/
theorem refKey_tokens (σ : DecoSel R R.Perms) : refKey σ.tokens = refOf σ := by
  cases σ with
  | lit s => simp [refKey, refOf, DecoSel.tokens]
  | ref i g b => simp [refKey, refOf, DecoSel.tokens]
  | dupRef s i g b => simp [refKey, refOf, DecoSel.tokens]
  | cat x y =>
      have h1 := List.length_pos_of_ne_nil (tokens_ne_nil x)
      unfold refKey
      split_ifs with hc
      · exfalso
        have := hc.1
        simp only [DecoSel.tokens, List.length_append, List.length_singleton] at this
        omega
      · rfl

end Keys

/-! ## The values of the keys at every node -/

section Looks

variable {laws : R.Laws} {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ]
  {val : Λ →* L.Kˣ}
  (X : CompressedExpansion R.signature) (cl : ℕ → Fin R.letters) (tr : Letter → ℕ → ℕ)
  (tp : Letter → ℕ → Fin R.signature.coupons)
  (tin : ∀ x M, R.signature.input (tp x M) = [X.letterOf x, cl M])
  (tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), X.letterOf x])
  (P : DecoProgram) (D : DecoReading R)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (letterCap : ∀ a : Letter, OExpr R.signature [X.letterOf (dualLetter a), X.letterOf a] [])
  (hF : ∀ a, Forced R laws (letterCap a)) (T : EvenTables M hsize Λ val)
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry)
  (letterH : Letter → R.Perms → (decoAlg P D).Sel → Fin M.blocks → T.Entry)
  (rr : Fin R.letters) (kc : Letter → Fin R.signature.coupons)
  (tinS : ∀ x M, R.signature.input ((fun z _ => kc z : Letter → ℕ → Fin R.signature.coupons) x M) = [X.letterOf x, rr])
  (toutS : ∀ x M, R.signature.output ((fun z _ => kc z : Letter → ℕ → Fin R.signature.coupons) x M) = [rr, X.letterOf x])
  (LB : LedgerOps Λ) (Gl : List ℕ)
  (cupFbP : Program (Word × R.Perms × SelWord R × Fin M.blocks) T.Entry
      (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (finBitEncoding M.blocks)))) (eBits T LB))
  (capFbP : Program (Word × R.Perms × SelWord R × SelWord R × Fin M.blocks) T.Entry
      (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (prodBitEncoding swBits (finBitEncoding M.blocks))))) (eBits T LB))
  (trFbP : Program (Word × ℕ × R.Perms × SelWord R × Fin M.blocks) T.Entry
    (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding NB (prodBitEncoding permsBits (prodBitEncoding swBits
      (finBitEncoding M.blocks))))) (eBits T LB))
  (rtabs : List (RestTab T Gl)) (n : ℕ)

/-- **The value of a read cup key**: in the tables at a node of the program, through the expansion of the empty word
off the program. -/
def cupLook (j : ℕ) (b : Bool) (g h : R.Perms) (col : Fin M.blocks) : T.Entry :=
  if j < n then restAt T Gl rtabs j (.inl (0, (b, g, h))) col else cupFbP.run ([], h, [], col)

/-- **The value of a read cap key.** -/
def capLook (j : ℕ) (b : Bool) (g h : R.Perms) (col : Fin M.blocks) : T.Entry :=
  if j < n then restAt T Gl rtabs j (.inl (1, (b, g, h))) col else capFbP.run ([], h, [], [], col)

/-- **The value of a transport key.** -/
def trLook (i : ℕ) (b : Bool) (g h : R.Perms) (col : Fin M.blocks) : T.Entry :=
  if i < n then restAt T Gl rtabs i (.inl (2, (b, g, h))) col else trFbP.run ([], 0, h, [], col)

/-- A node index beyond the program is the empty node. -/
theorem node_beyond {j : ℕ} (hj : P.length ≤ j) : P.node j = .empty := by
  simp [DecoProgram.node, List.getElem?_eq_none hj]

/-- The word of a node index beyond the program is empty. -/
theorem pw_beyond {j : ℕ} (hj : P.length ≤ j) (b : Bool) : pw (eraseDecorated P) j b = [] :=
  List.eq_nil_of_length_eq_zero (by rw [length_pw_erase, SymPlGH.Record.Direct.CompileProg.len_of_length_le hj])

/-- A reference to a node index beyond the program denotes the empty selected word. -/
theorem den_ref_beyond {j : ℕ} (hj : P.length ≤ j) (g : R.Perms) (b : Bool) :
    DecoSel.den P D (.ref j g b) = [] :=
  List.eq_nil_of_length_eq_zero (by rw [length_den_ref, SymPlGH.Record.Direct.CompileProg.len_of_length_le hj])

/-- A node index beyond the program is late. -/
theorem late_beyond {j : ℕ} (hj : P.length ≤ j) : Late P j := by
  unfold Late
  rw [node_beyond P hj]
  trivial

variable (idTabs : List (IdTab T))

end Looks

end SymPlGH.Evaluation.Odd.Record.EvenProg
