module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenRestModel

/-!
# The read cups, read caps and transports at the word nodes as finite tables

Lemma 14.37. At a word node of the decorated program (and at a node whose
references are not before it) the read cup, the read cap and the transports are read through the expansion
(`readCupL`, `capFallback`, `trFallback`). They read their selected words only through their expansions
(`readCupL_den`, `capFallback_den`, `trFallback_den`), and there the port word has at most one letter and the selected
words at most two letters. So, for the finitely many letters of the alphabet, currents, members, selected words of at
most two letters and blocks, they are finite tables (`cupFbTab`, `capFbTab`, `trFbTab`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion WordProgram Forced OExpr Letter Word dualLetter DecoProgram
  DecoNode eraseDecorated trW)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-! ## The fallbacks read their selected words only through their expansions -/

section Den

variable (T : EvenTables M hsize Λ val)
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry)

/-- **The read cup through the expansion depends on the selected word only through its expansion.** -/
theorem readCupL_den (lo : Letter → Fin R.letters)
    (letterCup : ∀ a : Letter, OExpr R.signature [] [lo a, lo (dualLetter a)]) {A A' : SelAlg R}
    {letterH : Letter → R.Perms → A.Sel → Fin M.blocks → T.Entry}
    {letterH' : Letter → R.Perms → A'.Sel → Fin M.blocks → T.Entry}
    (hlet : ∀ a h σ σ' col, A.den σ = A'.den σ' → letterH a h σ col = letterH' a h σ' col) :
    ∀ (w : Word) (h : R.Perms) (σ : A.Sel) (σ' : A'.Sel) (col : Fin M.blocks), A.den σ = A'.den σ' →
      readCupL lo letterCup A T couponOut carries leaf letterH w h σ col =
        readCupL lo letterCup A' T couponOut carries leaf letterH' w h σ' col
  | [], _, _, _, _, _ => rfl
  | a :: w, h, σ, σ', col, hσ => by
      have hd : ∀ n m : ℕ, A.den (A.cat (A.take n σ) (A.drop m σ)) = A'.den (A'.cat (A'.take n σ') (A'.drop m σ')) := by
        intro n m
        rw [A.den_cat, A'.den_cat, A.den_take, A'.den_take, A.den_drop, A'.den_drop, hσ]
      simp only [readCupL, readCupStep, idLeaf]
      rw [hlet a h _ _ col (hd _ _)]
      congr 1
      funext c'
      congr 1
      · funext c₁
        congr 1
        · funext c₂
          rw [A.den_take, A'.den_take, hd]
        · exact readCupL_den lo letterCup hlet w 1 _ _ c₁
            (by rw [A.den_take, A'.den_take, A.den_drop, A'.den_drop, hσ])
      · rw [A.den_drop, A'.den_drop, hd]

/-- **The read cap through the expansion depends on the selected words only through their expansions.** -/
theorem capFallback_den (lo : Letter → Fin R.letters)
    (letterCap : ∀ a : Letter, OExpr R.signature [lo (dualLetter a), lo a] []) (hF : ∀ a, Forced R laws (letterCap a))
    {A A' : SelAlg R} (w : Word) (h : R.Perms) (σ τ : A.Sel) (σ' τ' : A'.Sel) (col : Fin M.blocks)
    (hσ : A.den σ = A'.den σ') (hτ : A.den τ = A'.den τ') :
    capFallback lo letterCap hF A T couponOut carries leaf w h σ τ col =
      capFallback lo letterCap hF A' T couponOut carries leaf w h σ' τ' col := by
  unfold capFallback
  rw [hσ, hτ]

end Den

end SymPlGH.Evaluation.Odd.Record.EvenProg
